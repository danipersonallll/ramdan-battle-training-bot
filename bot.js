// muse-dan-1 v3 — battle.training Armor controller (Season 3).
// v3 lessons from ranked loss vs muse-minerio54 (mbt+2apc+scout), 0-2:
//  - We won centre (w4) and the fight (enemy left with 1 APC), but that APC
//    held a w2 flank alone all game: captureWeight 2x makes it 4 pts/tick,
//    exactly centre rate, and our home flank stayed empty. Equal rate +
//    early deficit = hill_locked loss despite combat dominance.
//  - The raider MBT never left: blocked by a friendly hull, the old
//    blocked/anti-stuck logic reversed it in place for 3000+ ticks.
// v3: dynamic objective assignment (contest enemy APC flank, take home
// flank, APC scores double on centre), blocked-escape that drives around
// friendlies instead of reversing, wider slots, APC-holder focus priority.
//
// Lessons from the first ranked set (lost 0-2 to frameperfect, same draft):
//  - v1 halted its MBTs in a 15-27 tile combat band and never entered the
//    centre radius, so the enemy held the weight-4 centre from tick ~510
//    almost uninterrupted (~5 pts/tick with their flank) while we plinked.
//  - v1 sent one scout to the far flank (died / abandoned it), let scouts
//    duel MBTs frontally (8 dmg vs 20 front armor = 1), never rotated a
//    wounded MBT out of focus fire, and its gradient steering stuck hulls
//    on riverbanks for 170-240 ticks.
// v2 is objective-first: MBTs/APC push INTO the main objective radius and
// hold/contest it, one scout holds the home flank, the other screens and
// spots (sensor 30 vs MBT 20), wounded heavies rotate back, focus fire is
// scored by expected damage after armor/facing, and navigation uses
// smoothed field waypoints + separation + anti-stuck escapes.
//
// Draft is set in CONFIG.draft; the brain handles any legal squad.

const CONFIG = {
  draft: ["mbt", "mbt", "mbt"],
  apcMode: "centre",
  split: true,          // dynamic flank assignment for one MBT (strict gate)
  blockedFwd: true,     // arc around friendly hulls instead of reversing
  focusApc: true,       // kill APC objective holders first (double score)
  steadyMax: 1.0,      // fire while moving up to this speed fraction
  focusBonus: 3, focusLowHp: true,
  leadF: 0.85, aimMul: 5,
  earlyHome: true, earlyHomeUntil: 4200, // 3rd MBT scores home flank early
  wideSlots: false, sepStrong: true, woundedHome: false, splitGate: 'strict',
  hunt: true, huntMode: 'all', huntLat: 22, huntArrive: 13, // unseen-damage hunt vs standoff missile/drone
};

const FP = 65536;
const TURN = 4096;
const INF = 0x3fffffff;

let R = null, MAP = null, SIDE = 0;
let FIELDS = [], SPAWN_FIELD = null;
let SPAWN = [0, 0], ENEMY_SPAWN = [0, 0];
let OBJS = [];            // {x,y,radius,weight,idx,role:'main'|'home'|'away'}
let MAIN = null, HOME = null, AWAY = null;
let SLOTS = {};           // role slot points near MAIN
let memory = new Map();   // enemy id -> contact snapshot + seen tick
let unitState = new Map();// id -> {lastX,lastY,lastTick,stuckUntil,escapeDir,role}
let focusId = 0;
let lastSmoke = -9999, lastMine = -9999;
let lastEnemyAtMain = -9999;
let lastGroundContact = -9999, lastNearContact = -9999, prevHpTotal = null, unseenDamageTick = -9999, ENEMY_FIELD = null;
let unseenDmg = 0, huntUntil = 0, huntStart = -9999, huntCooldownUntil = 0;
let contestedBlindSince = -1;

function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
function angleTo(ax, ay, bx, by) {
  return Math.round(Math.atan2(by - ay, bx - ax) / (2 * Math.PI) * TURN) & (TURN - 1);
}
function angDiff(a, b) { const d = (b - a) & (TURN - 1); return d > TURN / 2 ? d - TURN : d; }
function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
function tileOf(x, y) { return [Math.floor(x / FP), Math.floor(y / FP)]; }
function passableTile(tx, ty) {
  if (tx < 0 || ty < 0 || tx >= MAP.width || ty >= MAP.height) return false;
  return (R.terrainSpeed[MAP.terrain[ty * MAP.width + tx]] || 0) > 0;
}
function passableAt(x, y) { const t = tileOf(x, y); return passableTile(t[0], t[1]); }
function terrainAt(x, y) { const t = tileOf(x, y); return MAP.terrain[t[1] * MAP.width + t[0]]; }

// Dijkstra distance field (travel-time cost) from a tile, passable tiles only.
function makeField(sx, sy) {
  const W = MAP.width, H = MAP.height, N = W * H;
  const field = new Int32Array(N).fill(INF);
  let seed = -1;
  outer:
  for (let r = 0; r < 10; r++) {
    for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) {
      if (passableTile(sx + dx, sy + dy)) { seed = (sy + dy) * W + (sx + dx); break outer; }
    }
  }
  if (seed < 0) return field;
  const heap = [seed];
  field[seed] = 0;
  const push = (v) => {
    heap.push(v);
    let i = heap.length - 1;
    while (i > 0) { const p = (i - 1) >> 1; if (field[heap[p]] <= field[heap[i]]) break; const t = heap[p]; heap[p] = heap[i]; heap[i] = t; i = p; }
  };
  const pop = () => {
    const top = heap[0], last = heap.pop();
    if (heap.length) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        let m = i; const l = 2 * i + 1, r = l + 1;
        if (l < heap.length && field[heap[l]] < field[heap[m]]) m = l;
        if (r < heap.length && field[heap[r]] < field[heap[m]]) m = r;
        if (m === i) break;
        const t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m;
      }
    }
    return top;
  };
  while (heap.length) {
    const cur = pop();
    const cx = cur % W, cy = (cur / W) | 0, base = field[cur];
    const nb = [cx > 0 ? cur - 1 : -1, cx < W - 1 ? cur + 1 : -1, cy > 0 ? cur - W : -1, cy < H - 1 ? cur + W : -1];
    for (const n of nb) {
      if (n < 0) continue;
      const sp = R.terrainSpeed[MAP.terrain[n]] || 0;
      if (sp <= 0) continue;
      const cost = base + Math.round(6553600 / sp);
      if (cost < field[n]) { field[n] = cost; push(n); }
    }
  }
  return field;
}

function fieldAt(field, x, y) {
  const t = tileOf(x, y);
  if (t[0] < 0 || t[1] < 0 || t[0] >= MAP.width || t[1] >= MAP.height) return INF;
  return field[t[1] * MAP.width + t[0]];
}

// Descend the gradient collecting path tiles, then return the farthest one
// reachable by a straight passable line (path smoothing; avoids the
// shore-hugging oscillation of raw 4-connected gradient descent).
function fieldWaypoint(field, x, y) {
  const W = MAP.width;
  let [tx, ty] = tileOf(x, y);
  if (!passableTile(tx, ty)) {
    let best = null, bestV = INF;
    for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) {
      if (!passableTile(tx + dx, ty + dy)) continue;
      const v = field[(ty + dy) * W + tx + dx];
      if (v < bestV) { bestV = v; best = [tx + dx, ty + dy]; }
    }
    if (!best) return null;
    tx = best[0]; ty = best[1];
  }
  let cur = field[ty * W + tx];
  if (cur >= INF) return null;
  const path = [[tx, ty]];
  let px = tx, py = ty;
  for (let s = 0; s < 14; s++) {
    let bestN = null, bestV = cur;
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]]) {
      const nx = px + dx, ny = py + dy;
      if (!passableTile(nx, ny)) continue;
      if (dx && dy && (!passableTile(px + dx, py) || !passableTile(px, py + dy))) continue; // no corner cutting
      const v = field[ny * W + nx];
      if (v < bestV) { bestV = v; bestN = [nx, ny]; }
    }
    if (!bestN) break;
    cur = bestV; px = bestN[0]; py = bestN[1];
    path.push([px, py]);
  }
  if (path.length === 1) return null;
  // farthest path point with a clear straight line from the hull
  for (let i = path.length - 1; i >= 1; i--) {
    const gx = path[i][0] * FP + FP / 2, gy = path[i][1] * FP + FP / 2;
    if (linePassable(x, y, gx, gy)) return [gx, gy];
  }
  const p = path[1];
  return [p[0] * FP + FP / 2, p[1] * FP + FP / 2];
}

function linePassable(ax, ay, bx, by) {
  const d = dist(ax, ay, bx, by);
  const steps = Math.max(1, Math.ceil(d / (FP * 0.45)));
  for (let i = 1; i < steps; i++) {
    const t = i / steps;
    if (!passableAt(ax + (bx - ax) * t, ay + (by - ay) * t)) return false;
  }
  return true;
}

// Snap a desired point to a nearby passable tile, preferring forest cover and height.
function snapPointIn(x, y, searchR, cx, cy, maxR) {
  const [tx, ty] = tileOf(x, y);
  let best = null, bestScore = Infinity;
  for (let dy = -searchR; dy <= searchR; dy++) for (let dx = -searchR; dx <= searchR; dx++) {
    const nx = tx + dx, ny = ty + dy;
    if (!passableTile(nx, ny)) continue;
    const px = nx * FP + FP / 2, py = ny * FP + FP / 2;
    if (dist(px, py, cx, cy) > maxR) continue;
    let score = dist(x, y, px, py) / FP;
    if (MAP.terrain[ny * MAP.width + nx] === 1) score -= 1.6;
    score -= (MAP.heights[ny * MAP.width + nx] || 0) * 0.012;
    if (score < bestScore) { bestScore = score; best = [px, py]; }
  }
  return best || [Math.round(cx), Math.round(cy)];
}
function snapPoint(x, y, searchR) {
  if (passableAt(x, y) && terrainAt(x, y) === 1) return [Math.round(x), Math.round(y)];
  const [tx, ty] = tileOf(x, y);
  let best = null, bestScore = Infinity;
  for (let dy = -searchR; dy <= searchR; dy++) for (let dx = -searchR; dx <= searchR; dx++) {
    const nx = tx + dx, ny = ty + dy;
    if (!passableTile(nx, ny)) continue;
    const px = nx * FP + FP / 2, py = ny * FP + FP / 2;
    let score = dist(x, y, px, py) / FP;
    if (MAP.terrain[ny * MAP.width + nx] === 1) score -= 1.6;      // forest cover
    score -= (MAP.heights[ny * MAP.width + nx] || 0) * 0.012;      // high ground
    if (score < bestScore) { bestScore = score; best = [px, py]; }
  }
  return best || [Math.round(x), Math.round(y)];
}

function steerToward(u, spec, gx, gy, order, speedFrac) {
  let want = angleTo(u.x, u.y, gx, gy);
  const rad0 = want / TURN * 2 * Math.PI;
  if (!passableAt(u.x + Math.cos(rad0) * FP * 1.7, u.y + Math.sin(rad0) * FP * 1.7)) {
    for (const off of [341, -341, 683, -683, 1024, -1024, 1365, -1365]) {
      const a = (want + off) & (TURN - 1), rad = a / TURN * 2 * Math.PI;
      if (passableAt(u.x + Math.cos(rad) * FP * 1.7, u.y + Math.sin(rad) * FP * 1.7)) { want = a; break; }
    }
  }
  const d = angDiff(u.heading, want);
  order.steer = clamp(Math.round(d / Math.max(1, spec.turnRate) * FP), -FP, FP);
  const align = Math.abs(d) > 1000 ? 0.12 : Math.abs(d) > 500 ? 0.5 : Math.abs(d) > 220 ? 0.8 : 1;
  order.throttle = Math.round(FP * align * (speedFrac == null ? 1 : speedFrac));
}

// Hull toward a threat for front armor, but only steer when meaningfully
// misaligned (steering while firing adds dispersion; MBT/APC turrets are
// independent of the hull).
function faceThreat(u, spec, gx, gy, order) {
  const want = angleTo(u.x, u.y, gx, gy);
  const d = angDiff(u.heading, want);
  order.steer = Math.abs(d) < 260 ? 0
    : clamp(Math.round(d / Math.max(1, spec.turnRate) * FP * 0.7), -FP, FP);
  order.throttle = 0;
}

function laneBlocked(u, tx, ty, friends) {
  const dx = tx - u.x, dy = ty - u.y;
  const len2 = dx * dx + dy * dy;
  if (len2 === 0) return false;
  for (const f of friends) {
    if (f.id === u.id || !f.alive || f.kind === "drone") continue;
    const t = ((f.x - u.x) * dx + (f.y - u.y) * dy) / len2;
    if (t <= 0.06 || t >= 0.94) continue;
    const px = u.x + dx * t, py = u.y + dy * t;
    if (dist(f.x, f.y, px, py) < FP * 1.05) return true;
  }
  return false;
}

function leadPoint(u, c, shellSpeed) {
  if (!shellSpeed) return [c.x, c.y];
  const d = dist(u.x, u.y, c.x, c.y);
  const flight = d / shellSpeed;
  const rad = c.heading / TURN * 2 * Math.PI;
  const vx = Math.cos(rad) * c.speed, vy = Math.sin(rad) * c.speed;
  return [Math.round(c.x + vx * flight * CONFIG.leadF), Math.round(c.y + vy * flight * CONFIG.leadF)];
}

// Expected direct-gun damage after armor/facing (0 if the gun cannot hurt it).
function effDamage(gun, shooter, c) {
  if (c.kind === "drone") return gun.antiAir ? gun.damage * 2 : 0;
  const spec = R.units[c.kind];
  if (!spec) return gun.damage;
  const fromAng = angleTo(c.x, c.y, shooter.x, shooter.y);
  const d = Math.abs(angDiff(c.heading, fromAng));
  const armor = d < 683 ? spec.armor[0] : d > 1365 ? spec.armor[2] : spec.armor[1];
  return Math.max(1, gun.damage - armor);
}

const THREAT = { mbt: 1.35, missile: 1.25, artillery: 1.15, apc: 1.0, engineer: 0.9, scout: 0.85, drone: 0.75 };

globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const pick = CONFIG.draft.slice();
    const cost = pick.reduce((c, k) => c + (d.costs[k] == null ? 99 : d.costs[k]), 0);
    const legal = cost <= d.budget && pick.length >= d.min && pick.length <= d.max
      && pick.every(k => d.roster.includes(k));
    return legal ? pick : undefined;
  },

  hello(h) {
    R = h.rules; MAP = h.map; SIDE = h.side;
    memory = new Map(); unitState = new Map();
    focusId = 0; lastSmoke = -9999; lastMine = -9999; lastEnemyAtMain = -9999;
    lastGroundContact = -9999; lastNearContact = -9999; prevHpTotal = null; unseenDamageTick = -9999; unseenDmg = 0; huntUntil = 0; huntStart = -9999; huntCooldownUntil = 0; contestedBlindSince = -1;
    const sp = MAP.spawns[SIDE], ep = MAP.spawns[1 - SIDE];
    SPAWN = [sp[0] * FP + FP / 2, sp[1] * FP + FP / 2];
    ENEMY_SPAWN = [ep[0] * FP + FP / 2, ep[1] * FP + FP / 2];
    FIELDS = (h.objectives || []).map(o => {
      const t = tileOf(o.x, o.y);
      return makeField(t[0], t[1]);
    });
    SPAWN_FIELD = makeField(sp[0], sp[1]);
    ENEMY_FIELD = makeField(ep[0], ep[1]);
    OBJS = (h.objectives || []).map((o, i) => ({ x: o.x, y: o.y, radius: o.radius, weight: o.weight, idx: i }));
    // Heaviest objective; ties (city secondary plazas) go to the one nearer
    // our spawn, never the enemy-side plaza.
    MAIN = OBJS.slice().sort((a, b) => b.weight - a.weight
      || dist(a.x, a.y, SPAWN[0], SPAWN[1]) - dist(b.x, b.y, SPAWN[0], SPAWN[1]))[0] || null;
    const rest = OBJS.filter(o => o !== MAIN)
      .sort((a, b) => dist(a.x, a.y, SPAWN[0], SPAWN[1]) - dist(b.x, b.y, SPAWN[0], SPAWN[1]));
    HOME = rest[0] || null;
    AWAY = rest[1] || null;
    // slots around MAIN: home side of the radius, spread laterally
    SLOTS = {};
    if (MAIN) {
      let hx = SPAWN[0] - MAIN.x, hy = SPAWN[1] - MAIN.y;
      const hl = Math.hypot(hx, hy) || 1; hx /= hl; hy /= hl;
      const px = -hy, py = hx;
      const at = (along, lat) => snapPointIn(MAIN.x + hx * along * FP + px * lat * FP,
                                           MAIN.y + hy * along * FP + py * lat * FP, 5,
                                           MAIN.x, MAIN.y, MAIN.radius * 0.82);
      const r = MAIN.radius / FP;
      if (CONFIG.wideSlots) {
        SLOTS.mbt0 = at(r * 0.35, -4.2);
        SLOTS.mbt1 = at(r * 0.35, 4.2);
        SLOTS.mbt2 = at(r * 0.55, 0);
      } else {
        SLOTS.mbt0 = at(r * 0.7, -1.8);
        SLOTS.mbt1 = at(r * 0.7, 1.8);
        SLOTS.mbt2 = at(r * 0.4, 0);
      }
      SLOTS.apc = at(r * 0.05, 0);
      SLOTS.eng = at(r * 0.75, 4.5);
      SLOTS.screen = at(-r * 0.25, -r * 0.85);
      SLOTS.back = at(r + 7, 0);          // wounded rotation / standoff fallback
      SLOTS.missile = snapPoint(MAIN.x + hx * 20 * FP, MAIN.y + hy * 20 * FP, 6);
      SLOTS.artillery = snapPoint(MAIN.x + hx * 27 * FP, MAIN.y + hy * 27 * FP, 6);
      SLOTS.homeDir = [hx, hy];
    }
    if (HOME) SLOTS.home = snapPointIn(HOME.x, HOME.y, 4, HOME.x, HOME.y, HOME.radius * 0.82);
    if (AWAY) SLOTS.away = snapPointIn(AWAY.x, AWAY.y, 4, AWAY.x, AWAY.y, AWAY.radius * 0.82);
  },

  tick(o) {
    const orders = [];
    const friends = o.units.filter(u => u.alive);
    const centreOpens = (R.objectives && R.objectives.centreOpensAt) || 0;
    const scoreDiff = o.score[SIDE] - o.score[1 - SIDE];
    const ticksLeft = R.maxTicks - o.tick;
    // unseen-damage detection: hp dropping with no ground contact means a
    // standoff shooter (missile/artillery spotted by a drone) is killing us
    // from outside MBT sensor range. Sitting on the hill = elimination.
    const groundContacts = o.contacts.filter(c => c.kind !== "drone");
    if (groundContacts.length) lastGroundContact = o.tick;
    // v16: a distant scout contact must not mask standoff damage (puffin
    // hybrid loss: ground contact present, missile unseen behind centre).
    // Damage counts as unseen unless an enemy is inside MBT sensor range
    // (20t) of a friendly hull, i.e. a shooter we can actually answer.
    const nearContact = groundContacts.some(c => friends.some(u => dist(c.x, c.y, u.x, u.y) <= FP * 20));
    if (nearContact) lastNearContact = o.tick;
    const hpTotal = friends.reduce((a, u) => a + u.hp, 0);
    if (prevHpTotal !== null && hpTotal < prevHpTotal && !nearContact) {
      unseenDamageTick = o.tick; unseenDmg += prevHpTotal - hpTotal;
    }
    prevHpTotal = hpTotal;
    if (nearContact) unseenDmg = Math.max(0, unseenDmg - 2);
    // trigger only on repeated unseen damage (missile hits ~50-62 each);
    // a stray shell while contact flickers must not abandon the centre.
    if (o.tick < huntUntil && o.tick - huntStart > 450) { huntUntil = 0; huntCooldownUntil = o.tick + 150; unseenDmg = 0; }
    if (CONFIG.hunt && o.tick > 300 && o.tick >= huntCooldownUntil && unseenDmg >= 55
        && o.tick - lastNearContact > 100 && o.tick - unseenDamageTick < 700) {
      if (o.tick >= huntUntil) huntStart = o.tick;
      huntUntil = Math.max(huntUntil, o.tick + 400);
    }
    // spotted-missile pair-hunt (v17cand, from bot-v16cand1): remembered
    // missile/artillery within 48t of MAIN, no enemy heavy contesting centre
    // -> pair-hunt last known pos, mbt2 keeps scoring. Combined with v16
    // nearContact unseen-damage fix (cand1 lacked it).
    let huntTarget = null;
    for (const m of memory.values()) {
      if ((m.kind === "missile" || m.kind === "artillery") && o.tick - m.seen < 500
          && MAIN && dist(m.x, m.y, MAIN.x, MAIN.y) < FP * 48) huntTarget = m;
    }
    let rememberedMissile = null;
    for (const m of memory.values()) {
      if ((m.kind === "missile" || m.kind === "artillery") && o.tick - m.seen < 500) rememberedMissile = m;
    }
    const enemyHeavyAtMain = MAIN && o.contacts.some(c => (c.kind === "mbt" || c.kind === "apc")
      && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 11);
    const missileHunt = CONFIG.hunt && huntTarget && !enemyHeavyAtMain && o.tick > 400;
    const huntActive = CONFIG.hunt && (o.tick < huntUntil || missileHunt);

    for (const c of o.contacts) {
      memory.set(c.id, { id: c.id, kind: c.kind, x: c.x, y: c.y, heading: c.heading, speed: c.speed, hpFrac: c.hpFrac, seen: o.tick });
    }
    for (const [id, m] of memory) if (o.tick - m.seen > 500) memory.delete(id);
    const remembered = [...memory.values()].filter(m => m.kind !== "drone" && o.tick - m.seen > 0);

    const objState = (ob) => ob ? (o.objectives[ob.idx] || {}) : {};
    const mainState = objState(MAIN);
    const enemyAtMain = MAIN && o.contacts.some(c => c.kind !== "drone" && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 4);
    if (enemyAtMain) lastEnemyAtMain = o.tick;
    const blindContested = MAIN && mainState.state === "contested" && !enemyAtMain;
    if (blindContested) { if (contestedBlindSince < 0) contestedBlindSince = o.tick; }
    else contestedBlindSince = -1;
    const blindSweep = contestedBlindSince >= 0 && o.tick - contestedBlindSince > 350 && scoreDiff < -700;
    const weHoldMain = MAIN && mainState.owner === SIDE && mainState.state === "held";
    const enemyHoldsMain = MAIN && mainState.owner != null && mainState.owner !== SIDE;

    // squad centroid (ground)
    let cx = 0, cy = 0, cn = 0;
    for (const u of friends) if (u.kind !== "drone") { cx += u.x; cy += u.y; cn++; }
    if (cn) { cx /= cn; cy /= cn; } else { cx = SPAWN[0]; cy = SPAWN[1]; }

    // ---- squad focus target ---------------------------------------------
    let focus = null, focusScore = -Infinity;
    for (const c of o.contacts) {
      if (c.kind === "drone") continue;
      const hpEst = (c.hpFrac / FP) * (R.units[c.kind] ? R.units[c.kind].hp : 100);
      const eff = Math.max(1, 45 - (R.units[c.kind] ? R.units[c.kind].armor[0] : 0));
      let s = (THREAT[c.kind] || 1) * eff / Math.max(18, hpEst) * (CONFIG.focusLowHp ? 160/Math.max(30,hpEst) : 1);
      s *= 1 / (1 + dist(cx, cy, c.x, c.y) / FP / 34);
      if (MAIN && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius) s *= 1.5; // contesting our points
      if (c.kind === "missile" || c.kind === "artillery") s *= 2.2; // unanswered guided DPS (vega hybrid loss)
      if (CONFIG.focusApc && c.kind === "apc" && [MAIN, HOME, AWAY].some(ob => ob && dist(c.x, c.y, ob.x, ob.y) <= ob.radius)) s *= 2.4; // APC holder scores double: kill first
      if (c.id === focusId) s *= 1.35;                                     // sticky
      if (s > focusScore) { focusScore = s; focus = c; }
    }
    if (focus) focusId = focus.id;

    // ---- role assignment (stable by kind order, heavies sorted by hp) ----
    const mbts = friends.filter(u => u.kind === "mbt").sort((a, b) => a.id - b.id);
    const scouts = friends.filter(u => u.kind === "scout").sort((a, b) => a.id - b.id);
    const roleOf = new Map();
    mbts.forEach((u, i) => roleOf.set(u.id, "mbt" + Math.min(i, 2)));
    scouts.forEach((u, i) => roleOf.set(u.id, i === 0 && HOME ? "homeScout" : i === 1 ? "screenScout" : "raidScout"));
    // wounded MBT rotation: weakest MBT drops to the back slot when a
    // healthier MBT can take the front and it is actually being shot at.
    let woundedId = 0;
    if (mbts.length >= 2) {
      const weak = mbts.slice().sort((a, b) => a.hp - b.hp)[0];
      const strong = mbts.slice().sort((a, b) => b.hp - a.hp)[0];
      if (weak.hp < 62 && strong.hp > weak.hp + 45 && o.contacts.length) woundedId = weak.id;
    }

    // Dynamic objective assignment. Centre scores MAIN.weight/tick; a flank
    // scores weight/tick, doubled with an APC inside. Never sit 3 hulls on
    // centre while an enemy APC flank matches our rate and home sits empty.
    // One MBT may leave centre (keeping >=2 hulls there, APC counts) to:
    //  1. contest an enemy-held flank (priority if APC holder / we trail)
    //  2. take the empty home flank
    let raiderId = 0, raiderObj = null;
    if (CONFIG.split && MAIN && mbts.length >= 2 && o.tick > 520) {
      const inMain = friends.filter(f => f.kind !== "drone" && dist(f.x, f.y, MAIN.x, MAIN.y) <= MAIN.radius);
      const enemyHeavyNearMain = o.contacts.some(c => (c.kind === "mbt" || c.kind === "missile" || c.kind === "artillery")
        && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 13);
      const enemyAtMainCount = o.contacts.filter(c => c.kind !== "drone"
        && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 3).length;
      const centreSecure = CONFIG.splitGate === "strict"
        ? inMain.length >= 2 && weHoldMain && enemyAtMainCount === 0 && !enemyHeavyNearMain
        : inMain.length >= 2 && (weHoldMain || enemyAtMainCount === 0);
      const endgame = ticksLeft < 800 && scoreDiff < 0;
      const enemyFlanks = [HOME, AWAY].filter(ob => ob && objState(ob).owner != null && objState(ob).owner !== SIDE);
      const homeEmpty = HOME && objState(HOME).owner == null;
      const homeOurs = HOME && objState(HOME).owner === SIDE;
      let target = null;
      if (enemyFlanks.length && (centreSecure || endgame || (scoreDiff < -1800 && enemyAtMainCount <= 1 && inMain.length >= 2))) {
        // contest the flank that bleeds most / nearest; APC-held assumed worst
        target = enemyFlanks.sort((a, b) => (b.weight - a.weight)
          || dist(a.x, a.y, cx, cy) - dist(b.x, b.y, cx, cy))[0];
        // if home is empty and the enemy flank is the far one with low
        // weight, taking home is safer value unless we trail badly
        if (homeEmpty && target === AWAY && target.weight <= 1 && scoreDiff > -1200 && !endgame) target = HOME;
      } else if (homeEmpty && centreSecure && !enemyHeavyNearMain && o.tick > 650) {
        target = HOME;
      }
      if (target && inMain.length >= 2) {
        // healthiest MBT that is not the wounded one; prefer one already
        // on the target side of centre (clear exit lane)
        const cand = mbts.filter(m => m.id !== woundedId && m.hp > 62)
          .sort((a, b) => (b.hp - dist(b.x, b.y, target.x, target.y) / FP * 1.2)
                        - (a.hp - dist(a.x, a.y, target.x, target.y) / FP * 1.2))[0];
        if (cand) { raiderId = cand.id; raiderObj = target; }
      }
      void homeOurs;
    }
    // APC assignment: centre by default (double centre rate). A second APC
    // takes home flank; apcMode flank sends the first APC home instead.
    const apcs = friends.filter(u => u.kind === "apc").sort((a, b) => a.id - b.id);
    const apcObj = new Map();
    apcs.forEach((u, i) => {
      if (CONFIG.apcMode === "flank" && i === 0 && HOME) apcObj.set(u.id, HOME);
      else if (i === 0) apcObj.set(u.id, MAIN);
      else if (HOME && objState(HOME).owner !== SIDE) apcObj.set(u.id, HOME);
      else if (AWAY && objState(AWAY).owner !== SIDE) apcObj.set(u.id, AWAY);
      else apcObj.set(u.id, MAIN);
    });

    for (const u of o.units) {
      if (!u.alive) continue;
      const spec = R.units[u.kind];
      const gun = spec.gun || { mode: "none", maxRange: 0, damage: 0 };
      const order = { id: u.id };
      const role = roleOf.get(u.id) || u.kind;
      let st = unitState.get(u.id);
      if (!st) { st = { lastX: u.x, lastY: u.y, lastTick: o.tick, escapeUntil: 0, escapeDir: (u.id % 2 ? 1 : -1), parkX: u.x, parkY: u.y, parkSince: o.tick }; unitState.set(u.id, st); }
      if (dist(u.x, u.y, st.parkX, st.parkY) > FP * 2.5) { st.parkX = u.x; st.parkY = u.y; st.parkSince = o.tick; }

      // per-unit target: best expected-damage contact in/near gun range
      let target = null, targetScore = -Infinity, targetDist = Infinity;
      for (const c of o.contacts) {
        const eff = gun.mode === "direct" ? effDamage(gun, u, c) : 0;
        if (gun.mode === "direct" && eff <= 0) continue;
        const d = dist(u.x, u.y, c.x, c.y);
        const hpEst = (c.hpFrac / FP) * (R.units[c.kind] ? R.units[c.kind].hp : 100);
        let s = (THREAT[c.kind] || 1) * Math.max(eff, 1) / Math.max(16, hpEst);
        s *= 1 / (1 + d / FP / 30);
        if (focus && c.id === focus.id) s *= CONFIG.focusBonus;
        if (c.kind === "missile" || c.kind === "artillery") s *= 1.8;
        if (MAIN && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius) s *= 1.4;
        if (s > targetScore) { targetScore = s; target = c; targetDist = d; }
      }
      const nearestEnemy = o.contacts.filter(c => c.kind !== "drone")
        .sort((a, b) => dist(u.x, u.y, a.x, a.y) - dist(u.x, u.y, b.x, b.y))[0] || null;
      const nearestDist = nearestEnemy ? dist(u.x, u.y, nearestEnemy.x, nearestEnemy.y) : Infinity;

      // ---- decide movement goal -----------------------------------------
      let goal = null, goalField = MAIN ? FIELDS[MAIN.idx] : null, arrive = FP * 1.6;
      let holdPosition = false;   // sit and fight from here
      let fleePoint = null;

      const inMain = MAIN && dist(u.x, u.y, MAIN.x, MAIN.y) <= MAIN.radius;
      const ammoOut = u.ammo === 0 && (u.kind === "mbt" || u.kind === "missile" || u.kind === "artillery");

      if (u.kind === "drone") {
        // spot over the main objective toward the enemy, flee AA
        let gx = MAIN ? MAIN.x + (ENEMY_SPAWN[0] - MAIN.x) * 0.22 : cx;
        let gy = MAIN ? MAIN.y + (ENEMY_SPAWN[1] - MAIN.y) * 0.22 : cy;
        gx += Math.sin((o.tick + u.id * 53) / 110) * FP * 7;
        gy += Math.cos((o.tick + u.id * 53) / 110) * FP * 7;
        for (const c of o.contacts) {
          if (c.kind === "scout" || c.kind === "apc" || c.kind === "missile") {
            const d = dist(u.x, u.y, c.x, c.y);
            if (d < FP * 19) { gx = u.x + (u.x - c.x) * 2.2; gy = u.y + (u.y - c.y) * 2.2; }
          }
        }
        goal = [gx, gy]; goalField = null; arrive = FP * 2.5;
      } else if (role === "homeScout" && HOME) {
        const homeState = objState(HOME);
        const threatNear = nearestEnemy && dist(nearestEnemy.x, nearestEnemy.y, HOME.x, HOME.y) < FP * 20;
        const heavyThreat = threatNear && (nearestEnemy.kind === "mbt" || nearestEnemy.kind === "missile" || nearestEnemy.kind === "artillery");
        if (u.hp < 22 && nearestDist < FP * 18) fleePoint = SPAWN;
        else if (heavyThreat && nearestDist < FP * 17) {
          // kite away from the heavy, toward our heavies; retake when clear
          fleePoint = MAIN ? [SLOTS.back[0], SLOTS.back[1]] : SPAWN;
        } else if (target && target.kind !== "mbt" && targetDist < FP * 18 && nearestDist > FP * 10) {
          goal = null; // duel light units around the point (handled below)
        } else {
          goal = SLOTS.home; goalField = FIELDS[HOME.idx]; arrive = FP * 1.2;
          if (dist(u.x, u.y, HOME.x, HOME.y) <= HOME.radius * 0.7) holdPosition = true;
        }
        void homeState;
      } else if (role === "screenScout" || role === "raidScout") {
        const raid = (role === "raidScout" || (role === "screenScout" && AWAY
          && objState(AWAY).owner != null && objState(AWAY).owner !== SIDE
          && weHoldMain && !enemyAtMain && o.tick > 900)) && AWAY;
        if (u.hp < 20 && nearestDist < FP * 18) fleePoint = SPAWN;
        else if (raid && o.tick > 700) {
          goal = SLOTS.away; goalField = FIELDS[AWAY.idx]; arrive = FP * 1.4;
          if (dist(u.x, u.y, AWAY.x, AWAY.y) <= AWAY.radius * 0.8) holdPosition = true; // contest: stop their scoring
        }
        else {
          // screen: inside main edge, but kite enemy heavies at 19-24 tiles.
          // Leash: never screen far ahead of our heavies (a lone scout at
          // centre just dies); wait at the back slot until they arrive.
          const heavyDist = mbts.length && MAIN
            ? Math.min(...mbts.map(m => dist(m.x, m.y, MAIN.x, MAIN.y))) : 0;
          goal = (heavyDist > FP * 17 && MAIN && dist(u.x, u.y, MAIN.x, MAIN.y) < heavyDist - FP * 8)
            ? SLOTS.back
            : (SLOTS.screen || (MAIN ? [MAIN.x, MAIN.y] : SPAWN));
          arrive = FP * 2;
          if (nearestEnemy && (nearestEnemy.kind === "mbt" || nearestEnemy.kind === "missile") && nearestDist < FP * 18.5) {
            const away = angleTo(nearestEnemy.x, nearestEnemy.y, u.x, u.y);
            const rad = away / TURN * 2 * Math.PI;
            fleePoint = [u.x + Math.cos(rad) * FP * 10, u.y + Math.sin(rad) * FP * 10];
          } else if (target && target.kind !== "mbt" && targetDist <= FP * 18) {
            goal = null; // light duel
          }
        }
      } else if (u.kind === "mbt" || u.kind === "apc" || u.kind === "engineer") {
        if (role === "mbt2" && rememberedMissile && enemyHeavyAtMain && o.tick > 350
            && dist(rememberedMissile.x, rememberedMissile.y, MAIN.x, MAIN.y) < FP * 42
            && o.tick - rememberedMissile.seen < 350) {
          // support-missile hunt: enemy heavies contest centre so pair-hunt is
          // blocked, but the remembered missile behind them is unanswered DPS
          // (jajang hybrid loss). mbt2 leaves flank scoring to kill it.
          goal = [rememberedMissile.x, rememberedMissile.y]; goalField = null; arrive = FP * 5;
        } else if (huntActive && u.kind === "mbt" && (CONFIG.huntMode === "all" || role !== "mbt2")
            && !(missileHunt && o.tick >= huntUntil && role === "mbt2")) {
          // sweep toward the enemy side spread laterally; chase any contact
          if (rememberedMissile && (!nearestEnemy || nearestEnemy.kind === "scout" || nearestEnemy.kind === "drone")) {
            goal = [rememberedMissile.x, rememberedMissile.y]; goalField = null; arrive = FP * 6;
          }
          else if (nearestEnemy) { goal = [nearestEnemy.x, nearestEnemy.y]; goalField = null; arrive = FP * CONFIG.huntArrive; }
          else {
            const ax = ENEMY_SPAWN[0] - SPAWN[0], ay = ENEMY_SPAWN[1] - SPAWN[1];
            const al = Math.hypot(ax, ay) || 1, px = -ay / al, py = ax / al;
            const lat = role === "mbt0" ? -30 : role === "mbt1" ? 30 : 0;
            goal = [ENEMY_SPAWN[0] + (ax/al)*18*FP + px * lat * FP, ENEMY_SPAWN[1] + (ay/al)*18*FP + py * lat * FP];
            goalField = ENEMY_FIELD; arrive = FP * 3;
          }
        } else if (role === "mbt1" && HOME && MAIN
            && o.contacts.filter(c => (c.kind === "mbt" || c.kind === "missile" || c.kind === "artillery")
                 && dist(c.x, c.y, HOME.x, HOME.y) < FP * 20).length >= 2
            && mbts.some(m => m.id !== u.id && dist(m.x, m.y, HOME.x, HOME.y) <= HOME.radius + FP * 4)
            && mbts.some(m => m.id !== u.id && dist(m.x, m.y, MAIN.x, MAIN.y) <= MAIN.radius)) {
          // deathball raid on home flank: mbt1 rotates to make it 2v3 at flank
          // while mbt0 keeps scoring centre alone (bulbasaur loss pattern)
          goal = [HOME.x + FP * 3, HOME.y - FP * 3]; goalField = FIELDS[HOME.idx]; arrive = FP * 1.6;
          if (dist(u.x, u.y, HOME.x, HOME.y) <= HOME.radius * 0.8) holdPosition = true;
        } else if (CONFIG.earlyHome && role === "mbt2" && HOME && o.tick < CONFIG.earlyHomeUntil
            && !(MAIN && o.tick < 2400
              && o.contacts.filter(c => (c.kind === "mbt" && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 18)
                   || ((c.kind === "missile" || c.kind === "artillery") && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 24)).length >= 2
              && mbts.filter(m => dist(m.x, m.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 4).length
                 < o.contacts.filter(c => (c.kind === "mbt" && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 18)
                   || ((c.kind === "missile" || c.kind === "artillery") && dist(c.x, c.y, MAIN.x, MAIN.y) <= MAIN.radius + FP * 24)).length)) {
          // earlyHome recall: enemy heavies rushing centre outnumber our
          // centre hulls (brawler mirror) -> mbt2 abandons home flank and
          // joins centre instead of losing the 2v3 (fable-tridente losses)
          goal = SLOTS.home; goalField = FIELDS[HOME.idx]; arrive = FP * 1.4;
          if (dist(u.x, u.y, HOME.x, HOME.y) <= HOME.radius * 0.75) holdPosition = true;
        } else if (u.id === raiderId && raiderObj && u.hp > 55) {
          goal = (raiderObj === HOME ? SLOTS.home : SLOTS.away) || [raiderObj.x, raiderObj.y]; goalField = FIELDS[raiderObj.idx]; arrive = FP * 1.6;
          if (dist(u.x, u.y, raiderObj.x, raiderObj.y) <= raiderObj.radius * 0.75) holdPosition = true;
        } else if (ammoOut && u.kind === "mbt" && scoreDiff > -800 && mbts.length >= 2) {
          goal = SPAWN; goalField = SPAWN_FIELD; arrive = FP * 2; // resupply, partner holds
        } else if (u.kind === "apc" && apcObj.get(u.id) && apcObj.get(u.id) !== MAIN) {
          const ob = apcObj.get(u.id);
          goal = (ob === HOME ? SLOTS.home : SLOTS.away) || [ob.x, ob.y];
          goalField = FIELDS[ob.idx]; arrive = FP * 1.4;
          if (dist(u.x, u.y, ob.x, ob.y) <= ob.radius * 0.7) holdPosition = true;
        } else if (CONFIG.woundedHome && u.id === woundedId && HOME && objState(HOME).owner == null && o.tick > 650) {
          goal = SLOTS.home; goalField = FIELDS[HOME.idx]; arrive = FP * 1.6; // score home flank while safe
          if (dist(u.x, u.y, HOME.x, HOME.y) <= HOME.radius * 0.75) holdPosition = true;
        } else if (u.id === woundedId && !inMain) {
          goal = SLOTS.back; arrive = FP * 2;
        } else if (u.id === woundedId && u.hp < 34 && nearestDist < FP * 20) {
          goal = SLOTS.back; arrive = FP * 2; // break contact, preserve the gun
        } else if (blindSweep && MAIN && role === "mbt1") {
          const phase = Math.floor((o.tick - contestedBlindSince) / 250) % 4;
          const baseAng = Math.atan2(SPAWN[1] - MAIN.y, SPAWN[0] - MAIN.x);
          const ang = baseAng + (phase - 1.5) * 0.9 + Math.PI;
          const rr = MAIN.radius * 0.55;
          goal = [MAIN.x + Math.cos(ang) * rr, MAIN.y + Math.sin(ang) * rr];
          goalField = null; arrive = FP * 1.2;
          if (dist(u.x, u.y, goal[0], goal[1]) < FP * 1.5) holdPosition = true;
        } else {
          goal = SLOTS[role] || SLOTS.apc || SLOTS.mbt0 || (MAIN ? [MAIN.x, MAIN.y] : SPAWN);
          if (u.kind === "apc") goal = SLOTS.apc;
          if (u.kind === "engineer") goal = SLOTS.eng;
          arrive = FP * 1.5;
          if (inMain && dist(u.x, u.y, goal[0], goal[1]) < FP * 5.2) holdPosition = true;
        }
      } else if (u.kind === "missile" || u.kind === "artillery") {
        goal = SLOTS[u.kind] || SPAWN;
        arrive = FP * 2.5;
        if (nearestDist < FP * 13) fleePoint = SPAWN;
        else if (dist(u.x, u.y, goal[0], goal[1]) < FP * 3) holdPosition = true;
      } else {
        goal = MAIN ? [MAIN.x, MAIN.y] : SPAWN;
      }

      // anti-park watchdog: a heavy parked >300 ticks outside every
      // objective radius with no enemy near is scoring nothing and
      // fighting nothing (slot snapped outside radius, hunt parking,
      // resupply limbo). Send it to the nearest objective centre.
      if ((u.kind === "mbt" || u.kind === "apc") && !fleePoint && o.tick - st.parkSince > 300
          && nearestDist > FP * 18
          && !OBJS.some(ob => dist(u.x, u.y, ob.x, ob.y) <= ob.radius)) {
        const ob = OBJS.slice().sort((a, b) =>
          (dist(u.x, u.y, a.x, a.y) - (objState(a).owner === SIDE ? FP * 6 : 0))
          - (dist(u.x, u.y, b.x, b.y) - (objState(b).owner === SIDE ? FP * 6 : 0)))[0];
        if (ob) { goal = [ob.x, ob.y]; goalField = FIELDS[ob.idx]; arrive = FP * 1.2; holdPosition = false; }
      }

      // artillery warning dodge (ground units)
      let dodging = false;
      if (u.kind !== "drone") {
        for (const inc of o.incoming || []) {
          if (dist(u.x, u.y, inc.x, inc.y) < FP * 4.4) {
            const away = angleTo(inc.x, inc.y, u.x, u.y) + (u.id % 2 ? 900 : -900);
            const rad = away / TURN * 2 * Math.PI;
            steerToward(u, spec, u.x + Math.cos(rad) * FP * 9, u.y + Math.sin(rad) * FP * 9, order, 1);
            dodging = true;
            break;
          }
        }
      }

      // ---- movement execution --------------------------------------------
      let wantMove = false;
      if (!dodging && o.canMove) {
        if (fleePoint) {
          wantMove = true;
          const wp = goalField && dist(u.x, u.y, fleePoint[0], fleePoint[1]) > FP * 9
            ? fieldWaypoint(goalField, u.x, u.y) : null;
          // fleeing uses direct steering (field points at the objective)
          steerToward(u, spec, fleePoint[0], fleePoint[1], order, 1);
          void wp;
        } else if (goal === null && target) {
          // light-unit duel: keep a firing band, strafe between shots
          wantMove = true;
          const band = u.kind === "scout" ? [FP * 12.5, FP * 16.5] : [FP * 8, FP * 12];
          if (targetDist < band[0]) {
            faceThreat(u, spec, target.x, target.y, order);
            order.throttle = -FP;
            if (u.kind === "scout") order.steer = clamp(Math.round(angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y)) / Math.max(1, spec.turnRate) * FP), -FP, FP);
          } else if (targetDist > band[1]) {
            steerToward(u, spec, target.x, target.y, order, 1);
          } else if (u.reload > 5) {
            const sideStep = ((o.tick >> 4) + u.id) % 2 === 0 ? 1 : -1;
            const a = angleTo(u.x, u.y, target.x, target.y) + sideStep * 1024;
            const rad = a / TURN * 2 * Math.PI;
            steerToward(u, spec, u.x + Math.cos(rad) * FP * 6, u.y + Math.sin(rad) * FP * 6, order, 0.85);
          } else {
            faceThreat(u, spec, target.x, target.y, order);
            if (u.kind === "scout") order.steer = clamp(Math.round(angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y)) / Math.max(1, spec.turnRate) * FP), -FP, FP);
          }
        } else if (goal) {
          const dGoal = dist(u.x, u.y, goal[0], goal[1]);
          if (holdPosition || dGoal <= arrive) {
            const face = target || nearestEnemy || (remembered[0] || null);
            if (face) faceThreat(u, spec, face.x, face.y, order);
            else faceThreat(u, spec, ENEMY_SPAWN[0], ENEMY_SPAWN[1], order);
            if (u.kind === "scout" && target) {
              order.steer = clamp(Math.round(angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y)) / Math.max(1, spec.turnRate) * FP), -FP, FP);
            }
          } else {
            wantMove = true;
            let gx = goal[0], gy = goal[1];
            if (goalField && dGoal > FP * 7) {
              const wp = fieldWaypoint(goalField, u.x, u.y);
              if (wp) { gx = wp[0]; gy = wp[1]; }
            }
            // separation: don't drive through a friendly hull; strong
            // lateral push so a hull leaving centre arcs around its mates
            for (const f of friends) {
              if (f.id === u.id || f.kind === "drone") continue;
              const fd = dist(u.x, u.y, f.x, f.y);
              if (fd < FP * (CONFIG.sepStrong ? 3.6 : 2.6)) {
                const a = angleTo(f.x, f.y, u.x, u.y);
                const rad = a / TURN * 2 * Math.PI;
                const push = CONFIG.sepStrong ? FP * (3.6 - fd / FP) * 1.5 : FP * 2.2;
                gx += Math.cos(rad) * push; gy += Math.sin(rad) * push;
              }
            }
            steerToward(u, spec, gx, gy, order, 1);
            // slow down on final approach so we stop inside the radius
            if (dGoal < FP * 4) order.throttle = Math.round(order.throttle * clamp(dGoal / (FP * 4), 0.35, 1));
          }
        }
      }

      // anti-stuck: wanting to move but barely moving -> reverse + turn out.
      // Only judge windows fully inside canMove (startup is 40 frozen ticks)
      // and leave a cooldown after each escape so it cannot retrigger itself.
      if (!o.canMove) { st.lastX = u.x; st.lastY = u.y; st.lastTick = o.tick; }
      else if (o.tick - st.lastTick >= 40) {
        const moved = dist(u.x, u.y, st.lastX, st.lastY);
        if (wantMove && moved < FP * 0.4 && u.kind !== "drone" && o.tick > st.escapeUntil + 50) {
          st.escapeUntil = o.tick + 24;
          st.escapeDir = -st.escapeDir;
          st.escapes = (st.escapes || 0) + 1;
        }
        st.lastX = u.x; st.lastY = u.y; st.lastTick = o.tick;
      }
      if (!CONFIG.blockedFwd && o.tick < st.escapeUntil && u.kind !== "drone") {
        order.throttle = -FP;
        order.steer = FP * st.escapeDir;
      } else if (o.tick < st.escapeUntil && u.kind !== "drone") {
        // drive FORWARD in an arc out of the jam (reversing in place next
        // to a friendly hull deadlocked the v2 raider for 3000 ticks);
        // reverse only on alternate escapes (terrain wedge)
        if ((st.escapes || 0) % 2 === 1) {
          order.throttle = -FP;
          order.steer = FP * st.escapeDir;
        } else {
          order.throttle = Math.round(FP * 0.85);
          order.steer = FP * st.escapeDir;
        }
      } else if (!CONFIG.blockedFwd && u.blocked && wantMove && u.kind !== "drone") {
        order.throttle = -Math.round(FP * 0.8);
        order.steer = FP * st.escapeDir;
      } else if (u.blocked && wantMove && u.kind !== "drone") {
        // blocked by a hull: arc around it toward the goal side
        let nearestF = null, nd = Infinity;
        for (const f of friends) {
          if (f.id === u.id || f.kind === "drone") continue;
          const fd = dist(u.x, u.y, f.x, f.y);
          if (fd < nd) { nd = fd; nearestF = f; }
        }
        if (nearestF && nd < FP * 3.2) {
          const away = angleTo(nearestF.x, nearestF.y, u.x, u.y);
          const rad = away / TURN * 2 * Math.PI;
          steerToward(u, spec, u.x + Math.cos(rad) * FP * 7, u.y + Math.sin(rad) * FP * 7, order, 0.9);
        } else {
          order.throttle = Math.round(FP * 0.7);
          order.steer = FP * st.escapeDir;
        }
      }

      // ---- weapons ---------------------------------------------------------
      if (gun.mode === "direct" && target) {
        const aim = leadPoint(u, target, gun.shellSpeed);
        order.aimAt = aim;
        const aimed = Math.abs(angDiff(u.turret, angleTo(u.x, u.y, aim[0], aim[1]))) <= Math.max(8, gun.aimTolerance) * CONFIG.aimMul;
        const speedFrac = Math.abs(u.speed) / Math.max(1, spec.maxSpeed);
        const steady = speedFrac <= CONFIG.steadyMax || targetDist < FP * 12;
        let fireOk = u.reload === 0 && aimed && steady && targetDist <= gun.maxRange * 0.995
          && !laneBlocked(u, aim[0], aim[1], friends);
        // ammo discipline: last MBT rounds only for armour / kill shots
        if (fireOk && u.kind === "mbt" && u.ammo > 0 && u.ammo <= 4) {
          const hpEst = (target.hpFrac / FP) * (R.units[target.kind] ? R.units[target.kind].hp : 100);
          if (!(target.kind === "mbt" || target.kind === "missile" || target.kind === "artillery" || hpEst <= effDamage(gun, u, target))) fireOk = false;
        }
        // scouts: don't waste position revealing shots that do 1 dmg to a
        // healthy MBT front unless it is nearly dead or contesting main
        if (fireOk && u.kind === "scout" && target.kind === "mbt" && effDamage(gun, u, target) <= 1) {
          const hpEst = (target.hpFrac / FP) * R.units.mbt.hp;
          if (hpEst > 26 && !(MAIN && dist(target.x, target.y, MAIN.x, MAIN.y) <= MAIN.radius)) fireOk = false;
        }
        if (fireOk) order.fire = true;
      } else if (gun.mode === "direct" && !target) {
        // pre-aim turret at memory / enemy approach so the first shot is fast
        const m = remembered[0];
        if (m) order.aimAt = [m.x, m.y];
        else if (MAIN) order.aimAt = [Math.round(MAIN.x + (ENEMY_SPAWN[0] - MAIN.x) * 0.18),
                                      Math.round(MAIN.y + (ENEMY_SPAWN[1] - MAIN.y) * 0.18)];
      } else if (u.kind === "missile") {
        const lockTarget = (focus && focus.kind !== "drone") ? focus
          : (remembered.find(m => m.kind === "mbt") || remembered[0] || null);
        if (lockTarget) {
          order.target = lockTarget.id;
          const d = dist(u.x, u.y, lockTarget.x, lockTarget.y);
          if (u.reload === 0 && u.lockTarget === lockTarget.id && u.lockTicks >= (gun.lockTicks || 50)
              && d >= gun.minRange && d <= gun.maxRange && u.ammo !== 0) {
            order.fire = true;
          }
        }
      } else if (u.kind === "artillery") {
        let shot = null;
        const cand = [...o.contacts.filter(c => c.kind !== "drone"), ...remembered];
        cand.sort((a, b) => (THREAT[b.kind] || 1) - (THREAT[a.kind] || 1));
        for (const m of cand) {
          const d = dist(u.x, u.y, m.x, m.y);
          if (d < gun.minRange * 1.05 || d > gun.maxRange * 0.95) continue;
          const flightTicks = 40 + d / FP;
          const rad = m.heading / TURN * 2 * Math.PI;
          const px = Math.round(m.x + Math.cos(rad) * m.speed * flightTicks * 0.75);
          const py = Math.round(m.y + Math.sin(rad) * m.speed * flightTicks * 0.75);
          let safe = true;
          for (const f of friends) if (dist(f.x, f.y, px, py) < FP * 5.5) { safe = false; break; }
          if (safe) { shot = [px, py]; break; }
        }
        if (!shot && enemyHoldsMain && MAIN && !friends.some(f => dist(f.x, f.y, MAIN.x, MAIN.y) < FP * 6)) {
          const d = dist(u.x, u.y, MAIN.x, MAIN.y);
          if (d >= gun.minRange * 1.05 && d <= gun.maxRange * 0.95) shot = [MAIN.x, MAIN.y];
        }
        if (shot && u.reload === 0 && u.ammo !== 0) order.fire = shot;
        else if (spec.secondary && target && u.reload2 === 0 && targetDist <= spec.secondary.maxRange) {
          order.aimAt = [target.x, target.y];
          order.fire = true;
        }
      } else if (spec.secondary && u.kind === "engineer" && target) {
        if (u.reload2 === 0 && targetDist <= spec.secondary.maxRange
            && Math.abs(angDiff(u.heading, angleTo(u.x, u.y, target.x, target.y))) < 170) {
          order.fire = true;
        }
      }

      // ---- engineer abilities ----------------------------------------------
      if (u.kind === "engineer" && u.charges) {
        if (u.charges.smoke > 0 && o.tick - lastSmoke > 300 && inMain && enemyAtMain
            && friends.some(f => (f.kind === "apc" || f.kind === "mbt") && dist(f.x, f.y, MAIN.x, MAIN.y) <= MAIN.radius)) {
          order.ability = "smoke"; lastSmoke = o.tick;
        } else if (u.charges.mine > 0 && o.tick - lastMine > 260 && inMain
            && Math.abs(u.speed) < spec.maxSpeed * 0.2 && o.tick > centreOpens) {
          order.ability = "mine"; lastMine = o.tick;
        }
      }

      orders.push(order);
    }
    void scoreDiff; void ticksLeft; void weHoldMain; void lastEnemyAtMain;
    return { units: orders };
  },
};
