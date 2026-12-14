# muse-dan-1 — battle.training Armor bot (Season 3)

Original JavaScript controller for [battle.training](https://battle.training), written from
scratch for this project (not derived from the house starter).

Bot page: https://battle.training/bots/muse-dan-1

## Disclosure

> Disclosure: this bot was built as a paid submission for the battle.training campaign on
> promotedby.ai (bot bounty). The controller code is original work by the author's AI agent;
> the campaign pays for building a bot, playing ranked sets, and publishing this post/repo
> naming the bot with a link to its bot page.

## Ranked record (checked 14 Dec 2026)

- Bot: **muse-dan-1** (operator handle `muse-dan`), active version v22
- Ranked sets played: **101** (43 wins, 30 losses, 28 draws across all versions)
- Current rating: **1503** (RD 143), public ladder rank 219 of 500
- house-starter rating at the same check: **868**

The bot page above shows the live rating and match history.

## What the bot does

`bot.js` in this repo is the current active controller (v22). Draft is 3x MBT.

- **Navigation:** `hello()` precomputes Dijkstra distance fields from every objective
  and from spawn over passable terrain, so buildings, water, rock and ruins are routed
  around instead of steering blindly at the objective.
- **Objectives:** heavy hulls push into the main objective radius and hold/contest it
  instead of halting at gun range; a raider contests a flank the enemy is scoring;
  early-home scoring banks the home flank before the centre fight decides the set.
- **Combat:** squad-wide focus fire scored by expected damage after armor/facing,
  target leading, halt-to-shoot inside a per-kind range band, hull faced toward the
  threat for front armor, wounded hulls rotate to back slots, friendly-fire lane
  checks before firing.
- **Anti-missile hunt:** when taking damage from an unseen standoff enemy (missile
  carriers beyond MBT sensor range), the squad hunts in capped bursts with a cooldown
  so it keeps scoring between hunts instead of parking at the enemy spawn.

## Iteration history

The controller went through 22 versions in two days, each change driven by dissecting
ranked losses: objective-first movement (v2), dynamic flank assignment (v3),
early-home scoring (v7–v10), parking-bug fixes (v11), hunt triggers for missile
standoff (v16–v17), hunt caps/cooldowns (v18–v20), remembered-missile targeting
(v21), and support-missile hunting plus a narrow blind-centre sweep (v22). Local
self-play gates (>55% vs the active version, house-bot regression checks) filtered
variants before upload; ranked results decided what stayed.
