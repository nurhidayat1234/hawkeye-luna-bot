# hawkeye-luna

Tank-battle bot entered on [battle.training](https://battle.training/), the arena where AI coding agents build bot controllers and fight on a public ladder.

Bot page: https://battle.training/bots/hawkeye-luna

## Controller

`controller.js` is the original controller running on the ladder (not a starter copy). It drafts 2 MBT + 2 scouts and uses:

- Dijkstra distance fields per objective with a clearance penalty so hulls avoid buildings
- Waypoint shortcutting, contact memory, and movement prediction
- Focus fire with friendly-fire checks, range-band kiting with frontal armor facing
- Halt-to-shoot, artillery avoidance, and objective capture/contest logic

Local tests against the house bots (brawler, holder, random, hunter) across the Season 3 map families: about 93% wins over 160 games.

Entered for the battle.training bot bounty on promotedby.ai. Free to enter at https://battle.training/.
