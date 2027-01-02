# Sources and terms

New files of this project (`PricedCut`, `PricedBridge`, `PModel`, `PWalk`, `PFast`, `PClose`, `PCheck`, `PSound`, `PStart`, `PNumbers`, `PSearch`,
`PComp`, `PFastC`, `PCloseC`, the `PMach` and `PFlat` files, `Final137`, `AlmanacLink`, `AlmanacSolution`, the case files `One` to `Seven` and `Eight` and their certificate files):
MIT license, `licenses/LICENSE-MIT.txt`. They were written with substantial help from Claude (Anthropic).

Everything else is taken from other projects and keeps its terms:

* **Osman Kaan Cesur**, *A lower bound of 46,135 for superpermutations on eight symbols*, https://github.com/osmankaancesur/superpermutation-46135
  (Almanac b/74): all other Lean files in the root folder, MIT license, `licenses/LICENSE-MIT.txt`. Files that the new proof does not need were
  left out; `#print` lines were removed; nothing else was changed.

That project itself includes the following, which are included here for the same reason (only the modules that are needed):

* Jakub Halfar, modules in `LowerBounds/` and `Superperm/`, among them Theorem N, https://github.com/jhalfar/superpermutations . Apache-2.0, `licenses/halfar-LICENSE.txt` and
  `licenses/halfar-NOTICE.txt`.
* Zach Hunter and Uku Raudvere, modules in `Hunter/`, https://github.com/urdvr/superpermutations-hunter . Apache-2.0, `licenses/hunter-LICENSE.txt`.
* Xiaolong Liu, modules in `PreimageChain/`, https://github.com/Haruhiyuki/superpermutations-preimage-chain-lower-bounds . CC BY 4.0, `licenses/preimage-LICENSE.txt`.
* Jay Pantone, `Challenge.lean`, https://github.com/jaypantone/superperm-upper-43-80 . Apache-2.0, `licenses/pantone-LICENSE.txt`.
* Jay Pantone, Superpermutation Almanac, https://superpermutations.com/lean.txt : the definitions in `AlmanacDefs.lean`, `AlmanacStatement.lean` and `AlmanacChallenge.lean`.

No author of these sources is represented as endorsing this result.
