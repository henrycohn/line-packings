module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

/-! # Gram checks for row 23860 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23860_19_gram69_run : box23860_19_gram67_right.bind (run row23860Orientation.signs 0 0x0) = box23860_19_gram67_right :=
  run_from_zero row23860Orientation.signs 0 box23860_19_gram67_right

private def box23860_19_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram67_right 0 0 1 11 (137186845035174) false).map Grid.toRows)
private def box23860_19_gram69_left : Option (Grid 12) := box23860_19_gram69_leftRows.map Grid.ofRows
private theorem box23860_19_gram69_left_eq : splitChild? row23860Orientation.signs box23860_19_gram67_right 0 0 1 11 (137186845035174) false = box23860_19_gram69_left := by decide +kernel

private def box23860_19_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram67_right 0 0 1 11 (137186845035174) true).map Grid.toRows)
private def box23860_19_gram69_right : Option (Grid 12) := box23860_19_gram69_rightRows.map Grid.ofRows
private theorem box23860_19_gram69_right_eq : splitChild? row23860Orientation.signs box23860_19_gram67_right 0 0 1 11 (137186845035174) true = box23860_19_gram69_right := by decide +kernel

private def box23860_19_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram69_left.bind (run row23860Orientation.signs 4 0x61b5654054b143b1))).map Grid.toRows)
private def box23860_19_gram70_run0 : Option (Grid 12) := box23860_19_gram70_run0Rows.map Grid.ofRows
private theorem box23860_19_gram70_run0_eq : (box23860_19_gram69_left.bind (run row23860Orientation.signs 4 0x61b5654054b143b1)) = box23860_19_gram70_run0 := by decide +kernel

private theorem box23860_19_gram70_run : box23860_19_gram69_left.bind (run row23860Orientation.signs 4 0x61b5654054b143b1) = box23860_19_gram70_run0 :=
  box23860_19_gram70_run0_eq

private def box23860_19_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram70_run0 0 0 0 5 (186980824145202) false).map Grid.toRows)
private def box23860_19_gram70_left : Option (Grid 12) := box23860_19_gram70_leftRows.map Grid.ofRows
private theorem box23860_19_gram70_left_eq : splitChild? row23860Orientation.signs box23860_19_gram70_run0 0 0 0 5 (186980824145202) false = box23860_19_gram70_left := by decide +kernel

private def box23860_19_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram70_run0 0 0 0 5 (186980824145202) true).map Grid.toRows)
private def box23860_19_gram70_right : Option (Grid 12) := box23860_19_gram70_rightRows.map Grid.ofRows
private theorem box23860_19_gram70_right_eq : splitChild? row23860Orientation.signs box23860_19_gram70_run0 0 0 0 5 (186980824145202) true = box23860_19_gram70_right := by decide +kernel

private def box23860_19_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram70_left.bind (run row23860Orientation.signs 8 0x2153321073857032b051405121505310))).map Grid.toRows)
private def box23860_19_gram71_run0 : Option (Grid 12) := box23860_19_gram71_run0Rows.map Grid.ofRows
private theorem box23860_19_gram71_run0_eq : (box23860_19_gram70_left.bind (run row23860Orientation.signs 8 0x2153321073857032b051405121505310)) = box23860_19_gram71_run0 := by decide +kernel

private theorem box23860_19_gram71_run : box23860_19_gram70_left.bind (run row23860Orientation.signs 8 0x2153321073857032b051405121505310) = box23860_19_gram71_run0 :=
  box23860_19_gram71_run0_eq

private def box23860_19_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram71_run0 0 0 1 11 (125854292573733) false).map Grid.toRows)
private def box23860_19_gram71_left : Option (Grid 12) := box23860_19_gram71_leftRows.map Grid.ofRows
private theorem box23860_19_gram71_left_eq : splitChild? row23860Orientation.signs box23860_19_gram71_run0 0 0 1 11 (125854292573733) false = box23860_19_gram71_left := by decide +kernel

private def box23860_19_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram71_run0 0 0 1 11 (125854292573733) true).map Grid.toRows)
private def box23860_19_gram71_right : Option (Grid 12) := box23860_19_gram71_rightRows.map Grid.ofRows
private theorem box23860_19_gram71_right_eq : splitChild? row23860Orientation.signs box23860_19_gram71_run0 0 0 1 11 (125854292573733) true = box23860_19_gram71_right := by decide +kernel

private def box23860_19_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram71_left.bind (run row23860Orientation.signs 32 0x21b5a243a3726052b261b061425164b021b042606540321021b5a243a3726052b261b061425164b021b06540321021b56052b261b06121b0654021b5a243a3726052b261b06164b061b021b04260425065406052b26143514251405164b0654061b554b1b0512130))).map Grid.toRows)
private def box23860_19_gram72_run0 : Option (Grid 12) := box23860_19_gram72_run0Rows.map Grid.ofRows
private theorem box23860_19_gram72_run0_eq : (box23860_19_gram71_left.bind (run row23860Orientation.signs 32 0x21b5a243a3726052b261b061425164b021b042606540321021b5a243a3726052b261b061425164b021b06540321021b56052b261b06121b0654021b5a243a3726052b261b06164b061b021b04260425065406052b26143514251405164b0654061b554b1b0512130)) = box23860_19_gram72_run0 := by decide +kernel

private def box23860_19_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram72_run0.bind (run row23860Orientation.signs 20 0x21b5a243a3726052b261b061425164b021b042606540321021b5a243a3726052b261b061425164b0))).map Grid.toRows)
private def box23860_19_gram72_run32 : Option (Grid 12) := box23860_19_gram72_run32Rows.map Grid.ofRows
private theorem box23860_19_gram72_run32_eq : (box23860_19_gram72_run0.bind (run row23860Orientation.signs 20 0x21b5a243a3726052b261b061425164b021b042606540321021b5a243a3726052b261b061425164b0)) = box23860_19_gram72_run32 := by decide +kernel

private theorem box23860_19_gram72_run : box23860_19_gram71_left.bind (run row23860Orientation.signs 52 0x21b5a243a3726052b261b061425164b021b042606540321021b5a243a3726052b261b061425164b021b06540321021b56052b261b06121b0654021b5a243a3726052b261b06164b061b021b04260425065406052b26143514251405164b0654061b554b1b0512130) = box23860_19_gram72_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x21b5a243a3726052b261b061425164b021b042606540321021b5a243a3726052b261b061425164b021b06540321021b56052b261b06121b0654021b5a243a3726052b261b06164b061b021b04260425065406052b26143514251405164b0654061b554b1b0512130 box23860_19_gram72_run0_eq (box23860_19_gram72_run32_eq)

private def box23860_19_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram72_run32 0 0 0 5 (176730115113882) false).map Grid.toRows)
private def box23860_19_gram72_left : Option (Grid 12) := box23860_19_gram72_leftRows.map Grid.ofRows
private theorem box23860_19_gram72_left_eq : splitChild? row23860Orientation.signs box23860_19_gram72_run32 0 0 0 5 (176730115113882) false = box23860_19_gram72_left := by decide +kernel

private def box23860_19_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram72_run32 0 0 0 5 (176730115113882) true).map Grid.toRows)
private def box23860_19_gram72_right : Option (Grid 12) := box23860_19_gram72_rightRows.map Grid.ofRows
private theorem box23860_19_gram72_right_eq : splitChild? row23860Orientation.signs box23860_19_gram72_run32 0 0 0 5 (176730115113882) true = box23860_19_gram72_right := by decide +kernel

private def box23860_19_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram72_left.bind (run row23860Orientation.signs 32 0x829792879785987597a498b395b385b392b382b3b9639753b2539562b352635263427532b2614351425192315421b321532194b064b091b061b021b0b96092604260916074206120b2104210321021b5738590b3705361b2b352605260427532b2614261b351b2514251b0514051b960325021505310))).map Grid.toRows)
private def box23860_19_gram73_run0 : Option (Grid 12) := box23860_19_gram73_run0Rows.map Grid.ofRows
private theorem box23860_19_gram73_run0_eq : (box23860_19_gram72_left.bind (run row23860Orientation.signs 32 0x829792879785987597a498b395b385b392b382b3b9639753b2539562b352635263427532b2614351425192315421b321532194b064b091b061b021b0b96092604260916074206120b2104210321021b5738590b3705361b2b352605260427532b2614261b351b2514251b0514051b960325021505310)) = box23860_19_gram73_run0 := by decide +kernel

private def box23860_19_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram73_run0.bind (run row23860Orientation.signs 27 0x829792879785987597a498b395b385b392b382b3b9639753b2539562b352635263427532b2614351425192315421b321532194b064b0))).map Grid.toRows)
private def box23860_19_gram73_run32 : Option (Grid 12) := box23860_19_gram73_run32Rows.map Grid.ofRows
private theorem box23860_19_gram73_run32_eq : (box23860_19_gram73_run0.bind (run row23860Orientation.signs 27 0x829792879785987597a498b395b385b392b382b3b9639753b2539562b352635263427532b2614351425192315421b321532194b064b0)) = box23860_19_gram73_run32 := by decide +kernel

private theorem box23860_19_gram73_run : box23860_19_gram72_left.bind (run row23860Orientation.signs 59 0x829792879785987597a498b395b385b392b382b3b9639753b2539562b352635263427532b2614351425192315421b321532194b064b091b061b021b0b96092604260916074206120b2104210321021b5738590b3705361b2b352605260427532b2614261b351b2514251b0514051b960325021505310) = box23860_19_gram73_run32 :=
  run_from_eq row23860Orientation.signs 32 27 0x829792879785987597a498b395b385b392b382b3b9639753b2539562b352635263427532b2614351425192315421b321532194b064b091b061b021b0b96092604260916074206120b2104210321021b5738590b3705361b2b352605260427532b2614261b351b2514251b0514051b960325021505310 box23860_19_gram73_run0_eq (box23860_19_gram73_run32_eq)

def box23860_19_gram73 : Tree 12 := .close 59 0x829792879785987597a498b395b385b392b382b3b9639753b2539562b352635263427532b2614351425192315421b321532194b064b091b061b021b0b96092604260916074206120b2104210321021b5738590b3705361b2b352605260427532b2614261b351b2514251b0514051b960325021505310
private theorem box23860_19_gram73_checked : box23860_19_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram72_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram73_run (by decide +kernel)

private def box23860_19_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram72_right.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a5327532a640a5406540a340a2403210a3b9a0b921b57385a07260527532b261425164b0b960ba406540321021b57385a394a243a072605275327032b261425194b064b0b96042606540321021b57385a394a243a3726052b261b3514351b05194b064b0b9609460426042502150654053103210))).map Grid.toRows)
private def box23860_19_gram74_run0 : Option (Grid 12) := box23860_19_gram74_run0Rows.map Grid.ofRows
private theorem box23860_19_gram74_run0_eq : (box23860_19_gram72_right.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a5327532a640a5406540a340a2403210a3b9a0b921b57385a07260527532b261425164b0b960ba406540321021b57385a394a243a072605275327032b261425194b064b0b96042606540321021b57385a394a243a3726052b261b3514351b05194b064b0b9609460426042502150654053103210)) = box23860_19_gram74_run0 := by decide +kernel

private def box23860_19_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram74_run0.bind (run row23860Orientation.signs 31 0x613063a9a375a5436052a5327532a640a5406540a340a2403210a3b9a0b921b57385a07260527532b261425164b0b960ba406540321021b57385a394a243))).map Grid.toRows)
private def box23860_19_gram74_run32 : Option (Grid 12) := box23860_19_gram74_run32Rows.map Grid.ofRows
private theorem box23860_19_gram74_run32_eq : (box23860_19_gram74_run0.bind (run row23860Orientation.signs 31 0x613063a9a375a5436052a5327532a640a5406540a340a2403210a3b9a0b921b57385a07260527532b261425164b0b960ba406540321021b57385a394a243)) = box23860_19_gram74_run32 := by decide +kernel

private theorem box23860_19_gram74_run : box23860_19_gram72_right.bind (run row23860Orientation.signs 63 0x613063a9a375a5436052a5327532a640a5406540a340a2403210a3b9a0b921b57385a07260527532b261425164b0b960ba406540321021b57385a394a243a072605275327032b261425194b064b0b96042606540321021b57385a394a243a3726052b261b3514351b05194b064b0b9609460426042502150654053103210) = box23860_19_gram74_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x613063a9a375a5436052a5327532a640a5406540a340a2403210a3b9a0b921b57385a07260527532b261425164b0b960ba406540321021b57385a394a243a072605275327032b261425194b064b0b96042606540321021b57385a394a243a3726052b261b3514351b05194b064b0b9609460426042502150654053103210 box23860_19_gram74_run0_eq (box23860_19_gram74_run32_eq)

def box23860_19_gram74 : Tree 12 := .close 63 0x613063a9a375a5436052a5327532a640a5406540a340a2403210a3b9a0b921b57385a07260527532b261425164b0b960ba406540321021b57385a394a243a072605275327032b261425194b064b0b96042606540321021b57385a394a243a3726052b261b3514351b05194b064b0b9609460426042502150654053103210
private theorem box23860_19_gram74_checked : box23860_19_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram72_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram74_run (by decide +kernel)

def box23860_19_gram72 : Tree 12 := .split 52 0x21b5a243a3726052b261b061425164b021b042606540321021b5a243a3726052b261b061425164b021b06540321021b56052b261b06121b0654021b5a243a3726052b261b06164b061b021b04260425065406052b26143514251405164b0654061b554b1b0512130 0 5 (176730115113882) box23860_19_gram73 box23860_19_gram74
private theorem box23860_19_gram72_checked : box23860_19_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram71_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram72_run box23860_19_gram72_left_eq box23860_19_gram72_right_eq box23860_19_gram73_checked box23860_19_gram74_checked

private def box23860_19_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram71_right.bind (run row23860Orientation.signs 32 0xa164a693a193916363b261b29162b3526352a342b261426142515421b321432164b092b061b021b042606120b210321021b5a3946042b261b061435142514051432194b064b021b0b960426061b521b5a1b4605254b1b261b061b05161b02130))).map Grid.toRows)
private def box23860_19_gram75_run0 : Option (Grid 12) := box23860_19_gram75_run0Rows.map Grid.ofRows
private theorem box23860_19_gram75_run0_eq : (box23860_19_gram71_right.bind (run row23860Orientation.signs 32 0xa164a693a193916363b261b29162b3526352a342b261426142515421b321432164b092b061b021b042606120b210321021b5a3946042b261b061435142514051432194b064b021b0b960426061b521b5a1b4605254b1b261b061b05161b02130)) = box23860_19_gram75_run0 := by decide +kernel

private def box23860_19_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram75_run0.bind (run row23860Orientation.signs 16 0xa164a693a193916363b261b29162b3526352a342b261426142515421b3214321))).map Grid.toRows)
private def box23860_19_gram75_run32 : Option (Grid 12) := box23860_19_gram75_run32Rows.map Grid.ofRows
private theorem box23860_19_gram75_run32_eq : (box23860_19_gram75_run0.bind (run row23860Orientation.signs 16 0xa164a693a193916363b261b29162b3526352a342b261426142515421b3214321)) = box23860_19_gram75_run32 := by decide +kernel

private theorem box23860_19_gram75_run : box23860_19_gram71_right.bind (run row23860Orientation.signs 48 0xa164a693a193916363b261b29162b3526352a342b261426142515421b321432164b092b061b021b042606120b210321021b5a3946042b261b061435142514051432194b064b021b0b960426061b521b5a1b4605254b1b261b061b05161b02130) = box23860_19_gram75_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0xa164a693a193916363b261b29162b3526352a342b261426142515421b321432164b092b061b021b042606120b210321021b5a3946042b261b061435142514051432194b064b021b0b960426061b521b5a1b4605254b1b261b061b05161b02130 box23860_19_gram75_run0_eq (box23860_19_gram75_run32_eq)

def box23860_19_gram75 : Tree 12 := .close 48 0xa164a693a193916363b261b29162b3526352a342b261426142515421b321432164b092b061b021b042606120b210321021b5a3946042b261b061435142514051432194b064b021b0b960426061b521b5a1b4605254b1b261b061b05161b02130
private theorem box23860_19_gram75_checked : box23860_19_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram71_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram75_run (by decide +kernel)

def box23860_19_gram71 : Tree 12 := .split 8 0x2153321073857032b051405121505310 1 11 (125854292573733) box23860_19_gram72 box23860_19_gram75
private theorem box23860_19_gram71_checked : box23860_19_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram70_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram71_run box23860_19_gram71_left_eq box23860_19_gram71_right_eq box23860_19_gram72_checked box23860_19_gram75_checked

private def box23860_19_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram70_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_19_gram76_run0 : Option (Grid 12) := box23860_19_gram76_run0Rows.map Grid.ofRows
private theorem box23860_19_gram76_run0_eq : (box23860_19_gram70_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_19_gram76_run0 := by decide +kernel

private theorem box23860_19_gram76_run : box23860_19_gram70_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_19_gram76_run0 :=
  box23860_19_gram76_run0_eq

private def box23860_19_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram76_run0 0 0 1 11 (125854292573733) false).map Grid.toRows)
private def box23860_19_gram76_left : Option (Grid 12) := box23860_19_gram76_leftRows.map Grid.ofRows
private theorem box23860_19_gram76_left_eq : splitChild? row23860Orientation.signs box23860_19_gram76_run0 0 0 1 11 (125854292573733) false = box23860_19_gram76_left := by decide +kernel

private def box23860_19_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram76_run0 0 0 1 11 (125854292573733) true).map Grid.toRows)
private def box23860_19_gram76_right : Option (Grid 12) := box23860_19_gram76_rightRows.map Grid.ofRows
private theorem box23860_19_gram76_right_eq : splitChild? row23860Orientation.signs box23860_19_gram76_run0 0 0 1 11 (125854292573733) true = box23860_19_gram76_right := by decide +kernel

private def box23860_19_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram76_left.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23860_19_gram77_run0 : Option (Grid 12) := box23860_19_gram77_run0Rows.map Grid.ofRows
private theorem box23860_19_gram77_run0_eq : (box23860_19_gram76_left.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_19_gram77_run0 := by decide +kernel

private theorem box23860_19_gram77_run : box23860_19_gram76_left.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_19_gram77_run0 :=
  box23860_19_gram77_run0_eq

private def box23860_19_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram77_run0 0 0 0 5 (197231533176521) false).map Grid.toRows)
private def box23860_19_gram77_left : Option (Grid 12) := box23860_19_gram77_leftRows.map Grid.ofRows
private theorem box23860_19_gram77_left_eq : splitChild? row23860Orientation.signs box23860_19_gram77_run0 0 0 0 5 (197231533176521) false = box23860_19_gram77_left := by decide +kernel

private def box23860_19_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram77_run0 0 0 0 5 (197231533176521) true).map Grid.toRows)
private def box23860_19_gram77_right : Option (Grid 12) := box23860_19_gram77_rightRows.map Grid.ofRows
private theorem box23860_19_gram77_right_eq : splitChild? row23860Orientation.signs box23860_19_gram77_run0 0 0 0 5 (197231533176521) true = box23860_19_gram77_right := by decide +kernel

private def box23860_19_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram77_left.bind (run row23860Orientation.signs 32 0xa9409430a0b940a990a49043a07294b0b9a094a0b960a253a5439043a072a53294a0a340a240a3b9a0b9a072a562ba40a240a0b9a072ba40a640a243a072a39442537053a243a372703294b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310))).map Grid.toRows)
private def box23860_19_gram78_run0 : Option (Grid 12) := box23860_19_gram78_run0Rows.map Grid.ofRows
private theorem box23860_19_gram78_run0_eq : (box23860_19_gram77_left.bind (run row23860Orientation.signs 32 0xa9409430a0b940a990a49043a07294b0b9a094a0b960a253a5439043a072a53294a0a340a240a3b9a0b9a072a562ba40a240a0b9a072ba40a640a243a072a39442537053a243a372703294b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310)) = box23860_19_gram78_run0 := by decide +kernel

private def box23860_19_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram78_run0.bind (run row23860Orientation.signs 23 0xa9409430a0b940a990a49043a07294b0b9a094a0b960a253a5439043a072a53294a0a340a240a3b9a0b9a072a562))).map Grid.toRows)
private def box23860_19_gram78_run32 : Option (Grid 12) := box23860_19_gram78_run32Rows.map Grid.ofRows
private theorem box23860_19_gram78_run32_eq : (box23860_19_gram78_run0.bind (run row23860Orientation.signs 23 0xa9409430a0b940a990a49043a07294b0b9a094a0b960a253a5439043a072a53294a0a340a240a3b9a0b9a072a562)) = box23860_19_gram78_run32 := by decide +kernel

private theorem box23860_19_gram78_run : box23860_19_gram77_left.bind (run row23860Orientation.signs 55 0xa9409430a0b940a990a49043a07294b0b9a094a0b960a253a5439043a072a53294a0a340a240a3b9a0b9a072a562ba40a240a0b9a072ba40a640a243a072a39442537053a243a372703294b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310) = box23860_19_gram78_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0xa9409430a0b940a990a49043a07294b0b9a094a0b960a253a5439043a072a53294a0a340a240a3b9a0b9a072a562ba40a240a0b9a072ba40a640a243a072a39442537053a243a372703294b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310 box23860_19_gram78_run0_eq (box23860_19_gram78_run32_eq)

def box23860_19_gram78 : Tree 12 := .close 55 0xa9409430a0b940a990a49043a07294b0b9a094a0b960a253a5439043a072a53294a0a340a240a3b9a0b9a072a562ba40a240a0b9a072ba40a640a243a072a39442537053a243a372703294b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310
private theorem box23860_19_gram78_checked : box23860_19_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram77_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram78_run (by decide +kernel)

private def box23860_19_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram77_right.bind (run row23860Orientation.signs 32 0x9064904394b094a0904394a0a072a243a043a3b9a396a6b0ba40a6406340a0b96052a0b164b0b960ba40a1b4a072ba40a24365b2a372a072a243a3727032321042532153a243a372321042532153a243a37232107385b25342532153b3514351b251b051325021505310))).map Grid.toRows)
private def box23860_19_gram79_run0 : Option (Grid 12) := box23860_19_gram79_run0Rows.map Grid.ofRows
private theorem box23860_19_gram79_run0_eq : (box23860_19_gram77_right.bind (run row23860Orientation.signs 32 0x9064904394b094a0904394a0a072a243a043a3b9a396a6b0ba40a6406340a0b96052a0b164b0b960ba40a1b4a072ba40a24365b2a372a072a243a3727032321042532153a243a372321042532153a243a37232107385b25342532153b3514351b251b051325021505310)) = box23860_19_gram79_run0 := by decide +kernel

private def box23860_19_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram79_run0.bind (run row23860Orientation.signs 21 0x9064904394b094a0904394a0a072a243a043a3b9a396a6b0ba40a6406340a0b96052a0b164b0b960ba40))).map Grid.toRows)
private def box23860_19_gram79_run32 : Option (Grid 12) := box23860_19_gram79_run32Rows.map Grid.ofRows
private theorem box23860_19_gram79_run32_eq : (box23860_19_gram79_run0.bind (run row23860Orientation.signs 21 0x9064904394b094a0904394a0a072a243a043a3b9a396a6b0ba40a6406340a0b96052a0b164b0b960ba40)) = box23860_19_gram79_run32 := by decide +kernel

private theorem box23860_19_gram79_run : box23860_19_gram77_right.bind (run row23860Orientation.signs 53 0x9064904394b094a0904394a0a072a243a043a3b9a396a6b0ba40a6406340a0b96052a0b164b0b960ba40a1b4a072ba40a24365b2a372a072a243a3727032321042532153a243a372321042532153a243a37232107385b25342532153b3514351b251b051325021505310) = box23860_19_gram79_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x9064904394b094a0904394a0a072a243a043a3b9a396a6b0ba40a6406340a0b96052a0b164b0b960ba40a1b4a072ba40a24365b2a372a072a243a3727032321042532153a243a372321042532153a243a37232107385b25342532153b3514351b251b051325021505310 box23860_19_gram79_run0_eq (box23860_19_gram79_run32_eq)

def box23860_19_gram79 : Tree 12 := .close 53 0x9064904394b094a0904394a0a072a243a043a3b9a396a6b0ba40a6406340a0b96052a0b164b0b960ba40a1b4a072ba40a24365b2a372a072a243a3727032321042532153a243a372321042532153a243a37232107385b25342532153b3514351b251b051325021505310
private theorem box23860_19_gram79_checked : box23860_19_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram77_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram79_run (by decide +kernel)

def box23860_19_gram77 : Tree 12 := .split 2 0x405154b1 0 5 (197231533176521) box23860_19_gram78 box23860_19_gram79
private theorem box23860_19_gram77_checked : box23860_19_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram76_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram77_run box23860_19_gram77_left_eq box23860_19_gram77_right_eq box23860_19_gram78_checked box23860_19_gram79_checked

private def box23860_19_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram76_right.bind (run row23860Orientation.signs 18 0x2153a243a372321021b542532153b26142614351405161b0321061b521b554b1b261b051))).map Grid.toRows)
private def box23860_19_gram80_run0 : Option (Grid 12) := box23860_19_gram80_run0Rows.map Grid.ofRows
private theorem box23860_19_gram80_run0_eq : (box23860_19_gram76_right.bind (run row23860Orientation.signs 18 0x2153a243a372321021b542532153b26142614351405161b0321061b521b554b1b261b051)) = box23860_19_gram80_run0 := by decide +kernel

private theorem box23860_19_gram80_run : box23860_19_gram76_right.bind (run row23860Orientation.signs 18 0x2153a243a372321021b542532153b26142614351405161b0321061b521b554b1b261b051) = box23860_19_gram80_run0 :=
  box23860_19_gram80_run0_eq

private def box23860_19_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram80_run0 0 0 0 5 (197231533176521) false).map Grid.toRows)
private def box23860_19_gram80_left : Option (Grid 12) := box23860_19_gram80_leftRows.map Grid.ofRows
private theorem box23860_19_gram80_left_eq : splitChild? row23860Orientation.signs box23860_19_gram80_run0 0 0 0 5 (197231533176521) false = box23860_19_gram80_left := by decide +kernel

private def box23860_19_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram80_run0 0 0 0 5 (197231533176521) true).map Grid.toRows)
private def box23860_19_gram80_right : Option (Grid 12) := box23860_19_gram80_rightRows.map Grid.ofRows
private theorem box23860_19_gram80_right_eq : splitChild? row23860Orientation.signs box23860_19_gram80_run0 0 0 0 5 (197231533176521) true = box23860_19_gram80_right := by decide +kernel

private def box23860_19_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram80_left.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3a24365b2a372a07271327032b261425194b064b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310))).map Grid.toRows)
private def box23860_19_gram81_run0 : Option (Grid 12) := box23860_19_gram81_run0Rows.map Grid.ofRows
private theorem box23860_19_gram81_run0_eq : (box23860_19_gram80_left.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3a24365b2a372a07271327032b261425194b064b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310)) = box23860_19_gram81_run0 := by decide +kernel

private def box23860_19_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram81_run0.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3))).map Grid.toRows)
private def box23860_19_gram81_run32 : Option (Grid 12) := box23860_19_gram81_run32Rows.map Grid.ofRows
private theorem box23860_19_gram81_run32_eq : (box23860_19_gram81_run0.bind (run row23860Orientation.signs 32 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3)) = box23860_19_gram81_run32 := by decide +kernel

private def box23860_19_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram81_run32.bind (run row23860Orientation.signs 22 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a5))).map Grid.toRows)
private def box23860_19_gram81_run64 : Option (Grid 12) := box23860_19_gram81_run64Rows.map Grid.ofRows
private theorem box23860_19_gram81_run64_eq : (box23860_19_gram81_run32.bind (run row23860Orientation.signs 22 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a5)) = box23860_19_gram81_run64 := by decide +kernel

private theorem box23860_19_gram81_run : box23860_19_gram80_left.bind (run row23860Orientation.signs 86 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3a24365b2a372a07271327032b261425194b064b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310) = box23860_19_gram81_run64 :=
  run_from_eq row23860Orientation.signs 32 54 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3a24365b2a372a07271327032b261425194b064b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310 box23860_19_gram81_run0_eq (run_from_eq row23860Orientation.signs 32 22 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3 box23860_19_gram81_run32_eq (box23860_19_gram81_run64_eq))

def box23860_19_gram81 : Tree 12 := .close 86 0x613063a96097709697a576a5a693a54395439043a532753294b094a0a6406540a340a3b9a0b963a9957697a573a5a375a543a2439043a072956263526052a53275327621a2b092b061b094a0ba40a640a5406540a34071203210a3b9a0b921b5a394a0726052b960ba4090b3a24365b2a372a07271327032b261425194b064b0b9604260321021b57385b253a243a37260527681b2614261b3514351b0514051425032502150654071205310
private theorem box23860_19_gram81_checked : box23860_19_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram80_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram81_run (by decide +kernel)

private def box23860_19_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram80_right.bind (run row23860Orientation.signs 32 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2a372a07260527032b261426194b0321042532153a24365b2a372b960426032107385b25342532153a243a3726052b3514351b051405142502150654053103210))).map Grid.toRows)
private def box23860_19_gram82_run0 : Option (Grid 12) := box23860_19_gram82_run0Rows.map Grid.ofRows
private theorem box23860_19_gram82_run0_eq : (box23860_19_gram80_right.bind (run row23860Orientation.signs 32 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2a372a07260527032b261426194b0321042532153a24365b2a372b960426032107385b25342532153a243a3726052b3514351b051405142502150654053103210)) = box23860_19_gram82_run0 := by decide +kernel

private def box23860_19_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram82_run0.bind (run row23860Orientation.signs 32 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2))).map Grid.toRows)
private def box23860_19_gram82_run32 : Option (Grid 12) := box23860_19_gram82_run32Rows.map Grid.ofRows
private theorem box23860_19_gram82_run32_eq : (box23860_19_gram82_run0.bind (run row23860Orientation.signs 32 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2)) = box23860_19_gram82_run32 := by decide +kernel

private def box23860_19_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram82_run32.bind (run row23860Orientation.signs 5 0x6430431063a960a940a9))).map Grid.toRows)
private def box23860_19_gram82_run64 : Option (Grid 12) := box23860_19_gram82_run64Rows.map Grid.ofRows
private theorem box23860_19_gram82_run64_eq : (box23860_19_gram82_run32.bind (run row23860Orientation.signs 5 0x6430431063a960a940a9)) = box23860_19_gram82_run64 := by decide +kernel

private theorem box23860_19_gram82_run : box23860_19_gram80_right.bind (run row23860Orientation.signs 69 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2a372a07260527032b261426194b0321042532153a24365b2a372b960426032107385b25342532153a243a3726052b3514351b051405142502150654053103210) = box23860_19_gram82_run64 :=
  run_from_eq row23860Orientation.signs 32 37 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2a372a07260527032b261426194b0321042532153a24365b2a372b960426032107385b25342532153a243a3726052b3514351b051405142502150654053103210 box23860_19_gram82_run0_eq (run_from_eq row23860Orientation.signs 32 5 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2 box23860_19_gram82_run32_eq (box23860_19_gram82_run64_eq))

def box23860_19_gram82 : Tree 12 := .close 69 0x6430431063a960a940a990a49043a07294b094a0b960a640a340a253a543a0439043a072a53264b0a2b094a0ba40a540a340a3b9a0b9a072a2b0ba40a0b9a0726052b960ba40a24365b2a372a07260527032b261426194b0321042532153a24365b2a372b960426032107385b25342532153a243a3726052b3514351b051405142502150654053103210
private theorem box23860_19_gram82_checked : box23860_19_gram82.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram80_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram82_run (by decide +kernel)

def box23860_19_gram80 : Tree 12 := .split 18 0x2153a243a372321021b542532153b26142614351405161b0321061b521b554b1b261b051 0 5 (197231533176521) box23860_19_gram81 box23860_19_gram82
private theorem box23860_19_gram80_checked : box23860_19_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram76_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram80_run box23860_19_gram80_left_eq box23860_19_gram80_right_eq box23860_19_gram81_checked box23860_19_gram82_checked

def box23860_19_gram76 : Tree 12 := .split 2 0x73855310 1 11 (125854292573733) box23860_19_gram77 box23860_19_gram80
private theorem box23860_19_gram76_checked : box23860_19_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram70_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram76_run box23860_19_gram76_left_eq box23860_19_gram76_right_eq box23860_19_gram77_checked box23860_19_gram80_checked

def box23860_19_gram70 : Tree 12 := .split 4 0x61b5654054b143b1 0 5 (186980824145202) box23860_19_gram71 box23860_19_gram76
private theorem box23860_19_gram70_checked : box23860_19_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram69_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram70_run box23860_19_gram70_left_eq box23860_19_gram70_right_eq box23860_19_gram71_checked box23860_19_gram76_checked

private def box23860_19_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram69_right.bind (run row23860Orientation.signs 9 0x61b565b2b26161b5a1b4b25365b2b351b251))).map Grid.toRows)
private def box23860_19_gram83_run0 : Option (Grid 12) := box23860_19_gram83_run0Rows.map Grid.ofRows
private theorem box23860_19_gram83_run0_eq : (box23860_19_gram69_right.bind (run row23860Orientation.signs 9 0x61b565b2b26161b5a1b4b25365b2b351b251)) = box23860_19_gram83_run0 := by decide +kernel

private theorem box23860_19_gram83_run : box23860_19_gram69_right.bind (run row23860Orientation.signs 9 0x61b565b2b26161b5a1b4b25365b2b351b251) = box23860_19_gram83_run0 :=
  box23860_19_gram83_run0_eq

private def box23860_19_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram83_run0 0 0 0 5 (186980824145202) false).map Grid.toRows)
private def box23860_19_gram83_left : Option (Grid 12) := box23860_19_gram83_leftRows.map Grid.ofRows
private theorem box23860_19_gram83_left_eq : splitChild? row23860Orientation.signs box23860_19_gram83_run0 0 0 0 5 (186980824145202) false = box23860_19_gram83_left := by decide +kernel

private def box23860_19_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram83_run0 0 0 0 5 (186980824145202) true).map Grid.toRows)
private def box23860_19_gram83_right : Option (Grid 12) := box23860_19_gram83_rightRows.map Grid.ofRows
private theorem box23860_19_gram83_right_eq : splitChild? row23860Orientation.signs box23860_19_gram83_run0 0 0 0 5 (186980824145202) true = box23860_19_gram83_right := by decide +kernel

private def box23860_19_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram83_left.bind (run row23860Orientation.signs 11 0x521021b5b26161b021b0612021b56052b261b0512150))).map Grid.toRows)
private def box23860_19_gram84_run0 : Option (Grid 12) := box23860_19_gram84_run0Rows.map Grid.ofRows
private theorem box23860_19_gram84_run0_eq : (box23860_19_gram83_left.bind (run row23860Orientation.signs 11 0x521021b5b26161b021b0612021b56052b261b0512150)) = box23860_19_gram84_run0 := by decide +kernel

private theorem box23860_19_gram84_run : box23860_19_gram83_left.bind (run row23860Orientation.signs 11 0x521021b5b26161b021b0612021b56052b261b0512150) = box23860_19_gram84_run0 :=
  box23860_19_gram84_run0_eq

def box23860_19_gram84 : Tree 12 := .close 11 0x521021b5b26161b021b0612021b56052b261b0512150
private theorem box23860_19_gram84_checked : box23860_19_gram84.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram83_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram84_run (by decide +kernel)

private def box23860_19_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram83_right.bind (run row23860Orientation.signs 25 0x2153321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b261321021b57385b2532153b261b3515310))).map Grid.toRows)
private def box23860_19_gram85_run0 : Option (Grid 12) := box23860_19_gram85_run0Rows.map Grid.ofRows
private theorem box23860_19_gram85_run0_eq : (box23860_19_gram83_right.bind (run row23860Orientation.signs 25 0x2153321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b261321021b57385b2532153b261b3515310)) = box23860_19_gram85_run0 := by decide +kernel

private theorem box23860_19_gram85_run : box23860_19_gram83_right.bind (run row23860Orientation.signs 25 0x2153321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b261321021b57385b2532153b261b3515310) = box23860_19_gram85_run0 :=
  box23860_19_gram85_run0_eq

private def box23860_19_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram85_run0 0 0 1 11 (148519397496615) false).map Grid.toRows)
private def box23860_19_gram85_left : Option (Grid 12) := box23860_19_gram85_leftRows.map Grid.ofRows
private theorem box23860_19_gram85_left_eq : splitChild? row23860Orientation.signs box23860_19_gram85_run0 0 0 1 11 (148519397496615) false = box23860_19_gram85_left := by decide +kernel

private def box23860_19_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram85_run0 0 0 1 11 (148519397496615) true).map Grid.toRows)
private def box23860_19_gram85_right : Option (Grid 12) := box23860_19_gram85_rightRows.map Grid.ofRows
private theorem box23860_19_gram85_right_eq : splitChild? row23860Orientation.signs box23860_19_gram85_run0 0 0 1 11 (148519397496615) true = box23860_19_gram85_right := by decide +kernel

private def box23860_19_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram85_left.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231b3214321b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051a5414260321061b521b5215365b2605254b1b261b351b0513210))).map Grid.toRows)
private def box23860_19_gram86_run0 : Option (Grid 12) := box23860_19_gram86_run0Rows.map Grid.ofRows
private theorem box23860_19_gram86_run0_eq : (box23860_19_gram85_left.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231b3214321b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051a5414260321061b521b5215365b2605254b1b261b351b0513210)) = box23860_19_gram86_run0 := by decide +kernel

private def box23860_19_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram86_run0.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231))).map Grid.toRows)
private def box23860_19_gram86_run32 : Option (Grid 12) := box23860_19_gram86_run32Rows.map Grid.ofRows
private theorem box23860_19_gram86_run32_eq : (box23860_19_gram86_run0.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231)) = box23860_19_gram86_run32 := by decide +kernel

private def box23860_19_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram86_run32.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231))).map Grid.toRows)
private def box23860_19_gram86_run64 : Option (Grid 12) := box23860_19_gram86_run64Rows.map Grid.ofRows
private theorem box23860_19_gram86_run64_eq : (box23860_19_gram86_run32.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231)) = box23860_19_gram86_run64 := by decide +kernel

private def box23860_19_gram86_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram86_run64.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b261))).map Grid.toRows)
private def box23860_19_gram86_run96 : Option (Grid 12) := box23860_19_gram86_run96Rows.map Grid.ofRows
private theorem box23860_19_gram86_run96_eq : (box23860_19_gram86_run64.bind (run row23860Orientation.signs 32 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b261)) = box23860_19_gram86_run96 := by decide +kernel

private def box23860_19_gram86_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram86_run96.bind (run row23860Orientation.signs 19 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043))).map Grid.toRows)
private def box23860_19_gram86_run128 : Option (Grid 12) := box23860_19_gram86_run128Rows.map Grid.ofRows
private theorem box23860_19_gram86_run128_eq : (box23860_19_gram86_run96.bind (run row23860Orientation.signs 19 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043)) = box23860_19_gram86_run128 := by decide +kernel

private theorem box23860_19_gram86_run : box23860_19_gram85_left.bind (run row23860Orientation.signs 147 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231b3214321b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051a5414260321061b521b5215365b2605254b1b261b351b0513210) = box23860_19_gram86_run128 :=
  run_from_eq row23860Orientation.signs 32 115 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231b3214321b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051a5414260321061b521b5215365b2605254b1b261b351b0513210 box23860_19_gram86_run0_eq (run_from_eq row23860Orientation.signs 32 83 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231 box23860_19_gram86_run32_eq (run_from_eq row23860Orientation.signs 32 51 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231 box23860_19_gram86_run64_eq (run_from_eq row23860Orientation.signs 32 19 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b261 box23860_19_gram86_run96_eq (box23860_19_gram86_run128_eq))))

def box23860_19_gram86 : Tree 12 := .close 147 0x90a4a054a593549394539043432194b094a0b960a340957621b597a576a542a3a5439543a043904365b2a072a532b261432194b0a2b094a0a6904260ba40a640a3403210a3b9a0b9957621b597a5b25321539543904365b2a072a5629562b3526042a2b1b26142317621b321432194b092b061b094a0a690b9604260ba40a640a5403210a0b921b571b497a492b3b2532153a543a172a072b3526042b732a2b1b261a6414231b321b9604260ba407120321021b571b4b2532153a172a072b3526042b7327032b2614231b32194b07120321021b571b4b2532153a243a372b7327032b2614231b3214321b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051a5414260321061b521b5215365b2605254b1b261b351b0513210
private theorem box23860_19_gram86_checked : box23860_19_gram86.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram85_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram86_run (by decide +kernel)

private def box23860_19_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram85_right.bind (run row23860Orientation.signs 11 0x10b3b352b261325121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_19_gram87_run0 : Option (Grid 12) := box23860_19_gram87_run0Rows.map Grid.ofRows
private theorem box23860_19_gram87_run0_eq : (box23860_19_gram85_right.bind (run row23860Orientation.signs 11 0x10b3b352b261325121b0612021b5b253b261b351b051)) = box23860_19_gram87_run0 := by decide +kernel

private theorem box23860_19_gram87_run : box23860_19_gram85_right.bind (run row23860Orientation.signs 11 0x10b3b352b261325121b0612021b5b253b261b351b051) = box23860_19_gram87_run0 :=
  box23860_19_gram87_run0_eq

def box23860_19_gram87 : Tree 12 := .close 11 0x10b3b352b261325121b0612021b5b253b261b351b051
private theorem box23860_19_gram87_checked : box23860_19_gram87.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram85_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram87_run (by decide +kernel)

def box23860_19_gram85 : Tree 12 := .split 25 0x2153321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b261321021b57385b2532153b261b3515310 1 11 (148519397496615) box23860_19_gram86 box23860_19_gram87
private theorem box23860_19_gram85_checked : box23860_19_gram85.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram83_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram85_run box23860_19_gram85_left_eq box23860_19_gram85_right_eq box23860_19_gram86_checked box23860_19_gram87_checked

def box23860_19_gram83 : Tree 12 := .split 9 0x61b565b2b26161b5a1b4b25365b2b351b251 0 5 (186980824145202) box23860_19_gram84 box23860_19_gram85
private theorem box23860_19_gram83_checked : box23860_19_gram83.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram69_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram83_run box23860_19_gram83_left_eq box23860_19_gram83_right_eq box23860_19_gram84_checked box23860_19_gram85_checked

def box23860_19_gram69 : Tree 12 := .split 0 0x0 1 11 (137186845035174) box23860_19_gram70 box23860_19_gram83
theorem box23860_19_gram69_checked : box23860_19_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram67_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram69_run box23860_19_gram69_left_eq box23860_19_gram69_right_eq box23860_19_gram70_checked box23860_19_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
