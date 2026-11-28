module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram70_run : box36653_14_gram69_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram69_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram69_left

private def box36653_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram69_left 0 0 0 5 (52726045636846) false).map Grid.toRows)
private def box36653_14_gram70_left : Option (Grid 11) := box36653_14_gram70_leftRows.map Grid.ofRows
private theorem box36653_14_gram70_left_eq : splitChild? row36653Orientation.signs box36653_14_gram69_left 0 0 0 5 (52726045636846) false = box36653_14_gram70_left := by decide +kernel

private def box36653_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram69_left 0 0 0 5 (52726045636846) true).map Grid.toRows)
private def box36653_14_gram70_right : Option (Grid 11) := box36653_14_gram70_rightRows.map Grid.ofRows
private theorem box36653_14_gram70_right_eq : splitChild? row36653Orientation.signs box36653_14_gram69_left 0 0 0 5 (52726045636846) true = box36653_14_gram70_right := by decide +kernel

private def box36653_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram70_left.bind (run row36653Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box36653_14_gram71_run0 : Option (Grid 11) := box36653_14_gram71_run0Rows.map Grid.ofRows
private theorem box36653_14_gram71_run0_eq : (box36653_14_gram70_left.bind (run row36653Orientation.signs 2 0x50212150)) = box36653_14_gram71_run0 := by decide +kernel

private theorem box36653_14_gram71_run : box36653_14_gram70_left.bind (run row36653Orientation.signs 2 0x50212150) = box36653_14_gram71_run0 :=
  box36653_14_gram71_run0_eq

private def box36653_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram71_run0 0 0 0 8 (151352488492470) false).map Grid.toRows)
private def box36653_14_gram71_left : Option (Grid 11) := box36653_14_gram71_leftRows.map Grid.ofRows
private theorem box36653_14_gram71_left_eq : splitChild? row36653Orientation.signs box36653_14_gram71_run0 0 0 0 8 (151352488492470) false = box36653_14_gram71_left := by decide +kernel

private def box36653_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram71_run0 0 0 0 8 (151352488492470) true).map Grid.toRows)
private def box36653_14_gram71_right : Option (Grid 11) := box36653_14_gram71_rightRows.map Grid.ofRows
private theorem box36653_14_gram71_right_eq : splitChild? row36653Orientation.signs box36653_14_gram71_run0 0 0 0 8 (151352488492470) true = box36653_14_gram71_right := by decide +kernel

private def box36653_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram71_left.bind (run row36653Orientation.signs 2 0x21508210))).map Grid.toRows)
private def box36653_14_gram72_run0 : Option (Grid 11) := box36653_14_gram72_run0Rows.map Grid.ofRows
private theorem box36653_14_gram72_run0_eq : (box36653_14_gram71_left.bind (run row36653Orientation.signs 2 0x21508210)) = box36653_14_gram72_run0 := by decide +kernel

private theorem box36653_14_gram72_run : box36653_14_gram71_left.bind (run row36653Orientation.signs 2 0x21508210) = box36653_14_gram72_run0 :=
  box36653_14_gram72_run0_eq

private def box36653_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram72_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram72_left : Option (Grid 11) := box36653_14_gram72_leftRows.map Grid.ofRows
private theorem box36653_14_gram72_left_eq : splitChild? row36653Orientation.signs box36653_14_gram72_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram72_left := by decide +kernel

private def box36653_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram72_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram72_right : Option (Grid 11) := box36653_14_gram72_rightRows.map Grid.ofRows
private theorem box36653_14_gram72_right_eq : splitChild? row36653Orientation.signs box36653_14_gram72_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram72_right := by decide +kernel

private def box36653_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram72_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a254425140514210321054a8a285408131808150))).map Grid.toRows)
private def box36653_14_gram73_run0 : Option (Grid 11) := box36653_14_gram73_run0Rows.map Grid.ofRows
private theorem box36653_14_gram73_run0_eq : (box36653_14_gram72_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a254425140514210321054a8a285408131808150)) = box36653_14_gram73_run0 := by decide +kernel

private def box36653_14_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram73_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a2544251))).map Grid.toRows)
private def box36653_14_gram73_run8 : Option (Grid 11) := box36653_14_gram73_run8Rows.map Grid.ofRows
private theorem box36653_14_gram73_run8_eq : (box36653_14_gram73_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a2544251)) = box36653_14_gram73_run8 := by decide +kernel

private def box36653_14_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram73_run8.bind (run row36653Orientation.signs 2 0xa4505410))).map Grid.toRows)
private def box36653_14_gram73_run16 : Option (Grid 11) := box36653_14_gram73_run16Rows.map Grid.ofRows
private theorem box36653_14_gram73_run16_eq : (box36653_14_gram73_run8.bind (run row36653Orientation.signs 2 0xa4505410)) = box36653_14_gram73_run16 := by decide +kernel

private theorem box36653_14_gram73_run : box36653_14_gram72_left.bind (run row36653Orientation.signs 18 0xa450541040a5a083a052a34243804210a254425140514210321054a8a285408131808150) = box36653_14_gram73_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa450541040a5a083a052a34243804210a254425140514210321054a8a285408131808150 box36653_14_gram73_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa450541040a5a083a052a34243804210a2544251 box36653_14_gram73_run8_eq (box36653_14_gram73_run16_eq))

def box36653_14_gram73 : Tree 11 := .close 18 0xa450541040a5a083a052a34243804210a254425140514210321054a8a285408131808150
private theorem box36653_14_gram73_checked : box36653_14_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram73_run (by decide +kernel)

private def box36653_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram72_right.bind (run row36653Orientation.signs 4 0x531053a831808150))).map Grid.toRows)
private def box36653_14_gram74_run0 : Option (Grid 11) := box36653_14_gram74_run0Rows.map Grid.ofRows
private theorem box36653_14_gram74_run0_eq : (box36653_14_gram72_right.bind (run row36653Orientation.signs 4 0x531053a831808150)) = box36653_14_gram74_run0 := by decide +kernel

private theorem box36653_14_gram74_run : box36653_14_gram72_right.bind (run row36653Orientation.signs 4 0x531053a831808150) = box36653_14_gram74_run0 :=
  box36653_14_gram74_run0_eq

private def box36653_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram74_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram74_left : Option (Grid 11) := box36653_14_gram74_leftRows.map Grid.ofRows
private theorem box36653_14_gram74_left_eq : splitChild? row36653Orientation.signs box36653_14_gram74_run0 0 0 0 8 (126695877778564) false = box36653_14_gram74_left := by decide +kernel

private def box36653_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram74_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram74_right : Option (Grid 11) := box36653_14_gram74_rightRows.map Grid.ofRows
private theorem box36653_14_gram74_right_eq : splitChild? row36653Orientation.signs box36653_14_gram74_run0 0 0 0 8 (126695877778564) true = box36653_14_gram74_right := by decide +kernel

private def box36653_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram74_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_14_gram75_run0 : Option (Grid 11) := box36653_14_gram75_run0Rows.map Grid.ofRows
private theorem box36653_14_gram75_run0_eq : (box36653_14_gram74_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_14_gram75_run0 := by decide +kernel

private theorem box36653_14_gram75_run : box36653_14_gram74_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_14_gram75_run0 :=
  box36653_14_gram75_run0_eq

def box36653_14_gram75 : Tree 11 := .close 2 0x80535380
private theorem box36653_14_gram75_checked : box36653_14_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram75_run (by decide +kernel)

private def box36653_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram74_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_14_gram76_run0 : Option (Grid 11) := box36653_14_gram76_run0Rows.map Grid.ofRows
private theorem box36653_14_gram76_run0_eq : (box36653_14_gram74_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_14_gram76_run0 := by decide +kernel

private theorem box36653_14_gram76_run : box36653_14_gram74_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_14_gram76_run0 :=
  box36653_14_gram76_run0_eq

def box36653_14_gram76 : Tree 11 := .close 2 0x80535380
private theorem box36653_14_gram76_checked : box36653_14_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram76_run (by decide +kernel)

def box36653_14_gram74 : Tree 11 := .split 4 0x531053a831808150 0 8 (126695877778564) box36653_14_gram75 box36653_14_gram76
private theorem box36653_14_gram74_checked : box36653_14_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram74_run box36653_14_gram74_left_eq box36653_14_gram74_right_eq box36653_14_gram75_checked box36653_14_gram76_checked

def box36653_14_gram72 : Tree 11 := .split 2 0x21508210 5 8 (-151352488492470) box36653_14_gram73 box36653_14_gram74
private theorem box36653_14_gram72_checked : box36653_14_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram72_run box36653_14_gram72_left_eq box36653_14_gram72_right_eq box36653_14_gram73_checked box36653_14_gram74_checked

private def box36653_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram71_right.bind (run row36653Orientation.signs 8 0x32103160615250215360215065205310821042106083408350213180815021508130))).map Grid.toRows)
private def box36653_14_gram77_run0 : Option (Grid 11) := box36653_14_gram77_run0Rows.map Grid.ofRows
private theorem box36653_14_gram77_run0_eq : (box36653_14_gram71_right.bind (run row36653Orientation.signs 8 0x32103160615250215360215065205310821042106083408350213180815021508130)) = box36653_14_gram77_run0 := by decide +kernel

private def box36653_14_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram77_run0.bind (run row36653Orientation.signs 8 0x321031606152502153602150652053108210))).map Grid.toRows)
private def box36653_14_gram77_run8 : Option (Grid 11) := box36653_14_gram77_run8Rows.map Grid.ofRows
private theorem box36653_14_gram77_run8_eq : (box36653_14_gram77_run0.bind (run row36653Orientation.signs 8 0x321031606152502153602150652053108210)) = box36653_14_gram77_run8 := by decide +kernel

private def box36653_14_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram77_run8.bind (run row36653Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36653_14_gram77_run16 : Option (Grid 11) := box36653_14_gram77_run16Rows.map Grid.ofRows
private theorem box36653_14_gram77_run16_eq : (box36653_14_gram77_run8.bind (run row36653Orientation.signs 1 0x3210)) = box36653_14_gram77_run16 := by decide +kernel

private theorem box36653_14_gram77_run : box36653_14_gram71_right.bind (run row36653Orientation.signs 17 0x32103160615250215360215065205310821042106083408350213180815021508130) = box36653_14_gram77_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32103160615250215360215065205310821042106083408350213180815021508130 box36653_14_gram77_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x321031606152502153602150652053108210 box36653_14_gram77_run8_eq (box36653_14_gram77_run16_eq))

private def box36653_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram77_run16 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram77_left : Option (Grid 11) := box36653_14_gram77_leftRows.map Grid.ofRows
private theorem box36653_14_gram77_left_eq : splitChild? row36653Orientation.signs box36653_14_gram77_run16 0 0 5 8 (-151352488492470) false = box36653_14_gram77_left := by decide +kernel

private def box36653_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram77_run16 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram77_right : Option (Grid 11) := box36653_14_gram77_rightRows.map Grid.ofRows
private theorem box36653_14_gram77_right_eq : splitChild? row36653Orientation.signs box36653_14_gram77_run16 0 0 5 8 (-151352488492470) true = box36653_14_gram77_right := by decide +kernel

private def box36653_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram77_left.bind (run row36653Orientation.signs 8 0x653053a860536052a342653053a8a254a34242514380421054a8a2854085))).map Grid.toRows)
private def box36653_14_gram78_run0 : Option (Grid 11) := box36653_14_gram78_run0Rows.map Grid.ofRows
private theorem box36653_14_gram78_run0_eq : (box36653_14_gram77_left.bind (run row36653Orientation.signs 8 0x653053a860536052a342653053a8a254a34242514380421054a8a2854085)) = box36653_14_gram78_run0 := by decide +kernel

private def box36653_14_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram78_run0.bind (run row36653Orientation.signs 7 0x653053a860536052a342653053a8))).map Grid.toRows)
private def box36653_14_gram78_run8 : Option (Grid 11) := box36653_14_gram78_run8Rows.map Grid.ofRows
private theorem box36653_14_gram78_run8_eq : (box36653_14_gram78_run0.bind (run row36653Orientation.signs 7 0x653053a860536052a342653053a8)) = box36653_14_gram78_run8 := by decide +kernel

private theorem box36653_14_gram78_run : box36653_14_gram77_left.bind (run row36653Orientation.signs 15 0x653053a860536052a342653053a8a254a34242514380421054a8a2854085) = box36653_14_gram78_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x653053a860536052a342653053a8a254a34242514380421054a8a2854085 box36653_14_gram78_run0_eq (box36653_14_gram78_run8_eq)

def box36653_14_gram78 : Tree 11 := .close 15 0x653053a860536052a342653053a8a254a34242514380421054a8a2854085
private theorem box36653_14_gram78_checked : box36653_14_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram78_run (by decide +kernel)

private def box36653_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram77_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_14_gram79_run0 : Option (Grid 11) := box36653_14_gram79_run0Rows.map Grid.ofRows
private theorem box36653_14_gram79_run0_eq : (box36653_14_gram77_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_14_gram79_run0 := by decide +kernel

private theorem box36653_14_gram79_run : box36653_14_gram77_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_14_gram79_run0 :=
  box36653_14_gram79_run0_eq

private def box36653_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram79_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram79_left : Option (Grid 11) := box36653_14_gram79_leftRows.map Grid.ofRows
private theorem box36653_14_gram79_left_eq : splitChild? row36653Orientation.signs box36653_14_gram79_run0 0 0 0 8 (176009099206376) false = box36653_14_gram79_left := by decide +kernel

private def box36653_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram79_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram79_right : Option (Grid 11) := box36653_14_gram79_rightRows.map Grid.ofRows
private theorem box36653_14_gram79_right_eq : splitChild? row36653Orientation.signs box36653_14_gram79_run0 0 0 0 8 (176009099206376) true = box36653_14_gram79_right := by decide +kernel

private def box36653_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram79_left.bind (run row36653Orientation.signs 5 0x53a8a342423153804380))).map Grid.toRows)
private def box36653_14_gram80_run0 : Option (Grid 11) := box36653_14_gram80_run0Rows.map Grid.ofRows
private theorem box36653_14_gram80_run0_eq : (box36653_14_gram79_left.bind (run row36653Orientation.signs 5 0x53a8a342423153804380)) = box36653_14_gram80_run0 := by decide +kernel

private theorem box36653_14_gram80_run : box36653_14_gram79_left.bind (run row36653Orientation.signs 5 0x53a8a342423153804380) = box36653_14_gram80_run0 :=
  box36653_14_gram80_run0_eq

def box36653_14_gram80 : Tree 11 := .close 5 0x53a8a342423153804380
private theorem box36653_14_gram80_checked : box36653_14_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram80_run (by decide +kernel)

private def box36653_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram79_right.bind (run row36653Orientation.signs 8 0x325053a832a8a285a342423143803180825081508130))).map Grid.toRows)
private def box36653_14_gram81_run0 : Option (Grid 11) := box36653_14_gram81_run0Rows.map Grid.ofRows
private theorem box36653_14_gram81_run0_eq : (box36653_14_gram79_right.bind (run row36653Orientation.signs 8 0x325053a832a8a285a342423143803180825081508130)) = box36653_14_gram81_run0 := by decide +kernel

private def box36653_14_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram81_run0.bind (run row36653Orientation.signs 3 0x325053a832a8))).map Grid.toRows)
private def box36653_14_gram81_run8 : Option (Grid 11) := box36653_14_gram81_run8Rows.map Grid.ofRows
private theorem box36653_14_gram81_run8_eq : (box36653_14_gram81_run0.bind (run row36653Orientation.signs 3 0x325053a832a8)) = box36653_14_gram81_run8 := by decide +kernel

private theorem box36653_14_gram81_run : box36653_14_gram79_right.bind (run row36653Orientation.signs 11 0x325053a832a8a285a342423143803180825081508130) = box36653_14_gram81_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x325053a832a8a285a342423143803180825081508130 box36653_14_gram81_run0_eq (box36653_14_gram81_run8_eq)

def box36653_14_gram81 : Tree 11 := .close 11 0x325053a832a8a285a342423143803180825081508130
private theorem box36653_14_gram81_checked : box36653_14_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram81_run (by decide +kernel)

def box36653_14_gram79 : Tree 11 := .split 2 0xa2858250 0 8 (176009099206376) box36653_14_gram80 box36653_14_gram81
private theorem box36653_14_gram79_checked : box36653_14_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram79_run box36653_14_gram79_left_eq box36653_14_gram79_right_eq box36653_14_gram80_checked box36653_14_gram81_checked

def box36653_14_gram77 : Tree 11 := .split 17 0x32103160615250215360215065205310821042106083408350213180815021508130 5 8 (-151352488492470) box36653_14_gram78 box36653_14_gram79
private theorem box36653_14_gram77_checked : box36653_14_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram77_run box36653_14_gram77_left_eq box36653_14_gram77_right_eq box36653_14_gram78_checked box36653_14_gram79_checked

def box36653_14_gram71 : Tree 11 := .split 2 0x50212150 0 8 (151352488492470) box36653_14_gram72 box36653_14_gram77
private theorem box36653_14_gram71_checked : box36653_14_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram71_run box36653_14_gram71_left_eq box36653_14_gram71_right_eq box36653_14_gram72_checked box36653_14_gram77_checked

private def box36653_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram70_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram82_run0 : Option (Grid 11) := box36653_14_gram82_run0Rows.map Grid.ofRows
private theorem box36653_14_gram82_run0_eq : (box36653_14_gram70_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram82_run0 := by decide +kernel

private theorem box36653_14_gram82_run : box36653_14_gram70_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram82_run0 :=
  box36653_14_gram82_run0_eq

private def box36653_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram82_run0 0 0 0 8 (151352488492470) false).map Grid.toRows)
private def box36653_14_gram82_left : Option (Grid 11) := box36653_14_gram82_leftRows.map Grid.ofRows
private theorem box36653_14_gram82_left_eq : splitChild? row36653Orientation.signs box36653_14_gram82_run0 0 0 0 8 (151352488492470) false = box36653_14_gram82_left := by decide +kernel

private def box36653_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram82_run0 0 0 0 8 (151352488492470) true).map Grid.toRows)
private def box36653_14_gram82_right : Option (Grid 11) := box36653_14_gram82_rightRows.map Grid.ofRows
private theorem box36653_14_gram82_right_eq : splitChild? row36653Orientation.signs box36653_14_gram82_run0 0 0 0 8 (151352488492470) true = box36653_14_gram82_right := by decide +kernel

private theorem box36653_14_gram83_run : box36653_14_gram82_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram82_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram82_left

private def box36653_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram82_left 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram83_left : Option (Grid 11) := box36653_14_gram83_leftRows.map Grid.ofRows
private theorem box36653_14_gram83_left_eq : splitChild? row36653Orientation.signs box36653_14_gram82_left 0 0 5 8 (-151352488492470) false = box36653_14_gram83_left := by decide +kernel

private def box36653_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram82_left 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram83_right : Option (Grid 11) := box36653_14_gram83_rightRows.map Grid.ofRows
private theorem box36653_14_gram83_right_eq : splitChild? row36653Orientation.signs box36653_14_gram82_left 0 0 5 8 (-151352488492470) true = box36653_14_gram83_right := by decide +kernel

private def box36653_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram83_left.bind (run row36653Orientation.signs 3 0xa15454a882a5))).map Grid.toRows)
private def box36653_14_gram84_run0 : Option (Grid 11) := box36653_14_gram84_run0Rows.map Grid.ofRows
private theorem box36653_14_gram84_run0_eq : (box36653_14_gram83_left.bind (run row36653Orientation.signs 3 0xa15454a882a5)) = box36653_14_gram84_run0 := by decide +kernel

private theorem box36653_14_gram84_run : box36653_14_gram83_left.bind (run row36653Orientation.signs 3 0xa15454a882a5) = box36653_14_gram84_run0 :=
  box36653_14_gram84_run0_eq

private def box36653_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram84_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram84_left : Option (Grid 11) := box36653_14_gram84_leftRows.map Grid.ofRows
private theorem box36653_14_gram84_left_eq : splitChild? row36653Orientation.signs box36653_14_gram84_run0 0 0 0 5 (77382656350752) false = box36653_14_gram84_left := by decide +kernel

private def box36653_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram84_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram84_right : Option (Grid 11) := box36653_14_gram84_rightRows.map Grid.ofRows
private theorem box36653_14_gram84_right_eq : splitChild? row36653Orientation.signs box36653_14_gram84_run0 0 0 0 5 (77382656350752) true = box36653_14_gram84_right := by decide +kernel

private def box36653_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram84_left.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_14_gram85_run0 : Option (Grid 11) := box36653_14_gram85_run0Rows.map Grid.ofRows
private theorem box36653_14_gram85_run0_eq : (box36653_14_gram84_left.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_14_gram85_run0 := by decide +kernel

private theorem box36653_14_gram85_run : box36653_14_gram84_left.bind (run row36653Orientation.signs 2 0x81502150) = box36653_14_gram85_run0 :=
  box36653_14_gram85_run0_eq

private def box36653_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram85_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram85_left : Option (Grid 11) := box36653_14_gram85_leftRows.map Grid.ofRows
private theorem box36653_14_gram85_left_eq : splitChild? row36653Orientation.signs box36653_14_gram85_run0 0 0 0 8 (126695877778564) false = box36653_14_gram85_left := by decide +kernel

private def box36653_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram85_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram85_right : Option (Grid 11) := box36653_14_gram85_rightRows.map Grid.ofRows
private theorem box36653_14_gram85_right_eq : splitChild? row36653Orientation.signs box36653_14_gram85_run0 0 0 0 8 (126695877778564) true = box36653_14_gram85_right := by decide +kernel

private def box36653_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram85_left.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210))).map Grid.toRows)
private def box36653_14_gram86_run0 : Option (Grid 11) := box36653_14_gram86_run0Rows.map Grid.ofRows
private theorem box36653_14_gram86_run0_eq : (box36653_14_gram85_left.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210)) = box36653_14_gram86_run0 := by decide +kernel

private theorem box36653_14_gram86_run : box36653_14_gram85_left.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210) = box36653_14_gram86_run0 :=
  box36653_14_gram86_run0_eq

private def box36653_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram86_run0 0 0 5 8 (-176009099206376) false).map Grid.toRows)
private def box36653_14_gram86_left : Option (Grid 11) := box36653_14_gram86_leftRows.map Grid.ofRows
private theorem box36653_14_gram86_left_eq : splitChild? row36653Orientation.signs box36653_14_gram86_run0 0 0 5 8 (-176009099206376) false = box36653_14_gram86_left := by decide +kernel

private def box36653_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram86_run0 0 0 5 8 (-176009099206376) true).map Grid.toRows)
private def box36653_14_gram86_right : Option (Grid 11) := box36653_14_gram86_rightRows.map Grid.ofRows
private theorem box36653_14_gram86_right_eq : splitChild? row36653Orientation.signs box36653_14_gram86_run0 0 0 5 8 (-176009099206376) true = box36653_14_gram86_right := by decide +kernel

private def box36653_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram86_left.bind (run row36653Orientation.signs 8 0xa083a3424380421040a5a285a054548140818150))).map Grid.toRows)
private def box36653_14_gram87_run0 : Option (Grid 11) := box36653_14_gram87_run0Rows.map Grid.ofRows
private theorem box36653_14_gram87_run0_eq : (box36653_14_gram86_left.bind (run row36653Orientation.signs 8 0xa083a3424380421040a5a285a054548140818150)) = box36653_14_gram87_run0 := by decide +kernel

private def box36653_14_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram87_run0.bind (run row36653Orientation.signs 2 0xa083a342))).map Grid.toRows)
private def box36653_14_gram87_run8 : Option (Grid 11) := box36653_14_gram87_run8Rows.map Grid.ofRows
private theorem box36653_14_gram87_run8_eq : (box36653_14_gram87_run0.bind (run row36653Orientation.signs 2 0xa083a342)) = box36653_14_gram87_run8 := by decide +kernel

private theorem box36653_14_gram87_run : box36653_14_gram86_left.bind (run row36653Orientation.signs 10 0xa083a3424380421040a5a285a054548140818150) = box36653_14_gram87_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a3424380421040a5a285a054548140818150 box36653_14_gram87_run0_eq (box36653_14_gram87_run8_eq)

def box36653_14_gram87 : Tree 11 := .close 10 0xa083a3424380421040a5a285a054548140818150
private theorem box36653_14_gram87_checked : box36653_14_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram87_run (by decide +kernel)

private def box36653_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram86_right.bind (run row36653Orientation.signs 2 0xa850a085))).map Grid.toRows)
private def box36653_14_gram88_run0 : Option (Grid 11) := box36653_14_gram88_run0Rows.map Grid.ofRows
private theorem box36653_14_gram88_run0_eq : (box36653_14_gram86_right.bind (run row36653Orientation.signs 2 0xa850a085)) = box36653_14_gram88_run0 := by decide +kernel

private theorem box36653_14_gram88_run : box36653_14_gram86_right.bind (run row36653Orientation.signs 2 0xa850a085) = box36653_14_gram88_run0 :=
  box36653_14_gram88_run0_eq

def box36653_14_gram88 : Tree 11 := .close 2 0xa850a085
private theorem box36653_14_gram88_checked : box36653_14_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram88_run (by decide +kernel)

def box36653_14_gram86 : Tree 11 := .split 5 0xa054a052a285a0838210 5 8 (-176009099206376) box36653_14_gram87 box36653_14_gram88
private theorem box36653_14_gram86_checked : box36653_14_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram86_run box36653_14_gram86_left_eq box36653_14_gram86_right_eq box36653_14_gram87_checked box36653_14_gram88_checked

private def box36653_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram85_right.bind (run row36653Orientation.signs 8 0xa052438042103210a2854081318081508210))).map Grid.toRows)
private def box36653_14_gram89_run0 : Option (Grid 11) := box36653_14_gram89_run0Rows.map Grid.ofRows
private theorem box36653_14_gram89_run0_eq : (box36653_14_gram85_right.bind (run row36653Orientation.signs 8 0xa052438042103210a2854081318081508210)) = box36653_14_gram89_run0 := by decide +kernel

private def box36653_14_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram89_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_14_gram89_run8 : Option (Grid 11) := box36653_14_gram89_run8Rows.map Grid.ofRows
private theorem box36653_14_gram89_run8_eq : (box36653_14_gram89_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_14_gram89_run8 := by decide +kernel

private theorem box36653_14_gram89_run : box36653_14_gram85_right.bind (run row36653Orientation.signs 9 0xa052438042103210a2854081318081508210) = box36653_14_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052438042103210a2854081318081508210 box36653_14_gram89_run0_eq (box36653_14_gram89_run8_eq)

private def box36653_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram89_run8 0 0 5 8 (-176009099206376) false).map Grid.toRows)
private def box36653_14_gram89_left : Option (Grid 11) := box36653_14_gram89_leftRows.map Grid.ofRows
private theorem box36653_14_gram89_left_eq : splitChild? row36653Orientation.signs box36653_14_gram89_run8 0 0 5 8 (-176009099206376) false = box36653_14_gram89_left := by decide +kernel

private def box36653_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram89_run8 0 0 5 8 (-176009099206376) true).map Grid.toRows)
private def box36653_14_gram89_right : Option (Grid 11) := box36653_14_gram89_rightRows.map Grid.ofRows
private theorem box36653_14_gram89_right_eq : splitChild? row36653Orientation.signs box36653_14_gram89_run8 0 0 5 8 (-176009099206376) true = box36653_14_gram89_right := by decide +kernel

private def box36653_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram89_left.bind (run row36653Orientation.signs 8 0xa083a361a685a154a05461525481408165808150))).map Grid.toRows)
private def box36653_14_gram90_run0 : Option (Grid 11) := box36653_14_gram90_run0Rows.map Grid.ofRows
private theorem box36653_14_gram90_run0_eq : (box36653_14_gram89_left.bind (run row36653Orientation.signs 8 0xa083a361a685a154a05461525481408165808150)) = box36653_14_gram90_run0 := by decide +kernel

private def box36653_14_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram90_run0.bind (run row36653Orientation.signs 2 0xa083a361))).map Grid.toRows)
private def box36653_14_gram90_run8 : Option (Grid 11) := box36653_14_gram90_run8Rows.map Grid.ofRows
private theorem box36653_14_gram90_run8_eq : (box36653_14_gram90_run0.bind (run row36653Orientation.signs 2 0xa083a361)) = box36653_14_gram90_run8 := by decide +kernel

private theorem box36653_14_gram90_run : box36653_14_gram89_left.bind (run row36653Orientation.signs 10 0xa083a361a685a154a05461525481408165808150) = box36653_14_gram90_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a361a685a154a05461525481408165808150 box36653_14_gram90_run0_eq (box36653_14_gram90_run8_eq)

def box36653_14_gram90 : Tree 11 := .close 10 0xa083a361a685a154a05461525481408165808150
private theorem box36653_14_gram90_checked : box36653_14_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram90_run (by decide +kernel)

private def box36653_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram89_right.bind (run row36653Orientation.signs 8 0xa083a3424380a25040a5a085a054a083a052a342a285))).map Grid.toRows)
private def box36653_14_gram91_run0 : Option (Grid 11) := box36653_14_gram91_run0Rows.map Grid.ofRows
private theorem box36653_14_gram91_run0_eq : (box36653_14_gram89_right.bind (run row36653Orientation.signs 8 0xa083a3424380a25040a5a085a054a083a052a342a285)) = box36653_14_gram91_run0 := by decide +kernel

private def box36653_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram91_run0.bind (run row36653Orientation.signs 3 0xa083a3424380))).map Grid.toRows)
private def box36653_14_gram91_run8 : Option (Grid 11) := box36653_14_gram91_run8Rows.map Grid.ofRows
private theorem box36653_14_gram91_run8_eq : (box36653_14_gram91_run0.bind (run row36653Orientation.signs 3 0xa083a3424380)) = box36653_14_gram91_run8 := by decide +kernel

private theorem box36653_14_gram91_run : box36653_14_gram89_right.bind (run row36653Orientation.signs 11 0xa083a3424380a25040a5a085a054a083a052a342a285) = box36653_14_gram91_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa083a3424380a25040a5a085a054a083a052a342a285 box36653_14_gram91_run0_eq (box36653_14_gram91_run8_eq)

def box36653_14_gram91 : Tree 11 := .close 11 0xa083a3424380a25040a5a085a054a083a052a342a285
private theorem box36653_14_gram91_checked : box36653_14_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram91_run (by decide +kernel)

def box36653_14_gram89 : Tree 11 := .split 9 0xa052438042103210a2854081318081508210 5 8 (-176009099206376) box36653_14_gram90 box36653_14_gram91
private theorem box36653_14_gram89_checked : box36653_14_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram89_run box36653_14_gram89_left_eq box36653_14_gram89_right_eq box36653_14_gram90_checked box36653_14_gram91_checked

def box36653_14_gram85 : Tree 11 := .split 2 0x81502150 0 8 (126695877778564) box36653_14_gram86 box36653_14_gram89
private theorem box36653_14_gram85_checked : box36653_14_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram84_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram85_run box36653_14_gram85_left_eq box36653_14_gram85_right_eq box36653_14_gram86_checked box36653_14_gram89_checked

private def box36653_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram84_right.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_14_gram92_run0 : Option (Grid 11) := box36653_14_gram92_run0Rows.map Grid.ofRows
private theorem box36653_14_gram92_run0_eq : (box36653_14_gram84_right.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_14_gram92_run0 := by decide +kernel

private theorem box36653_14_gram92_run : box36653_14_gram84_right.bind (run row36653Orientation.signs 2 0x81502150) = box36653_14_gram92_run0 :=
  box36653_14_gram92_run0_eq

private def box36653_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram92_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram92_left : Option (Grid 11) := box36653_14_gram92_leftRows.map Grid.ofRows
private theorem box36653_14_gram92_left_eq : splitChild? row36653Orientation.signs box36653_14_gram92_run0 0 0 0 8 (126695877778564) false = box36653_14_gram92_left := by decide +kernel

private def box36653_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram92_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram92_right : Option (Grid 11) := box36653_14_gram92_rightRows.map Grid.ofRows
private theorem box36653_14_gram92_right_eq : splitChild? row36653Orientation.signs box36653_14_gram92_run0 0 0 0 8 (126695877778564) true = box36653_14_gram92_right := by decide +kernel

private def box36653_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram92_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_14_gram93_run0 : Option (Grid 11) := box36653_14_gram93_run0Rows.map Grid.ofRows
private theorem box36653_14_gram93_run0_eq : (box36653_14_gram92_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210)) = box36653_14_gram93_run0 := by decide +kernel

private theorem box36653_14_gram93_run : box36653_14_gram92_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210) = box36653_14_gram93_run0 :=
  box36653_14_gram93_run0_eq

private def box36653_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram93_run0 0 0 5 8 (-176009099206376) false).map Grid.toRows)
private def box36653_14_gram93_left : Option (Grid 11) := box36653_14_gram93_leftRows.map Grid.ofRows
private theorem box36653_14_gram93_left_eq : splitChild? row36653Orientation.signs box36653_14_gram93_run0 0 0 5 8 (-176009099206376) false = box36653_14_gram93_left := by decide +kernel

private def box36653_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram93_run0 0 0 5 8 (-176009099206376) true).map Grid.toRows)
private def box36653_14_gram93_right : Option (Grid 11) := box36653_14_gram93_rightRows.map Grid.ofRows
private theorem box36653_14_gram93_right_eq : splitChild? row36653Orientation.signs box36653_14_gram93_run0 0 0 5 8 (-176009099206376) true = box36653_14_gram93_right := by decide +kernel

private def box36653_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram93_left.bind (run row36653Orientation.signs 8 0x83a0a380a360a054a083a34243803260421054a8a285408560526580))).map Grid.toRows)
private def box36653_14_gram94_run0 : Option (Grid 11) := box36653_14_gram94_run0Rows.map Grid.ofRows
private theorem box36653_14_gram94_run0_eq : (box36653_14_gram93_left.bind (run row36653Orientation.signs 8 0x83a0a380a360a054a083a34243803260421054a8a285408560526580)) = box36653_14_gram94_run0 := by decide +kernel

private def box36653_14_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram94_run0.bind (run row36653Orientation.signs 6 0x83a0a380a360a054a083a342))).map Grid.toRows)
private def box36653_14_gram94_run8 : Option (Grid 11) := box36653_14_gram94_run8Rows.map Grid.ofRows
private theorem box36653_14_gram94_run8_eq : (box36653_14_gram94_run0.bind (run row36653Orientation.signs 6 0x83a0a380a360a054a083a342)) = box36653_14_gram94_run8 := by decide +kernel

private theorem box36653_14_gram94_run : box36653_14_gram93_left.bind (run row36653Orientation.signs 14 0x83a0a380a360a054a083a34243803260421054a8a285408560526580) = box36653_14_gram94_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x83a0a380a360a054a083a34243803260421054a8a285408560526580 box36653_14_gram94_run0_eq (box36653_14_gram94_run8_eq)

def box36653_14_gram94 : Tree 11 := .close 14 0x83a0a380a360a054a083a34243803260421054a8a285408560526580
private theorem box36653_14_gram94_checked : box36653_14_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram94_run (by decide +kernel)

private def box36653_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram93_right.bind (run row36653Orientation.signs 8 0xa45050a840a5a083a321a2502150a12050a8a083a3213260a120a0836052a321a12065a8a285a085))).map Grid.toRows)
private def box36653_14_gram95_run0 : Option (Grid 11) := box36653_14_gram95_run0Rows.map Grid.ofRows
private theorem box36653_14_gram95_run0_eq : (box36653_14_gram93_right.bind (run row36653Orientation.signs 8 0xa45050a840a5a083a321a2502150a12050a8a083a3213260a120a0836052a321a12065a8a285a085)) = box36653_14_gram95_run0 := by decide +kernel

private def box36653_14_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram95_run0.bind (run row36653Orientation.signs 8 0xa45050a840a5a083a321a2502150a12050a8a083a3213260))).map Grid.toRows)
private def box36653_14_gram95_run8 : Option (Grid 11) := box36653_14_gram95_run8Rows.map Grid.ofRows
private theorem box36653_14_gram95_run8_eq : (box36653_14_gram95_run0.bind (run row36653Orientation.signs 8 0xa45050a840a5a083a321a2502150a12050a8a083a3213260)) = box36653_14_gram95_run8 := by decide +kernel

private def box36653_14_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram95_run8.bind (run row36653Orientation.signs 4 0xa45050a840a5a083))).map Grid.toRows)
private def box36653_14_gram95_run16 : Option (Grid 11) := box36653_14_gram95_run16Rows.map Grid.ofRows
private theorem box36653_14_gram95_run16_eq : (box36653_14_gram95_run8.bind (run row36653Orientation.signs 4 0xa45050a840a5a083)) = box36653_14_gram95_run16 := by decide +kernel

private theorem box36653_14_gram95_run : box36653_14_gram93_right.bind (run row36653Orientation.signs 20 0xa45050a840a5a083a321a2502150a12050a8a083a3213260a120a0836052a321a12065a8a285a085) = box36653_14_gram95_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa45050a840a5a083a321a2502150a12050a8a083a3213260a120a0836052a321a12065a8a285a085 box36653_14_gram95_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa45050a840a5a083a321a2502150a12050a8a083a3213260 box36653_14_gram95_run8_eq (box36653_14_gram95_run16_eq))

def box36653_14_gram95 : Tree 11 := .close 20 0xa45050a840a5a083a321a2502150a12050a8a083a3213260a120a0836052a321a12065a8a285a085
private theorem box36653_14_gram95_checked : box36653_14_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram95_run (by decide +kernel)

def box36653_14_gram93 : Tree 11 := .split 8 0xa054a0528210a285a083318081508210 5 8 (-176009099206376) box36653_14_gram94 box36653_14_gram95
private theorem box36653_14_gram93_checked : box36653_14_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram93_run box36653_14_gram93_left_eq box36653_14_gram93_right_eq box36653_14_gram94_checked box36653_14_gram95_checked

private def box36653_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram92_right.bind (run row36653Orientation.signs 8 0xa05243804210a2854085a083605265808210))).map Grid.toRows)
private def box36653_14_gram96_run0 : Option (Grid 11) := box36653_14_gram96_run0Rows.map Grid.ofRows
private theorem box36653_14_gram96_run0_eq : (box36653_14_gram92_right.bind (run row36653Orientation.signs 8 0xa05243804210a2854085a083605265808210)) = box36653_14_gram96_run0 := by decide +kernel

private def box36653_14_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram96_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_14_gram96_run8 : Option (Grid 11) := box36653_14_gram96_run8Rows.map Grid.ofRows
private theorem box36653_14_gram96_run8_eq : (box36653_14_gram96_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_14_gram96_run8 := by decide +kernel

private theorem box36653_14_gram96_run : box36653_14_gram92_right.bind (run row36653Orientation.signs 9 0xa05243804210a2854085a083605265808210) = box36653_14_gram96_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05243804210a2854085a083605265808210 box36653_14_gram96_run0_eq (box36653_14_gram96_run8_eq)

private def box36653_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram96_run8 0 0 5 8 (-176009099206376) false).map Grid.toRows)
private def box36653_14_gram96_left : Option (Grid 11) := box36653_14_gram96_leftRows.map Grid.ofRows
private theorem box36653_14_gram96_left_eq : splitChild? row36653Orientation.signs box36653_14_gram96_run8 0 0 5 8 (-176009099206376) false = box36653_14_gram96_left := by decide +kernel

private def box36653_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram96_run8 0 0 5 8 (-176009099206376) true).map Grid.toRows)
private def box36653_14_gram96_right : Option (Grid 11) := box36653_14_gram96_rightRows.map Grid.ofRows
private theorem box36653_14_gram96_right_eq : splitChild? row36653Orientation.signs box36653_14_gram96_run8 0 0 5 8 (-176009099206376) true = box36653_14_gram96_right := by decide +kernel

private def box36653_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram96_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a6854085a054605265805480))).map Grid.toRows)
private def box36653_14_gram97_run0 : Option (Grid 11) := box36653_14_gram97_run0Rows.map Grid.ofRows
private theorem box36653_14_gram97_run0_eq : (box36653_14_gram96_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a6854085a054605265805480)) = box36653_14_gram97_run0 := by decide +kernel

private def box36653_14_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram97_run0.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_14_gram97_run8 : Option (Grid 11) := box36653_14_gram97_run8Rows.map Grid.ofRows
private theorem box36653_14_gram97_run8_eq : (box36653_14_gram97_run0.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_14_gram97_run8 := by decide +kernel

private theorem box36653_14_gram97_run : box36653_14_gram96_left.bind (run row36653Orientation.signs 10 0xa054a083a36054a8a6854085a054605265805480) = box36653_14_gram97_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa054a083a36054a8a6854085a054605265805480 box36653_14_gram97_run0_eq (box36653_14_gram97_run8_eq)

def box36653_14_gram97 : Tree 11 := .close 10 0xa054a083a36054a8a6854085a054605265805480
private theorem box36653_14_gram97_checked : box36653_14_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram97_run (by decide +kernel)

private def box36653_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram96_right.bind (run row36653Orientation.signs 8 0x6350653053a86052a360653053a8a083a3424286a05464a2a052a685a285))).map Grid.toRows)
private def box36653_14_gram98_run0 : Option (Grid 11) := box36653_14_gram98_run0Rows.map Grid.ofRows
private theorem box36653_14_gram98_run0_eq : (box36653_14_gram96_right.bind (run row36653Orientation.signs 8 0x6350653053a86052a360653053a8a083a3424286a05464a2a052a685a285)) = box36653_14_gram98_run0 := by decide +kernel

private def box36653_14_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram98_run0.bind (run row36653Orientation.signs 7 0x6350653053a86052a360653053a8))).map Grid.toRows)
private def box36653_14_gram98_run8 : Option (Grid 11) := box36653_14_gram98_run8Rows.map Grid.ofRows
private theorem box36653_14_gram98_run8_eq : (box36653_14_gram98_run0.bind (run row36653Orientation.signs 7 0x6350653053a86052a360653053a8)) = box36653_14_gram98_run8 := by decide +kernel

private theorem box36653_14_gram98_run : box36653_14_gram96_right.bind (run row36653Orientation.signs 15 0x6350653053a86052a360653053a8a083a3424286a05464a2a052a685a285) = box36653_14_gram98_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6350653053a86052a360653053a8a083a3424286a05464a2a052a685a285 box36653_14_gram98_run0_eq (box36653_14_gram98_run8_eq)

def box36653_14_gram98 : Tree 11 := .close 15 0x6350653053a86052a360653053a8a083a3424286a05464a2a052a685a285
private theorem box36653_14_gram98_checked : box36653_14_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram98_run (by decide +kernel)

def box36653_14_gram96 : Tree 11 := .split 9 0xa05243804210a2854085a083605265808210 5 8 (-176009099206376) box36653_14_gram97 box36653_14_gram98
private theorem box36653_14_gram96_checked : box36653_14_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram96_run box36653_14_gram96_left_eq box36653_14_gram96_right_eq box36653_14_gram97_checked box36653_14_gram98_checked

def box36653_14_gram92 : Tree 11 := .split 2 0x81502150 0 8 (126695877778564) box36653_14_gram93 box36653_14_gram96
private theorem box36653_14_gram92_checked : box36653_14_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram84_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram92_run box36653_14_gram92_left_eq box36653_14_gram92_right_eq box36653_14_gram93_checked box36653_14_gram96_checked

def box36653_14_gram84 : Tree 11 := .split 3 0xa15454a882a5 0 5 (77382656350752) box36653_14_gram85 box36653_14_gram92
private theorem box36653_14_gram84_checked : box36653_14_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram84_run box36653_14_gram84_left_eq box36653_14_gram84_right_eq box36653_14_gram85_checked box36653_14_gram92_checked

private def box36653_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram83_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram99_run0 : Option (Grid 11) := box36653_14_gram99_run0Rows.map Grid.ofRows
private theorem box36653_14_gram99_run0_eq : (box36653_14_gram83_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram99_run0 := by decide +kernel

private theorem box36653_14_gram99_run : box36653_14_gram83_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_14_gram99_run0 :=
  box36653_14_gram99_run0_eq

private def box36653_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram99_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram99_left : Option (Grid 11) := box36653_14_gram99_leftRows.map Grid.ofRows
private theorem box36653_14_gram99_left_eq : splitChild? row36653Orientation.signs box36653_14_gram99_run0 0 0 0 5 (77382656350752) false = box36653_14_gram99_left := by decide +kernel

private def box36653_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram99_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram99_right : Option (Grid 11) := box36653_14_gram99_rightRows.map Grid.ofRows
private theorem box36653_14_gram99_right_eq : splitChild? row36653Orientation.signs box36653_14_gram99_run0 0 0 0 5 (77382656350752) true = box36653_14_gram99_right := by decide +kernel

private theorem box36653_14_gram100_run : box36653_14_gram99_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram99_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram99_left

private def box36653_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram99_left 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram100_left : Option (Grid 11) := box36653_14_gram100_leftRows.map Grid.ofRows
private theorem box36653_14_gram100_left_eq : splitChild? row36653Orientation.signs box36653_14_gram99_left 0 0 0 8 (126695877778564) false = box36653_14_gram100_left := by decide +kernel

private def box36653_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram99_left 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram100_right : Option (Grid 11) := box36653_14_gram100_rightRows.map Grid.ofRows
private theorem box36653_14_gram100_right_eq : splitChild? row36653Orientation.signs box36653_14_gram99_left 0 0 0 8 (126695877778564) true = box36653_14_gram100_right := by decide +kernel

private def box36653_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram100_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_14_gram101_run0 : Option (Grid 11) := box36653_14_gram101_run0Rows.map Grid.ofRows
private theorem box36653_14_gram101_run0_eq : (box36653_14_gram100_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_14_gram101_run0 := by decide +kernel

private theorem box36653_14_gram101_run : box36653_14_gram100_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_14_gram101_run0 :=
  box36653_14_gram101_run0_eq

private def box36653_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram101_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram101_left : Option (Grid 11) := box36653_14_gram101_leftRows.map Grid.ofRows
private theorem box36653_14_gram101_left_eq : splitChild? row36653Orientation.signs box36653_14_gram101_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram101_left := by decide +kernel

private def box36653_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram101_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram101_right : Option (Grid 11) := box36653_14_gram101_rightRows.map Grid.ofRows
private theorem box36653_14_gram101_right_eq : splitChild? row36653Orientation.signs box36653_14_gram101_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram101_right := by decide +kernel

private def box36653_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram101_left.bind (run row36653Orientation.signs 6 0x30a5a385a085a08350835380))).map Grid.toRows)
private def box36653_14_gram102_run0 : Option (Grid 11) := box36653_14_gram102_run0Rows.map Grid.ofRows
private theorem box36653_14_gram102_run0_eq : (box36653_14_gram101_left.bind (run row36653Orientation.signs 6 0x30a5a385a085a08350835380)) = box36653_14_gram102_run0 := by decide +kernel

private theorem box36653_14_gram102_run : box36653_14_gram101_left.bind (run row36653Orientation.signs 6 0x30a5a385a085a08350835380) = box36653_14_gram102_run0 :=
  box36653_14_gram102_run0_eq

def box36653_14_gram102 : Tree 11 := .close 6 0x30a5a385a085a08350835380
private theorem box36653_14_gram102_checked : box36653_14_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram102_run (by decide +kernel)

private def box36653_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram101_right.bind (run row36653Orientation.signs 5 0xa085a083508380535380))).map Grid.toRows)
private def box36653_14_gram103_run0 : Option (Grid 11) := box36653_14_gram103_run0Rows.map Grid.ofRows
private theorem box36653_14_gram103_run0_eq : (box36653_14_gram101_right.bind (run row36653Orientation.signs 5 0xa085a083508380535380)) = box36653_14_gram103_run0 := by decide +kernel

private theorem box36653_14_gram103_run : box36653_14_gram101_right.bind (run row36653Orientation.signs 5 0xa085a083508380535380) = box36653_14_gram103_run0 :=
  box36653_14_gram103_run0_eq

def box36653_14_gram103 : Tree 11 := .close 5 0xa085a083508380535380
private theorem box36653_14_gram103_checked : box36653_14_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram103_run (by decide +kernel)

def box36653_14_gram101 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-126695877778564) box36653_14_gram102 box36653_14_gram103
private theorem box36653_14_gram101_checked : box36653_14_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram101_run box36653_14_gram101_left_eq box36653_14_gram101_right_eq box36653_14_gram102_checked box36653_14_gram103_checked

private def box36653_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram100_right.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_14_gram104_run0 : Option (Grid 11) := box36653_14_gram104_run0Rows.map Grid.ofRows
private theorem box36653_14_gram104_run0_eq : (box36653_14_gram100_right.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_14_gram104_run0 := by decide +kernel

private theorem box36653_14_gram104_run : box36653_14_gram100_right.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_14_gram104_run0 :=
  box36653_14_gram104_run0_eq

private def box36653_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram104_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram104_left : Option (Grid 11) := box36653_14_gram104_leftRows.map Grid.ofRows
private theorem box36653_14_gram104_left_eq : splitChild? row36653Orientation.signs box36653_14_gram104_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram104_left := by decide +kernel

private def box36653_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram104_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram104_right : Option (Grid 11) := box36653_14_gram104_rightRows.map Grid.ofRows
private theorem box36653_14_gram104_right_eq : splitChild? row36653Orientation.signs box36653_14_gram104_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram104_right := by decide +kernel

private def box36653_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram104_left.bind (run row36653Orientation.signs 8 0xa380a350a0855083a052538053a8a285508353808250))).map Grid.toRows)
private def box36653_14_gram105_run0 : Option (Grid 11) := box36653_14_gram105_run0Rows.map Grid.ofRows
private theorem box36653_14_gram105_run0_eq : (box36653_14_gram104_left.bind (run row36653Orientation.signs 8 0xa380a350a0855083a052538053a8a285508353808250)) = box36653_14_gram105_run0 := by decide +kernel

private def box36653_14_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram105_run0.bind (run row36653Orientation.signs 3 0xa380a350a085))).map Grid.toRows)
private def box36653_14_gram105_run8 : Option (Grid 11) := box36653_14_gram105_run8Rows.map Grid.ofRows
private theorem box36653_14_gram105_run8_eq : (box36653_14_gram105_run0.bind (run row36653Orientation.signs 3 0xa380a350a085)) = box36653_14_gram105_run8 := by decide +kernel

private theorem box36653_14_gram105_run : box36653_14_gram104_left.bind (run row36653Orientation.signs 11 0xa380a350a0855083a052538053a8a285508353808250) = box36653_14_gram105_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa380a350a0855083a052538053a8a285508353808250 box36653_14_gram105_run0_eq (box36653_14_gram105_run8_eq)

def box36653_14_gram105 : Tree 11 := .close 11 0xa380a350a0855083a052538053a8a285508353808250
private theorem box36653_14_gram105_checked : box36653_14_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram104_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram105_run (by decide +kernel)

private def box36653_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram104_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_14_gram106_run0 : Option (Grid 11) := box36653_14_gram106_run0Rows.map Grid.ofRows
private theorem box36653_14_gram106_run0_eq : (box36653_14_gram104_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_14_gram106_run0 := by decide +kernel

private theorem box36653_14_gram106_run : box36653_14_gram104_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_14_gram106_run0 :=
  box36653_14_gram106_run0_eq

def box36653_14_gram106 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_14_gram106_checked : box36653_14_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram106_run (by decide +kernel)

def box36653_14_gram104 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-126695877778564) box36653_14_gram105 box36653_14_gram106
private theorem box36653_14_gram104_checked : box36653_14_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram104_run box36653_14_gram104_left_eq box36653_14_gram104_right_eq box36653_14_gram105_checked box36653_14_gram106_checked

def box36653_14_gram100 : Tree 11 := .split 0 0x0 0 8 (126695877778564) box36653_14_gram101 box36653_14_gram104
private theorem box36653_14_gram100_checked : box36653_14_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram100_run box36653_14_gram100_left_eq box36653_14_gram100_right_eq box36653_14_gram101_checked box36653_14_gram104_checked

private def box36653_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram99_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram107_run0 : Option (Grid 11) := box36653_14_gram107_run0Rows.map Grid.ofRows
private theorem box36653_14_gram107_run0_eq : (box36653_14_gram99_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram107_run0 := by decide +kernel

private theorem box36653_14_gram107_run : box36653_14_gram99_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram107_run0 :=
  box36653_14_gram107_run0_eq

private def box36653_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram107_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram107_left : Option (Grid 11) := box36653_14_gram107_leftRows.map Grid.ofRows
private theorem box36653_14_gram107_left_eq : splitChild? row36653Orientation.signs box36653_14_gram107_run0 0 0 0 8 (126695877778564) false = box36653_14_gram107_left := by decide +kernel

private def box36653_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram107_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram107_right : Option (Grid 11) := box36653_14_gram107_rightRows.map Grid.ofRows
private theorem box36653_14_gram107_right_eq : splitChild? row36653Orientation.signs box36653_14_gram107_run0 0 0 0 8 (126695877778564) true = box36653_14_gram107_right := by decide +kernel

private def box36653_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram107_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150))).map Grid.toRows)
private def box36653_14_gram108_run0 : Option (Grid 11) := box36653_14_gram108_run0Rows.map Grid.ofRows
private theorem box36653_14_gram108_run0_eq : (box36653_14_gram107_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150)) = box36653_14_gram108_run0 := by decide +kernel

private theorem box36653_14_gram108_run : box36653_14_gram107_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150) = box36653_14_gram108_run0 :=
  box36653_14_gram108_run0_eq

private def box36653_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram108_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram108_left : Option (Grid 11) := box36653_14_gram108_leftRows.map Grid.ofRows
private theorem box36653_14_gram108_left_eq : splitChild? row36653Orientation.signs box36653_14_gram108_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram108_left := by decide +kernel

private def box36653_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram108_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram108_right : Option (Grid 11) := box36653_14_gram108_rightRows.map Grid.ofRows
private theorem box36653_14_gram108_right_eq : splitChild? row36653Orientation.signs box36653_14_gram108_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram108_right := by decide +kernel

private def box36653_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram108_left.bind (run row36653Orientation.signs 3 0xa085a052a285))).map Grid.toRows)
private def box36653_14_gram109_run0 : Option (Grid 11) := box36653_14_gram109_run0Rows.map Grid.ofRows
private theorem box36653_14_gram109_run0_eq : (box36653_14_gram108_left.bind (run row36653Orientation.signs 3 0xa085a052a285)) = box36653_14_gram109_run0 := by decide +kernel

private theorem box36653_14_gram109_run : box36653_14_gram108_left.bind (run row36653Orientation.signs 3 0xa085a052a285) = box36653_14_gram109_run0 :=
  box36653_14_gram109_run0_eq

private def box36653_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram109_run0 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram109_left : Option (Grid 11) := box36653_14_gram109_leftRows.map Grid.ofRows
private theorem box36653_14_gram109_left_eq : splitChild? row36653Orientation.signs box36653_14_gram109_run0 0 0 0 8 (114367572421611) false = box36653_14_gram109_left := by decide +kernel

private def box36653_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram109_run0 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram109_right : Option (Grid 11) := box36653_14_gram109_rightRows.map Grid.ofRows
private theorem box36653_14_gram109_right_eq : splitChild? row36653Orientation.signs box36653_14_gram109_run0 0 0 0 8 (114367572421611) true = box36653_14_gram109_right := by decide +kernel

private def box36653_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram109_left.bind (run row36653Orientation.signs 6 0xa23132a0a380a18031808150))).map Grid.toRows)
private def box36653_14_gram110_run0 : Option (Grid 11) := box36653_14_gram110_run0Rows.map Grid.ofRows
private theorem box36653_14_gram110_run0_eq : (box36653_14_gram109_left.bind (run row36653Orientation.signs 6 0xa23132a0a380a18031808150)) = box36653_14_gram110_run0 := by decide +kernel

private theorem box36653_14_gram110_run : box36653_14_gram109_left.bind (run row36653Orientation.signs 6 0xa23132a0a380a18031808150) = box36653_14_gram110_run0 :=
  box36653_14_gram110_run0_eq

def box36653_14_gram110 : Tree 11 := .close 6 0xa23132a0a380a18031808150
private theorem box36653_14_gram110_checked : box36653_14_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram110_run (by decide +kernel)

private def box36653_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram109_right.bind (run row36653Orientation.signs 6 0xa23132a0a380a18031808150))).map Grid.toRows)
private def box36653_14_gram111_run0 : Option (Grid 11) := box36653_14_gram111_run0Rows.map Grid.ofRows
private theorem box36653_14_gram111_run0_eq : (box36653_14_gram109_right.bind (run row36653Orientation.signs 6 0xa23132a0a380a18031808150)) = box36653_14_gram111_run0 := by decide +kernel

private theorem box36653_14_gram111_run : box36653_14_gram109_right.bind (run row36653Orientation.signs 6 0xa23132a0a380a18031808150) = box36653_14_gram111_run0 :=
  box36653_14_gram111_run0_eq

def box36653_14_gram111 : Tree 11 := .close 6 0xa23132a0a380a18031808150
private theorem box36653_14_gram111_checked : box36653_14_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram111_run (by decide +kernel)

def box36653_14_gram109 : Tree 11 := .split 3 0xa085a052a285 0 8 (114367572421611) box36653_14_gram110 box36653_14_gram111
private theorem box36653_14_gram109_checked : box36653_14_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram109_run box36653_14_gram109_left_eq box36653_14_gram109_right_eq box36653_14_gram110_checked box36653_14_gram111_checked

private def box36653_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram108_right.bind (run row36653Orientation.signs 4 0xa083a350a0855380))).map Grid.toRows)
private def box36653_14_gram112_run0 : Option (Grid 11) := box36653_14_gram112_run0Rows.map Grid.ofRows
private theorem box36653_14_gram112_run0_eq : (box36653_14_gram108_right.bind (run row36653Orientation.signs 4 0xa083a350a0855380)) = box36653_14_gram112_run0 := by decide +kernel

private theorem box36653_14_gram112_run : box36653_14_gram108_right.bind (run row36653Orientation.signs 4 0xa083a350a0855380) = box36653_14_gram112_run0 :=
  box36653_14_gram112_run0_eq

def box36653_14_gram112 : Tree 11 := .close 4 0xa083a350a0855380
private theorem box36653_14_gram112_checked : box36653_14_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram112_run (by decide +kernel)

def box36653_14_gram108 : Tree 11 := .split 7 0xa052a28553108210a08331808150 5 8 (-126695877778564) box36653_14_gram109 box36653_14_gram112
private theorem box36653_14_gram108_checked : box36653_14_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram108_run box36653_14_gram108_left_eq box36653_14_gram108_right_eq box36653_14_gram109_checked box36653_14_gram112_checked

private theorem box36653_14_gram113_run : box36653_14_gram107_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram107_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram107_right

private def box36653_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram107_right 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram113_left : Option (Grid 11) := box36653_14_gram113_leftRows.map Grid.ofRows
private theorem box36653_14_gram113_left_eq : splitChild? row36653Orientation.signs box36653_14_gram107_right 0 0 5 8 (-126695877778564) false = box36653_14_gram113_left := by decide +kernel

private def box36653_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram107_right 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram113_right : Option (Grid 11) := box36653_14_gram113_rightRows.map Grid.ofRows
private theorem box36653_14_gram113_right_eq : splitChild? row36653Orientation.signs box36653_14_gram107_right 0 0 5 8 (-126695877778564) true = box36653_14_gram113_right := by decide +kernel

private def box36653_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram113_left.bind (run row36653Orientation.signs 6 0x6052a2856582821031808150))).map Grid.toRows)
private def box36653_14_gram114_run0 : Option (Grid 11) := box36653_14_gram114_run0Rows.map Grid.ofRows
private theorem box36653_14_gram114_run0_eq : (box36653_14_gram113_left.bind (run row36653Orientation.signs 6 0x6052a2856582821031808150)) = box36653_14_gram114_run0 := by decide +kernel

private theorem box36653_14_gram114_run : box36653_14_gram113_left.bind (run row36653Orientation.signs 6 0x6052a2856582821031808150) = box36653_14_gram114_run0 :=
  box36653_14_gram114_run0_eq

private def box36653_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram114_run0 0 0 0 5 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram114_left : Option (Grid 11) := box36653_14_gram114_leftRows.map Grid.ofRows
private theorem box36653_14_gram114_left_eq : splitChild? row36653Orientation.signs box36653_14_gram114_run0 0 0 0 5 (89710961707705) false = box36653_14_gram114_left := by decide +kernel

private def box36653_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram114_run0 0 0 0 5 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram114_right : Option (Grid 11) := box36653_14_gram114_rightRows.map Grid.ofRows
private theorem box36653_14_gram114_right_eq : splitChild? row36653Orientation.signs box36653_14_gram114_run0 0 0 0 5 (89710961707705) true = box36653_14_gram114_right := by decide +kernel

private def box36653_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram114_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052538053605310))).map Grid.toRows)
private def box36653_14_gram115_run0 : Option (Grid 11) := box36653_14_gram115_run0Rows.map Grid.ofRows
private theorem box36653_14_gram115_run0_eq : (box36653_14_gram114_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052538053605310)) = box36653_14_gram115_run0 := by decide +kernel

private theorem box36653_14_gram115_run : box36653_14_gram114_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052538053605310) = box36653_14_gram115_run0 :=
  box36653_14_gram115_run0_eq

def box36653_14_gram115 : Tree 11 := .close 7 0xa083a350a085a052538053605310
private theorem box36653_14_gram115_checked : box36653_14_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram115_run (by decide +kernel)

private def box36653_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram114_right.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a052538043805360531082104210408560524051658081502150))).map Grid.toRows)
private def box36653_14_gram116_run0 : Option (Grid 11) := box36653_14_gram116_run0Rows.map Grid.ofRows
private theorem box36653_14_gram116_run0_eq : (box36653_14_gram114_right.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a052538043805360531082104210408560524051658081502150)) = box36653_14_gram116_run0 := by decide +kernel

private def box36653_14_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram116_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a0525380438053605310))).map Grid.toRows)
private def box36653_14_gram116_run8 : Option (Grid 11) := box36653_14_gram116_run8Rows.map Grid.ofRows
private theorem box36653_14_gram116_run8_eq : (box36653_14_gram116_run0.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a0525380438053605310)) = box36653_14_gram116_run8 := by decide +kernel

private def box36653_14_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram116_run8.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342428664a8))).map Grid.toRows)
private def box36653_14_gram116_run16 : Option (Grid 11) := box36653_14_gram116_run16Rows.map Grid.ofRows
private theorem box36653_14_gram116_run16_eq : (box36653_14_gram116_run8.bind (run row36653Orientation.signs 8 0xa085a054a083a35154313150a12053a8a083a342428664a8)) = box36653_14_gram116_run16 := by decide +kernel

private def box36653_14_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram116_run16.bind (run row36653Orientation.signs 4 0xa085a054a083a351))).map Grid.toRows)
private def box36653_14_gram116_run24 : Option (Grid 11) := box36653_14_gram116_run24Rows.map Grid.ofRows
private theorem box36653_14_gram116_run24_eq : (box36653_14_gram116_run16.bind (run row36653Orientation.signs 4 0xa085a054a083a351)) = box36653_14_gram116_run24 := by decide +kernel

private theorem box36653_14_gram116_run : box36653_14_gram114_right.bind (run row36653Orientation.signs 28 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a052538043805360531082104210408560524051658081502150) = box36653_14_gram116_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a052538043805360531082104210408560524051658081502150 box36653_14_gram116_run0_eq (run_from_eq row36653Orientation.signs 8 12 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a0525380438053605310 box36653_14_gram116_run8_eq (run_from_eq row36653Orientation.signs 8 4 0xa085a054a083a35154313150a12053a8a083a342428664a8 box36653_14_gram116_run16_eq (box36653_14_gram116_run24_eq)))

def box36653_14_gram116 : Tree 11 := .close 28 0xa085a054a083a35154313150a12053a8a083a342428664a8a685a2856582a052538043805360531082104210408560524051658081502150
private theorem box36653_14_gram116_checked : box36653_14_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram116_run (by decide +kernel)

def box36653_14_gram114 : Tree 11 := .split 6 0x6052a2856582821031808150 0 5 (89710961707705) box36653_14_gram115 box36653_14_gram116
private theorem box36653_14_gram114_checked : box36653_14_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram114_run box36653_14_gram114_left_eq box36653_14_gram114_right_eq box36653_14_gram115_checked box36653_14_gram116_checked

private def box36653_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram113_right.bind (run row36653Orientation.signs 8 0xa083a350a0855083a0525380a2855310821053a831808150))).map Grid.toRows)
private def box36653_14_gram117_run0 : Option (Grid 11) := box36653_14_gram117_run0Rows.map Grid.ofRows
private theorem box36653_14_gram117_run0_eq : (box36653_14_gram113_right.bind (run row36653Orientation.signs 8 0xa083a350a0855083a0525380a2855310821053a831808150)) = box36653_14_gram117_run0 := by decide +kernel

private def box36653_14_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram117_run0.bind (run row36653Orientation.signs 4 0xa083a350a0855083))).map Grid.toRows)
private def box36653_14_gram117_run8 : Option (Grid 11) := box36653_14_gram117_run8Rows.map Grid.ofRows
private theorem box36653_14_gram117_run8_eq : (box36653_14_gram117_run0.bind (run row36653Orientation.signs 4 0xa083a350a0855083)) = box36653_14_gram117_run8 := by decide +kernel

private theorem box36653_14_gram117_run : box36653_14_gram113_right.bind (run row36653Orientation.signs 12 0xa083a350a0855083a0525380a2855310821053a831808150) = box36653_14_gram117_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa083a350a0855083a0525380a2855310821053a831808150 box36653_14_gram117_run0_eq (box36653_14_gram117_run8_eq)

def box36653_14_gram117 : Tree 11 := .close 12 0xa083a350a0855083a0525380a2855310821053a831808150
private theorem box36653_14_gram117_checked : box36653_14_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram117_run (by decide +kernel)

def box36653_14_gram113 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram114 box36653_14_gram117
private theorem box36653_14_gram113_checked : box36653_14_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram107_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram113_run box36653_14_gram113_left_eq box36653_14_gram113_right_eq box36653_14_gram114_checked box36653_14_gram117_checked

def box36653_14_gram107 : Tree 11 := .split 1 0x2150 0 8 (126695877778564) box36653_14_gram108 box36653_14_gram113
private theorem box36653_14_gram107_checked : box36653_14_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram107_run box36653_14_gram107_left_eq box36653_14_gram107_right_eq box36653_14_gram108_checked box36653_14_gram113_checked

def box36653_14_gram99 : Tree 11 := .split 1 0x53a8 0 5 (77382656350752) box36653_14_gram100 box36653_14_gram107
private theorem box36653_14_gram99_checked : box36653_14_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram99_run box36653_14_gram99_left_eq box36653_14_gram99_right_eq box36653_14_gram100_checked box36653_14_gram107_checked

def box36653_14_gram83 : Tree 11 := .split 0 0x0 5 8 (-151352488492470) box36653_14_gram84 box36653_14_gram99
private theorem box36653_14_gram83_checked : box36653_14_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram83_run box36653_14_gram83_left_eq box36653_14_gram83_right_eq box36653_14_gram84_checked box36653_14_gram99_checked

private def box36653_14_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram82_right.bind (run row36653Orientation.signs 4 0x6083408381308210))).map Grid.toRows)
private def box36653_14_gram118_run0 : Option (Grid 11) := box36653_14_gram118_run0Rows.map Grid.ofRows
private theorem box36653_14_gram118_run0_eq : (box36653_14_gram82_right.bind (run row36653Orientation.signs 4 0x6083408381308210)) = box36653_14_gram118_run0 := by decide +kernel

private theorem box36653_14_gram118_run : box36653_14_gram82_right.bind (run row36653Orientation.signs 4 0x6083408381308210) = box36653_14_gram118_run0 :=
  box36653_14_gram118_run0_eq

private def box36653_14_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram118_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram118_left : Option (Grid 11) := box36653_14_gram118_leftRows.map Grid.ofRows
private theorem box36653_14_gram118_left_eq : splitChild? row36653Orientation.signs box36653_14_gram118_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram118_left := by decide +kernel

private def box36653_14_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram118_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram118_right : Option (Grid 11) := box36653_14_gram118_rightRows.map Grid.ofRows
private theorem box36653_14_gram118_right_eq : splitChild? row36653Orientation.signs box36653_14_gram118_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram118_right := by decide +kernel

private def box36653_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram118_left.bind (run row36653Orientation.signs 8 0xa285318054a882a581a5a68540856580))).map Grid.toRows)
private def box36653_14_gram119_run0 : Option (Grid 11) := box36653_14_gram119_run0Rows.map Grid.ofRows
private theorem box36653_14_gram119_run0_eq : (box36653_14_gram118_left.bind (run row36653Orientation.signs 8 0xa285318054a882a581a5a68540856580)) = box36653_14_gram119_run0 := by decide +kernel

private theorem box36653_14_gram119_run : box36653_14_gram118_left.bind (run row36653Orientation.signs 8 0xa285318054a882a581a5a68540856580) = box36653_14_gram119_run0 :=
  box36653_14_gram119_run0_eq

private def box36653_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram119_run0 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram119_left : Option (Grid 11) := box36653_14_gram119_leftRows.map Grid.ofRows
private theorem box36653_14_gram119_left_eq : splitChild? row36653Orientation.signs box36653_14_gram119_run0 0 0 0 5 (77382656350752) false = box36653_14_gram119_left := by decide +kernel

private def box36653_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram119_run0 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram119_right : Option (Grid 11) := box36653_14_gram119_rightRows.map Grid.ofRows
private theorem box36653_14_gram119_right_eq : splitChild? row36653Orientation.signs box36653_14_gram119_run0 0 0 0 5 (77382656350752) true = box36653_14_gram119_right := by decide +kernel

private def box36653_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram119_left.bind (run row36653Orientation.signs 7 0xa28582104210a054a05221505310))).map Grid.toRows)
private def box36653_14_gram120_run0 : Option (Grid 11) := box36653_14_gram120_run0Rows.map Grid.ofRows
private theorem box36653_14_gram120_run0_eq : (box36653_14_gram119_left.bind (run row36653Orientation.signs 7 0xa28582104210a054a05221505310)) = box36653_14_gram120_run0 := by decide +kernel

private theorem box36653_14_gram120_run : box36653_14_gram119_left.bind (run row36653Orientation.signs 7 0xa28582104210a054a05221505310) = box36653_14_gram120_run0 :=
  box36653_14_gram120_run0_eq

private def box36653_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram120_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram120_left : Option (Grid 11) := box36653_14_gram120_leftRows.map Grid.ofRows
private theorem box36653_14_gram120_left_eq : splitChild? row36653Orientation.signs box36653_14_gram120_run0 0 0 0 8 (176009099206376) false = box36653_14_gram120_left := by decide +kernel

private def box36653_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram120_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram120_right : Option (Grid 11) := box36653_14_gram120_rightRows.map Grid.ofRows
private theorem box36653_14_gram120_right_eq : splitChild? row36653Orientation.signs box36653_14_gram120_run0 0 0 0 8 (176009099206376) true = box36653_14_gram120_right := by decide +kernel

private def box36653_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram120_left.bind (run row36653Orientation.signs 8 0xa0545483a083a380a36053604350541053a860a840a5a083a3424380))).map Grid.toRows)
private def box36653_14_gram121_run0 : Option (Grid 11) := box36653_14_gram121_run0Rows.map Grid.ofRows
private theorem box36653_14_gram121_run0_eq : (box36653_14_gram120_left.bind (run row36653Orientation.signs 8 0xa0545483a083a380a36053604350541053a860a840a5a083a3424380)) = box36653_14_gram121_run0 := by decide +kernel

private def box36653_14_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram121_run0.bind (run row36653Orientation.signs 6 0xa0545483a083a380a3605360))).map Grid.toRows)
private def box36653_14_gram121_run8 : Option (Grid 11) := box36653_14_gram121_run8Rows.map Grid.ofRows
private theorem box36653_14_gram121_run8_eq : (box36653_14_gram121_run0.bind (run row36653Orientation.signs 6 0xa0545483a083a380a3605360)) = box36653_14_gram121_run8 := by decide +kernel

private theorem box36653_14_gram121_run : box36653_14_gram120_left.bind (run row36653Orientation.signs 14 0xa0545483a083a380a36053604350541053a860a840a5a083a3424380) = box36653_14_gram121_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa0545483a083a380a36053604350541053a860a840a5a083a3424380 box36653_14_gram121_run0_eq (box36653_14_gram121_run8_eq)

def box36653_14_gram121 : Tree 11 := .close 14 0xa0545483a083a380a36053604350541053a860a840a5a083a3424380
private theorem box36653_14_gram121_checked : box36653_14_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram120_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram121_run (by decide +kernel)

private def box36653_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram120_right.bind (run row36653Orientation.signs 8 0xa6313160a65063506150653053a860a8a685a185a0836152a34243816580318081508130))).map Grid.toRows)
private def box36653_14_gram122_run0 : Option (Grid 11) := box36653_14_gram122_run0Rows.map Grid.ofRows
private theorem box36653_14_gram122_run0_eq : (box36653_14_gram120_right.bind (run row36653Orientation.signs 8 0xa6313160a65063506150653053a860a8a685a185a0836152a34243816580318081508130)) = box36653_14_gram122_run0 := by decide +kernel

private def box36653_14_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram122_run0.bind (run row36653Orientation.signs 8 0xa6313160a65063506150653053a860a8a685a185))).map Grid.toRows)
private def box36653_14_gram122_run8 : Option (Grid 11) := box36653_14_gram122_run8Rows.map Grid.ofRows
private theorem box36653_14_gram122_run8_eq : (box36653_14_gram122_run0.bind (run row36653Orientation.signs 8 0xa6313160a65063506150653053a860a8a685a185)) = box36653_14_gram122_run8 := by decide +kernel

private def box36653_14_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram122_run8.bind (run row36653Orientation.signs 2 0xa6313160))).map Grid.toRows)
private def box36653_14_gram122_run16 : Option (Grid 11) := box36653_14_gram122_run16Rows.map Grid.ofRows
private theorem box36653_14_gram122_run16_eq : (box36653_14_gram122_run8.bind (run row36653Orientation.signs 2 0xa6313160)) = box36653_14_gram122_run16 := by decide +kernel

private theorem box36653_14_gram122_run : box36653_14_gram120_right.bind (run row36653Orientation.signs 18 0xa6313160a65063506150653053a860a8a685a185a0836152a34243816580318081508130) = box36653_14_gram122_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa6313160a65063506150653053a860a8a685a185a0836152a34243816580318081508130 box36653_14_gram122_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa6313160a65063506150653053a860a8a685a185 box36653_14_gram122_run8_eq (box36653_14_gram122_run16_eq))

def box36653_14_gram122 : Tree 11 := .close 18 0xa6313160a65063506150653053a860a8a685a185a0836152a34243816580318081508130
private theorem box36653_14_gram122_checked : box36653_14_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram120_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram122_run (by decide +kernel)

def box36653_14_gram120 : Tree 11 := .split 7 0xa28582104210a054a05221505310 0 8 (176009099206376) box36653_14_gram121 box36653_14_gram122
private theorem box36653_14_gram120_checked : box36653_14_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram120_run box36653_14_gram120_left_eq box36653_14_gram120_right_eq box36653_14_gram121_checked box36653_14_gram122_checked

private def box36653_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram119_right.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a054536031605410a086a68540856152605265802150))).map Grid.toRows)
private def box36653_14_gram123_run0 : Option (Grid 11) := box36653_14_gram123_run0Rows.map Grid.ofRows
private theorem box36653_14_gram123_run0_eq : (box36653_14_gram119_right.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a054536031605410a086a68540856152605265802150)) = box36653_14_gram123_run0 := by decide +kernel

private def box36653_14_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram123_run0.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a05453603160))).map Grid.toRows)
private def box36653_14_gram123_run8 : Option (Grid 11) := box36653_14_gram123_run8Rows.map Grid.ofRows
private theorem box36653_14_gram123_run8_eq : (box36653_14_gram123_run0.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a05453603160)) = box36653_14_gram123_run8 := by decide +kernel

private def box36653_14_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram123_run8.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8))).map Grid.toRows)
private def box36653_14_gram123_run16 : Option (Grid 11) := box36653_14_gram123_run16Rows.map Grid.ofRows
private theorem box36653_14_gram123_run16_eq : (box36653_14_gram123_run8.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8)) = box36653_14_gram123_run16 := by decide +kernel

private def box36653_14_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram123_run16.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680))).map Grid.toRows)
private def box36653_14_gram123_run24 : Option (Grid 11) := box36653_14_gram123_run24Rows.map Grid.ofRows
private theorem box36653_14_gram123_run24_eq : (box36653_14_gram123_run16.bind (run row36653Orientation.signs 8 0x5320321031a521a550a4a163a063a6536153605361523251a680)) = box36653_14_gram123_run24 := by decide +kernel

private def box36653_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram123_run24.bind (run row36653Orientation.signs 5 0x5320321031a521a550a4))).map Grid.toRows)
private def box36653_14_gram123_run32 : Option (Grid 11) := box36653_14_gram123_run32Rows.map Grid.ofRows
private theorem box36653_14_gram123_run32_eq : (box36653_14_gram123_run24.bind (run row36653Orientation.signs 5 0x5320321031a521a550a4)) = box36653_14_gram123_run32 := by decide +kernel

private theorem box36653_14_gram123_run : box36653_14_gram119_right.bind (run row36653Orientation.signs 37 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a054536031605410a086a68540856152605265802150) = box36653_14_gram123_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a054536031605410a086a68540856152605265802150 box36653_14_gram123_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a05453603160 box36653_14_gram123_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8 box36653_14_gram123_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x5320321031a521a550a4a163a063a6536153605361523251a680 box36653_14_gram123_run24_eq (box36653_14_gram123_run32_eq))))

def box36653_14_gram123 : Tree 11 := .close 37 0x5320321031a521a550a4a163a063a6536153605361523251a680a36053603160a65063506150653053a8a083a360a083a361a154a054536031605410a086a68540856152605265802150
private theorem box36653_14_gram123_checked : box36653_14_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram119_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram123_run (by decide +kernel)

def box36653_14_gram119 : Tree 11 := .split 8 0xa285318054a882a581a5a68540856580 0 5 (77382656350752) box36653_14_gram120 box36653_14_gram123
private theorem box36653_14_gram119_checked : box36653_14_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram118_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram119_run box36653_14_gram119_left_eq box36653_14_gram119_right_eq box36653_14_gram120_checked box36653_14_gram123_checked

private theorem box36653_14_gram124_run : box36653_14_gram118_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram118_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram118_right

private def box36653_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram118_right 0 0 0 5 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram124_left : Option (Grid 11) := box36653_14_gram124_leftRows.map Grid.ofRows
private theorem box36653_14_gram124_left_eq : splitChild? row36653Orientation.signs box36653_14_gram118_right 0 0 0 5 (77382656350752) false = box36653_14_gram124_left := by decide +kernel

private def box36653_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram118_right 0 0 0 5 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram124_right : Option (Grid 11) := box36653_14_gram124_rightRows.map Grid.ofRows
private theorem box36653_14_gram124_right_eq : splitChild? row36653Orientation.signs box36653_14_gram118_right 0 0 0 5 (77382656350752) true = box36653_14_gram124_right := by decide +kernel

private def box36653_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram124_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram125_run0 : Option (Grid 11) := box36653_14_gram125_run0Rows.map Grid.ofRows
private theorem box36653_14_gram125_run0_eq : (box36653_14_gram124_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram125_run0 := by decide +kernel

private theorem box36653_14_gram125_run : box36653_14_gram124_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram125_run0 :=
  box36653_14_gram125_run0_eq

private def box36653_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram125_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram125_left : Option (Grid 11) := box36653_14_gram125_leftRows.map Grid.ofRows
private theorem box36653_14_gram125_left_eq : splitChild? row36653Orientation.signs box36653_14_gram125_run0 0 0 0 8 (176009099206376) false = box36653_14_gram125_left := by decide +kernel

private def box36653_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram125_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram125_right : Option (Grid 11) := box36653_14_gram125_rightRows.map Grid.ofRows
private theorem box36653_14_gram125_right_eq : splitChild? row36653Orientation.signs box36653_14_gram125_run0 0 0 0 8 (176009099206376) true = box36653_14_gram125_right := by decide +kernel

private def box36653_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram125_left.bind (run row36653Orientation.signs 8 0x43805360531042104083658243803180))).map Grid.toRows)
private def box36653_14_gram126_run0 : Option (Grid 11) := box36653_14_gram126_run0Rows.map Grid.ofRows
private theorem box36653_14_gram126_run0_eq : (box36653_14_gram125_left.bind (run row36653Orientation.signs 8 0x43805360531042104083658243803180)) = box36653_14_gram126_run0 := by decide +kernel

private theorem box36653_14_gram126_run : box36653_14_gram125_left.bind (run row36653Orientation.signs 8 0x43805360531042104083658243803180) = box36653_14_gram126_run0 :=
  box36653_14_gram126_run0_eq

private def box36653_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram126_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram126_left : Option (Grid 11) := box36653_14_gram126_leftRows.map Grid.ofRows
private theorem box36653_14_gram126_left_eq : splitChild? row36653Orientation.signs box36653_14_gram126_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram126_left := by decide +kernel

private def box36653_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram126_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram126_right : Option (Grid 11) := box36653_14_gram126_rightRows.map Grid.ofRows
private theorem box36653_14_gram126_right_eq : splitChild? row36653Orientation.signs box36653_14_gram126_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram126_right := by decide +kernel

private def box36653_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram126_left.bind (run row36653Orientation.signs 8 0x53a8a386a68553606350653053a860a8a083a052a3423210a685a2856582318082508150))).map Grid.toRows)
private def box36653_14_gram127_run0 : Option (Grid 11) := box36653_14_gram127_run0Rows.map Grid.ofRows
private theorem box36653_14_gram127_run0_eq : (box36653_14_gram126_left.bind (run row36653Orientation.signs 8 0x53a8a386a68553606350653053a860a8a083a052a3423210a685a2856582318082508150)) = box36653_14_gram127_run0 := by decide +kernel

private def box36653_14_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram127_run0.bind (run row36653Orientation.signs 8 0x53a8a386a68553606350653053a860a8a083a052))).map Grid.toRows)
private def box36653_14_gram127_run8 : Option (Grid 11) := box36653_14_gram127_run8Rows.map Grid.ofRows
private theorem box36653_14_gram127_run8_eq : (box36653_14_gram127_run0.bind (run row36653Orientation.signs 8 0x53a8a386a68553606350653053a860a8a083a052)) = box36653_14_gram127_run8 := by decide +kernel

private def box36653_14_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram127_run8.bind (run row36653Orientation.signs 2 0x53a8a386))).map Grid.toRows)
private def box36653_14_gram127_run16 : Option (Grid 11) := box36653_14_gram127_run16Rows.map Grid.ofRows
private theorem box36653_14_gram127_run16_eq : (box36653_14_gram127_run8.bind (run row36653Orientation.signs 2 0x53a8a386)) = box36653_14_gram127_run16 := by decide +kernel

private theorem box36653_14_gram127_run : box36653_14_gram126_left.bind (run row36653Orientation.signs 18 0x53a8a386a68553606350653053a860a8a083a052a3423210a685a2856582318082508150) = box36653_14_gram127_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x53a8a386a68553606350653053a860a8a083a052a3423210a685a2856582318082508150 box36653_14_gram127_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x53a8a386a68553606350653053a860a8a083a052 box36653_14_gram127_run8_eq (box36653_14_gram127_run16_eq))

def box36653_14_gram127 : Tree 11 := .close 18 0x53a8a386a68553606350653053a860a8a083a052a3423210a685a2856582318082508150
private theorem box36653_14_gram127_checked : box36653_14_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram126_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram127_run (by decide +kernel)

private def box36653_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram126_right.bind (run row36653Orientation.signs 8 0x853053a8a3423210a2855380318082508150))).map Grid.toRows)
private def box36653_14_gram128_run0 : Option (Grid 11) := box36653_14_gram128_run0Rows.map Grid.ofRows
private theorem box36653_14_gram128_run0_eq : (box36653_14_gram126_right.bind (run row36653Orientation.signs 8 0x853053a8a3423210a2855380318082508150)) = box36653_14_gram128_run0 := by decide +kernel

private def box36653_14_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram128_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_14_gram128_run8 : Option (Grid 11) := box36653_14_gram128_run8Rows.map Grid.ofRows
private theorem box36653_14_gram128_run8_eq : (box36653_14_gram128_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_14_gram128_run8 := by decide +kernel

private theorem box36653_14_gram128_run : box36653_14_gram126_right.bind (run row36653Orientation.signs 9 0x853053a8a3423210a2855380318082508150) = box36653_14_gram128_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a3423210a2855380318082508150 box36653_14_gram128_run0_eq (box36653_14_gram128_run8_eq)

def box36653_14_gram128 : Tree 11 := .close 9 0x853053a8a3423210a2855380318082508150
private theorem box36653_14_gram128_checked : box36653_14_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram128_run (by decide +kernel)

def box36653_14_gram126 : Tree 11 := .split 8 0x43805360531042104083658243803180 5 8 (-126695877778564) box36653_14_gram127 box36653_14_gram128
private theorem box36653_14_gram126_checked : box36653_14_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram126_run box36653_14_gram126_left_eq box36653_14_gram126_right_eq box36653_14_gram127_checked box36653_14_gram128_checked

private def box36653_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram125_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380536042103210a285608340834380318081308210))).map Grid.toRows)
private def box36653_14_gram129_run0 : Option (Grid 11) := box36653_14_gram129_run0Rows.map Grid.ofRows
private theorem box36653_14_gram129_run0_eq : (box36653_14_gram125_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380536042103210a285608340834380318081308210)) = box36653_14_gram129_run0 := by decide +kernel

private def box36653_14_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram129_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a342438053604210))).map Grid.toRows)
private def box36653_14_gram129_run8 : Option (Grid 11) := box36653_14_gram129_run8Rows.map Grid.ofRows
private theorem box36653_14_gram129_run8_eq : (box36653_14_gram129_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a342438053604210)) = box36653_14_gram129_run8 := by decide +kernel

private theorem box36653_14_gram129_run : box36653_14_gram125_right.bind (run row36653Orientation.signs 15 0x6350653053a8a3424380536042103210a285608340834380318081308210) = box36653_14_gram129_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6350653053a8a3424380536042103210a285608340834380318081308210 box36653_14_gram129_run0_eq (box36653_14_gram129_run8_eq)

def box36653_14_gram129 : Tree 11 := .close 15 0x6350653053a8a3424380536042103210a285608340834380318081308210
private theorem box36653_14_gram129_checked : box36653_14_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram125_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram129_run (by decide +kernel)

def box36653_14_gram125 : Tree 11 := .split 1 0x2150 0 8 (176009099206376) box36653_14_gram126 box36653_14_gram129
private theorem box36653_14_gram125_checked : box36653_14_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram124_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram125_run box36653_14_gram125_left_eq box36653_14_gram125_right_eq box36653_14_gram126_checked box36653_14_gram129_checked

private def box36653_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram124_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram130_run0 : Option (Grid 11) := box36653_14_gram130_run0Rows.map Grid.ofRows
private theorem box36653_14_gram130_run0_eq : (box36653_14_gram124_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram130_run0 := by decide +kernel

private theorem box36653_14_gram130_run : box36653_14_gram124_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram130_run0 :=
  box36653_14_gram130_run0_eq

private def box36653_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram130_run0 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram130_left : Option (Grid 11) := box36653_14_gram130_leftRows.map Grid.ofRows
private theorem box36653_14_gram130_left_eq : splitChild? row36653Orientation.signs box36653_14_gram130_run0 0 0 0 8 (176009099206376) false = box36653_14_gram130_left := by decide +kernel

private def box36653_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram130_run0 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram130_right : Option (Grid 11) := box36653_14_gram130_rightRows.map Grid.ofRows
private theorem box36653_14_gram130_right_eq : splitChild? row36653Orientation.signs box36653_14_gram130_run0 0 0 0 8 (176009099206376) true = box36653_14_gram130_right := by decide +kernel

private def box36653_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram130_left.bind (run row36653Orientation.signs 7 0x4380536053104210318081508210))).map Grid.toRows)
private def box36653_14_gram131_run0 : Option (Grid 11) := box36653_14_gram131_run0Rows.map Grid.ofRows
private theorem box36653_14_gram131_run0_eq : (box36653_14_gram130_left.bind (run row36653Orientation.signs 7 0x4380536053104210318081508210)) = box36653_14_gram131_run0 := by decide +kernel

private theorem box36653_14_gram131_run : box36653_14_gram130_left.bind (run row36653Orientation.signs 7 0x4380536053104210318081508210) = box36653_14_gram131_run0 :=
  box36653_14_gram131_run0_eq

private def box36653_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram131_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram131_left : Option (Grid 11) := box36653_14_gram131_leftRows.map Grid.ofRows
private theorem box36653_14_gram131_left_eq : splitChild? row36653Orientation.signs box36653_14_gram131_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram131_left := by decide +kernel

private def box36653_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram131_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram131_right : Option (Grid 11) := box36653_14_gram131_rightRows.map Grid.ofRows
private theorem box36653_14_gram131_right_eq : splitChild? row36653Orientation.signs box36653_14_gram131_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram131_right := by decide +kernel

private def box36653_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram131_left.bind (run row36653Orientation.signs 8 0x53a8a3545431536063503150653053a8a3424380536032604210a285408560526580))).map Grid.toRows)
private def box36653_14_gram132_run0 : Option (Grid 11) := box36653_14_gram132_run0Rows.map Grid.ofRows
private theorem box36653_14_gram132_run0_eq : (box36653_14_gram131_left.bind (run row36653Orientation.signs 8 0x53a8a3545431536063503150653053a8a3424380536032604210a285408560526580)) = box36653_14_gram132_run0 := by decide +kernel

private def box36653_14_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram132_run0.bind (run row36653Orientation.signs 8 0x53a8a3545431536063503150653053a8a342))).map Grid.toRows)
private def box36653_14_gram132_run8 : Option (Grid 11) := box36653_14_gram132_run8Rows.map Grid.ofRows
private theorem box36653_14_gram132_run8_eq : (box36653_14_gram132_run0.bind (run row36653Orientation.signs 8 0x53a8a3545431536063503150653053a8a342)) = box36653_14_gram132_run8 := by decide +kernel

private def box36653_14_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram132_run8.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram132_run16 : Option (Grid 11) := box36653_14_gram132_run16Rows.map Grid.ofRows
private theorem box36653_14_gram132_run16_eq : (box36653_14_gram132_run8.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram132_run16 := by decide +kernel

private theorem box36653_14_gram132_run : box36653_14_gram131_left.bind (run row36653Orientation.signs 17 0x53a8a3545431536063503150653053a8a3424380536032604210a285408560526580) = box36653_14_gram132_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x53a8a3545431536063503150653053a8a3424380536032604210a285408560526580 box36653_14_gram132_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x53a8a3545431536063503150653053a8a342 box36653_14_gram132_run8_eq (box36653_14_gram132_run16_eq))

def box36653_14_gram132 : Tree 11 := .close 17 0x53a8a3545431536063503150653053a8a3424380536032604210a285408560526580
private theorem box36653_14_gram132_checked : box36653_14_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram131_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram132_run (by decide +kernel)

private def box36653_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram131_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_14_gram133_run0 : Option (Grid 11) := box36653_14_gram133_run0Rows.map Grid.ofRows
private theorem box36653_14_gram133_run0_eq : (box36653_14_gram131_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_14_gram133_run0 := by decide +kernel

private theorem box36653_14_gram133_run : box36653_14_gram131_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_14_gram133_run0 :=
  box36653_14_gram133_run0_eq

private def box36653_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram133_run0 0 0 0 5 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram133_left : Option (Grid 11) := box36653_14_gram133_leftRows.map Grid.ofRows
private theorem box36653_14_gram133_left_eq : splitChild? row36653Orientation.signs box36653_14_gram133_run0 0 0 0 5 (89710961707705) false = box36653_14_gram133_left := by decide +kernel

private def box36653_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram133_run0 0 0 0 5 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram133_right : Option (Grid 11) := box36653_14_gram133_rightRows.map Grid.ofRows
private theorem box36653_14_gram133_right_eq : splitChild? row36653Orientation.signs box36653_14_gram133_run0 0 0 0 5 (89710961707705) true = box36653_14_gram133_right := by decide +kernel

private def box36653_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram133_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150))).map Grid.toRows)
private def box36653_14_gram134_run0 : Option (Grid 11) := box36653_14_gram134_run0Rows.map Grid.ofRows
private theorem box36653_14_gram134_run0_eq : (box36653_14_gram133_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150)) = box36653_14_gram134_run0 := by decide +kernel

private theorem box36653_14_gram134_run : box36653_14_gram133_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150) = box36653_14_gram134_run0 :=
  box36653_14_gram134_run0_eq

def box36653_14_gram134 : Tree 11 := .close 8 0x853053a8a34242315380318081502150
private theorem box36653_14_gram134_checked : box36653_14_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram134_run (by decide +kernel)

private def box36653_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram133_right.bind (run row36653Orientation.signs 8 0x53a8a354a34254314231315053a8a321a1855380318081502150))).map Grid.toRows)
private def box36653_14_gram135_run0 : Option (Grid 11) := box36653_14_gram135_run0Rows.map Grid.ofRows
private theorem box36653_14_gram135_run0_eq : (box36653_14_gram133_right.bind (run row36653Orientation.signs 8 0x53a8a354a34254314231315053a8a321a1855380318081502150)) = box36653_14_gram135_run0 := by decide +kernel

private def box36653_14_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram135_run0.bind (run row36653Orientation.signs 5 0x53a8a354a34254314231))).map Grid.toRows)
private def box36653_14_gram135_run8 : Option (Grid 11) := box36653_14_gram135_run8Rows.map Grid.ofRows
private theorem box36653_14_gram135_run8_eq : (box36653_14_gram135_run0.bind (run row36653Orientation.signs 5 0x53a8a354a34254314231)) = box36653_14_gram135_run8 := by decide +kernel

private theorem box36653_14_gram135_run : box36653_14_gram133_right.bind (run row36653Orientation.signs 13 0x53a8a354a34254314231315053a8a321a1855380318081502150) = box36653_14_gram135_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a354a34254314231315053a8a321a1855380318081502150 box36653_14_gram135_run0_eq (box36653_14_gram135_run8_eq)

def box36653_14_gram135 : Tree 11 := .close 13 0x53a8a354a34254314231315053a8a321a1855380318081502150
private theorem box36653_14_gram135_checked : box36653_14_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram133_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram135_run (by decide +kernel)

def box36653_14_gram133 : Tree 11 := .split 1 0xa285 0 5 (89710961707705) box36653_14_gram134 box36653_14_gram135
private theorem box36653_14_gram133_checked : box36653_14_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram131_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram133_run box36653_14_gram133_left_eq box36653_14_gram133_right_eq box36653_14_gram134_checked box36653_14_gram135_checked

def box36653_14_gram131 : Tree 11 := .split 7 0x4380536053104210318081508210 5 8 (-126695877778564) box36653_14_gram132 box36653_14_gram133
private theorem box36653_14_gram131_checked : box36653_14_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram130_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram131_run box36653_14_gram131_left_eq box36653_14_gram131_right_eq box36653_14_gram132_checked box36653_14_gram133_checked

private def box36653_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram130_right.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a34243805360326082104210a28540856052658081308210))).map Grid.toRows)
private def box36653_14_gram136_run0 : Option (Grid 11) := box36653_14_gram136_run0Rows.map Grid.ofRows
private theorem box36653_14_gram136_run0_eq : (box36653_14_gram130_right.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a34243805360326082104210a28540856052658081308210)) = box36653_14_gram136_run0 := by decide +kernel

private def box36653_14_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram136_run0.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a342438053603260))).map Grid.toRows)
private def box36653_14_gram136_run8 : Option (Grid 11) := box36653_14_gram136_run8Rows.map Grid.ofRows
private theorem box36653_14_gram136_run8_eq : (box36653_14_gram136_run0.bind (run row36653Orientation.signs 8 0x532053a8a35454313250312053a832a8a342438053603260)) = box36653_14_gram136_run8 := by decide +kernel

private def box36653_14_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram136_run8.bind (run row36653Orientation.signs 4 0x532053a8a3545431))).map Grid.toRows)
private def box36653_14_gram136_run16 : Option (Grid 11) := box36653_14_gram136_run16Rows.map Grid.ofRows
private theorem box36653_14_gram136_run16_eq : (box36653_14_gram136_run8.bind (run row36653Orientation.signs 4 0x532053a8a3545431)) = box36653_14_gram136_run16 := by decide +kernel

private theorem box36653_14_gram136_run : box36653_14_gram130_right.bind (run row36653Orientation.signs 20 0x532053a8a35454313250312053a832a8a34243805360326082104210a28540856052658081308210) = box36653_14_gram136_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x532053a8a35454313250312053a832a8a34243805360326082104210a28540856052658081308210 box36653_14_gram136_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x532053a8a35454313250312053a832a8a342438053603260 box36653_14_gram136_run8_eq (box36653_14_gram136_run16_eq))

def box36653_14_gram136 : Tree 11 := .close 20 0x532053a8a35454313250312053a832a8a34243805360326082104210a28540856052658081308210
private theorem box36653_14_gram136_checked : box36653_14_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram136_run (by decide +kernel)

def box36653_14_gram130 : Tree 11 := .split 1 0x2150 0 8 (176009099206376) box36653_14_gram131 box36653_14_gram136
private theorem box36653_14_gram130_checked : box36653_14_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram130_run box36653_14_gram130_left_eq box36653_14_gram130_right_eq box36653_14_gram131_checked box36653_14_gram136_checked

def box36653_14_gram124 : Tree 11 := .split 0 0x0 0 5 (77382656350752) box36653_14_gram125 box36653_14_gram130
private theorem box36653_14_gram124_checked : box36653_14_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram118_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram124_run box36653_14_gram124_left_eq box36653_14_gram124_right_eq box36653_14_gram125_checked box36653_14_gram130_checked

def box36653_14_gram118 : Tree 11 := .split 4 0x6083408381308210 5 8 (-151352488492470) box36653_14_gram119 box36653_14_gram124
private theorem box36653_14_gram118_checked : box36653_14_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram82_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram118_run box36653_14_gram118_left_eq box36653_14_gram118_right_eq box36653_14_gram119_checked box36653_14_gram124_checked

def box36653_14_gram82 : Tree 11 := .split 1 0x2150 0 8 (151352488492470) box36653_14_gram83 box36653_14_gram118
private theorem box36653_14_gram82_checked : box36653_14_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram82_run box36653_14_gram82_left_eq box36653_14_gram82_right_eq box36653_14_gram83_checked box36653_14_gram118_checked

def box36653_14_gram70 : Tree 11 := .split 0 0x0 0 5 (52726045636846) box36653_14_gram71 box36653_14_gram82
theorem box36653_14_gram70_checked : box36653_14_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram70_run box36653_14_gram70_left_eq box36653_14_gram70_right_eq box36653_14_gram71_checked box36653_14_gram82_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
