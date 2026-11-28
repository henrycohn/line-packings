module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.Bounds

/-! # Gram checks for row 30327 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_11_gram13_run : box30327_11_gram12_left.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram12_left :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram12_left

private def box30327_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram12_left 0 0 0 5 (162539828117554) false).map Grid.toRows)
private def box30327_11_gram13_left : Option (Grid 12) := box30327_11_gram13_leftRows.map Grid.ofRows
private theorem box30327_11_gram13_left_eq : splitChild? row30327Orientation.signs box30327_11_gram12_left 0 0 0 5 (162539828117554) false = box30327_11_gram13_left := by decide +kernel

private def box30327_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram12_left 0 0 0 5 (162539828117554) true).map Grid.toRows)
private def box30327_11_gram13_right : Option (Grid 12) := box30327_11_gram13_rightRows.map Grid.ofRows
private theorem box30327_11_gram13_right_eq : splitChild? row30327Orientation.signs box30327_11_gram12_left 0 0 0 5 (162539828117554) true = box30327_11_gram13_right := by decide +kernel

private def box30327_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150))).map Grid.toRows)
private def box30327_11_gram14_run0 : Option (Grid 12) := box30327_11_gram14_run0Rows.map Grid.ofRows
private theorem box30327_11_gram14_run0_eq : (box30327_11_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150)) = box30327_11_gram14_run0 := by decide +kernel

private theorem box30327_11_gram14_run : box30327_11_gram13_left.bind (run row30327Orientation.signs 3 0x508282102150) = box30327_11_gram14_run0 :=
  box30327_11_gram14_run0_eq

def box30327_11_gram14 : Tree 12 := .close 3 0x508282102150
private theorem box30327_11_gram14_checked : box30327_11_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram14_run (by decide +kernel)

private def box30327_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram13_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_11_gram15_run0 : Option (Grid 12) := box30327_11_gram15_run0Rows.map Grid.ofRows
private theorem box30327_11_gram15_run0_eq : (box30327_11_gram13_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_11_gram15_run0 := by decide +kernel

private theorem box30327_11_gram15_run : box30327_11_gram13_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_11_gram15_run0 :=
  box30327_11_gram15_run0_eq

private def box30327_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram15_run0 0 0 0 8 (71177256309250) false).map Grid.toRows)
private def box30327_11_gram15_left : Option (Grid 12) := box30327_11_gram15_leftRows.map Grid.ofRows
private theorem box30327_11_gram15_left_eq : splitChild? row30327Orientation.signs box30327_11_gram15_run0 0 0 0 8 (71177256309250) false = box30327_11_gram15_left := by decide +kernel

private def box30327_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram15_run0 0 0 0 8 (71177256309250) true).map Grid.toRows)
private def box30327_11_gram15_right : Option (Grid 12) := box30327_11_gram15_rightRows.map Grid.ofRows
private theorem box30327_11_gram15_right_eq : splitChild? row30327Orientation.signs box30327_11_gram15_run0 0 0 0 8 (71177256309250) true = box30327_11_gram15_right := by decide +kernel

private def box30327_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram15_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_11_gram16_run0 : Option (Grid 12) := box30327_11_gram16_run0Rows.map Grid.ofRows
private theorem box30327_11_gram16_run0_eq : (box30327_11_gram15_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_11_gram16_run0 := by decide +kernel

private theorem box30327_11_gram16_run : box30327_11_gram15_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_11_gram16_run0 :=
  box30327_11_gram16_run0_eq

def box30327_11_gram16 : Tree 12 := .close 2 0x85208210
private theorem box30327_11_gram16_checked : box30327_11_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram16_run (by decide +kernel)

private theorem box30327_11_gram17_run : box30327_11_gram15_right.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram15_right :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram15_right

private def box30327_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram15_right 0 0 0 5 (185380471069630) false).map Grid.toRows)
private def box30327_11_gram17_left : Option (Grid 12) := box30327_11_gram17_leftRows.map Grid.ofRows
private theorem box30327_11_gram17_left_eq : splitChild? row30327Orientation.signs box30327_11_gram15_right 0 0 0 5 (185380471069630) false = box30327_11_gram17_left := by decide +kernel

private def box30327_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram15_right 0 0 0 5 (185380471069630) true).map Grid.toRows)
private def box30327_11_gram17_right : Option (Grid 12) := box30327_11_gram17_rightRows.map Grid.ofRows
private theorem box30327_11_gram17_right_eq : splitChild? row30327Orientation.signs box30327_11_gram15_right 0 0 0 5 (185380471069630) true = box30327_11_gram17_right := by decide +kernel

private def box30327_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram17_left.bind (run row30327Orientation.signs 4 0x5280825082108150))).map Grid.toRows)
private def box30327_11_gram18_run0 : Option (Grid 12) := box30327_11_gram18_run0Rows.map Grid.ofRows
private theorem box30327_11_gram18_run0_eq : (box30327_11_gram17_left.bind (run row30327Orientation.signs 4 0x5280825082108150)) = box30327_11_gram18_run0 := by decide +kernel

private theorem box30327_11_gram18_run : box30327_11_gram17_left.bind (run row30327Orientation.signs 4 0x5280825082108150) = box30327_11_gram18_run0 :=
  box30327_11_gram18_run0_eq

def box30327_11_gram18 : Tree 12 := .close 4 0x5280825082108150
private theorem box30327_11_gram18_checked : box30327_11_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram18_run (by decide +kernel)

private def box30327_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram17_right.bind (run row30327Orientation.signs 24 0x42a6815240515410821064a240a281528210421042a664a240a2815240518210421054a1a05142a6a085a15240512150))).map Grid.toRows)
private def box30327_11_gram19_run0 : Option (Grid 12) := box30327_11_gram19_run0Rows.map Grid.ofRows
private theorem box30327_11_gram19_run0_eq : (box30327_11_gram17_right.bind (run row30327Orientation.signs 24 0x42a6815240515410821064a240a281528210421042a664a240a2815240518210421054a1a05142a6a085a15240512150)) = box30327_11_gram19_run0 := by decide +kernel

private theorem box30327_11_gram19_run : box30327_11_gram17_right.bind (run row30327Orientation.signs 24 0x42a6815240515410821064a240a281528210421042a664a240a2815240518210421054a1a05142a6a085a15240512150) = box30327_11_gram19_run0 :=
  box30327_11_gram19_run0_eq

private def box30327_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram19_run0 0 0 0 8 (94017899261326) false).map Grid.toRows)
private def box30327_11_gram19_left : Option (Grid 12) := box30327_11_gram19_leftRows.map Grid.ofRows
private theorem box30327_11_gram19_left_eq : splitChild? row30327Orientation.signs box30327_11_gram19_run0 0 0 0 8 (94017899261326) false = box30327_11_gram19_left := by decide +kernel

private def box30327_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram19_run0 0 0 0 8 (94017899261326) true).map Grid.toRows)
private def box30327_11_gram19_right : Option (Grid 12) := box30327_11_gram19_rightRows.map Grid.ofRows
private theorem box30327_11_gram19_right_eq : splitChild? row30327Orientation.signs box30327_11_gram19_run0 0 0 0 8 (94017899261326) true = box30327_11_gram19_right := by decide +kernel

private def box30327_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram19_left.bind (run row30327Orientation.signs 2 0x82508210))).map Grid.toRows)
private def box30327_11_gram20_run0 : Option (Grid 12) := box30327_11_gram20_run0Rows.map Grid.ofRows
private theorem box30327_11_gram20_run0_eq : (box30327_11_gram19_left.bind (run row30327Orientation.signs 2 0x82508210)) = box30327_11_gram20_run0 := by decide +kernel

private theorem box30327_11_gram20_run : box30327_11_gram19_left.bind (run row30327Orientation.signs 2 0x82508210) = box30327_11_gram20_run0 :=
  box30327_11_gram20_run0_eq

def box30327_11_gram20 : Tree 12 := .close 2 0x82508210
private theorem box30327_11_gram20_checked : box30327_11_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram20_run (by decide +kernel)

private def box30327_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram19_right.bind (run row30327Orientation.signs 32 0x5420541042a664a2a4825082408280524051428082505410821021a5a254a15440a2a05140515410421040a2a152a051405142802180812054108210421042a6a185218564a240a2a1528152405121808150541082104210))).map Grid.toRows)
private def box30327_11_gram21_run0 : Option (Grid 12) := box30327_11_gram21_run0Rows.map Grid.ofRows
private theorem box30327_11_gram21_run0_eq : (box30327_11_gram19_right.bind (run row30327Orientation.signs 32 0x5420541042a664a2a4825082408280524051428082505410821021a5a254a15440a2a05140515410421040a2a152a051405142802180812054108210421042a6a185218564a240a2a1528152405121808150541082104210)) = box30327_11_gram21_run0 := by decide +kernel

private def box30327_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram21_run0.bind (run row30327Orientation.signs 12 0x5420541042a664a2a4825082408280524051428082505410))).map Grid.toRows)
private def box30327_11_gram21_run32 : Option (Grid 12) := box30327_11_gram21_run32Rows.map Grid.ofRows
private theorem box30327_11_gram21_run32_eq : (box30327_11_gram21_run0.bind (run row30327Orientation.signs 12 0x5420541042a664a2a4825082408280524051428082505410)) = box30327_11_gram21_run32 := by decide +kernel

private theorem box30327_11_gram21_run : box30327_11_gram19_right.bind (run row30327Orientation.signs 44 0x5420541042a664a2a4825082408280524051428082505410821021a5a254a15440a2a05140515410421040a2a152a051405142802180812054108210421042a6a185218564a240a2a1528152405121808150541082104210) = box30327_11_gram21_run32 :=
  run_from_eq row30327Orientation.signs 32 12 0x5420541042a664a2a4825082408280524051428082505410821021a5a254a15440a2a05140515410421040a2a152a051405142802180812054108210421042a6a185218564a240a2a1528152405121808150541082104210 box30327_11_gram21_run0_eq (box30327_11_gram21_run32_eq)

def box30327_11_gram21 : Tree 12 := .close 44 0x5420541042a664a2a4825082408280524051428082505410821021a5a254a15440a2a05140515410421040a2a152a051405142802180812054108210421042a6a185218564a240a2a1528152405121808150541082104210
private theorem box30327_11_gram21_checked : box30327_11_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram21_run (by decide +kernel)

def box30327_11_gram19 : Tree 12 := .split 24 0x42a6815240515410821064a240a281528210421042a664a240a2815240518210421054a1a05142a6a085a15240512150 0 8 (94017899261326) box30327_11_gram20 box30327_11_gram21
private theorem box30327_11_gram19_checked : box30327_11_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram19_run box30327_11_gram19_left_eq box30327_11_gram19_right_eq box30327_11_gram20_checked box30327_11_gram21_checked

def box30327_11_gram17 : Tree 12 := .split 0 0x0 0 5 (185380471069630) box30327_11_gram18 box30327_11_gram19
private theorem box30327_11_gram17_checked : box30327_11_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram17_run box30327_11_gram17_left_eq box30327_11_gram17_right_eq box30327_11_gram18_checked box30327_11_gram19_checked

def box30327_11_gram15 : Tree 12 := .split 1 0x2150 0 8 (71177256309250) box30327_11_gram16 box30327_11_gram17
private theorem box30327_11_gram15_checked : box30327_11_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram15_run box30327_11_gram15_left_eq box30327_11_gram15_right_eq box30327_11_gram16_checked box30327_11_gram17_checked

def box30327_11_gram13 : Tree 12 := .split 0 0x0 0 5 (162539828117554) box30327_11_gram14 box30327_11_gram15
theorem box30327_11_gram13_checked : box30327_11_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram13_run box30327_11_gram13_left_eq box30327_11_gram13_right_eq box30327_11_gram14_checked box30327_11_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
