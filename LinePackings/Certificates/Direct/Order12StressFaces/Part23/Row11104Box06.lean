module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11104_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11104_6_start : Option (Grid 12) := box11104_6_startRows.map Grid.ofRows
private theorem box11104_6_start_eq : (some (angleStart row11104Pattern row11104Cuts (206004498580110, 206373934487043))) = box11104_6_start := by decide +kernel

private def box11104_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_start.bind (run row11104Orientation.signs 3 0x51a4a197a7b9))).map Grid.toRows)
private def box11104_6_gram0_run0 : Option (Grid 12) := box11104_6_gram0_run0Rows.map Grid.ofRows
private theorem box11104_6_gram0_run0_eq : (box11104_6_start.bind (run row11104Orientation.signs 3 0x51a4a197a7b9)) = box11104_6_gram0_run0 := by decide +kernel

private theorem box11104_6_gram0_run : box11104_6_start.bind (run row11104Orientation.signs 3 0x51a4a197a7b9) = box11104_6_gram0_run0 :=
  box11104_6_gram0_run0_eq

private def box11104_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram0_run0 0 0 3 6 (113065928756824) false).map Grid.toRows)
private def box11104_6_gram0_left : Option (Grid 12) := box11104_6_gram0_leftRows.map Grid.ofRows
private theorem box11104_6_gram0_left_eq : splitChild? row11104Orientation.signs box11104_6_gram0_run0 0 0 3 6 (113065928756824) false = box11104_6_gram0_left := by decide +kernel

private def box11104_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram0_run0 0 0 3 6 (113065928756824) true).map Grid.toRows)
private def box11104_6_gram0_right : Option (Grid 12) := box11104_6_gram0_rightRows.map Grid.ofRows
private theorem box11104_6_gram0_right_eq : splitChild? row11104Orientation.signs box11104_6_gram0_run0 0 0 3 6 (113065928756824) true = box11104_6_gram0_right := by decide +kernel

private theorem box11104_6_gram1_run : box11104_6_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram0_left

private def box11104_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram0_left 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11104_6_gram1_left : Option (Grid 12) := box11104_6_gram1_leftRows.map Grid.ofRows
private theorem box11104_6_gram1_left_eq : splitChild? row11104Orientation.signs box11104_6_gram0_left 0 0 3 4 (101688156262597) false = box11104_6_gram1_left := by decide +kernel

private def box11104_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram0_left 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11104_6_gram1_right : Option (Grid 12) := box11104_6_gram1_rightRows.map Grid.ofRows
private theorem box11104_6_gram1_right_eq : splitChild? row11104Orientation.signs box11104_6_gram0_left 0 0 3 4 (101688156262597) true = box11104_6_gram1_right := by decide +kernel

private def box11104_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram1_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11104_6_gram2_run0 : Option (Grid 12) := box11104_6_gram2_run0Rows.map Grid.ofRows
private theorem box11104_6_gram2_run0_eq : (box11104_6_gram1_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_6_gram2_run0 := by decide +kernel

private theorem box11104_6_gram2_run : box11104_6_gram1_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_6_gram2_run0 :=
  box11104_6_gram2_run0_eq

private def box11104_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram2_run0 0 0 3 6 (66565018421401) false).map Grid.toRows)
private def box11104_6_gram2_left : Option (Grid 12) := box11104_6_gram2_leftRows.map Grid.ofRows
private theorem box11104_6_gram2_left_eq : splitChild? row11104Orientation.signs box11104_6_gram2_run0 0 0 3 6 (66565018421401) false = box11104_6_gram2_left := by decide +kernel

private def box11104_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram2_run0 0 0 3 6 (66565018421401) true).map Grid.toRows)
private def box11104_6_gram2_right : Option (Grid 12) := box11104_6_gram2_rightRows.map Grid.ofRows
private theorem box11104_6_gram2_right_eq : splitChild? row11104Orientation.signs box11104_6_gram2_run0 0 0 3 6 (66565018421401) true = box11104_6_gram2_right := by decide +kernel

private theorem box11104_6_gram3_run : box11104_6_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram2_left

private def box11104_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram2_left 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11104_6_gram3_left : Option (Grid 12) := box11104_6_gram3_leftRows.map Grid.ofRows
private theorem box11104_6_gram3_left_eq : splitChild? row11104Orientation.signs box11104_6_gram2_left 0 0 3 4 (60876132174287) false = box11104_6_gram3_left := by decide +kernel

private def box11104_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram2_left 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11104_6_gram3_right : Option (Grid 12) := box11104_6_gram3_rightRows.map Grid.ofRows
private theorem box11104_6_gram3_right_eq : splitChild? row11104Orientation.signs box11104_6_gram2_left 0 0 3 4 (60876132174287) true = box11104_6_gram3_right := by decide +kernel

private theorem box11104_6_gram4_run : box11104_6_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram3_left

private def box11104_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram3_left 0 0 3 6 (43314563253689) false).map Grid.toRows)
private def box11104_6_gram4_left : Option (Grid 12) := box11104_6_gram4_leftRows.map Grid.ofRows
private theorem box11104_6_gram4_left_eq : splitChild? row11104Orientation.signs box11104_6_gram3_left 0 0 3 6 (43314563253689) false = box11104_6_gram4_left := by decide +kernel

private def box11104_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram3_left 0 0 3 6 (43314563253689) true).map Grid.toRows)
private def box11104_6_gram4_right : Option (Grid 12) := box11104_6_gram4_rightRows.map Grid.ofRows
private theorem box11104_6_gram4_right_eq : splitChild? row11104Orientation.signs box11104_6_gram3_left 0 0 3 6 (43314563253689) true = box11104_6_gram4_right := by decide +kernel

private def box11104_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram4_left.bind (run row11104Orientation.signs 30 0x21632130321021632130321021632130321021303210216375312130321051632163653221303210216332602140a3b7b39793647063406360326031))).map Grid.toRows)
private def box11104_6_gram5_run0 : Option (Grid 12) := box11104_6_gram5_run0Rows.map Grid.ofRows
private theorem box11104_6_gram5_run0_eq : (box11104_6_gram4_left.bind (run row11104Orientation.signs 30 0x21632130321021632130321021632130321021303210216375312130321051632163653221303210216332602140a3b7b39793647063406360326031)) = box11104_6_gram5_run0 := by decide +kernel

private theorem box11104_6_gram5_run : box11104_6_gram4_left.bind (run row11104Orientation.signs 30 0x21632130321021632130321021632130321021303210216375312130321051632163653221303210216332602140a3b7b39793647063406360326031) = box11104_6_gram5_run0 :=
  box11104_6_gram5_run0_eq

private def box11104_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram5_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11104_6_gram5_left : Option (Grid 12) := box11104_6_gram5_leftRows.map Grid.ofRows
private theorem box11104_6_gram5_left_eq : splitChild? row11104Orientation.signs box11104_6_gram5_run0 0 0 3 4 (40470120130132) false = box11104_6_gram5_left := by decide +kernel

private def box11104_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram5_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11104_6_gram5_right : Option (Grid 12) := box11104_6_gram5_rightRows.map Grid.ofRows
private theorem box11104_6_gram5_right_eq : splitChild? row11104Orientation.signs box11104_6_gram5_run0 0 0 3 4 (40470120130132) true = box11104_6_gram5_right := by decide +kernel

private def box11104_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram5_left.bind (run row11104Orientation.signs 31 0xa7647463a653a342653274614361a251a32174303210a3b7b39751a4a3949364a254a1545483546342637163516321634063614321436532634140313210))).map Grid.toRows)
private def box11104_6_gram6_run0 : Option (Grid 12) := box11104_6_gram6_run0Rows.map Grid.ofRows
private theorem box11104_6_gram6_run0_eq : (box11104_6_gram5_left.bind (run row11104Orientation.signs 31 0xa7647463a653a342653274614361a251a32174303210a3b7b39751a4a3949364a254a1545483546342637163516321634063614321436532634140313210)) = box11104_6_gram6_run0 := by decide +kernel

private theorem box11104_6_gram6_run : box11104_6_gram5_left.bind (run row11104Orientation.signs 31 0xa7647463a653a342653274614361a251a32174303210a3b7b39751a4a3949364a254a1545483546342637163516321634063614321436532634140313210) = box11104_6_gram6_run0 :=
  box11104_6_gram6_run0_eq

def box11104_6_gram6 : Tree 12 := .close 31 0xa7647463a653a342653274614361a251a32174303210a3b7b39751a4a3949364a254a1545483546342637163516321634063614321436532634140313210
private theorem box11104_6_gram6_checked : box11104_6_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram6_run (by decide +kernel)

private def box11104_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram5_right.bind (run row11104Orientation.signs 20 0xa47674a575a4a674a7645463a6536532756132407430a3b7b397a36493647463a6536532a3414031))).map Grid.toRows)
private def box11104_6_gram7_run0 : Option (Grid 12) := box11104_6_gram7_run0Rows.map Grid.ofRows
private theorem box11104_6_gram7_run0_eq : (box11104_6_gram5_right.bind (run row11104Orientation.signs 20 0xa47674a575a4a674a7645463a6536532756132407430a3b7b397a36493647463a6536532a3414031)) = box11104_6_gram7_run0 := by decide +kernel

private theorem box11104_6_gram7_run : box11104_6_gram5_right.bind (run row11104Orientation.signs 20 0xa47674a575a4a674a7645463a6536532756132407430a3b7b397a36493647463a6536532a3414031) = box11104_6_gram7_run0 :=
  box11104_6_gram7_run0_eq

def box11104_6_gram7 : Tree 12 := .close 20 0xa47674a575a4a674a7645463a6536532756132407430a3b7b397a36493647463a6536532a3414031
private theorem box11104_6_gram7_checked : box11104_6_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram7_run (by decide +kernel)

def box11104_6_gram5 : Tree 12 := .split 30 0x21632130321021632130321021632130321021303210216375312130321051632163653221303210216332602140a3b7b39793647063406360326031 3 4 (40470120130132) box11104_6_gram6 box11104_6_gram7
private theorem box11104_6_gram5_checked : box11104_6_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram5_run box11104_6_gram5_left_eq box11104_6_gram5_right_eq box11104_6_gram6_checked box11104_6_gram7_checked

private theorem box11104_6_gram8_run : box11104_6_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram4_right

private def box11104_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram4_right 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11104_6_gram8_left : Option (Grid 12) := box11104_6_gram8_leftRows.map Grid.ofRows
private theorem box11104_6_gram8_left_eq : splitChild? row11104Orientation.signs box11104_6_gram4_right 0 0 3 4 (40470120130132) false = box11104_6_gram8_left := by decide +kernel

private def box11104_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram4_right 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11104_6_gram8_right : Option (Grid 12) := box11104_6_gram8_rightRows.map Grid.ofRows
private theorem box11104_6_gram8_right_eq : splitChild? row11104Orientation.signs box11104_6_gram4_right 0 0 3 4 (40470120130132) true = box11104_6_gram8_right := by decide +kernel

private def box11104_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram8_left.bind (run row11104Orientation.signs 6 0x3240548365436143a3414031))).map Grid.toRows)
private def box11104_6_gram9_run0 : Option (Grid 12) := box11104_6_gram9_run0Rows.map Grid.ofRows
private theorem box11104_6_gram9_run0_eq : (box11104_6_gram8_left.bind (run row11104Orientation.signs 6 0x3240548365436143a3414031)) = box11104_6_gram9_run0 := by decide +kernel

private theorem box11104_6_gram9_run : box11104_6_gram8_left.bind (run row11104Orientation.signs 6 0x3240548365436143a3414031) = box11104_6_gram9_run0 :=
  box11104_6_gram9_run0_eq

private def box11104_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram9_run0 0 0 3 6 (54939790837545) false).map Grid.toRows)
private def box11104_6_gram9_left : Option (Grid 12) := box11104_6_gram9_leftRows.map Grid.ofRows
private theorem box11104_6_gram9_left_eq : splitChild? row11104Orientation.signs box11104_6_gram9_run0 0 0 3 6 (54939790837545) false = box11104_6_gram9_left := by decide +kernel

private def box11104_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram9_run0 0 0 3 6 (54939790837545) true).map Grid.toRows)
private def box11104_6_gram9_right : Option (Grid 12) := box11104_6_gram9_rightRows.map Grid.ofRows
private theorem box11104_6_gram9_right_eq : splitChild? row11104Orientation.signs box11104_6_gram9_run0 0 0 3 6 (54939790837545) true = box11104_6_gram9_right := by decide +kernel

private def box11104_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram9_left.bind (run row11104Orientation.signs 24 0xa25454a35463a2436532a3613240a376a674a15474635463426351634063653260313240743042637063406361436031))).map Grid.toRows)
private def box11104_6_gram10_run0 : Option (Grid 12) := box11104_6_gram10_run0Rows.map Grid.ofRows
private theorem box11104_6_gram10_run0_eq : (box11104_6_gram9_left.bind (run row11104Orientation.signs 24 0xa25454a35463a2436532a3613240a376a674a15474635463426351634063653260313240743042637063406361436031)) = box11104_6_gram10_run0 := by decide +kernel

private theorem box11104_6_gram10_run : box11104_6_gram9_left.bind (run row11104Orientation.signs 24 0xa25454a35463a2436532a3613240a376a674a15474635463426351634063653260313240743042637063406361436031) = box11104_6_gram10_run0 :=
  box11104_6_gram10_run0_eq

def box11104_6_gram10 : Tree 12 := .close 24 0xa25454a35463a2436532a3613240a376a674a15474635463426351634063653260313240743042637063406361436031
private theorem box11104_6_gram10_checked : box11104_6_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram10_run (by decide +kernel)

private def box11104_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram9_right.bind (run row11104Orientation.signs 13 0x42a55463a24365323240a376a674746374304263706340636031))).map Grid.toRows)
private def box11104_6_gram11_run0 : Option (Grid 12) := box11104_6_gram11_run0Rows.map Grid.ofRows
private theorem box11104_6_gram11_run0_eq : (box11104_6_gram9_right.bind (run row11104Orientation.signs 13 0x42a55463a24365323240a376a674746374304263706340636031)) = box11104_6_gram11_run0 := by decide +kernel

private theorem box11104_6_gram11_run : box11104_6_gram9_right.bind (run row11104Orientation.signs 13 0x42a55463a24365323240a376a674746374304263706340636031) = box11104_6_gram11_run0 :=
  box11104_6_gram11_run0_eq

def box11104_6_gram11 : Tree 12 := .close 13 0x42a55463a24365323240a376a674746374304263706340636031
private theorem box11104_6_gram11_checked : box11104_6_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram11_run (by decide +kernel)

def box11104_6_gram9 : Tree 12 := .split 6 0x3240548365436143a3414031 3 6 (54939790837545) box11104_6_gram10 box11104_6_gram11
private theorem box11104_6_gram9_checked : box11104_6_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram9_run box11104_6_gram9_left_eq box11104_6_gram9_right_eq box11104_6_gram10_checked box11104_6_gram11_checked

private def box11104_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram8_right.bind (run row11104Orientation.signs 20 0x6432324042a5a274a7647463546372634263a653653232407430a3b7b397936470636043a3414031))).map Grid.toRows)
private def box11104_6_gram12_run0 : Option (Grid 12) := box11104_6_gram12_run0Rows.map Grid.ofRows
private theorem box11104_6_gram12_run0_eq : (box11104_6_gram8_right.bind (run row11104Orientation.signs 20 0x6432324042a5a274a7647463546372634263a653653232407430a3b7b397936470636043a3414031)) = box11104_6_gram12_run0 := by decide +kernel

private theorem box11104_6_gram12_run : box11104_6_gram8_right.bind (run row11104Orientation.signs 20 0x6432324042a5a274a7647463546372634263a653653232407430a3b7b397936470636043a3414031) = box11104_6_gram12_run0 :=
  box11104_6_gram12_run0_eq

def box11104_6_gram12 : Tree 12 := .close 20 0x6432324042a5a274a7647463546372634263a653653232407430a3b7b397936470636043a3414031
private theorem box11104_6_gram12_checked : box11104_6_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram12_run (by decide +kernel)

def box11104_6_gram8 : Tree 12 := .split 0 0x0 3 4 (40470120130132) box11104_6_gram9 box11104_6_gram12
private theorem box11104_6_gram8_checked : box11104_6_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_6_gram8_run box11104_6_gram8_left_eq box11104_6_gram8_right_eq box11104_6_gram9_checked box11104_6_gram12_checked

def box11104_6_gram4 : Tree 12 := .split 0 0x0 3 6 (43314563253689) box11104_6_gram5 box11104_6_gram8
private theorem box11104_6_gram4_checked : box11104_6_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram4_run box11104_6_gram4_left_eq box11104_6_gram4_right_eq box11104_6_gram5_checked box11104_6_gram8_checked

private def box11104_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram3_right.bind (run row11104Orientation.signs 7 0x7261213072633240a342a3414031))).map Grid.toRows)
private def box11104_6_gram13_run0 : Option (Grid 12) := box11104_6_gram13_run0Rows.map Grid.ofRows
private theorem box11104_6_gram13_run0_eq : (box11104_6_gram3_right.bind (run row11104Orientation.signs 7 0x7261213072633240a342a3414031)) = box11104_6_gram13_run0 := by decide +kernel

private theorem box11104_6_gram13_run : box11104_6_gram3_right.bind (run row11104Orientation.signs 7 0x7261213072633240a342a3414031) = box11104_6_gram13_run0 :=
  box11104_6_gram13_run0_eq

private def box11104_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram13_run0 0 0 3 6 (43314563253689) false).map Grid.toRows)
private def box11104_6_gram13_left : Option (Grid 12) := box11104_6_gram13_leftRows.map Grid.ofRows
private theorem box11104_6_gram13_left_eq : splitChild? row11104Orientation.signs box11104_6_gram13_run0 0 0 3 6 (43314563253689) false = box11104_6_gram13_left := by decide +kernel

private def box11104_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram13_run0 0 0 3 6 (43314563253689) true).map Grid.toRows)
private def box11104_6_gram13_right : Option (Grid 12) := box11104_6_gram13_rightRows.map Grid.ofRows
private theorem box11104_6_gram13_right_eq : splitChild? row11104Orientation.signs box11104_6_gram13_run0 0 0 3 6 (43314563253689) true = box11104_6_gram13_right := by decide +kernel

private def box11104_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram13_left.bind (run row11104Orientation.signs 32 0xa97090baa7b9b0a990a7a964a764a6539062a342a042a632a240a7b9a3b792a7a964a764a073a653a253a342a042a7b9a3b7a964a764a653a253a342a632a376a653a253a342a632a376a653a253a342a376a653a253a342a6327430b0737063a253a3b7b397a2659364a653653260326031))).map Grid.toRows)
private def box11104_6_gram14_run0 : Option (Grid 12) := box11104_6_gram14_run0Rows.map Grid.ofRows
private theorem box11104_6_gram14_run0_eq : (box11104_6_gram13_left.bind (run row11104Orientation.signs 32 0xa97090baa7b9b0a990a7a964a764a6539062a342a042a632a240a7b9a3b792a7a964a764a073a653a253a342a042a7b9a3b7a964a764a653a253a342a632a376a653a253a342a632a376a653a253a342a376a653a253a342a6327430b0737063a253a3b7b397a2659364a653653260326031)) = box11104_6_gram14_run0 := by decide +kernel

private def box11104_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram14_run0.bind (run row11104Orientation.signs 25 0xa97090baa7b9b0a990a7a964a764a6539062a342a042a632a240a7b9a3b792a7a964a764a073a653a253a342a042a7b9a3b7))).map Grid.toRows)
private def box11104_6_gram14_run32 : Option (Grid 12) := box11104_6_gram14_run32Rows.map Grid.ofRows
private theorem box11104_6_gram14_run32_eq : (box11104_6_gram14_run0.bind (run row11104Orientation.signs 25 0xa97090baa7b9b0a990a7a964a764a6539062a342a042a632a240a7b9a3b792a7a964a764a073a653a253a342a042a7b9a3b7)) = box11104_6_gram14_run32 := by decide +kernel

private theorem box11104_6_gram14_run : box11104_6_gram13_left.bind (run row11104Orientation.signs 57 0xa97090baa7b9b0a990a7a964a764a6539062a342a042a632a240a7b9a3b792a7a964a764a073a653a253a342a042a7b9a3b7a964a764a653a253a342a632a376a653a253a342a632a376a653a253a342a376a653a253a342a6327430b0737063a253a3b7b397a2659364a653653260326031) = box11104_6_gram14_run32 :=
  run_from_eq row11104Orientation.signs 32 25 0xa97090baa7b9b0a990a7a964a764a6539062a342a042a632a240a7b9a3b792a7a964a764a073a653a253a342a042a7b9a3b7a964a764a653a253a342a632a376a653a253a342a632a376a653a253a342a376a653a253a342a6327430b0737063a253a3b7b397a2659364a653653260326031 box11104_6_gram14_run0_eq (box11104_6_gram14_run32_eq)

def box11104_6_gram14 : Tree 12 := .close 57 0xa97090baa7b9b0a990a7a964a764a6539062a342a042a632a240a7b9a3b792a7a964a764a073a653a253a342a042a7b9a3b7a964a764a653a253a342a632a376a653a253a342a632a376a653a253a342a376a653a253a342a6327430b0737063a253a3b7b397a2659364a653653260326031
private theorem box11104_6_gram14_checked : box11104_6_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram14_run (by decide +kernel)

private def box11104_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram13_right.bind (run row11104Orientation.signs 19 0xa673a763a653a643a372a342a732a253a342a253a342a376a653a253a376a2657263a6536532))).map Grid.toRows)
private def box11104_6_gram15_run0 : Option (Grid 12) := box11104_6_gram15_run0Rows.map Grid.ofRows
private theorem box11104_6_gram15_run0_eq : (box11104_6_gram13_right.bind (run row11104Orientation.signs 19 0xa673a763a653a643a372a342a732a253a342a253a342a376a653a253a376a2657263a6536532)) = box11104_6_gram15_run0 := by decide +kernel

private theorem box11104_6_gram15_run : box11104_6_gram13_right.bind (run row11104Orientation.signs 19 0xa673a763a653a643a372a342a732a253a342a253a342a376a653a253a376a2657263a6536532) = box11104_6_gram15_run0 :=
  box11104_6_gram15_run0_eq

def box11104_6_gram15 : Tree 12 := .close 19 0xa673a763a653a643a372a342a732a253a342a253a342a376a653a253a376a2657263a6536532
private theorem box11104_6_gram15_checked : box11104_6_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram15_run (by decide +kernel)

def box11104_6_gram13 : Tree 12 := .split 7 0x7261213072633240a342a3414031 3 6 (43314563253689) box11104_6_gram14 box11104_6_gram15
private theorem box11104_6_gram13_checked : box11104_6_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_6_gram13_run box11104_6_gram13_left_eq box11104_6_gram13_right_eq box11104_6_gram14_checked box11104_6_gram15_checked

def box11104_6_gram3 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11104_6_gram4 box11104_6_gram13
private theorem box11104_6_gram3_checked : box11104_6_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram3_run box11104_6_gram3_left_eq box11104_6_gram3_right_eq box11104_6_gram4_checked box11104_6_gram13_checked

private theorem box11104_6_gram16_run : box11104_6_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram2_right

private def box11104_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram2_right 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11104_6_gram16_left : Option (Grid 12) := box11104_6_gram16_leftRows.map Grid.ofRows
private theorem box11104_6_gram16_left_eq : splitChild? row11104Orientation.signs box11104_6_gram2_right 0 0 3 4 (60876132174287) false = box11104_6_gram16_left := by decide +kernel

private def box11104_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram2_right 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11104_6_gram16_right : Option (Grid 12) := box11104_6_gram16_rightRows.map Grid.ofRows
private theorem box11104_6_gram16_right_eq : splitChild? row11104Orientation.signs box11104_6_gram2_right 0 0 3 4 (60876132174287) true = box11104_6_gram16_right := by decide +kernel

private def box11104_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram16_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_6_gram17_run0 : Option (Grid 12) := box11104_6_gram17_run0Rows.map Grid.ofRows
private theorem box11104_6_gram17_run0_eq : (box11104_6_gram16_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_6_gram17_run0 := by decide +kernel

private theorem box11104_6_gram17_run : box11104_6_gram16_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_6_gram17_run0 :=
  box11104_6_gram17_run0_eq

private def box11104_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram17_run0 0 0 3 6 (89815473589112) false).map Grid.toRows)
private def box11104_6_gram17_left : Option (Grid 12) := box11104_6_gram17_leftRows.map Grid.ofRows
private theorem box11104_6_gram17_left_eq : splitChild? row11104Orientation.signs box11104_6_gram17_run0 0 0 3 6 (89815473589112) false = box11104_6_gram17_left := by decide +kernel

private def box11104_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram17_run0 0 0 3 6 (89815473589112) true).map Grid.toRows)
private def box11104_6_gram17_right : Option (Grid 12) := box11104_6_gram17_rightRows.map Grid.ofRows
private theorem box11104_6_gram17_right_eq : splitChild? row11104Orientation.signs box11104_6_gram17_run0 0 0 3 6 (89815473589112) true = box11104_6_gram17_right := by decide +kernel

private def box11104_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram17_left.bind (run row11104Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11104_6_gram18_run0 : Option (Grid 12) := box11104_6_gram18_run0Rows.map Grid.ofRows
private theorem box11104_6_gram18_run0_eq : (box11104_6_gram17_left.bind (run row11104Orientation.signs 1 0x9364)) = box11104_6_gram18_run0 := by decide +kernel

private theorem box11104_6_gram18_run : box11104_6_gram17_left.bind (run row11104Orientation.signs 1 0x9364) = box11104_6_gram18_run0 :=
  box11104_6_gram18_run0_eq

private def box11104_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram18_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11104_6_gram18_left : Option (Grid 12) := box11104_6_gram18_leftRows.map Grid.ofRows
private theorem box11104_6_gram18_left_eq : splitChild? row11104Orientation.signs box11104_6_gram18_run0 0 0 3 4 (40470120130132) false = box11104_6_gram18_left := by decide +kernel

private def box11104_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram18_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11104_6_gram18_right : Option (Grid 12) := box11104_6_gram18_rightRows.map Grid.ofRows
private theorem box11104_6_gram18_right_eq : splitChild? row11104Orientation.signs box11104_6_gram18_run0 0 0 3 4 (40470120130132) true = box11104_6_gram18_right := by decide +kernel

private def box11104_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram18_left.bind (run row11104Orientation.signs 5 0x726332406543a3414031))).map Grid.toRows)
private def box11104_6_gram19_run0 : Option (Grid 12) := box11104_6_gram19_run0Rows.map Grid.ofRows
private theorem box11104_6_gram19_run0_eq : (box11104_6_gram18_left.bind (run row11104Orientation.signs 5 0x726332406543a3414031)) = box11104_6_gram19_run0 := by decide +kernel

private theorem box11104_6_gram19_run : box11104_6_gram18_left.bind (run row11104Orientation.signs 5 0x726332406543a3414031) = box11104_6_gram19_run0 :=
  box11104_6_gram19_run0_eq

private def box11104_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram19_run0 0 0 3 6 (78190246005256) false).map Grid.toRows)
private def box11104_6_gram19_left : Option (Grid 12) := box11104_6_gram19_leftRows.map Grid.ofRows
private theorem box11104_6_gram19_left_eq : splitChild? row11104Orientation.signs box11104_6_gram19_run0 0 0 3 6 (78190246005256) false = box11104_6_gram19_left := by decide +kernel

private def box11104_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram19_run0 0 0 3 6 (78190246005256) true).map Grid.toRows)
private def box11104_6_gram19_right : Option (Grid 12) := box11104_6_gram19_rightRows.map Grid.ofRows
private theorem box11104_6_gram19_right_eq : splitChild? row11104Orientation.signs box11104_6_gram19_run0 0 0 3 6 (78190246005256) true = box11104_6_gram19_right := by decide +kernel

private def box11104_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram19_left.bind (run row11104Orientation.signs 32 0x42a55463a2436532a361326042a5a37575a4a16454a375635463a643a2436532756160313260a3766194a674a7647463426351639143653260313260743093647163706361436043756265326031))).map Grid.toRows)
private def box11104_6_gram20_run0 : Option (Grid 12) := box11104_6_gram20_run0Rows.map Grid.ofRows
private theorem box11104_6_gram20_run0_eq : (box11104_6_gram19_left.bind (run row11104Orientation.signs 32 0x42a55463a2436532a361326042a5a37575a4a16454a375635463a643a2436532756160313260a3766194a674a7647463426351639143653260313260743093647163706361436043756265326031)) = box11104_6_gram20_run0 := by decide +kernel

private def box11104_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram20_run0.bind (run row11104Orientation.signs 7 0x42a55463a2436532a361326042a5))).map Grid.toRows)
private def box11104_6_gram20_run32 : Option (Grid 12) := box11104_6_gram20_run32Rows.map Grid.ofRows
private theorem box11104_6_gram20_run32_eq : (box11104_6_gram20_run0.bind (run row11104Orientation.signs 7 0x42a55463a2436532a361326042a5)) = box11104_6_gram20_run32 := by decide +kernel

private theorem box11104_6_gram20_run : box11104_6_gram19_left.bind (run row11104Orientation.signs 39 0x42a55463a2436532a361326042a5a37575a4a16454a375635463a643a2436532756160313260a3766194a674a7647463426351639143653260313260743093647163706361436043756265326031) = box11104_6_gram20_run32 :=
  run_from_eq row11104Orientation.signs 32 7 0x42a55463a2436532a361326042a5a37575a4a16454a375635463a643a2436532756160313260a3766194a674a7647463426351639143653260313260743093647163706361436043756265326031 box11104_6_gram20_run0_eq (box11104_6_gram20_run32_eq)

def box11104_6_gram20 : Tree 12 := .close 39 0x42a55463a2436532a361326042a5a37575a4a16454a375635463a643a2436532756160313260a3766194a674a7647463426351639143653260313260743093647163706361436043756265326031
private theorem box11104_6_gram20_checked : box11104_6_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram20_run (by decide +kernel)

private def box11104_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram19_right.bind (run row11104Orientation.signs 22 0xa376a6437561716351636031a197a3766194a674a76474639143756265327430936471637063654360436031))).map Grid.toRows)
private def box11104_6_gram21_run0 : Option (Grid 12) := box11104_6_gram21_run0Rows.map Grid.ofRows
private theorem box11104_6_gram21_run0_eq : (box11104_6_gram19_right.bind (run row11104Orientation.signs 22 0xa376a6437561716351636031a197a3766194a674a76474639143756265327430936471637063654360436031)) = box11104_6_gram21_run0 := by decide +kernel

private theorem box11104_6_gram21_run : box11104_6_gram19_right.bind (run row11104Orientation.signs 22 0xa376a6437561716351636031a197a3766194a674a76474639143756265327430936471637063654360436031) = box11104_6_gram21_run0 :=
  box11104_6_gram21_run0_eq

private def box11104_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram21_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11104_6_gram21_left : Option (Grid 12) := box11104_6_gram21_leftRows.map Grid.ofRows
private theorem box11104_6_gram21_left_eq : splitChild? row11104Orientation.signs box11104_6_gram21_run0 0 0 3 4 (30267114108055) false = box11104_6_gram21_left := by decide +kernel

private def box11104_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram21_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11104_6_gram21_right : Option (Grid 12) := box11104_6_gram21_rightRows.map Grid.ofRows
private theorem box11104_6_gram21_right_eq : splitChild? row11104Orientation.signs box11104_6_gram21_run0 0 0 3 4 (30267114108055) true = box11104_6_gram21_right := by decide +kernel

private def box11104_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram21_left.bind (run row11104Orientation.signs 12 0x75a454a3756354636532a3613260a7647463a64360434031))).map Grid.toRows)
private def box11104_6_gram22_run0 : Option (Grid 12) := box11104_6_gram22_run0Rows.map Grid.ofRows
private theorem box11104_6_gram22_run0_eq : (box11104_6_gram21_left.bind (run row11104Orientation.signs 12 0x75a454a3756354636532a3613260a7647463a64360434031)) = box11104_6_gram22_run0 := by decide +kernel

private theorem box11104_6_gram22_run : box11104_6_gram21_left.bind (run row11104Orientation.signs 12 0x75a454a3756354636532a3613260a7647463a64360434031) = box11104_6_gram22_run0 :=
  box11104_6_gram22_run0_eq

def box11104_6_gram22 : Tree 12 := .close 12 0x75a454a3756354636532a3613260a7647463a64360434031
private theorem box11104_6_gram22_checked : box11104_6_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram22_run (by decide +kernel)

private def box11104_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram21_right.bind (run row11104Orientation.signs 16 0x31203276217672a575a4a25454a3a763756374637163a24361436532a3413240))).map Grid.toRows)
private def box11104_6_gram23_run0 : Option (Grid 12) := box11104_6_gram23_run0Rows.map Grid.ofRows
private theorem box11104_6_gram23_run0_eq : (box11104_6_gram21_right.bind (run row11104Orientation.signs 16 0x31203276217672a575a4a25454a3a763756374637163a24361436532a3413240)) = box11104_6_gram23_run0 := by decide +kernel

private theorem box11104_6_gram23_run : box11104_6_gram21_right.bind (run row11104Orientation.signs 16 0x31203276217672a575a4a25454a3a763756374637163a24361436532a3413240) = box11104_6_gram23_run0 :=
  box11104_6_gram23_run0_eq

def box11104_6_gram23 : Tree 12 := .close 16 0x31203276217672a575a4a25454a3a763756374637163a24361436532a3413240
private theorem box11104_6_gram23_checked : box11104_6_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram23_run (by decide +kernel)

def box11104_6_gram21 : Tree 12 := .split 22 0xa376a6437561716351636031a197a3766194a674a76474639143756265327430936471637063654360436031 3 4 (30267114108055) box11104_6_gram22 box11104_6_gram23
private theorem box11104_6_gram21_checked : box11104_6_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box11104_6_gram21_run box11104_6_gram21_left_eq box11104_6_gram21_right_eq box11104_6_gram22_checked box11104_6_gram23_checked

def box11104_6_gram19 : Tree 12 := .split 5 0x726332406543a3414031 3 6 (78190246005256) box11104_6_gram20 box11104_6_gram21
private theorem box11104_6_gram19_checked : box11104_6_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram19_run box11104_6_gram19_left_eq box11104_6_gram19_right_eq box11104_6_gram20_checked box11104_6_gram21_checked

private def box11104_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram18_right.bind (run row11104Orientation.signs 22 0x75a4a76475637463a653756265325432a34032407430a09754637263706390436043a341a041904140313240))).map Grid.toRows)
private def box11104_6_gram24_run0 : Option (Grid 12) := box11104_6_gram24_run0Rows.map Grid.ofRows
private theorem box11104_6_gram24_run0_eq : (box11104_6_gram18_right.bind (run row11104Orientation.signs 22 0x75a4a76475637463a653756265325432a34032407430a09754637263706390436043a341a041904140313240)) = box11104_6_gram24_run0 := by decide +kernel

private theorem box11104_6_gram24_run : box11104_6_gram18_right.bind (run row11104Orientation.signs 22 0x75a4a76475637463a653756265325432a34032407430a09754637263706390436043a341a041904140313240) = box11104_6_gram24_run0 :=
  box11104_6_gram24_run0_eq

def box11104_6_gram24 : Tree 12 := .close 22 0x75a4a76475637463a653756265325432a34032407430a09754637263706390436043a341a041904140313240
private theorem box11104_6_gram24_checked : box11104_6_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram24_run (by decide +kernel)

def box11104_6_gram18 : Tree 12 := .split 1 0x9364 3 4 (40470120130132) box11104_6_gram19 box11104_6_gram24
private theorem box11104_6_gram18_checked : box11104_6_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram18_run box11104_6_gram18_left_eq box11104_6_gram18_right_eq box11104_6_gram19_checked box11104_6_gram24_checked

private theorem box11104_6_gram25_run : box11104_6_gram17_right.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram17_right :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram17_right

private def box11104_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram17_right 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11104_6_gram25_left : Option (Grid 12) := box11104_6_gram25_leftRows.map Grid.ofRows
private theorem box11104_6_gram25_left_eq : splitChild? row11104Orientation.signs box11104_6_gram17_right 0 0 3 4 (40470120130132) false = box11104_6_gram25_left := by decide +kernel

private def box11104_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram17_right 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11104_6_gram25_right : Option (Grid 12) := box11104_6_gram25_rightRows.map Grid.ofRows
private theorem box11104_6_gram25_right_eq : splitChild? row11104Orientation.signs box11104_6_gram17_right 0 0 3 4 (40470120130132) true = box11104_6_gram25_right := by decide +kernel

private def box11104_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram25_left.bind (run row11104Orientation.signs 9 0x7432726332402140b39893646543a3414031))).map Grid.toRows)
private def box11104_6_gram26_run0 : Option (Grid 12) := box11104_6_gram26_run0Rows.map Grid.ofRows
private theorem box11104_6_gram26_run0_eq : (box11104_6_gram25_left.bind (run row11104Orientation.signs 9 0x7432726332402140b39893646543a3414031)) = box11104_6_gram26_run0 := by decide +kernel

private theorem box11104_6_gram26_run : box11104_6_gram25_left.bind (run row11104Orientation.signs 9 0x7432726332402140b39893646543a3414031) = box11104_6_gram26_run0 :=
  box11104_6_gram26_run0_eq

private def box11104_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram26_run0 0 0 3 6 (101440701172968) false).map Grid.toRows)
private def box11104_6_gram26_left : Option (Grid 12) := box11104_6_gram26_leftRows.map Grid.ofRows
private theorem box11104_6_gram26_left_eq : splitChild? row11104Orientation.signs box11104_6_gram26_run0 0 0 3 6 (101440701172968) false = box11104_6_gram26_left := by decide +kernel

private def box11104_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram26_run0 0 0 3 6 (101440701172968) true).map Grid.toRows)
private def box11104_6_gram26_right : Option (Grid 12) := box11104_6_gram26_rightRows.map Grid.ofRows
private theorem box11104_6_gram26_right_eq : splitChild? row11104Orientation.signs box11104_6_gram26_run0 0 0 3 6 (101440701172968) true = box11104_6_gram26_right := by decide +kernel

private def box11104_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram26_left.bind (run row11104Orientation.signs 21 0xb573b5a875a454a3a843a376a643a3767563a6437521a376a674a7647463546372637163516375626532))).map Grid.toRows)
private def box11104_6_gram27_run0 : Option (Grid 12) := box11104_6_gram27_run0Rows.map Grid.ofRows
private theorem box11104_6_gram27_run0_eq : (box11104_6_gram26_left.bind (run row11104Orientation.signs 21 0xb573b5a875a454a3a843a376a643a3767563a6437521a376a674a7647463546372637163516375626532)) = box11104_6_gram27_run0 := by decide +kernel

private theorem box11104_6_gram27_run : box11104_6_gram26_left.bind (run row11104Orientation.signs 21 0xb573b5a875a454a3a843a376a643a3767563a6437521a376a674a7647463546372637163516375626532) = box11104_6_gram27_run0 :=
  box11104_6_gram27_run0_eq

private def box11104_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram27_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11104_6_gram27_left : Option (Grid 12) := box11104_6_gram27_leftRows.map Grid.ofRows
private theorem box11104_6_gram27_left_eq : splitChild? row11104Orientation.signs box11104_6_gram27_run0 0 0 3 4 (30267114108055) false = box11104_6_gram27_left := by decide +kernel

private def box11104_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram27_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11104_6_gram27_right : Option (Grid 12) := box11104_6_gram27_rightRows.map Grid.ofRows
private theorem box11104_6_gram27_right_eq : splitChild? row11104Orientation.signs box11104_6_gram27_run0 0 0 3 4 (30267114108055) true = box11104_6_gram27_right := by decide +kernel

private def box11104_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram27_left.bind (run row11104Orientation.signs 32 0x4275746575a4756372635342653254bab4763276b6a572a5a25454a3b483b57365737563a643a2436532a361324075bab398a376a7649364a1647463a6436143a3414031))).map Grid.toRows)
private def box11104_6_gram28_run0 : Option (Grid 12) := box11104_6_gram28_run0Rows.map Grid.ofRows
private theorem box11104_6_gram28_run0_eq : (box11104_6_gram27_left.bind (run row11104Orientation.signs 32 0x4275746575a4756372635342653254bab4763276b6a572a5a25454a3b483b57365737563a643a2436532a361324075bab398a376a7649364a1647463a6436143a3414031)) = box11104_6_gram28_run0 := by decide +kernel

private def box11104_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram28_run0.bind (run row11104Orientation.signs 2 0x42757465))).map Grid.toRows)
private def box11104_6_gram28_run32 : Option (Grid 12) := box11104_6_gram28_run32Rows.map Grid.ofRows
private theorem box11104_6_gram28_run32_eq : (box11104_6_gram28_run0.bind (run row11104Orientation.signs 2 0x42757465)) = box11104_6_gram28_run32 := by decide +kernel

private theorem box11104_6_gram28_run : box11104_6_gram27_left.bind (run row11104Orientation.signs 34 0x4275746575a4756372635342653254bab4763276b6a572a5a25454a3b483b57365737563a643a2436532a361324075bab398a376a7649364a1647463a6436143a3414031) = box11104_6_gram28_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x4275746575a4756372635342653254bab4763276b6a572a5a25454a3b483b57365737563a643a2436532a361324075bab398a376a7649364a1647463a6436143a3414031 box11104_6_gram28_run0_eq (box11104_6_gram28_run32_eq)

def box11104_6_gram28 : Tree 12 := .close 34 0x4275746575a4756372635342653254bab4763276b6a572a5a25454a3b483b57365737563a643a2436532a361324075bab398a376a7649364a1647463a6436143a3414031
private theorem box11104_6_gram28_checked : box11104_6_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram28_run (by decide +kernel)

private def box11104_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram27_right.bind (run row11104Orientation.signs 12 0x32103276217672a575a4a25454a3a7637463a2436143a341))).map Grid.toRows)
private def box11104_6_gram29_run0 : Option (Grid 12) := box11104_6_gram29_run0Rows.map Grid.ofRows
private theorem box11104_6_gram29_run0_eq : (box11104_6_gram27_right.bind (run row11104Orientation.signs 12 0x32103276217672a575a4a25454a3a7637463a2436143a341)) = box11104_6_gram29_run0 := by decide +kernel

private theorem box11104_6_gram29_run : box11104_6_gram27_right.bind (run row11104Orientation.signs 12 0x32103276217672a575a4a25454a3a7637463a2436143a341) = box11104_6_gram29_run0 :=
  box11104_6_gram29_run0_eq

def box11104_6_gram29 : Tree 12 := .close 12 0x32103276217672a575a4a25454a3a7637463a2436143a341
private theorem box11104_6_gram29_checked : box11104_6_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram29_run (by decide +kernel)

def box11104_6_gram27 : Tree 12 := .split 21 0xb573b5a875a454a3a843a376a643a3767563a6437521a376a674a7647463546372637163516375626532 3 4 (30267114108055) box11104_6_gram28 box11104_6_gram29
private theorem box11104_6_gram27_checked : box11104_6_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram27_run box11104_6_gram27_left_eq box11104_6_gram27_right_eq box11104_6_gram28_checked box11104_6_gram29_checked

private def box11104_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram26_right.bind (run row11104Orientation.signs 25 0xb57375b8b573b5a8a37675a454a38753a843a643a3767563a64375626532b398a397a376a674936487637463546372636543))).map Grid.toRows)
private def box11104_6_gram30_run0 : Option (Grid 12) := box11104_6_gram30_run0Rows.map Grid.ofRows
private theorem box11104_6_gram30_run0_eq : (box11104_6_gram26_right.bind (run row11104Orientation.signs 25 0xb57375b8b573b5a8a37675a454a38753a843a643a3767563a64375626532b398a397a376a674936487637463546372636543)) = box11104_6_gram30_run0 := by decide +kernel

private theorem box11104_6_gram30_run : box11104_6_gram26_right.bind (run row11104Orientation.signs 25 0xb57375b8b573b5a8a37675a454a38753a843a643a3767563a64375626532b398a397a376a674936487637463546372636543) = box11104_6_gram30_run0 :=
  box11104_6_gram30_run0_eq

private def box11104_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram30_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11104_6_gram30_left : Option (Grid 12) := box11104_6_gram30_leftRows.map Grid.ofRows
private theorem box11104_6_gram30_left_eq : splitChild? row11104Orientation.signs box11104_6_gram30_run0 0 0 3 4 (30267114108055) false = box11104_6_gram30_left := by decide +kernel

private def box11104_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram30_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11104_6_gram30_right : Option (Grid 12) := box11104_6_gram30_rightRows.map Grid.ofRows
private theorem box11104_6_gram30_right_eq : splitChild? row11104Orientation.signs box11104_6_gram30_run0 0 0 3 4 (30267114108055) true = box11104_6_gram30_right := by decide +kernel

private def box11104_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram30_left.bind (run row11104Orientation.signs 32 0xb172b162b142b2617261b6212130b2763276b2a572a575a4a254b493b193b183b673b573a243324054bab398b4a7b397a37675a4a764936474637163a64381436143a3414031))).map Grid.toRows)
private def box11104_6_gram31_run0 : Option (Grid 12) := box11104_6_gram31_run0Rows.map Grid.ofRows
private theorem box11104_6_gram31_run0_eq : (box11104_6_gram30_left.bind (run row11104Orientation.signs 32 0xb172b162b142b2617261b6212130b2763276b2a572a575a4a254b493b193b183b673b573a243324054bab398b4a7b397a37675a4a764936474637163a64381436143a3414031)) = box11104_6_gram31_run0 := by decide +kernel

private def box11104_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram31_run0.bind (run row11104Orientation.signs 3 0xb172b162b142))).map Grid.toRows)
private def box11104_6_gram31_run32 : Option (Grid 12) := box11104_6_gram31_run32Rows.map Grid.ofRows
private theorem box11104_6_gram31_run32_eq : (box11104_6_gram31_run0.bind (run row11104Orientation.signs 3 0xb172b162b142)) = box11104_6_gram31_run32 := by decide +kernel

private theorem box11104_6_gram31_run : box11104_6_gram30_left.bind (run row11104Orientation.signs 35 0xb172b162b142b2617261b6212130b2763276b2a572a575a4a254b493b193b183b673b573a243324054bab398b4a7b397a37675a4a764936474637163a64381436143a3414031) = box11104_6_gram31_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0xb172b162b142b2617261b6212130b2763276b2a572a575a4a254b493b193b183b673b573a243324054bab398b4a7b397a37675a4a764936474637163a64381436143a3414031 box11104_6_gram31_run0_eq (box11104_6_gram31_run32_eq)

def box11104_6_gram31 : Tree 12 := .close 35 0xb172b162b142b2617261b6212130b2763276b2a572a575a4a254b493b193b183b673b573a243324054bab398b4a7b397a37675a4a764936474637163a64381436143a3414031
private theorem box11104_6_gram31_checked : box11104_6_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram31_run (by decide +kernel)

private def box11104_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram30_right.bind (run row11104Orientation.signs 12 0x327672a575a4a25454a3a76375637463a2436532a3413240))).map Grid.toRows)
private def box11104_6_gram32_run0 : Option (Grid 12) := box11104_6_gram32_run0Rows.map Grid.ofRows
private theorem box11104_6_gram32_run0_eq : (box11104_6_gram30_right.bind (run row11104Orientation.signs 12 0x327672a575a4a25454a3a76375637463a2436532a3413240)) = box11104_6_gram32_run0 := by decide +kernel

private theorem box11104_6_gram32_run : box11104_6_gram30_right.bind (run row11104Orientation.signs 12 0x327672a575a4a25454a3a76375637463a2436532a3413240) = box11104_6_gram32_run0 :=
  box11104_6_gram32_run0_eq

def box11104_6_gram32 : Tree 12 := .close 12 0x327672a575a4a25454a3a76375637463a2436532a3413240
private theorem box11104_6_gram32_checked : box11104_6_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram32_run (by decide +kernel)

def box11104_6_gram30 : Tree 12 := .split 25 0xb57375b8b573b5a8a37675a454a38753a843a643a3767563a64375626532b398a397a376a674936487637463546372636543 3 4 (30267114108055) box11104_6_gram31 box11104_6_gram32
private theorem box11104_6_gram30_checked : box11104_6_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box11104_6_gram30_run box11104_6_gram30_left_eq box11104_6_gram30_right_eq box11104_6_gram31_checked box11104_6_gram32_checked

def box11104_6_gram26 : Tree 12 := .split 9 0x7432726332402140b39893646543a3414031 3 6 (101440701172968) box11104_6_gram27 box11104_6_gram30
private theorem box11104_6_gram26_checked : box11104_6_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram26_run box11104_6_gram26_left_eq box11104_6_gram26_right_eq box11104_6_gram27_checked box11104_6_gram30_checked

private def box11104_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram25_right.bind (run row11104Orientation.signs 16 0x327575a475637463726375626532743254323240743054637263654340313240))).map Grid.toRows)
private def box11104_6_gram33_run0 : Option (Grid 12) := box11104_6_gram33_run0Rows.map Grid.ofRows
private theorem box11104_6_gram33_run0_eq : (box11104_6_gram25_right.bind (run row11104Orientation.signs 16 0x327575a475637463726375626532743254323240743054637263654340313240)) = box11104_6_gram33_run0 := by decide +kernel

private theorem box11104_6_gram33_run : box11104_6_gram25_right.bind (run row11104Orientation.signs 16 0x327575a475637463726375626532743254323240743054637263654340313240) = box11104_6_gram33_run0 :=
  box11104_6_gram33_run0_eq

def box11104_6_gram33 : Tree 12 := .close 16 0x327575a475637463726375626532743254323240743054637263654340313240
private theorem box11104_6_gram33_checked : box11104_6_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram33_run (by decide +kernel)

def box11104_6_gram25 : Tree 12 := .split 0 0x0 3 4 (40470120130132) box11104_6_gram26 box11104_6_gram33
private theorem box11104_6_gram25_checked : box11104_6_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box11104_6_gram25_run box11104_6_gram25_left_eq box11104_6_gram25_right_eq box11104_6_gram26_checked box11104_6_gram33_checked

def box11104_6_gram17 : Tree 12 := .split 1 0x4031 3 6 (89815473589112) box11104_6_gram18 box11104_6_gram25
private theorem box11104_6_gram17_checked : box11104_6_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram17_run box11104_6_gram17_left_eq box11104_6_gram17_right_eq box11104_6_gram18_checked box11104_6_gram25_checked

private def box11104_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram16_right.bind (run row11104Orientation.signs 26 0xa253a24343a2a372a342a732a253a342a253a340a0979062a042a2979264a25472634263924354326032324093645463a3414031))).map Grid.toRows)
private def box11104_6_gram34_run0 : Option (Grid 12) := box11104_6_gram34_run0Rows.map Grid.ofRows
private theorem box11104_6_gram34_run0_eq : (box11104_6_gram16_right.bind (run row11104Orientation.signs 26 0xa253a24343a2a372a342a732a253a342a253a340a0979062a042a2979264a25472634263924354326032324093645463a3414031)) = box11104_6_gram34_run0 := by decide +kernel

private theorem box11104_6_gram34_run : box11104_6_gram16_right.bind (run row11104Orientation.signs 26 0xa253a24343a2a372a342a732a253a342a253a340a0979062a042a2979264a25472634263924354326032324093645463a3414031) = box11104_6_gram34_run0 :=
  box11104_6_gram34_run0_eq

def box11104_6_gram34 : Tree 12 := .close 26 0xa253a24343a2a372a342a732a253a342a253a340a0979062a042a2979264a25472634263924354326032324093645463a3414031
private theorem box11104_6_gram34_checked : box11104_6_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram34_run (by decide +kernel)

def box11104_6_gram16 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11104_6_gram17 box11104_6_gram34
private theorem box11104_6_gram16_checked : box11104_6_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_6_gram16_run box11104_6_gram16_left_eq box11104_6_gram16_right_eq box11104_6_gram17_checked box11104_6_gram34_checked

def box11104_6_gram2 : Tree 12 := .split 1 0x3210 3 6 (66565018421401) box11104_6_gram3 box11104_6_gram16
private theorem box11104_6_gram2_checked : box11104_6_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram2_run box11104_6_gram2_left_eq box11104_6_gram2_right_eq box11104_6_gram3_checked box11104_6_gram16_checked

private def box11104_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_6_gram35_run0 : Option (Grid 12) := box11104_6_gram35_run0Rows.map Grid.ofRows
private theorem box11104_6_gram35_run0_eq : (box11104_6_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_6_gram35_run0 := by decide +kernel

private theorem box11104_6_gram35_run : box11104_6_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_6_gram35_run0 :=
  box11104_6_gram35_run0_eq

def box11104_6_gram35 : Tree 12 := .close 1 0x3041
private theorem box11104_6_gram35_checked : box11104_6_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram35_run (by decide +kernel)

def box11104_6_gram1 : Tree 12 := .split 0 0x0 3 4 (101688156262597) box11104_6_gram2 box11104_6_gram35
private theorem box11104_6_gram1_checked : box11104_6_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram1_run box11104_6_gram1_left_eq box11104_6_gram1_right_eq box11104_6_gram2_checked box11104_6_gram35_checked

private theorem box11104_6_gram36_run : box11104_6_gram0_right.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram0_right :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram0_right

private def box11104_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram0_right 0 0 3 4 (67160740893119) false).map Grid.toRows)
private def box11104_6_gram36_left : Option (Grid 12) := box11104_6_gram36_leftRows.map Grid.ofRows
private theorem box11104_6_gram36_left_eq : splitChild? row11104Orientation.signs box11104_6_gram0_right 0 0 3 4 (67160740893119) false = box11104_6_gram36_left := by decide +kernel

private def box11104_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram0_right 0 0 3 4 (67160740893119) true).map Grid.toRows)
private def box11104_6_gram36_right : Option (Grid 12) := box11104_6_gram36_rightRows.map Grid.ofRows
private theorem box11104_6_gram36_right_eq : splitChild? row11104Orientation.signs box11104_6_gram0_right 0 0 3 4 (67160740893119) true = box11104_6_gram36_right := by decide +kernel

private def box11104_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram36_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11104_6_gram37_run0 : Option (Grid 12) := box11104_6_gram37_run0Rows.map Grid.ofRows
private theorem box11104_6_gram37_run0_eq : (box11104_6_gram36_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_6_gram37_run0 := by decide +kernel

private theorem box11104_6_gram37_run : box11104_6_gram36_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_6_gram37_run0 :=
  box11104_6_gram37_run0_eq

private def box11104_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram37_run0 0 0 3 6 (141604400083657) false).map Grid.toRows)
private def box11104_6_gram37_left : Option (Grid 12) := box11104_6_gram37_leftRows.map Grid.ofRows
private theorem box11104_6_gram37_left_eq : splitChild? row11104Orientation.signs box11104_6_gram37_run0 0 0 3 6 (141604400083657) false = box11104_6_gram37_left := by decide +kernel

private def box11104_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram37_run0 0 0 3 6 (141604400083657) true).map Grid.toRows)
private def box11104_6_gram37_right : Option (Grid 12) := box11104_6_gram37_rightRows.map Grid.ofRows
private theorem box11104_6_gram37_right_eq : splitChild? row11104Orientation.signs box11104_6_gram37_run0 0 0 3 6 (141604400083657) true = box11104_6_gram37_right := by decide +kernel

private theorem box11104_6_gram38_run : box11104_6_gram37_left.bind (run row11104Orientation.signs 0 0x0) = box11104_6_gram37_left :=
  run_from_zero row11104Orientation.signs 0 box11104_6_gram37_left

private def box11104_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram37_left 0 0 3 4 (43612424489548) false).map Grid.toRows)
private def box11104_6_gram38_left : Option (Grid 12) := box11104_6_gram38_leftRows.map Grid.ofRows
private theorem box11104_6_gram38_left_eq : splitChild? row11104Orientation.signs box11104_6_gram37_left 0 0 3 4 (43612424489548) false = box11104_6_gram38_left := by decide +kernel

private def box11104_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram37_left 0 0 3 4 (43612424489548) true).map Grid.toRows)
private def box11104_6_gram38_right : Option (Grid 12) := box11104_6_gram38_rightRows.map Grid.ofRows
private theorem box11104_6_gram38_right_eq : splitChild? row11104Orientation.signs box11104_6_gram37_left 0 0 3 4 (43612424489548) true = box11104_6_gram38_right := by decide +kernel

private def box11104_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram38_left.bind (run row11104Orientation.signs 12 0x743275bab593b48372633240b398936432646543a3414031))).map Grid.toRows)
private def box11104_6_gram39_run0 : Option (Grid 12) := box11104_6_gram39_run0Rows.map Grid.ofRows
private theorem box11104_6_gram39_run0_eq : (box11104_6_gram38_left.bind (run row11104Orientation.signs 12 0x743275bab593b48372633240b398936432646543a3414031)) = box11104_6_gram39_run0 := by decide +kernel

private theorem box11104_6_gram39_run : box11104_6_gram38_left.bind (run row11104Orientation.signs 12 0x743275bab593b48372633240b398936432646543a3414031) = box11104_6_gram39_run0 :=
  box11104_6_gram39_run0_eq

private def box11104_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram39_run0 0 0 3 6 (127335164420240) false).map Grid.toRows)
private def box11104_6_gram39_left : Option (Grid 12) := box11104_6_gram39_leftRows.map Grid.ofRows
private theorem box11104_6_gram39_left_eq : splitChild? row11104Orientation.signs box11104_6_gram39_run0 0 0 3 6 (127335164420240) false = box11104_6_gram39_left := by decide +kernel

private def box11104_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_6_gram39_run0 0 0 3 6 (127335164420240) true).map Grid.toRows)
private def box11104_6_gram39_right : Option (Grid 12) := box11104_6_gram39_rightRows.map Grid.ofRows
private theorem box11104_6_gram39_right_eq : splitChild? row11104Orientation.signs box11104_6_gram39_run0 0 0 3 6 (127335164420240) true = box11104_6_gram39_right := by decide +kernel

private def box11104_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram39_left.bind (run row11104Orientation.signs 32 0xb172b162b132b261213072b932b6b2a5a254b5737563b632653254ba53b8b2a5a254b573b263b45354ba75b8b197b493b183b673b5738753a243b397a397a376a6749364b2738763756374637263816375626532))).map Grid.toRows)
private def box11104_6_gram40_run0 : Option (Grid 12) := box11104_6_gram40_run0Rows.map Grid.ofRows
private theorem box11104_6_gram40_run0_eq : (box11104_6_gram39_left.bind (run row11104Orientation.signs 32 0xb172b162b132b261213072b932b6b2a5a254b5737563b632653254ba53b8b2a5a254b573b263b45354ba75b8b197b493b183b673b5738753a243b397a397a376a6749364b2738763756374637263816375626532)) = box11104_6_gram40_run0 := by decide +kernel

private def box11104_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram40_run0.bind (run row11104Orientation.signs 10 0xb172b162b132b261213072b932b6b2a5a254b573))).map Grid.toRows)
private def box11104_6_gram40_run32 : Option (Grid 12) := box11104_6_gram40_run32Rows.map Grid.ofRows
private theorem box11104_6_gram40_run32_eq : (box11104_6_gram40_run0.bind (run row11104Orientation.signs 10 0xb172b162b132b261213072b932b6b2a5a254b573)) = box11104_6_gram40_run32 := by decide +kernel

private theorem box11104_6_gram40_run : box11104_6_gram39_left.bind (run row11104Orientation.signs 42 0xb172b162b132b261213072b932b6b2a5a254b5737563b632653254ba53b8b2a5a254b573b263b45354ba75b8b197b493b183b673b5738753a243b397a397a376a6749364b2738763756374637263816375626532) = box11104_6_gram40_run32 :=
  run_from_eq row11104Orientation.signs 32 10 0xb172b162b132b261213072b932b6b2a5a254b5737563b632653254ba53b8b2a5a254b573b263b45354ba75b8b197b493b183b673b5738753a243b397a397a376a6749364b2738763756374637263816375626532 box11104_6_gram40_run0_eq (box11104_6_gram40_run32_eq)

def box11104_6_gram40 : Tree 12 := .close 42 0xb172b162b132b261213072b932b6b2a5a254b5737563b632653254ba53b8b2a5a254b573b263b45354ba75b8b197b493b183b673b5738753a243b397a397a376a6749364b2738763756374637263816375626532
private theorem box11104_6_gram40_checked : box11104_6_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box11104_6_gram40_run (by decide +kernel)

private def box11104_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram39_right.bind (run row11104Orientation.signs 19 0x32b6b376b685b2858265869465b38493b673b563653293b8b398b397936432648254b6738463))).map Grid.toRows)
private def box11104_6_gram41_run0 : Option (Grid 12) := box11104_6_gram41_run0Rows.map Grid.ofRows
private theorem box11104_6_gram41_run0_eq : (box11104_6_gram39_right.bind (run row11104Orientation.signs 19 0x32b6b376b685b2858265869465b38493b673b563653293b8b398b397936432648254b6738463)) = box11104_6_gram41_run0 := by decide +kernel

private theorem box11104_6_gram41_run : box11104_6_gram39_right.bind (run row11104Orientation.signs 19 0x32b6b376b685b2858265869465b38493b673b563653293b8b398b397936432648254b6738463) = box11104_6_gram41_run0 :=
  box11104_6_gram41_run0_eq

def box11104_6_gram41 : Tree 12 := .close 19 0x32b6b376b685b2858265869465b38493b673b563653293b8b398b397936432648254b6738463
private theorem box11104_6_gram41_checked : box11104_6_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram41_run (by decide +kernel)

def box11104_6_gram39 : Tree 12 := .split 12 0x743275bab593b48372633240b398936432646543a3414031 3 6 (127335164420240) box11104_6_gram40 box11104_6_gram41
private theorem box11104_6_gram39_checked : box11104_6_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram39_run box11104_6_gram39_left_eq box11104_6_gram39_right_eq box11104_6_gram40_checked box11104_6_gram41_checked

private def box11104_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram38_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_6_gram42_run0 : Option (Grid 12) := box11104_6_gram42_run0Rows.map Grid.ofRows
private theorem box11104_6_gram42_run0_eq : (box11104_6_gram38_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_6_gram42_run0 := by decide +kernel

private theorem box11104_6_gram42_run : box11104_6_gram38_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_6_gram42_run0 :=
  box11104_6_gram42_run0_eq

def box11104_6_gram42 : Tree 12 := .close 3 0x432032644031
private theorem box11104_6_gram42_checked : box11104_6_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram42_run (by decide +kernel)

def box11104_6_gram38 : Tree 12 := .split 0 0x0 3 4 (43612424489548) box11104_6_gram39 box11104_6_gram42
private theorem box11104_6_gram38_checked : box11104_6_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram38_run box11104_6_gram38_left_eq box11104_6_gram38_right_eq box11104_6_gram39_checked box11104_6_gram42_checked

private def box11104_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram37_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_6_gram43_run0 : Option (Grid 12) := box11104_6_gram43_run0Rows.map Grid.ofRows
private theorem box11104_6_gram43_run0_eq : (box11104_6_gram37_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_6_gram43_run0 := by decide +kernel

private theorem box11104_6_gram43_run : box11104_6_gram37_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_6_gram43_run0 :=
  box11104_6_gram43_run0_eq

def box11104_6_gram43 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_6_gram43_checked : box11104_6_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram43_run (by decide +kernel)

def box11104_6_gram37 : Tree 12 := .split 1 0x3210 3 6 (141604400083657) box11104_6_gram38 box11104_6_gram43
private theorem box11104_6_gram37_checked : box11104_6_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box11104_6_gram37_run box11104_6_gram37_left_eq box11104_6_gram37_right_eq box11104_6_gram38_checked box11104_6_gram43_checked

private def box11104_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_6_gram36_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_6_gram44_run0 : Option (Grid 12) := box11104_6_gram44_run0Rows.map Grid.ofRows
private theorem box11104_6_gram44_run0_eq : (box11104_6_gram36_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_6_gram44_run0 := by decide +kernel

private theorem box11104_6_gram44_run : box11104_6_gram36_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_6_gram44_run0 :=
  box11104_6_gram44_run0_eq

def box11104_6_gram44 : Tree 12 := .close 3 0x432032644031
private theorem box11104_6_gram44_checked : box11104_6_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box11104_6_gram44_run (by decide +kernel)

def box11104_6_gram36 : Tree 12 := .split 0 0x0 3 4 (67160740893119) box11104_6_gram37 box11104_6_gram44
private theorem box11104_6_gram36_checked : box11104_6_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_6_gram36_run box11104_6_gram36_left_eq box11104_6_gram36_right_eq box11104_6_gram37_checked box11104_6_gram44_checked

def box11104_6_gram0 : Tree 12 := .split 3 0x51a4a197a7b9 3 6 (113065928756824) box11104_6_gram1 box11104_6_gram36
private theorem box11104_6_gram0_checked : box11104_6_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_6_start = true :=
  Tree.checkToFrom_split_eq box11104_6_gram0_run box11104_6_gram0_left_eq box11104_6_gram0_right_eq box11104_6_gram1_checked box11104_6_gram36_checked

def box11104_6 : CoherenceTree 12 := .box box11104_6_gram0

theorem box11104_6_checked : box11104_6.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11104_6_gram0)
    box11104_6_start_eq box11104_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
