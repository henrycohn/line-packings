module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12076_0_start : Option (Grid 12) := box12076_0_startRows.map Grid.ofRows
private theorem box12076_0_start_eq : (some (angleStart row12076Pattern row12076Cuts (203787883138514, 204157319045446))) = box12076_0_start := by decide +kernel

private def box12076_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_start.bind (run row12076Orientation.signs 8 0xa3b7b3a7a3b760323260b3a76032a3b7))).map Grid.toRows)
private def box12076_0_gram0_run0 : Option (Grid 12) := box12076_0_gram0_run0Rows.map Grid.ofRows
private theorem box12076_0_gram0_run0_eq : (box12076_0_start.bind (run row12076Orientation.signs 8 0xa3b7b3a7a3b760323260b3a76032a3b7)) = box12076_0_gram0_run0 := by decide +kernel

private theorem box12076_0_gram0_run : box12076_0_start.bind (run row12076Orientation.signs 8 0xa3b7b3a7a3b760323260b3a76032a3b7) = box12076_0_gram0_run0 :=
  box12076_0_gram0_run0_eq

private def box12076_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram0_run0 0 0 6 10 (-108883598559678) false).map Grid.toRows)
private def box12076_0_gram0_left : Option (Grid 12) := box12076_0_gram0_leftRows.map Grid.ofRows
private theorem box12076_0_gram0_left_eq : splitChild? row12076Orientation.signs box12076_0_gram0_run0 0 0 6 10 (-108883598559678) false = box12076_0_gram0_left := by decide +kernel

private def box12076_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram0_run0 0 0 6 10 (-108883598559678) true).map Grid.toRows)
private def box12076_0_gram0_right : Option (Grid 12) := box12076_0_gram0_rightRows.map Grid.ofRows
private theorem box12076_0_gram0_right_eq : splitChild? row12076Orientation.signs box12076_0_gram0_run0 0 0 6 10 (-108883598559678) true = box12076_0_gram0_right := by decide +kernel

private def box12076_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba))).map Grid.toRows)
private def box12076_0_gram1_run0 : Option (Grid 12) := box12076_0_gram1_run0Rows.map Grid.ofRows
private theorem box12076_0_gram1_run0_eq : (box12076_0_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba)) = box12076_0_gram1_run0 := by decide +kernel

private theorem box12076_0_gram1_run : box12076_0_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba) = box12076_0_gram1_run0 :=
  box12076_0_gram1_run0_eq

def box12076_0_gram1 : Tree 12 := .close 6 0xa67376baa6b776baa6b776ba
private theorem box12076_0_gram1_checked : box12076_0_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_0_gram1_run (by decide +kernel)

private theorem box12076_0_gram2_run : box12076_0_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_0_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_0_gram0_right

private def box12076_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram0_right 0 0 8 10 (-104283252478444) false).map Grid.toRows)
private def box12076_0_gram2_left : Option (Grid 12) := box12076_0_gram2_leftRows.map Grid.ofRows
private theorem box12076_0_gram2_left_eq : splitChild? row12076Orientation.signs box12076_0_gram0_right 0 0 8 10 (-104283252478444) false = box12076_0_gram2_left := by decide +kernel

private def box12076_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram0_right 0 0 8 10 (-104283252478444) true).map Grid.toRows)
private def box12076_0_gram2_right : Option (Grid 12) := box12076_0_gram2_rightRows.map Grid.ofRows
private theorem box12076_0_gram2_right_eq : splitChild? row12076Orientation.signs box12076_0_gram0_right 0 0 8 10 (-104283252478444) true = box12076_0_gram2_right := by decide +kernel

private theorem box12076_0_gram3_run : box12076_0_gram2_left.bind (run row12076Orientation.signs 0 0x0) = box12076_0_gram2_left :=
  run_from_zero row12076Orientation.signs 0 box12076_0_gram2_left

private def box12076_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram2_left 0 0 6 10 (-61246738316794) false).map Grid.toRows)
private def box12076_0_gram3_left : Option (Grid 12) := box12076_0_gram3_leftRows.map Grid.ofRows
private theorem box12076_0_gram3_left_eq : splitChild? row12076Orientation.signs box12076_0_gram2_left 0 0 6 10 (-61246738316794) false = box12076_0_gram3_left := by decide +kernel

private def box12076_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram2_left 0 0 6 10 (-61246738316794) true).map Grid.toRows)
private def box12076_0_gram3_right : Option (Grid 12) := box12076_0_gram3_rightRows.map Grid.ofRows
private theorem box12076_0_gram3_right_eq : splitChild? row12076Orientation.signs box12076_0_gram2_left 0 0 6 10 (-61246738316794) true = box12076_0_gram3_right := by decide +kernel

private def box12076_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_0_gram4_run0 : Option (Grid 12) := box12076_0_gram4_run0Rows.map Grid.ofRows
private theorem box12076_0_gram4_run0_eq : (box12076_0_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_0_gram4_run0 := by decide +kernel

private theorem box12076_0_gram4_run : box12076_0_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_0_gram4_run0 :=
  box12076_0_gram4_run0_eq

def box12076_0_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_0_gram4_checked : box12076_0_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_0_gram4_run (by decide +kernel)

private theorem box12076_0_gram5_run : box12076_0_gram3_right.bind (run row12076Orientation.signs 0 0x0) = box12076_0_gram3_right :=
  run_from_zero row12076Orientation.signs 0 box12076_0_gram3_right

private def box12076_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram3_right 0 0 8 10 (-142287938624629) false).map Grid.toRows)
private def box12076_0_gram5_left : Option (Grid 12) := box12076_0_gram5_leftRows.map Grid.ofRows
private theorem box12076_0_gram5_left_eq : splitChild? row12076Orientation.signs box12076_0_gram3_right 0 0 8 10 (-142287938624629) false = box12076_0_gram5_left := by decide +kernel

private def box12076_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram3_right 0 0 8 10 (-142287938624629) true).map Grid.toRows)
private def box12076_0_gram5_right : Option (Grid 12) := box12076_0_gram5_rightRows.map Grid.ofRows
private theorem box12076_0_gram5_right_eq : splitChild? row12076Orientation.signs box12076_0_gram3_right 0 0 8 10 (-142287938624629) true = box12076_0_gram5_right := by decide +kernel

private def box12076_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram5_left.bind (run row12076Orientation.signs 20 0x432042b642a632a6a285a683b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285))).map Grid.toRows)
private def box12076_0_gram6_run0 : Option (Grid 12) := box12076_0_gram6_run0Rows.map Grid.ofRows
private theorem box12076_0_gram6_run0_eq : (box12076_0_gram5_left.bind (run row12076Orientation.signs 20 0x432042b642a632a6a285a683b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285)) = box12076_0_gram6_run0 := by decide +kernel

private theorem box12076_0_gram6_run : box12076_0_gram5_left.bind (run row12076Orientation.signs 20 0x432042b642a632a6a285a683b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285) = box12076_0_gram6_run0 :=
  box12076_0_gram6_run0_eq

def box12076_0_gram6 : Tree 12 := .close 20 0x432042b642a632a6a285a683b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285
private theorem box12076_0_gram6_checked : box12076_0_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_0_gram6_run (by decide +kernel)

private theorem box12076_0_gram7_run : box12076_0_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_0_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_0_gram5_right

private def box12076_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram5_right 0 0 6 10 (-37428308195352) false).map Grid.toRows)
private def box12076_0_gram7_left : Option (Grid 12) := box12076_0_gram7_leftRows.map Grid.ofRows
private theorem box12076_0_gram7_left_eq : splitChild? row12076Orientation.signs box12076_0_gram5_right 0 0 6 10 (-37428308195352) false = box12076_0_gram7_left := by decide +kernel

private def box12076_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram5_right 0 0 6 10 (-37428308195352) true).map Grid.toRows)
private def box12076_0_gram7_right : Option (Grid 12) := box12076_0_gram7_rightRows.map Grid.ofRows
private theorem box12076_0_gram7_right_eq : splitChild? row12076Orientation.signs box12076_0_gram5_right 0 0 6 10 (-37428308195352) true = box12076_0_gram7_right := by decide +kernel

private def box12076_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386))).map Grid.toRows)
private def box12076_0_gram8_run0 : Option (Grid 12) := box12076_0_gram8_run0Rows.map Grid.ofRows
private theorem box12076_0_gram8_run0_eq : (box12076_0_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386)) = box12076_0_gram8_run0 := by decide +kernel

private theorem box12076_0_gram8_run : box12076_0_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386) = box12076_0_gram8_run0 :=
  box12076_0_gram8_run0_eq

def box12076_0_gram8 : Tree 12 := .close 5 0x63a7a386a67376baa386
private theorem box12076_0_gram8_checked : box12076_0_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_0_gram8_run (by decide +kernel)

private def box12076_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram7_right.bind (run row12076Orientation.signs 29 0x61a86198a1968196a176816361986174816391a261a2613021303210a19491a221303210a19491a26032213032a6a376a28576ba64a982a6a986))).map Grid.toRows)
private def box12076_0_gram9_run0 : Option (Grid 12) := box12076_0_gram9_run0Rows.map Grid.ofRows
private theorem box12076_0_gram9_run0_eq : (box12076_0_gram7_right.bind (run row12076Orientation.signs 29 0x61a86198a1968196a176816361986174816391a261a2613021303210a19491a221303210a19491a26032213032a6a376a28576ba64a982a6a986)) = box12076_0_gram9_run0 := by decide +kernel

private theorem box12076_0_gram9_run : box12076_0_gram7_right.bind (run row12076Orientation.signs 29 0x61a86198a1968196a176816361986174816391a261a2613021303210a19491a221303210a19491a26032213032a6a376a28576ba64a982a6a986) = box12076_0_gram9_run0 :=
  box12076_0_gram9_run0_eq

def box12076_0_gram9 : Tree 12 := .close 29 0x61a86198a1968196a176816361986174816391a261a2613021303210a19491a221303210a19491a26032213032a6a376a28576ba64a982a6a986
private theorem box12076_0_gram9_checked : box12076_0_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box12076_0_gram9_run (by decide +kernel)

def box12076_0_gram7 : Tree 12 := .split 0 0x0 6 10 (-37428308195352) box12076_0_gram8 box12076_0_gram9
private theorem box12076_0_gram7_checked : box12076_0_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_0_gram7_run box12076_0_gram7_left_eq box12076_0_gram7_right_eq box12076_0_gram8_checked box12076_0_gram9_checked

def box12076_0_gram5 : Tree 12 := .split 0 0x0 8 10 (-142287938624629) box12076_0_gram6 box12076_0_gram7
private theorem box12076_0_gram5_checked : box12076_0_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_0_gram5_run box12076_0_gram5_left_eq box12076_0_gram5_right_eq box12076_0_gram6_checked box12076_0_gram7_checked

def box12076_0_gram3 : Tree 12 := .split 0 0x0 6 10 (-61246738316794) box12076_0_gram4 box12076_0_gram5
private theorem box12076_0_gram3_checked : box12076_0_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_0_gram3_run box12076_0_gram3_left_eq box12076_0_gram3_right_eq box12076_0_gram4_checked box12076_0_gram5_checked

private theorem box12076_0_gram10_run : box12076_0_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_0_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_0_gram2_right

private def box12076_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram2_right 0 0 6 10 (-61246738316794) false).map Grid.toRows)
private def box12076_0_gram10_left : Option (Grid 12) := box12076_0_gram10_leftRows.map Grid.ofRows
private theorem box12076_0_gram10_left_eq : splitChild? row12076Orientation.signs box12076_0_gram2_right 0 0 6 10 (-61246738316794) false = box12076_0_gram10_left := by decide +kernel

private def box12076_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram2_right 0 0 6 10 (-61246738316794) true).map Grid.toRows)
private def box12076_0_gram10_right : Option (Grid 12) := box12076_0_gram10_rightRows.map Grid.ofRows
private theorem box12076_0_gram10_right_eq : splitChild? row12076Orientation.signs box12076_0_gram2_right 0 0 6 10 (-61246738316794) true = box12076_0_gram10_right := by decide +kernel

private def box12076_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram10_left.bind (run row12076Orientation.signs 15 0x7640649884966473704343104031647043104031431040314376706376ba))).map Grid.toRows)
private def box12076_0_gram11_run0 : Option (Grid 12) := box12076_0_gram11_run0Rows.map Grid.ofRows
private theorem box12076_0_gram11_run0_eq : (box12076_0_gram10_left.bind (run row12076Orientation.signs 15 0x7640649884966473704343104031647043104031431040314376706376ba)) = box12076_0_gram11_run0 := by decide +kernel

private theorem box12076_0_gram11_run : box12076_0_gram10_left.bind (run row12076Orientation.signs 15 0x7640649884966473704343104031647043104031431040314376706376ba) = box12076_0_gram11_run0 :=
  box12076_0_gram11_run0_eq

def box12076_0_gram11 : Tree 12 := .close 15 0x7640649884966473704343104031647043104031431040314376706376ba
private theorem box12076_0_gram11_checked : box12076_0_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12076_0_gram11_run (by decide +kernel)

private def box12076_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram10_right.bind (run row12076Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box12076_0_gram12_run0 : Option (Grid 12) := box12076_0_gram12_run0Rows.map Grid.ofRows
private theorem box12076_0_gram12_run0_eq : (box12076_0_gram10_right.bind (run row12076Orientation.signs 1 0x76ba)) = box12076_0_gram12_run0 := by decide +kernel

private theorem box12076_0_gram12_run : box12076_0_gram10_right.bind (run row12076Orientation.signs 1 0x76ba) = box12076_0_gram12_run0 :=
  box12076_0_gram12_run0_eq

private def box12076_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram12_run0 0 0 8 10 (-58946565276177) false).map Grid.toRows)
private def box12076_0_gram12_left : Option (Grid 12) := box12076_0_gram12_leftRows.map Grid.ofRows
private theorem box12076_0_gram12_left_eq : splitChild? row12076Orientation.signs box12076_0_gram12_run0 0 0 8 10 (-58946565276177) false = box12076_0_gram12_left := by decide +kernel

private def box12076_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram12_run0 0 0 8 10 (-58946565276177) true).map Grid.toRows)
private def box12076_0_gram12_right : Option (Grid 12) := box12076_0_gram12_rightRows.map Grid.ofRows
private theorem box12076_0_gram12_right_eq : splitChild? row12076Orientation.signs box12076_0_gram12_run0 0 0 8 10 (-58946565276177) true = box12076_0_gram12_right := by decide +kernel

private theorem box12076_0_gram13_run : box12076_0_gram12_left.bind (run row12076Orientation.signs 0 0x0) = box12076_0_gram12_left :=
  run_from_zero row12076Orientation.signs 0 box12076_0_gram12_left

private def box12076_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram12_left 0 0 6 10 (-37428308195352) false).map Grid.toRows)
private def box12076_0_gram13_left : Option (Grid 12) := box12076_0_gram13_leftRows.map Grid.ofRows
private theorem box12076_0_gram13_left_eq : splitChild? row12076Orientation.signs box12076_0_gram12_left 0 0 6 10 (-37428308195352) false = box12076_0_gram13_left := by decide +kernel

private def box12076_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_0_gram12_left 0 0 6 10 (-37428308195352) true).map Grid.toRows)
private def box12076_0_gram13_right : Option (Grid 12) := box12076_0_gram13_rightRows.map Grid.ofRows
private theorem box12076_0_gram13_right_eq : splitChild? row12076Orientation.signs box12076_0_gram12_left 0 0 6 10 (-37428308195352) true = box12076_0_gram13_right := by decide +kernel

private def box12076_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram13_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986))).map Grid.toRows)
private def box12076_0_gram14_run0 : Option (Grid 12) := box12076_0_gram14_run0Rows.map Grid.ofRows
private theorem box12076_0_gram14_run0_eq : (box12076_0_gram13_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986)) = box12076_0_gram14_run0 := by decide +kernel

private theorem box12076_0_gram14_run : box12076_0_gram13_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986) = box12076_0_gram14_run0 :=
  box12076_0_gram14_run0_eq

def box12076_0_gram14 : Tree 12 := .close 6 0x304143a6a37676ba64a9a986
private theorem box12076_0_gram14_checked : box12076_0_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box12076_0_gram14_run (by decide +kernel)

private def box12076_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram13_right.bind (run row12076Orientation.signs 28 0xa196a1769176a194619461749172647076407230613021307064726360324031326043106074403197a643a6a37697ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_0_gram15_run0 : Option (Grid 12) := box12076_0_gram15_run0Rows.map Grid.ofRows
private theorem box12076_0_gram15_run0_eq : (box12076_0_gram13_right.bind (run row12076Orientation.signs 28 0xa196a1769176a194619461749172647076407230613021307064726360324031326043106074403197a643a6a37697ba76ba64a9b9a6a986)) = box12076_0_gram15_run0 := by decide +kernel

private theorem box12076_0_gram15_run : box12076_0_gram13_right.bind (run row12076Orientation.signs 28 0xa196a1769176a194619461749172647076407230613021307064726360324031326043106074403197a643a6a37697ba76ba64a9b9a6a986) = box12076_0_gram15_run0 :=
  box12076_0_gram15_run0_eq

def box12076_0_gram15 : Tree 12 := .close 28 0xa196a1769176a194619461749172647076407230613021307064726360324031326043106074403197a643a6a37697ba76ba64a9b9a6a986
private theorem box12076_0_gram15_checked : box12076_0_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box12076_0_gram15_run (by decide +kernel)

def box12076_0_gram13 : Tree 12 := .split 0 0x0 6 10 (-37428308195352) box12076_0_gram14 box12076_0_gram15
private theorem box12076_0_gram13_checked : box12076_0_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box12076_0_gram13_run box12076_0_gram13_left_eq box12076_0_gram13_right_eq box12076_0_gram14_checked box12076_0_gram15_checked

private def box12076_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram12_right.bind (run row12076Orientation.signs 32 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031431064a9b3a8a3b7b3a743a6a964403164a9b3a8a3b7b3a7a38743a6a96487a364a9b3a8a387a96487a364a9a38791a4a96487ba64a9b9a697a6a986a08587a3))).map Grid.toRows)
private def box12076_0_gram16_run0 : Option (Grid 12) := box12076_0_gram16_run0Rows.map Grid.ofRows
private theorem box12076_0_gram16_run0_eq : (box12076_0_gram12_right.bind (run row12076Orientation.signs 32 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031431064a9b3a8a3b7b3a743a6a964403164a9b3a8a3b7b3a7a38743a6a96487a364a9b3a8a387a96487a364a9a38791a4a96487ba64a9b9a697a6a986a08587a3)) = box12076_0_gram16_run0 := by decide +kernel

private def box12076_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram16_run0.bind (run row12076Orientation.signs 32 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031))).map Grid.toRows)
private def box12076_0_gram16_run32 : Option (Grid 12) := box12076_0_gram16_run32Rows.map Grid.ofRows
private theorem box12076_0_gram16_run32_eq : (box12076_0_gram16_run0.bind (run row12076Orientation.signs 32 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031)) = box12076_0_gram16_run32 := by decide +kernel

private def box12076_0_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_0_gram16_run32.bind (run row12076Orientation.signs 22 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a1635092917290626032403132607230))).map Grid.toRows)
private def box12076_0_gram16_run64 : Option (Grid 12) := box12076_0_gram16_run64Rows.map Grid.ofRows
private theorem box12076_0_gram16_run64_eq : (box12076_0_gram16_run32.bind (run row12076Orientation.signs 22 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a1635092917290626032403132607230)) = box12076_0_gram16_run64 := by decide +kernel

private theorem box12076_0_gram16_run : box12076_0_gram12_right.bind (run row12076Orientation.signs 86 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031431064a9b3a8a3b7b3a743a6a964403164a9b3a8a3b7b3a7a38743a6a96487a364a9b3a8a387a96487a364a9a38791a4a96487ba64a9b9a697a6a986a08587a3) = box12076_0_gram16_run64 :=
  run_from_eq row12076Orientation.signs 32 54 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031431064a9b3a8a3b7b3a743a6a964403164a9b3a8a3b7b3a7a38743a6a96487a364a9b3a8a387a96487a364a9a38791a4a96487ba64a9b9a697a6a986a08587a3 box12076_0_gram16_run0_eq (run_from_eq row12076Orientation.signs 32 22 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031 box12076_0_gram16_run32_eq (box12076_0_gram16_run64_eq))

def box12076_0_gram16 : Tree 12 := .close 86 0x643164906320609861a790b643a6b096b08561a490a4a19460748073a163509291729062603240313260723061302130431050a8a3b7b3a743a67295a0746074706487a3b0736032904140313260431097ba64a975a8b3a860a8a3b7b3a743a66194a074a964706487a34031431064a9b3a8a3b7b3a743a6a964403164a9b3a8a3b7b3a7a38743a6a96487a364a9b3a8a387a96487a364a9a38791a4a96487ba64a9b9a697a6a986a08587a3
private theorem box12076_0_gram16_checked : box12076_0_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box12076_0_gram16_run (by decide +kernel)

def box12076_0_gram12 : Tree 12 := .split 1 0x76ba 8 10 (-58946565276177) box12076_0_gram13 box12076_0_gram16
private theorem box12076_0_gram12_checked : box12076_0_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box12076_0_gram12_run box12076_0_gram12_left_eq box12076_0_gram12_right_eq box12076_0_gram13_checked box12076_0_gram16_checked

def box12076_0_gram10 : Tree 12 := .split 0 0x0 6 10 (-61246738316794) box12076_0_gram11 box12076_0_gram12
private theorem box12076_0_gram10_checked : box12076_0_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_0_gram10_run box12076_0_gram10_left_eq box12076_0_gram10_right_eq box12076_0_gram11_checked box12076_0_gram12_checked

def box12076_0_gram2 : Tree 12 := .split 0 0x0 8 10 (-104283252478444) box12076_0_gram3 box12076_0_gram10
private theorem box12076_0_gram2_checked : box12076_0_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_0_gram2_run box12076_0_gram2_left_eq box12076_0_gram2_right_eq box12076_0_gram3_checked box12076_0_gram10_checked

def box12076_0_gram0 : Tree 12 := .split 8 0xa3b7b3a7a3b760323260b3a76032a3b7 6 10 (-108883598559678) box12076_0_gram1 box12076_0_gram2
private theorem box12076_0_gram0_checked : box12076_0_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_0_start = true :=
  Tree.checkToFrom_split_eq box12076_0_gram0_run box12076_0_gram0_left_eq box12076_0_gram0_right_eq box12076_0_gram1_checked box12076_0_gram2_checked

def box12076_0 : CoherenceTree 12 := .box box12076_0_gram0

theorem box12076_0_checked : box12076_0.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12076_0_gram0)
    box12076_0_start_eq box12076_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
