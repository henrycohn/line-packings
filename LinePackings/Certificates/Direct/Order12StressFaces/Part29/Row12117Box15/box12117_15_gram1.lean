module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.Bounds

/-! # Gram checks for row 12117 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12117_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram0_left.bind (run row12117Orientation.signs 4 0xa96474b964b9b495))).map Grid.toRows)
private def box12117_15_gram1_run0 : Option (Grid 12) := box12117_15_gram1_run0Rows.map Grid.ofRows
private theorem box12117_15_gram1_run0_eq : (box12117_15_gram0_left.bind (run row12117Orientation.signs 4 0xa96474b964b9b495)) = box12117_15_gram1_run0 := by decide +kernel

private theorem box12117_15_gram1_run : box12117_15_gram0_left.bind (run row12117Orientation.signs 4 0xa96474b964b9b495) = box12117_15_gram1_run0 :=
  box12117_15_gram1_run0_eq

private def box12117_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram1_run0 0 0 5 11 (-81438676096204) false).map Grid.toRows)
private def box12117_15_gram1_left : Option (Grid 12) := box12117_15_gram1_leftRows.map Grid.ofRows
private theorem box12117_15_gram1_left_eq : splitChild? row12117Orientation.signs box12117_15_gram1_run0 0 0 5 11 (-81438676096204) false = box12117_15_gram1_left := by decide +kernel

private def box12117_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram1_run0 0 0 5 11 (-81438676096204) true).map Grid.toRows)
private def box12117_15_gram1_right : Option (Grid 12) := box12117_15_gram1_rightRows.map Grid.ofRows
private theorem box12117_15_gram1_right_eq : splitChild? row12117Orientation.signs box12117_15_gram1_run0 0 0 5 11 (-81438676096204) true = box12117_15_gram1_right := by decide +kernel

private def box12117_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram1_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_15_gram2_run0 : Option (Grid 12) := box12117_15_gram2_run0Rows.map Grid.ofRows
private theorem box12117_15_gram2_run0_eq : (box12117_15_gram1_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_15_gram2_run0 := by decide +kernel

private theorem box12117_15_gram2_run : box12117_15_gram1_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_15_gram2_run0 :=
  box12117_15_gram2_run0_eq

def box12117_15_gram2 : Tree 12 := .close 1 0xb495
private theorem box12117_15_gram2_checked : box12117_15_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram2_run (by decide +kernel)

private theorem box12117_15_gram3_run : box12117_15_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram1_right

private def box12117_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram1_right 0 0 5 9 (-145200620201492) false).map Grid.toRows)
private def box12117_15_gram3_left : Option (Grid 12) := box12117_15_gram3_leftRows.map Grid.ofRows
private theorem box12117_15_gram3_left_eq : splitChild? row12117Orientation.signs box12117_15_gram1_right 0 0 5 9 (-145200620201492) false = box12117_15_gram3_left := by decide +kernel

private def box12117_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram1_right 0 0 5 9 (-145200620201492) true).map Grid.toRows)
private def box12117_15_gram3_right : Option (Grid 12) := box12117_15_gram3_rightRows.map Grid.ofRows
private theorem box12117_15_gram3_right_eq : splitChild? row12117Orientation.signs box12117_15_gram1_right 0 0 5 9 (-145200620201492) true = box12117_15_gram3_right := by decide +kernel

private def box12117_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram3_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_15_gram4_run0 : Option (Grid 12) := box12117_15_gram4_run0Rows.map Grid.ofRows
private theorem box12117_15_gram4_run0_eq : (box12117_15_gram3_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_15_gram4_run0 := by decide +kernel

private theorem box12117_15_gram4_run : box12117_15_gram3_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_15_gram4_run0 :=
  box12117_15_gram4_run0_eq

def box12117_15_gram4 : Tree 12 := .close 1 0xa095
private theorem box12117_15_gram4_checked : box12117_15_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram4_run (by decide +kernel)

private def box12117_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram3_right.bind (run row12117Orientation.signs 3 0x7594549775b9))).map Grid.toRows)
private def box12117_15_gram5_run0 : Option (Grid 12) := box12117_15_gram5_run0Rows.map Grid.ofRows
private theorem box12117_15_gram5_run0_eq : (box12117_15_gram3_right.bind (run row12117Orientation.signs 3 0x7594549775b9)) = box12117_15_gram5_run0 := by decide +kernel

private theorem box12117_15_gram5_run : box12117_15_gram3_right.bind (run row12117Orientation.signs 3 0x7594549775b9) = box12117_15_gram5_run0 :=
  box12117_15_gram5_run0_eq

private def box12117_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram5_run0 0 0 5 11 (-55657524024903) false).map Grid.toRows)
private def box12117_15_gram5_left : Option (Grid 12) := box12117_15_gram5_leftRows.map Grid.ofRows
private theorem box12117_15_gram5_left_eq : splitChild? row12117Orientation.signs box12117_15_gram5_run0 0 0 5 11 (-55657524024903) false = box12117_15_gram5_left := by decide +kernel

private def box12117_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram5_run0 0 0 5 11 (-55657524024903) true).map Grid.toRows)
private def box12117_15_gram5_right : Option (Grid 12) := box12117_15_gram5_rightRows.map Grid.ofRows
private theorem box12117_15_gram5_right_eq : splitChild? row12117Orientation.signs box12117_15_gram5_run0 0 0 5 11 (-55657524024903) true = box12117_15_gram5_right := by decide +kernel

private def box12117_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram5_left.bind (run row12117Orientation.signs 19 0x61522130321051982197729661a46594a194619451949174725454ba75b974b9a9b592b5b495))).map Grid.toRows)
private def box12117_15_gram6_run0 : Option (Grid 12) := box12117_15_gram6_run0Rows.map Grid.ofRows
private theorem box12117_15_gram6_run0_eq : (box12117_15_gram5_left.bind (run row12117Orientation.signs 19 0x61522130321051982197729661a46594a194619451949174725454ba75b974b9a9b592b5b495)) = box12117_15_gram6_run0 := by decide +kernel

private theorem box12117_15_gram6_run : box12117_15_gram5_left.bind (run row12117Orientation.signs 19 0x61522130321051982197729661a46594a194619451949174725454ba75b974b9a9b592b5b495) = box12117_15_gram6_run0 :=
  box12117_15_gram6_run0_eq

def box12117_15_gram6 : Tree 12 := .close 19 0x61522130321051982197729661a46594a194619451949174725454ba75b974b9a9b592b5b495
private theorem box12117_15_gram6_checked : box12117_15_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram6_run (by decide +kernel)

private theorem box12117_15_gram7_run : box12117_15_gram5_right.bind (run row12117Orientation.signs 0 0x0) = box12117_15_gram5_right :=
  run_from_zero row12117Orientation.signs 0 box12117_15_gram5_right

private def box12117_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram5_right 0 0 5 9 (-130272380894032) false).map Grid.toRows)
private def box12117_15_gram7_left : Option (Grid 12) := box12117_15_gram7_leftRows.map Grid.ofRows
private theorem box12117_15_gram7_left_eq : splitChild? row12117Orientation.signs box12117_15_gram5_right 0 0 5 9 (-130272380894032) false = box12117_15_gram7_left := by decide +kernel

private def box12117_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_15_gram5_right 0 0 5 9 (-130272380894032) true).map Grid.toRows)
private def box12117_15_gram7_right : Option (Grid 12) := box12117_15_gram7_rightRows.map Grid.ofRows
private theorem box12117_15_gram7_right_eq : splitChild? row12117Orientation.signs box12117_15_gram5_right 0 0 5 9 (-130272380894032) true = box12117_15_gram7_right := by decide +kernel

private def box12117_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram7_left.bind (run row12117Orientation.signs 13 0x312021b5b175b1a47594a1945194917474b951985497a9b5b495))).map Grid.toRows)
private def box12117_15_gram8_run0 : Option (Grid 12) := box12117_15_gram8_run0Rows.map Grid.ofRows
private theorem box12117_15_gram8_run0_eq : (box12117_15_gram7_left.bind (run row12117Orientation.signs 13 0x312021b5b175b1a47594a1945194917474b951985497a9b5b495)) = box12117_15_gram8_run0 := by decide +kernel

private theorem box12117_15_gram8_run : box12117_15_gram7_left.bind (run row12117Orientation.signs 13 0x312021b5b175b1a47594a1945194917474b951985497a9b5b495) = box12117_15_gram8_run0 :=
  box12117_15_gram8_run0_eq

def box12117_15_gram8 : Tree 12 := .close 13 0x312021b5b175b1a47594a1945194917474b951985497a9b5b495
private theorem box12117_15_gram8_checked : box12117_15_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12117_15_gram8_run (by decide +kernel)

private def box12117_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram7_right.bind (run row12117Orientation.signs 32 0x60525041603163212130321021b863b7b17681b5b1a461a4619491745174a1976197519791a451a4a19791a4a19791a4a19791a4a19791a45497a197a7b975b965b9a796a9b582b5))).map Grid.toRows)
private def box12117_15_gram9_run0 : Option (Grid 12) := box12117_15_gram9_run0Rows.map Grid.ofRows
private theorem box12117_15_gram9_run0_eq : (box12117_15_gram7_right.bind (run row12117Orientation.signs 32 0x60525041603163212130321021b863b7b17681b5b1a461a4619491745174a1976197519791a451a4a19791a4a19791a4a19791a4a19791a45497a197a7b975b965b9a796a9b582b5)) = box12117_15_gram9_run0 := by decide +kernel

private def box12117_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_15_gram9_run0.bind (run row12117Orientation.signs 4 0x6052504160316321))).map Grid.toRows)
private def box12117_15_gram9_run32 : Option (Grid 12) := box12117_15_gram9_run32Rows.map Grid.ofRows
private theorem box12117_15_gram9_run32_eq : (box12117_15_gram9_run0.bind (run row12117Orientation.signs 4 0x6052504160316321)) = box12117_15_gram9_run32 := by decide +kernel

private theorem box12117_15_gram9_run : box12117_15_gram7_right.bind (run row12117Orientation.signs 36 0x60525041603163212130321021b863b7b17681b5b1a461a4619491745174a1976197519791a451a4a19791a4a19791a4a19791a4a19791a45497a197a7b975b965b9a796a9b582b5) = box12117_15_gram9_run32 :=
  run_from_eq row12117Orientation.signs 32 4 0x60525041603163212130321021b863b7b17681b5b1a461a4619491745174a1976197519791a451a4a19791a4a19791a4a19791a4a19791a45497a197a7b975b965b9a796a9b582b5 box12117_15_gram9_run0_eq (box12117_15_gram9_run32_eq)

def box12117_15_gram9 : Tree 12 := .close 36 0x60525041603163212130321021b863b7b17681b5b1a461a4619491745174a1976197519791a451a4a19791a4a19791a4a19791a4a19791a45497a197a7b975b965b9a796a9b582b5
private theorem box12117_15_gram9_checked : box12117_15_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box12117_15_gram9_run (by decide +kernel)

def box12117_15_gram7 : Tree 12 := .split 0 0x0 5 9 (-130272380894032) box12117_15_gram8 box12117_15_gram9
private theorem box12117_15_gram7_checked : box12117_15_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram7_run box12117_15_gram7_left_eq box12117_15_gram7_right_eq box12117_15_gram8_checked box12117_15_gram9_checked

def box12117_15_gram5 : Tree 12 := .split 3 0x7594549775b9 5 11 (-55657524024903) box12117_15_gram6 box12117_15_gram7
private theorem box12117_15_gram5_checked : box12117_15_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram5_run box12117_15_gram5_left_eq box12117_15_gram5_right_eq box12117_15_gram6_checked box12117_15_gram7_checked

def box12117_15_gram3 : Tree 12 := .split 0 0x0 5 9 (-145200620201492) box12117_15_gram4 box12117_15_gram5
private theorem box12117_15_gram3_checked : box12117_15_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram3_run box12117_15_gram3_left_eq box12117_15_gram3_right_eq box12117_15_gram4_checked box12117_15_gram5_checked

def box12117_15_gram1 : Tree 12 := .split 4 0xa96474b964b9b495 5 11 (-81438676096204) box12117_15_gram2 box12117_15_gram3
theorem box12117_15_gram1_checked : box12117_15_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_15_gram1_run box12117_15_gram1_left_eq box12117_15_gram1_right_eq box12117_15_gram2_checked box12117_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
