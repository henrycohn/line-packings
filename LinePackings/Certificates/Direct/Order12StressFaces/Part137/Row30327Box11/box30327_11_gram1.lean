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
private def box30327_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_11_gram1_run0 : Option (Grid 12) := box30327_11_gram1_run0Rows.map Grid.ofRows
private theorem box30327_11_gram1_run0_eq : (box30327_11_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_11_gram1_run0 := by decide +kernel

private theorem box30327_11_gram1_run : box30327_11_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_11_gram1_run0 :=
  box30327_11_gram1_run0_eq

private def box30327_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram1_run0 0 0 0 8 (116858542213402) false).map Grid.toRows)
private def box30327_11_gram1_left : Option (Grid 12) := box30327_11_gram1_leftRows.map Grid.ofRows
private theorem box30327_11_gram1_left_eq : splitChild? row30327Orientation.signs box30327_11_gram1_run0 0 0 0 8 (116858542213402) false = box30327_11_gram1_left := by decide +kernel

private def box30327_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram1_run0 0 0 0 8 (116858542213402) true).map Grid.toRows)
private def box30327_11_gram1_right : Option (Grid 12) := box30327_11_gram1_rightRows.map Grid.ofRows
private theorem box30327_11_gram1_right_eq : splitChild? row30327Orientation.signs box30327_11_gram1_run0 0 0 0 8 (116858542213402) true = box30327_11_gram1_right := by decide +kernel

private def box30327_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram1_left.bind (run row30327Orientation.signs 24 0x81308120312032a8a3b5805350825320821032108053215053203120321050822150821081baa1855082318081208210))).map Grid.toRows)
private def box30327_11_gram2_run0 : Option (Grid 12) := box30327_11_gram2_run0Rows.map Grid.ofRows
private theorem box30327_11_gram2_run0_eq : (box30327_11_gram1_left.bind (run row30327Orientation.signs 24 0x81308120312032a8a3b5805350825320821032108053215053203120321050822150821081baa1855082318081208210)) = box30327_11_gram2_run0 := by decide +kernel

private theorem box30327_11_gram2_run : box30327_11_gram1_left.bind (run row30327Orientation.signs 24 0x81308120312032a8a3b5805350825320821032108053215053203120321050822150821081baa1855082318081208210) = box30327_11_gram2_run0 :=
  box30327_11_gram2_run0_eq

def box30327_11_gram2 : Tree 12 := .close 24 0x81308120312032a8a3b5805350825320821032108053215053203120321050822150821081baa1855082318081208210
private theorem box30327_11_gram2_checked : box30327_11_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram2_run (by decide +kernel)

private theorem box30327_11_gram3_run : box30327_11_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram1_right

private def box30327_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram1_right 0 0 0 8 (162539828117554) false).map Grid.toRows)
private def box30327_11_gram3_left : Option (Grid 12) := box30327_11_gram3_leftRows.map Grid.ofRows
private theorem box30327_11_gram3_left_eq : splitChild? row30327Orientation.signs box30327_11_gram1_right 0 0 0 8 (162539828117554) false = box30327_11_gram3_left := by decide +kernel

private def box30327_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram1_right 0 0 0 8 (162539828117554) true).map Grid.toRows)
private def box30327_11_gram3_right : Option (Grid 12) := box30327_11_gram3_rightRows.map Grid.ofRows
private theorem box30327_11_gram3_right_eq : splitChild? row30327Orientation.signs box30327_11_gram1_right 0 0 0 8 (162539828117554) true = box30327_11_gram3_right := by decide +kernel

private def box30327_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram3_left.bind (run row30327Orientation.signs 26 0x50baa0b8b0a8a0b5b0a5a065a08360a2b052a3b131b0a185a0835083805365b2b0526052a0518150b28550835310b2a831808210))).map Grid.toRows)
private def box30327_11_gram4_run0 : Option (Grid 12) := box30327_11_gram4_run0Rows.map Grid.ofRows
private theorem box30327_11_gram4_run0_eq : (box30327_11_gram3_left.bind (run row30327Orientation.signs 26 0x50baa0b8b0a8a0b5b0a5a065a08360a2b052a3b131b0a185a0835083805365b2b0526052a0518150b28550835310b2a831808210)) = box30327_11_gram4_run0 := by decide +kernel

private theorem box30327_11_gram4_run : box30327_11_gram3_left.bind (run row30327Orientation.signs 26 0x50baa0b8b0a8a0b5b0a5a065a08360a2b052a3b131b0a185a0835083805365b2b0526052a0518150b28550835310b2a831808210) = box30327_11_gram4_run0 :=
  box30327_11_gram4_run0_eq

def box30327_11_gram4 : Tree 12 := .close 26 0x50baa0b8b0a8a0b5b0a5a065a08360a2b052a3b131b0a185a0835083805365b2b0526052a0518150b28550835310b2a831808210
private theorem box30327_11_gram4_checked : box30327_11_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram4_run (by decide +kernel)

private def box30327_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram3_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_11_gram5_run0 : Option (Grid 12) := box30327_11_gram5_run0Rows.map Grid.ofRows
private theorem box30327_11_gram5_run0_eq : (box30327_11_gram3_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_11_gram5_run0 := by decide +kernel

private theorem box30327_11_gram5_run : box30327_11_gram3_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_11_gram5_run0 :=
  box30327_11_gram5_run0_eq

private def box30327_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram5_run0 0 0 0 5 (71177256309250) false).map Grid.toRows)
private def box30327_11_gram5_left : Option (Grid 12) := box30327_11_gram5_leftRows.map Grid.ofRows
private theorem box30327_11_gram5_left_eq : splitChild? row30327Orientation.signs box30327_11_gram5_run0 0 0 0 5 (71177256309250) false = box30327_11_gram5_left := by decide +kernel

private def box30327_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram5_run0 0 0 0 5 (71177256309250) true).map Grid.toRows)
private def box30327_11_gram5_right : Option (Grid 12) := box30327_11_gram5_rightRows.map Grid.ofRows
private theorem box30327_11_gram5_right_eq : splitChild? row30327Orientation.signs box30327_11_gram5_run0 0 0 0 5 (71177256309250) true = box30327_11_gram5_right := by decide +kernel

private def box30327_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram5_left.bind (run row30327Orientation.signs 3 0x508353805310))).map Grid.toRows)
private def box30327_11_gram6_run0 : Option (Grid 12) := box30327_11_gram6_run0Rows.map Grid.ofRows
private theorem box30327_11_gram6_run0_eq : (box30327_11_gram5_left.bind (run row30327Orientation.signs 3 0x508353805310)) = box30327_11_gram6_run0 := by decide +kernel

private theorem box30327_11_gram6_run : box30327_11_gram5_left.bind (run row30327Orientation.signs 3 0x508353805310) = box30327_11_gram6_run0 :=
  box30327_11_gram6_run0_eq

def box30327_11_gram6 : Tree 12 := .close 3 0x508353805310
private theorem box30327_11_gram6_checked : box30327_11_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram6_run (by decide +kernel)

private theorem box30327_11_gram7_run : box30327_11_gram5_right.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram5_right :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram5_right

private def box30327_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram5_right 0 0 0 8 (185380471069630) false).map Grid.toRows)
private def box30327_11_gram7_left : Option (Grid 12) := box30327_11_gram7_leftRows.map Grid.ofRows
private theorem box30327_11_gram7_left_eq : splitChild? row30327Orientation.signs box30327_11_gram5_right 0 0 0 8 (185380471069630) false = box30327_11_gram7_left := by decide +kernel

private def box30327_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram5_right 0 0 0 8 (185380471069630) true).map Grid.toRows)
private def box30327_11_gram7_right : Option (Grid 12) := box30327_11_gram7_rightRows.map Grid.ofRows
private theorem box30327_11_gram7_right_eq : splitChild? row30327Orientation.signs box30327_11_gram5_right 0 0 0 8 (185380471069630) true = box30327_11_gram7_right := by decide +kernel

private def box30327_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram7_left.bind (run row30327Orientation.signs 5 0x80535380508353103180))).map Grid.toRows)
private def box30327_11_gram8_run0 : Option (Grid 12) := box30327_11_gram8_run0Rows.map Grid.ofRows
private theorem box30327_11_gram8_run0_eq : (box30327_11_gram7_left.bind (run row30327Orientation.signs 5 0x80535380508353103180)) = box30327_11_gram8_run0 := by decide +kernel

private theorem box30327_11_gram8_run : box30327_11_gram7_left.bind (run row30327Orientation.signs 5 0x80535380508353103180) = box30327_11_gram8_run0 :=
  box30327_11_gram8_run0_eq

def box30327_11_gram8 : Tree 12 := .close 5 0x80535380508353103180
private theorem box30327_11_gram8_checked : box30327_11_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram8_run (by decide +kernel)

private def box30327_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram7_right.bind (run row30327Orientation.signs 5 0x53a8a3b5531031808130))).map Grid.toRows)
private def box30327_11_gram9_run0 : Option (Grid 12) := box30327_11_gram9_run0Rows.map Grid.ofRows
private theorem box30327_11_gram9_run0_eq : (box30327_11_gram7_right.bind (run row30327Orientation.signs 5 0x53a8a3b5531031808130)) = box30327_11_gram9_run0 := by decide +kernel

private theorem box30327_11_gram9_run : box30327_11_gram7_right.bind (run row30327Orientation.signs 5 0x53a8a3b5531031808130) = box30327_11_gram9_run0 :=
  box30327_11_gram9_run0_eq

private def box30327_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram9_run0 0 0 0 5 (94017899261326) false).map Grid.toRows)
private def box30327_11_gram9_left : Option (Grid 12) := box30327_11_gram9_leftRows.map Grid.ofRows
private theorem box30327_11_gram9_left_eq : splitChild? row30327Orientation.signs box30327_11_gram9_run0 0 0 0 5 (94017899261326) false = box30327_11_gram9_left := by decide +kernel

private def box30327_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram9_run0 0 0 0 5 (94017899261326) true).map Grid.toRows)
private def box30327_11_gram9_right : Option (Grid 12) := box30327_11_gram9_rightRows.map Grid.ofRows
private theorem box30327_11_gram9_right_eq : splitChild? row30327Orientation.signs box30327_11_gram9_run0 0 0 0 5 (94017899261326) true = box30327_11_gram9_right := by decide +kernel

private def box30327_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram9_left.bind (run row30327Orientation.signs 2 0x85305310))).map Grid.toRows)
private def box30327_11_gram10_run0 : Option (Grid 12) := box30327_11_gram10_run0Rows.map Grid.ofRows
private theorem box30327_11_gram10_run0_eq : (box30327_11_gram9_left.bind (run row30327Orientation.signs 2 0x85305310)) = box30327_11_gram10_run0 := by decide +kernel

private theorem box30327_11_gram10_run : box30327_11_gram9_left.bind (run row30327Orientation.signs 2 0x85305310) = box30327_11_gram10_run0 :=
  box30327_11_gram10_run0_eq

def box30327_11_gram10 : Tree 12 := .close 2 0x85305310
private theorem box30327_11_gram10_checked : box30327_11_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram10_run (by decide +kernel)

private def box30327_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram9_right.bind (run row30327Orientation.signs 5 0x83505083538053103150))).map Grid.toRows)
private def box30327_11_gram11_run0 : Option (Grid 12) := box30327_11_gram11_run0Rows.map Grid.ofRows
private theorem box30327_11_gram11_run0_eq : (box30327_11_gram9_right.bind (run row30327Orientation.signs 5 0x83505083538053103150)) = box30327_11_gram11_run0 := by decide +kernel

private theorem box30327_11_gram11_run : box30327_11_gram9_right.bind (run row30327Orientation.signs 5 0x83505083538053103150) = box30327_11_gram11_run0 :=
  box30327_11_gram11_run0_eq

def box30327_11_gram11 : Tree 12 := .close 5 0x83505083538053103150
private theorem box30327_11_gram11_checked : box30327_11_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram11_run (by decide +kernel)

def box30327_11_gram9 : Tree 12 := .split 5 0x53a8a3b5531031808130 0 5 (94017899261326) box30327_11_gram10 box30327_11_gram11
private theorem box30327_11_gram9_checked : box30327_11_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram9_run box30327_11_gram9_left_eq box30327_11_gram9_right_eq box30327_11_gram10_checked box30327_11_gram11_checked

def box30327_11_gram7 : Tree 12 := .split 0 0x0 0 8 (185380471069630) box30327_11_gram8 box30327_11_gram9
private theorem box30327_11_gram7_checked : box30327_11_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram7_run box30327_11_gram7_left_eq box30327_11_gram7_right_eq box30327_11_gram8_checked box30327_11_gram9_checked

def box30327_11_gram5 : Tree 12 := .split 2 0x31808130 0 5 (71177256309250) box30327_11_gram6 box30327_11_gram7
private theorem box30327_11_gram5_checked : box30327_11_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram5_run box30327_11_gram5_left_eq box30327_11_gram5_right_eq box30327_11_gram6_checked box30327_11_gram7_checked

def box30327_11_gram3 : Tree 12 := .split 0 0x0 0 8 (162539828117554) box30327_11_gram4 box30327_11_gram5
private theorem box30327_11_gram3_checked : box30327_11_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram3_run box30327_11_gram3_left_eq box30327_11_gram3_right_eq box30327_11_gram4_checked box30327_11_gram5_checked

def box30327_11_gram1 : Tree 12 := .split 2 0x31202150 0 8 (116858542213402) box30327_11_gram2 box30327_11_gram3
theorem box30327_11_gram1_checked : box30327_11_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram1_run box30327_11_gram1_left_eq box30327_11_gram1_right_eq box30327_11_gram2_checked box30327_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
