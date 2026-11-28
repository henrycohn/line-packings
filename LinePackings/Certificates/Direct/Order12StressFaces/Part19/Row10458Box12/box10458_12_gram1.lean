module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12.Bounds

/-! # Gram checks for row 10458 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram0_left.bind (run row10458Orientation.signs 6 0xa0414380a198908398314031))).map Grid.toRows)
private def box10458_12_gram1_run0 : Option (Grid 12) := box10458_12_gram1_run0Rows.map Grid.ofRows
private theorem box10458_12_gram1_run0_eq : (box10458_12_gram0_left.bind (run row10458Orientation.signs 6 0xa0414380a198908398314031)) = box10458_12_gram1_run0 := by decide +kernel

private theorem box10458_12_gram1_run : box10458_12_gram0_left.bind (run row10458Orientation.signs 6 0xa0414380a198908398314031) = box10458_12_gram1_run0 :=
  box10458_12_gram1_run0_eq

private def box10458_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram1_run0 0 0 3 9 (-167382281009721) false).map Grid.toRows)
private def box10458_12_gram1_left : Option (Grid 12) := box10458_12_gram1_leftRows.map Grid.ofRows
private theorem box10458_12_gram1_left_eq : splitChild? row10458Orientation.signs box10458_12_gram1_run0 0 0 3 9 (-167382281009721) false = box10458_12_gram1_left := by decide +kernel

private def box10458_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram1_run0 0 0 3 9 (-167382281009721) true).map Grid.toRows)
private def box10458_12_gram1_right : Option (Grid 12) := box10458_12_gram1_rightRows.map Grid.ofRows
private theorem box10458_12_gram1_right_eq : splitChild? row10458Orientation.signs box10458_12_gram1_run0 0 0 3 9 (-167382281009721) true = box10458_12_gram1_right := by decide +kernel

private def box10458_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram1_left.bind (run row10458Orientation.signs 1 0x9031))).map Grid.toRows)
private def box10458_12_gram2_run0 : Option (Grid 12) := box10458_12_gram2_run0Rows.map Grid.ofRows
private theorem box10458_12_gram2_run0_eq : (box10458_12_gram1_left.bind (run row10458Orientation.signs 1 0x9031)) = box10458_12_gram2_run0 := by decide +kernel

private theorem box10458_12_gram2_run : box10458_12_gram1_left.bind (run row10458Orientation.signs 1 0x9031) = box10458_12_gram2_run0 :=
  box10458_12_gram2_run0_eq

def box10458_12_gram2 : Tree 12 := .close 1 0x9031
private theorem box10458_12_gram2_checked : box10458_12_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram2_run (by decide +kernel)

private def box10458_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram1_right.bind (run row10458Orientation.signs 4 0x4271213032707093))).map Grid.toRows)
private def box10458_12_gram3_run0 : Option (Grid 12) := box10458_12_gram3_run0Rows.map Grid.ofRows
private theorem box10458_12_gram3_run0_eq : (box10458_12_gram1_right.bind (run row10458Orientation.signs 4 0x4271213032707093)) = box10458_12_gram3_run0 := by decide +kernel

private theorem box10458_12_gram3_run : box10458_12_gram1_right.bind (run row10458Orientation.signs 4 0x4271213032707093) = box10458_12_gram3_run0 :=
  box10458_12_gram3_run0_eq

private def box10458_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram3_run0 0 0 3 4 (85197129275833) false).map Grid.toRows)
private def box10458_12_gram3_left : Option (Grid 12) := box10458_12_gram3_leftRows.map Grid.ofRows
private theorem box10458_12_gram3_left_eq : splitChild? row10458Orientation.signs box10458_12_gram3_run0 0 0 3 4 (85197129275833) false = box10458_12_gram3_left := by decide +kernel

private def box10458_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram3_run0 0 0 3 4 (85197129275833) true).map Grid.toRows)
private def box10458_12_gram3_right : Option (Grid 12) := box10458_12_gram3_rightRows.map Grid.ofRows
private theorem box10458_12_gram3_right_eq : splitChild? row10458Orientation.signs box10458_12_gram3_run0 0 0 3 4 (85197129275833) true = box10458_12_gram3_right := by decide +kernel

private def box10458_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram3_left.bind (run row10458Orientation.signs 32 0xb0a6a0438291a397b183823132702170a740b3a8a398a098a397907498738143804370438241438042702170a740874060a8a098a09490744083804370434031))).map Grid.toRows)
private def box10458_12_gram4_run0 : Option (Grid 12) := box10458_12_gram4_run0Rows.map Grid.ofRows
private theorem box10458_12_gram4_run0_eq : (box10458_12_gram3_left.bind (run row10458Orientation.signs 32 0xb0a6a0438291a397b183823132702170a740b3a8a398a098a397907498738143804370438241438042702170a740874060a8a098a09490744083804370434031)) = box10458_12_gram4_run0 := by decide +kernel

private theorem box10458_12_gram4_run : box10458_12_gram3_left.bind (run row10458Orientation.signs 32 0xb0a6a0438291a397b183823132702170a740b3a8a398a098a397907498738143804370438241438042702170a740874060a8a098a09490744083804370434031) = box10458_12_gram4_run0 :=
  box10458_12_gram4_run0_eq

private def box10458_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram4_run0 0 0 3 9 (-147731543628731) false).map Grid.toRows)
private def box10458_12_gram4_left : Option (Grid 12) := box10458_12_gram4_leftRows.map Grid.ofRows
private theorem box10458_12_gram4_left_eq : splitChild? row10458Orientation.signs box10458_12_gram4_run0 0 0 3 9 (-147731543628731) false = box10458_12_gram4_left := by decide +kernel

private def box10458_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram4_run0 0 0 3 9 (-147731543628731) true).map Grid.toRows)
private def box10458_12_gram4_right : Option (Grid 12) := box10458_12_gram4_rightRows.map Grid.ofRows
private theorem box10458_12_gram4_right_eq : splitChild? row10458Orientation.signs box10458_12_gram4_run0 0 0 3 9 (-147731543628731) true = box10458_12_gram4_right := by decide +kernel

private def box10458_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram4_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_12_gram5_run0 : Option (Grid 12) := box10458_12_gram5_run0Rows.map Grid.ofRows
private theorem box10458_12_gram5_run0_eq : (box10458_12_gram4_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_12_gram5_run0 := by decide +kernel

private theorem box10458_12_gram5_run : box10458_12_gram4_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_12_gram5_run0 :=
  box10458_12_gram5_run0_eq

def box10458_12_gram5 : Tree 12 := .close 1 0x9043
private theorem box10458_12_gram5_checked : box10458_12_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram5_run (by decide +kernel)

private def box10458_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram4_right.bind (run row10458Orientation.signs 9 0xb29154bab198b084b9a3b4a3b3a8a3978793))).map Grid.toRows)
private def box10458_12_gram6_run0 : Option (Grid 12) := box10458_12_gram6_run0Rows.map Grid.ofRows
private theorem box10458_12_gram6_run0_eq : (box10458_12_gram4_right.bind (run row10458Orientation.signs 9 0xb29154bab198b084b9a3b4a3b3a8a3978793)) = box10458_12_gram6_run0 := by decide +kernel

private theorem box10458_12_gram6_run : box10458_12_gram4_right.bind (run row10458Orientation.signs 9 0xb29154bab198b084b9a3b4a3b3a8a3978793) = box10458_12_gram6_run0 :=
  box10458_12_gram6_run0_eq

private def box10458_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram6_run0 0 0 3 4 (72008161331072) false).map Grid.toRows)
private def box10458_12_gram6_left : Option (Grid 12) := box10458_12_gram6_leftRows.map Grid.ofRows
private theorem box10458_12_gram6_left_eq : splitChild? row10458Orientation.signs box10458_12_gram6_run0 0 0 3 4 (72008161331072) false = box10458_12_gram6_left := by decide +kernel

private def box10458_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_12_gram6_run0 0 0 3 4 (72008161331072) true).map Grid.toRows)
private def box10458_12_gram6_right : Option (Grid 12) := box10458_12_gram6_rightRows.map Grid.ofRows
private theorem box10458_12_gram6_right_eq : splitChild? row10458Orientation.signs box10458_12_gram6_run0 0 0 3 4 (72008161331072) true = box10458_12_gram6_right := by decide +kernel

private def box10458_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram6_left.bind (run row10458Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box10458_12_gram7_run0 : Option (Grid 12) := box10458_12_gram7_run0Rows.map Grid.ofRows
private theorem box10458_12_gram7_run0_eq : (box10458_12_gram6_left.bind (run row10458Orientation.signs 2 0x43104083)) = box10458_12_gram7_run0 := by decide +kernel

private theorem box10458_12_gram7_run : box10458_12_gram6_left.bind (run row10458Orientation.signs 2 0x43104083) = box10458_12_gram7_run0 :=
  box10458_12_gram7_run0_eq

def box10458_12_gram7 : Tree 12 := .close 2 0x43104083
private theorem box10458_12_gram7_checked : box10458_12_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box10458_12_gram7_run (by decide +kernel)

private def box10458_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram6_right.bind (run row10458Orientation.signs 31 0xb4a0ba80b480a840a0b8b052b0a8b29882b69286507454a3b29154a08270539782b6a394a094957474937083984387439143a04390438043704350434031))).map Grid.toRows)
private def box10458_12_gram8_run0 : Option (Grid 12) := box10458_12_gram8_run0Rows.map Grid.ofRows
private theorem box10458_12_gram8_run0_eq : (box10458_12_gram6_right.bind (run row10458Orientation.signs 31 0xb4a0ba80b480a840a0b8b052b0a8b29882b69286507454a3b29154a08270539782b6a394a094957474937083984387439143a04390438043704350434031)) = box10458_12_gram8_run0 := by decide +kernel

private theorem box10458_12_gram8_run : box10458_12_gram6_right.bind (run row10458Orientation.signs 31 0xb4a0ba80b480a840a0b8b052b0a8b29882b69286507454a3b29154a08270539782b6a394a094957474937083984387439143a04390438043704350434031) = box10458_12_gram8_run0 :=
  box10458_12_gram8_run0_eq

def box10458_12_gram8 : Tree 12 := .close 31 0xb4a0ba80b480a840a0b8b052b0a8b29882b69286507454a3b29154a08270539782b6a394a094957474937083984387439143a04390438043704350434031
private theorem box10458_12_gram8_checked : box10458_12_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram8_run (by decide +kernel)

def box10458_12_gram6 : Tree 12 := .split 9 0xb29154bab198b084b9a3b4a3b3a8a3978793 3 4 (72008161331072) box10458_12_gram7 box10458_12_gram8
private theorem box10458_12_gram6_checked : box10458_12_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram6_run box10458_12_gram6_left_eq box10458_12_gram6_right_eq box10458_12_gram7_checked box10458_12_gram8_checked

def box10458_12_gram4 : Tree 12 := .split 32 0xb0a6a0438291a397b183823132702170a740b3a8a398a098a397907498738143804370438241438042702170a740874060a8a098a09490744083804370434031 3 9 (-147731543628731) box10458_12_gram5 box10458_12_gram6
private theorem box10458_12_gram4_checked : box10458_12_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram4_run box10458_12_gram4_left_eq box10458_12_gram4_right_eq box10458_12_gram5_checked box10458_12_gram6_checked

private def box10458_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_12_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_12_gram9_run0 : Option (Grid 12) := box10458_12_gram9_run0Rows.map Grid.ofRows
private theorem box10458_12_gram9_run0_eq : (box10458_12_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_12_gram9_run0 := by decide +kernel

private theorem box10458_12_gram9_run : box10458_12_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_12_gram9_run0 :=
  box10458_12_gram9_run0_eq

def box10458_12_gram9 : Tree 12 := .close 1 0x9043
private theorem box10458_12_gram9_checked : box10458_12_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_12_gram9_run (by decide +kernel)

def box10458_12_gram3 : Tree 12 := .split 4 0x4271213032707093 3 4 (85197129275833) box10458_12_gram4 box10458_12_gram9
private theorem box10458_12_gram3_checked : box10458_12_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_12_gram3_run box10458_12_gram3_left_eq box10458_12_gram3_right_eq box10458_12_gram4_checked box10458_12_gram9_checked

def box10458_12_gram1 : Tree 12 := .split 6 0xa0414380a198908398314031 3 9 (-167382281009721) box10458_12_gram2 box10458_12_gram3
theorem box10458_12_gram1_checked : box10458_12_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_12_gram1_run box10458_12_gram1_left_eq box10458_12_gram1_right_eq box10458_12_gram2_checked box10458_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
