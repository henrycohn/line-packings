module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11.Bounds

/-! # Gram checks for row 10458 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram0_left.bind (run row10458Orientation.signs 10 0x4380a04140314380a19890834391983140314380))).map Grid.toRows)
private def box10458_11_gram1_run0 : Option (Grid 12) := box10458_11_gram1_run0Rows.map Grid.ofRows
private theorem box10458_11_gram1_run0_eq : (box10458_11_gram0_left.bind (run row10458Orientation.signs 10 0x4380a04140314380a19890834391983140314380)) = box10458_11_gram1_run0 := by decide +kernel

private theorem box10458_11_gram1_run : box10458_11_gram0_left.bind (run row10458Orientation.signs 10 0x4380a04140314380a19890834391983140314380) = box10458_11_gram1_run0 :=
  box10458_11_gram1_run0_eq

private def box10458_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram1_run0 0 0 3 9 (-167701314442694) false).map Grid.toRows)
private def box10458_11_gram1_left : Option (Grid 12) := box10458_11_gram1_leftRows.map Grid.ofRows
private theorem box10458_11_gram1_left_eq : splitChild? row10458Orientation.signs box10458_11_gram1_run0 0 0 3 9 (-167701314442694) false = box10458_11_gram1_left := by decide +kernel

private def box10458_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram1_run0 0 0 3 9 (-167701314442694) true).map Grid.toRows)
private def box10458_11_gram1_right : Option (Grid 12) := box10458_11_gram1_rightRows.map Grid.ofRows
private theorem box10458_11_gram1_right_eq : splitChild? row10458Orientation.signs box10458_11_gram1_run0 0 0 3 9 (-167701314442694) true = box10458_11_gram1_right := by decide +kernel

private def box10458_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram1_left.bind (run row10458Orientation.signs 1 0x9031))).map Grid.toRows)
private def box10458_11_gram2_run0 : Option (Grid 12) := box10458_11_gram2_run0Rows.map Grid.ofRows
private theorem box10458_11_gram2_run0_eq : (box10458_11_gram1_left.bind (run row10458Orientation.signs 1 0x9031)) = box10458_11_gram2_run0 := by decide +kernel

private theorem box10458_11_gram2_run : box10458_11_gram1_left.bind (run row10458Orientation.signs 1 0x9031) = box10458_11_gram2_run0 :=
  box10458_11_gram2_run0_eq

def box10458_11_gram2 : Tree 12 := .close 1 0x9031
private theorem box10458_11_gram2_checked : box10458_11_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram2_run (by decide +kernel)

private theorem box10458_11_gram3_run : box10458_11_gram1_right.bind (run row10458Orientation.signs 0 0x0) = box10458_11_gram1_right :=
  run_from_zero row10458Orientation.signs 0 box10458_11_gram1_right

private def box10458_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram1_right 0 0 3 4 (85242834796593) false).map Grid.toRows)
private def box10458_11_gram3_left : Option (Grid 12) := box10458_11_gram3_leftRows.map Grid.ofRows
private theorem box10458_11_gram3_left_eq : splitChild? row10458Orientation.signs box10458_11_gram1_right 0 0 3 4 (85242834796593) false = box10458_11_gram3_left := by decide +kernel

private def box10458_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram1_right 0 0 3 4 (85242834796593) true).map Grid.toRows)
private def box10458_11_gram3_right : Option (Grid 12) := box10458_11_gram3_rightRows.map Grid.ofRows
private theorem box10458_11_gram3_right_eq : splitChild? row10458Orientation.signs box10458_11_gram1_right 0 0 3 4 (85242834796593) true = box10458_11_gram3_right := by decide +kernel

private def box10458_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram3_left.bind (run row10458Orientation.signs 31 0xb0a6a043829140314380a74060a8a398a397a0948231403143803270a740a098907498738743814380437043824143804270217087404083804370434031))).map Grid.toRows)
private def box10458_11_gram4_run0 : Option (Grid 12) := box10458_11_gram4_run0Rows.map Grid.ofRows
private theorem box10458_11_gram4_run0_eq : (box10458_11_gram3_left.bind (run row10458Orientation.signs 31 0xb0a6a043829140314380a74060a8a398a397a0948231403143803270a740a098907498738743814380437043824143804270217087404083804370434031)) = box10458_11_gram4_run0 := by decide +kernel

private theorem box10458_11_gram4_run : box10458_11_gram3_left.bind (run row10458Orientation.signs 31 0xb0a6a043829140314380a74060a8a398a397a0948231403143803270a740a098907498738743814380437043824143804270217087404083804370434031) = box10458_11_gram4_run0 :=
  box10458_11_gram4_run0_eq

private def box10458_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram4_run0 0 0 3 9 (-147177848216175) false).map Grid.toRows)
private def box10458_11_gram4_left : Option (Grid 12) := box10458_11_gram4_leftRows.map Grid.ofRows
private theorem box10458_11_gram4_left_eq : splitChild? row10458Orientation.signs box10458_11_gram4_run0 0 0 3 9 (-147177848216175) false = box10458_11_gram4_left := by decide +kernel

private def box10458_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram4_run0 0 0 3 9 (-147177848216175) true).map Grid.toRows)
private def box10458_11_gram4_right : Option (Grid 12) := box10458_11_gram4_rightRows.map Grid.ofRows
private theorem box10458_11_gram4_right_eq : splitChild? row10458Orientation.signs box10458_11_gram4_run0 0 0 3 9 (-147177848216175) true = box10458_11_gram4_right := by decide +kernel

private def box10458_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram4_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_11_gram5_run0 : Option (Grid 12) := box10458_11_gram5_run0Rows.map Grid.ofRows
private theorem box10458_11_gram5_run0_eq : (box10458_11_gram4_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_11_gram5_run0 := by decide +kernel

private theorem box10458_11_gram5_run : box10458_11_gram4_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_11_gram5_run0 :=
  box10458_11_gram5_run0_eq

def box10458_11_gram5 : Tree 12 := .close 1 0x9043
private theorem box10458_11_gram5_checked : box10458_11_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram5_run (by decide +kernel)

private def box10458_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram4_right.bind (run row10458Orientation.signs 9 0xb198b184b084b9a3b4a38270b3a8a3978793))).map Grid.toRows)
private def box10458_11_gram6_run0 : Option (Grid 12) := box10458_11_gram6_run0Rows.map Grid.ofRows
private theorem box10458_11_gram6_run0_eq : (box10458_11_gram4_right.bind (run row10458Orientation.signs 9 0xb198b184b084b9a3b4a38270b3a8a3978793)) = box10458_11_gram6_run0 := by decide +kernel

private theorem box10458_11_gram6_run : box10458_11_gram4_right.bind (run row10458Orientation.signs 9 0xb198b184b084b9a3b4a38270b3a8a3978793) = box10458_11_gram6_run0 :=
  box10458_11_gram6_run0_eq

private def box10458_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram6_run0 0 0 3 4 (71289714866029) false).map Grid.toRows)
private def box10458_11_gram6_left : Option (Grid 12) := box10458_11_gram6_leftRows.map Grid.ofRows
private theorem box10458_11_gram6_left_eq : splitChild? row10458Orientation.signs box10458_11_gram6_run0 0 0 3 4 (71289714866029) false = box10458_11_gram6_left := by decide +kernel

private def box10458_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram6_run0 0 0 3 4 (71289714866029) true).map Grid.toRows)
private def box10458_11_gram6_right : Option (Grid 12) := box10458_11_gram6_rightRows.map Grid.ofRows
private theorem box10458_11_gram6_right_eq : splitChild? row10458Orientation.signs box10458_11_gram6_run0 0 0 3 4 (71289714866029) true = box10458_11_gram6_right := by decide +kernel

private def box10458_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram6_left.bind (run row10458Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box10458_11_gram7_run0 : Option (Grid 12) := box10458_11_gram7_run0Rows.map Grid.ofRows
private theorem box10458_11_gram7_run0_eq : (box10458_11_gram6_left.bind (run row10458Orientation.signs 2 0x43104083)) = box10458_11_gram7_run0 := by decide +kernel

private theorem box10458_11_gram7_run : box10458_11_gram6_left.bind (run row10458Orientation.signs 2 0x43104083) = box10458_11_gram7_run0 :=
  box10458_11_gram7_run0_eq

def box10458_11_gram7 : Tree 12 := .close 2 0x43104083
private theorem box10458_11_gram7_checked : box10458_11_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box10458_11_gram7_run (by decide +kernel)

private def box10458_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram6_right.bind (run row10458Orientation.signs 32 0xb4a0ba80b480a840a0b8b052b2989286507454a3b0a8539782b69574b9a3a04354a08270b298a39782b6a394a094a78398738743a043804370435043b2914031))).map Grid.toRows)
private def box10458_11_gram8_run0 : Option (Grid 12) := box10458_11_gram8_run0Rows.map Grid.ofRows
private theorem box10458_11_gram8_run0_eq : (box10458_11_gram6_right.bind (run row10458Orientation.signs 32 0xb4a0ba80b480a840a0b8b052b2989286507454a3b0a8539782b69574b9a3a04354a08270b298a39782b6a394a094a78398738743a043804370435043b2914031)) = box10458_11_gram8_run0 := by decide +kernel

private theorem box10458_11_gram8_run : box10458_11_gram6_right.bind (run row10458Orientation.signs 32 0xb4a0ba80b480a840a0b8b052b2989286507454a3b0a8539782b69574b9a3a04354a08270b298a39782b6a394a094a78398738743a043804370435043b2914031) = box10458_11_gram8_run0 :=
  box10458_11_gram8_run0_eq

def box10458_11_gram8 : Tree 12 := .close 32 0xb4a0ba80b480a840a0b8b052b2989286507454a3b0a8539782b69574b9a3a04354a08270b298a39782b6a394a094a78398738743a043804370435043b2914031
private theorem box10458_11_gram8_checked : box10458_11_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram8_run (by decide +kernel)

def box10458_11_gram6 : Tree 12 := .split 9 0xb198b184b084b9a3b4a38270b3a8a3978793 3 4 (71289714866029) box10458_11_gram7 box10458_11_gram8
private theorem box10458_11_gram6_checked : box10458_11_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram6_run box10458_11_gram6_left_eq box10458_11_gram6_right_eq box10458_11_gram7_checked box10458_11_gram8_checked

def box10458_11_gram4 : Tree 12 := .split 31 0xb0a6a043829140314380a74060a8a398a397a0948231403143803270a740a098907498738743814380437043824143804270217087404083804370434031 3 9 (-147177848216175) box10458_11_gram5 box10458_11_gram6
private theorem box10458_11_gram4_checked : box10458_11_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram4_run box10458_11_gram4_left_eq box10458_11_gram4_right_eq box10458_11_gram5_checked box10458_11_gram6_checked

private def box10458_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_11_gram9_run0 : Option (Grid 12) := box10458_11_gram9_run0Rows.map Grid.ofRows
private theorem box10458_11_gram9_run0_eq : (box10458_11_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_11_gram9_run0 := by decide +kernel

private theorem box10458_11_gram9_run : box10458_11_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_11_gram9_run0 :=
  box10458_11_gram9_run0_eq

def box10458_11_gram9 : Tree 12 := .close 1 0x9043
private theorem box10458_11_gram9_checked : box10458_11_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_11_gram9_run (by decide +kernel)

def box10458_11_gram3 : Tree 12 := .split 0 0x0 3 4 (85242834796593) box10458_11_gram4 box10458_11_gram9
private theorem box10458_11_gram3_checked : box10458_11_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_11_gram3_run box10458_11_gram3_left_eq box10458_11_gram3_right_eq box10458_11_gram4_checked box10458_11_gram9_checked

def box10458_11_gram1 : Tree 12 := .split 10 0x4380a04140314380a19890834391983140314380 3 9 (-167701314442694) box10458_11_gram2 box10458_11_gram3
theorem box10458_11_gram1_checked : box10458_11_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_11_gram1_run box10458_11_gram1_left_eq box10458_11_gram1_right_eq box10458_11_gram2_checked box10458_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
