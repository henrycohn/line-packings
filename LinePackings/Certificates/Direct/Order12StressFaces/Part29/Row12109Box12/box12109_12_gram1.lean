module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box12.Bounds

/-! # Gram checks for row 12109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12109_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram0_left.bind (run row12109Orientation.signs 1 0x3280))).map Grid.toRows)
private def box12109_12_gram1_run0 : Option (Grid 12) := box12109_12_gram1_run0Rows.map Grid.ofRows
private theorem box12109_12_gram1_run0_eq : (box12109_12_gram0_left.bind (run row12109Orientation.signs 1 0x3280)) = box12109_12_gram1_run0 := by decide +kernel

private theorem box12109_12_gram1_run : box12109_12_gram0_left.bind (run row12109Orientation.signs 1 0x3280) = box12109_12_gram1_run0 :=
  box12109_12_gram1_run0_eq

private def box12109_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram1_run0 0 0 2 3 (78115529305735) false).map Grid.toRows)
private def box12109_12_gram1_left : Option (Grid 12) := box12109_12_gram1_leftRows.map Grid.ofRows
private theorem box12109_12_gram1_left_eq : splitChild? row12109Orientation.signs box12109_12_gram1_run0 0 0 2 3 (78115529305735) false = box12109_12_gram1_left := by decide +kernel

private def box12109_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram1_run0 0 0 2 3 (78115529305735) true).map Grid.toRows)
private def box12109_12_gram1_right : Option (Grid 12) := box12109_12_gram1_rightRows.map Grid.ofRows
private theorem box12109_12_gram1_right_eq : splitChild? row12109Orientation.signs box12109_12_gram1_run0 0 0 2 3 (78115529305735) true = box12109_12_gram1_right := by decide +kernel

private def box12109_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram1_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_12_gram2_run0 : Option (Grid 12) := box12109_12_gram2_run0Rows.map Grid.ofRows
private theorem box12109_12_gram2_run0_eq : (box12109_12_gram1_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_12_gram2_run0 := by decide +kernel

private theorem box12109_12_gram2_run : box12109_12_gram1_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_12_gram2_run0 :=
  box12109_12_gram2_run0_eq

private def box12109_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram2_run0 0 0 2 8 (-163089952817595) false).map Grid.toRows)
private def box12109_12_gram2_left : Option (Grid 12) := box12109_12_gram2_leftRows.map Grid.ofRows
private theorem box12109_12_gram2_left_eq : splitChild? row12109Orientation.signs box12109_12_gram2_run0 0 0 2 8 (-163089952817595) false = box12109_12_gram2_left := by decide +kernel

private def box12109_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram2_run0 0 0 2 8 (-163089952817595) true).map Grid.toRows)
private def box12109_12_gram2_right : Option (Grid 12) := box12109_12_gram2_rightRows.map Grid.ofRows
private theorem box12109_12_gram2_right_eq : splitChild? row12109Orientation.signs box12109_12_gram2_run0 0 0 2 8 (-163089952817595) true = box12109_12_gram2_right := by decide +kernel

private theorem box12109_12_gram3_run : box12109_12_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_12_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_12_gram2_left

private def box12109_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram2_left 0 0 2 8 (-185840251373118) false).map Grid.toRows)
private def box12109_12_gram3_left : Option (Grid 12) := box12109_12_gram3_leftRows.map Grid.ofRows
private theorem box12109_12_gram3_left_eq : splitChild? row12109Orientation.signs box12109_12_gram2_left 0 0 2 8 (-185840251373118) false = box12109_12_gram3_left := by decide +kernel

private def box12109_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram2_left 0 0 2 8 (-185840251373118) true).map Grid.toRows)
private def box12109_12_gram3_right : Option (Grid 12) := box12109_12_gram3_rightRows.map Grid.ofRows
private theorem box12109_12_gram3_right_eq : splitChild? row12109Orientation.signs box12109_12_gram2_left 0 0 2 8 (-185840251373118) true = box12109_12_gram3_right := by decide +kernel

private def box12109_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram3_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_12_gram4_run0 : Option (Grid 12) := box12109_12_gram4_run0Rows.map Grid.ofRows
private theorem box12109_12_gram4_run0_eq : (box12109_12_gram3_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_12_gram4_run0 := by decide +kernel

private theorem box12109_12_gram4_run : box12109_12_gram3_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_12_gram4_run0 :=
  box12109_12_gram4_run0_eq

def box12109_12_gram4 : Tree 12 := .close 1 0x8120
private theorem box12109_12_gram4_checked : box12109_12_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram4_run (by decide +kernel)

private def box12109_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram3_right.bind (run row12109Orientation.signs 2 0x72b6b285))).map Grid.toRows)
private def box12109_12_gram5_run0 : Option (Grid 12) := box12109_12_gram5_run0Rows.map Grid.ofRows
private theorem box12109_12_gram5_run0_eq : (box12109_12_gram3_right.bind (run row12109Orientation.signs 2 0x72b6b285)) = box12109_12_gram5_run0 := by decide +kernel

private theorem box12109_12_gram5_run : box12109_12_gram3_right.bind (run row12109Orientation.signs 2 0x72b6b285) = box12109_12_gram5_run0 :=
  box12109_12_gram5_run0_eq

private def box12109_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram5_run0 0 0 2 3 (47862902483760) false).map Grid.toRows)
private def box12109_12_gram5_left : Option (Grid 12) := box12109_12_gram5_leftRows.map Grid.ofRows
private theorem box12109_12_gram5_left_eq : splitChild? row12109Orientation.signs box12109_12_gram5_run0 0 0 2 3 (47862902483760) false = box12109_12_gram5_left := by decide +kernel

private def box12109_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram5_run0 0 0 2 3 (47862902483760) true).map Grid.toRows)
private def box12109_12_gram5_right : Option (Grid 12) := box12109_12_gram5_rightRows.map Grid.ofRows
private theorem box12109_12_gram5_right_eq : splitChild? row12109Orientation.signs box12109_12_gram5_run0 0 0 2 3 (47862902483760) true = box12109_12_gram5_right := by decide +kernel

private def box12109_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram5_left.bind (run row12109Orientation.signs 8 0xb276a25376b2b27676b2b27672832130))).map Grid.toRows)
private def box12109_12_gram6_run0 : Option (Grid 12) := box12109_12_gram6_run0Rows.map Grid.ofRows
private theorem box12109_12_gram6_run0_eq : (box12109_12_gram5_left.bind (run row12109Orientation.signs 8 0xb276a25376b2b27676b2b27672832130)) = box12109_12_gram6_run0 := by decide +kernel

private theorem box12109_12_gram6_run : box12109_12_gram5_left.bind (run row12109Orientation.signs 8 0xb276a25376b2b27676b2b27672832130) = box12109_12_gram6_run0 :=
  box12109_12_gram6_run0_eq

private def box12109_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram6_run0 0 0 2 8 (-174465102095357) false).map Grid.toRows)
private def box12109_12_gram6_left : Option (Grid 12) := box12109_12_gram6_leftRows.map Grid.ofRows
private theorem box12109_12_gram6_left_eq : splitChild? row12109Orientation.signs box12109_12_gram6_run0 0 0 2 8 (-174465102095357) false = box12109_12_gram6_left := by decide +kernel

private def box12109_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram6_run0 0 0 2 8 (-174465102095357) true).map Grid.toRows)
private def box12109_12_gram6_right : Option (Grid 12) := box12109_12_gram6_rightRows.map Grid.ofRows
private theorem box12109_12_gram6_right_eq : splitChild? row12109Orientation.signs box12109_12_gram6_run0 0 0 2 8 (-174465102095357) true = box12109_12_gram6_right := by decide +kernel

private def box12109_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram6_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_12_gram7_run0 : Option (Grid 12) := box12109_12_gram7_run0Rows.map Grid.ofRows
private theorem box12109_12_gram7_run0_eq : (box12109_12_gram6_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_12_gram7_run0 := by decide +kernel

private theorem box12109_12_gram7_run : box12109_12_gram6_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_12_gram7_run0 :=
  box12109_12_gram7_run0_eq

def box12109_12_gram7 : Tree 12 := .close 1 0x8120
private theorem box12109_12_gram7_checked : box12109_12_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram7_run (by decide +kernel)

private def box12109_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram6_right.bind (run row12109Orientation.signs 32 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4b962a1329271a9b7b27691a4a25376b2a372b962a132a9b7b1a74297b276a25376b2a372b962a1329271b2769174a25376b2b372a3729172713292b672b6b285))).map Grid.toRows)
private def box12109_12_gram8_run0 : Option (Grid 12) := box12109_12_gram8_run0Rows.map Grid.ofRows
private theorem box12109_12_gram8_run0_eq : (box12109_12_gram6_right.bind (run row12109Orientation.signs 32 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4b962a1329271a9b7b27691a4a25376b2a372b962a132a9b7b1a74297b276a25376b2a372b962a1329271b2769174a25376b2b372a3729172713292b672b6b285)) = box12109_12_gram8_run0 := by decide +kernel

private def box12109_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram8_run0.bind (run row12109Orientation.signs 32 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4))).map Grid.toRows)
private def box12109_12_gram8_run32 : Option (Grid 12) := box12109_12_gram8_run32Rows.map Grid.ofRows
private theorem box12109_12_gram8_run32_eq : (box12109_12_gram8_run0.bind (run row12109Orientation.signs 32 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4)) = box12109_12_gram8_run32 := by decide +kernel

private def box12109_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram8_run32.bind (run row12109Orientation.signs 20 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2))).map Grid.toRows)
private def box12109_12_gram8_run64 : Option (Grid 12) := box12109_12_gram8_run64Rows.map Grid.ofRows
private theorem box12109_12_gram8_run64_eq : (box12109_12_gram8_run32.bind (run row12109Orientation.signs 20 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2)) = box12109_12_gram8_run64 := by decide +kernel

private theorem box12109_12_gram8_run : box12109_12_gram6_right.bind (run row12109Orientation.signs 84 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4b962a1329271a9b7b27691a4a25376b2a372b962a132a9b7b1a74297b276a25376b2a372b962a1329271b2769174a25376b2b372a3729172713292b672b6b285) = box12109_12_gram8_run64 :=
  run_from_eq row12109Orientation.signs 32 52 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4b962a1329271a9b7b27691a4a25376b2a372b962a132a9b7b1a74297b276a25376b2a372b962a1329271b2769174a25376b2b372a3729172713292b672b6b285 box12109_12_gram8_run0_eq (run_from_eq row12109Orientation.signs 32 20 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4 box12109_12_gram8_run32_eq (box12109_12_gram8_run64_eq))

private def box12109_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram8_run64 0 0 2 3 (37225531984109) false).map Grid.toRows)
private def box12109_12_gram8_left : Option (Grid 12) := box12109_12_gram8_leftRows.map Grid.ofRows
private theorem box12109_12_gram8_left_eq : splitChild? row12109Orientation.signs box12109_12_gram8_run64 0 0 2 3 (37225531984109) false = box12109_12_gram8_left := by decide +kernel

private def box12109_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram8_run64 0 0 2 3 (37225531984109) true).map Grid.toRows)
private def box12109_12_gram8_right : Option (Grid 12) := box12109_12_gram8_rightRows.map Grid.ofRows
private theorem box12109_12_gram8_right_eq : splitChild? row12109Orientation.signs box12109_12_gram8_run64 0 0 2 3 (37225531984109) true = box12109_12_gram8_right := by decide +kernel

private def box12109_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram8_left.bind (run row12109Orientation.signs 18 0x81ba81b991b8a1b7b197b1a491a4a194b4a29172b962b132a13281327132927142712130))).map Grid.toRows)
private def box12109_12_gram9_run0 : Option (Grid 12) := box12109_12_gram9_run0Rows.map Grid.ofRows
private theorem box12109_12_gram9_run0_eq : (box12109_12_gram8_left.bind (run row12109Orientation.signs 18 0x81ba81b991b8a1b7b197b1a491a4a194b4a29172b962b132a13281327132927142712130)) = box12109_12_gram9_run0 := by decide +kernel

private theorem box12109_12_gram9_run : box12109_12_gram8_left.bind (run row12109Orientation.signs 18 0x81ba81b991b8a1b7b197b1a491a4a194b4a29172b962b132a13281327132927142712130) = box12109_12_gram9_run0 :=
  box12109_12_gram9_run0_eq

def box12109_12_gram9 : Tree 12 := .close 18 0x81ba81b991b8a1b7b197b1a491a4a194b4a29172b962b132a13281327132927142712130
private theorem box12109_12_gram9_checked : box12109_12_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram9_run (by decide +kernel)

private def box12109_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram8_right.bind (run row12109Orientation.signs 2 0x97212130))).map Grid.toRows)
private def box12109_12_gram10_run0 : Option (Grid 12) := box12109_12_gram10_run0Rows.map Grid.ofRows
private theorem box12109_12_gram10_run0_eq : (box12109_12_gram8_right.bind (run row12109Orientation.signs 2 0x97212130)) = box12109_12_gram10_run0 := by decide +kernel

private theorem box12109_12_gram10_run : box12109_12_gram8_right.bind (run row12109Orientation.signs 2 0x97212130) = box12109_12_gram10_run0 :=
  box12109_12_gram10_run0_eq

def box12109_12_gram10 : Tree 12 := .close 2 0x97212130
private theorem box12109_12_gram10_checked : box12109_12_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram10_run (by decide +kernel)

def box12109_12_gram8 : Tree 12 := .split 84 0xa9b7219791a49172b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a476b2b962a13271329271a9b7219791a4b962a13271329271a9b7219791a4b962a13271329271a9b72197b27691a4b9629271a9b7b3a791a476b2b9629271a9b791a4b962a1329271a9b7b27691a4a25376b2a372b962a132a9b7b1a74297b276a25376b2a372b962a1329271b2769174a25376b2b372a3729172713292b672b6b285 2 3 (37225531984109) box12109_12_gram9 box12109_12_gram10
private theorem box12109_12_gram8_checked : box12109_12_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram8_run box12109_12_gram8_left_eq box12109_12_gram8_right_eq box12109_12_gram9_checked box12109_12_gram10_checked

def box12109_12_gram6 : Tree 12 := .split 8 0xb276a25376b2b27676b2b27672832130 2 8 (-174465102095357) box12109_12_gram7 box12109_12_gram8
private theorem box12109_12_gram6_checked : box12109_12_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram6_run box12109_12_gram6_left_eq box12109_12_gram6_right_eq box12109_12_gram7_checked box12109_12_gram8_checked

private def box12109_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram5_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_12_gram11_run0 : Option (Grid 12) := box12109_12_gram11_run0Rows.map Grid.ofRows
private theorem box12109_12_gram11_run0_eq : (box12109_12_gram5_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_12_gram11_run0 := by decide +kernel

private theorem box12109_12_gram11_run : box12109_12_gram5_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_12_gram11_run0 :=
  box12109_12_gram11_run0_eq

def box12109_12_gram11 : Tree 12 := .close 1 0x8032
private theorem box12109_12_gram11_checked : box12109_12_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram11_run (by decide +kernel)

def box12109_12_gram5 : Tree 12 := .split 2 0x72b6b285 2 3 (47862902483760) box12109_12_gram6 box12109_12_gram11
private theorem box12109_12_gram5_checked : box12109_12_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram5_run box12109_12_gram5_left_eq box12109_12_gram5_right_eq box12109_12_gram6_checked box12109_12_gram11_checked

def box12109_12_gram3 : Tree 12 := .split 0 0x0 2 8 (-185840251373118) box12109_12_gram4 box12109_12_gram5
private theorem box12109_12_gram3_checked : box12109_12_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram3_run box12109_12_gram3_left_eq box12109_12_gram3_right_eq box12109_12_gram4_checked box12109_12_gram5_checked

private def box12109_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_12_gram12_run0 : Option (Grid 12) := box12109_12_gram12_run0Rows.map Grid.ofRows
private theorem box12109_12_gram12_run0_eq : (box12109_12_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_12_gram12_run0 := by decide +kernel

private theorem box12109_12_gram12_run : box12109_12_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_12_gram12_run0 :=
  box12109_12_gram12_run0_eq

private def box12109_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram12_run0 0 0 2 3 (52351845395096) false).map Grid.toRows)
private def box12109_12_gram12_left : Option (Grid 12) := box12109_12_gram12_leftRows.map Grid.ofRows
private theorem box12109_12_gram12_left_eq : splitChild? row12109Orientation.signs box12109_12_gram12_run0 0 0 2 3 (52351845395096) false = box12109_12_gram12_left := by decide +kernel

private def box12109_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram12_run0 0 0 2 3 (52351845395096) true).map Grid.toRows)
private def box12109_12_gram12_right : Option (Grid 12) := box12109_12_gram12_rightRows.map Grid.ofRows
private theorem box12109_12_gram12_right_eq : splitChild? row12109Orientation.signs box12109_12_gram12_run0 0 0 2 3 (52351845395096) true = box12109_12_gram12_right := by decide +kernel

private def box12109_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram12_left.bind (run row12109Orientation.signs 1 0xa253))).map Grid.toRows)
private def box12109_12_gram13_run0 : Option (Grid 12) := box12109_12_gram13_run0Rows.map Grid.ofRows
private theorem box12109_12_gram13_run0_eq : (box12109_12_gram12_left.bind (run row12109Orientation.signs 1 0xa253)) = box12109_12_gram13_run0 := by decide +kernel

private theorem box12109_12_gram13_run : box12109_12_gram12_left.bind (run row12109Orientation.signs 1 0xa253) = box12109_12_gram13_run0 :=
  box12109_12_gram13_run0_eq

private def box12109_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram13_run0 0 0 2 8 (-140339654262072) false).map Grid.toRows)
private def box12109_12_gram13_left : Option (Grid 12) := box12109_12_gram13_leftRows.map Grid.ofRows
private theorem box12109_12_gram13_left_eq : splitChild? row12109Orientation.signs box12109_12_gram13_run0 0 0 2 8 (-140339654262072) false = box12109_12_gram13_left := by decide +kernel

private def box12109_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram13_run0 0 0 2 8 (-140339654262072) true).map Grid.toRows)
private def box12109_12_gram13_right : Option (Grid 12) := box12109_12_gram13_rightRows.map Grid.ofRows
private theorem box12109_12_gram13_right_eq : splitChild? row12109Orientation.signs box12109_12_gram13_run0 0 0 2 8 (-140339654262072) true = box12109_12_gram13_right := by decide +kernel

private def box12109_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram13_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283))).map Grid.toRows)
private def box12109_12_gram14_run0 : Option (Grid 12) := box12109_12_gram14_run0Rows.map Grid.ofRows
private theorem box12109_12_gram14_run0_eq : (box12109_12_gram13_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283)) = box12109_12_gram14_run0 := by decide +kernel

private theorem box12109_12_gram14_run : box12109_12_gram13_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283) = box12109_12_gram14_run0 :=
  box12109_12_gram14_run0_eq

private def box12109_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram14_run0 0 0 2 3 (39470003439777) false).map Grid.toRows)
private def box12109_12_gram14_left : Option (Grid 12) := box12109_12_gram14_leftRows.map Grid.ofRows
private theorem box12109_12_gram14_left_eq : splitChild? row12109Orientation.signs box12109_12_gram14_run0 0 0 2 3 (39470003439777) false = box12109_12_gram14_left := by decide +kernel

private def box12109_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram14_run0 0 0 2 3 (39470003439777) true).map Grid.toRows)
private def box12109_12_gram14_right : Option (Grid 12) := box12109_12_gram14_rightRows.map Grid.ofRows
private theorem box12109_12_gram14_right_eq : splitChild? row12109Orientation.signs box12109_12_gram14_run0 0 0 2 3 (39470003439777) true = box12109_12_gram14_right := by decide +kernel

private def box12109_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram14_left.bind (run row12109Orientation.signs 6 0x4210a25351a2a13292712130))).map Grid.toRows)
private def box12109_12_gram15_run0 : Option (Grid 12) := box12109_12_gram15_run0Rows.map Grid.ofRows
private theorem box12109_12_gram15_run0_eq : (box12109_12_gram14_left.bind (run row12109Orientation.signs 6 0x4210a25351a2a13292712130)) = box12109_12_gram15_run0 := by decide +kernel

private theorem box12109_12_gram15_run : box12109_12_gram14_left.bind (run row12109Orientation.signs 6 0x4210a25351a2a13292712130) = box12109_12_gram15_run0 :=
  box12109_12_gram15_run0_eq

private def box12109_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram15_run0 0 0 2 8 (-151714803539834) false).map Grid.toRows)
private def box12109_12_gram15_left : Option (Grid 12) := box12109_12_gram15_leftRows.map Grid.ofRows
private theorem box12109_12_gram15_left_eq : splitChild? row12109Orientation.signs box12109_12_gram15_run0 0 0 2 8 (-151714803539834) false = box12109_12_gram15_left := by decide +kernel

private def box12109_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram15_run0 0 0 2 8 (-151714803539834) true).map Grid.toRows)
private def box12109_12_gram15_right : Option (Grid 12) := box12109_12_gram15_rightRows.map Grid.ofRows
private theorem box12109_12_gram15_right_eq : splitChild? row12109Orientation.signs box12109_12_gram15_run0 0 0 2 8 (-151714803539834) true = box12109_12_gram15_right := by decide +kernel

private def box12109_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram15_left.bind (run row12109Orientation.signs 32 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7b276a25376b286929582a372b962a632927140316320b2769174a25376b260b2b4a2a37263724372917271324271429792b672b6b276b2857283b08250828032))).map Grid.toRows)
private def box12109_12_gram16_run0 : Option (Grid 12) := box12109_12_gram16_run0Rows.map Grid.ofRows
private theorem box12109_12_gram16_run0_eq : (box12109_12_gram15_left.bind (run row12109Orientation.signs 32 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7b276a25376b286929582a372b962a632927140316320b2769174a25376b260b2b4a2a37263724372917271324271429792b672b6b276b2857283b08250828032)) = box12109_12_gram16_run0 := by decide +kernel

private def box12109_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram16_run0.bind (run row12109Orientation.signs 32 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7))).map Grid.toRows)
private def box12109_12_gram16_run32 : Option (Grid 12) := box12109_12_gram16_run32Rows.map Grid.ofRows
private theorem box12109_12_gram16_run32_eq : (box12109_12_gram16_run0.bind (run row12109Orientation.signs 32 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7)) = box12109_12_gram16_run32 := by decide +kernel

private def box12109_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram16_run32.bind (run row12109Orientation.signs 30 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a03292714031))).map Grid.toRows)
private def box12109_12_gram16_run64 : Option (Grid 12) := box12109_12_gram16_run64Rows.map Grid.ofRows
private theorem box12109_12_gram16_run64_eq : (box12109_12_gram16_run32.bind (run row12109Orientation.signs 30 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a03292714031)) = box12109_12_gram16_run64 := by decide +kernel

private theorem box12109_12_gram16_run : box12109_12_gram15_left.bind (run row12109Orientation.signs 94 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7b276a25376b286929582a372b962a632927140316320b2769174a25376b260b2b4a2a37263724372917271324271429792b672b6b276b2857283b08250828032) = box12109_12_gram16_run64 :=
  run_from_eq row12109Orientation.signs 32 62 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7b276a25376b286929582a372b962a632927140316320b2769174a25376b260b2b4a2a37263724372917271324271429792b672b6b276b2857283b08250828032 box12109_12_gram16_run0_eq (run_from_eq row12109Orientation.signs 32 30 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7 box12109_12_gram16_run32_eq (box12109_12_gram16_run64_eq))

def box12109_12_gram16 : Tree 12 := .close 94 0xb276b27376b172b17691b321b1206120b098b1972197b296b19561956095b1a491a490a4619460b295826582b9629062a13271325132a032927140316420431095b8a9b7b3a72197b296609591a486929582a372b96290629271a04190414031431095b8a9b7b27691a460b265826082b962a1324031431076baa9b7b276a25376b286929582a372b962a632927140316320b2769174a25376b260b2b4a2a37263724372917271324271429792b672b6b276b2857283b08250828032
private theorem box12109_12_gram16_checked : box12109_12_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram16_run (by decide +kernel)

private def box12109_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram15_right.bind (run row12109Orientation.signs 29 0x63959341403143104031431095b89582b9624031431065826382a85240314310869292714031917493724372917271324271429792b6b2857283))).map Grid.toRows)
private def box12109_12_gram17_run0 : Option (Grid 12) := box12109_12_gram17_run0Rows.map Grid.ofRows
private theorem box12109_12_gram17_run0_eq : (box12109_12_gram15_right.bind (run row12109Orientation.signs 29 0x63959341403143104031431095b89582b9624031431065826382a85240314310869292714031917493724372917271324271429792b6b2857283)) = box12109_12_gram17_run0 := by decide +kernel

private theorem box12109_12_gram17_run : box12109_12_gram15_right.bind (run row12109Orientation.signs 29 0x63959341403143104031431095b89582b9624031431065826382a85240314310869292714031917493724372917271324271429792b6b2857283) = box12109_12_gram17_run0 :=
  box12109_12_gram17_run0_eq

private def box12109_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram17_run0 0 0 2 3 (33029082462117) false).map Grid.toRows)
private def box12109_12_gram17_left : Option (Grid 12) := box12109_12_gram17_leftRows.map Grid.ofRows
private theorem box12109_12_gram17_left_eq : splitChild? row12109Orientation.signs box12109_12_gram17_run0 0 0 2 3 (33029082462117) false = box12109_12_gram17_left := by decide +kernel

private def box12109_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram17_run0 0 0 2 3 (33029082462117) true).map Grid.toRows)
private def box12109_12_gram17_right : Option (Grid 12) := box12109_12_gram17_rightRows.map Grid.ofRows
private theorem box12109_12_gram17_right_eq : splitChild? row12109Orientation.signs box12109_12_gram17_run0 0 0 2 3 (33029082462117) true = box12109_12_gram17_right := by decide +kernel

private def box12109_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram17_left.bind (run row12109Orientation.signs 16 0x72b6b2857621b8a76194917472839172a8327432643271324271213063204310))).map Grid.toRows)
private def box12109_12_gram18_run0 : Option (Grid 12) := box12109_12_gram18_run0Rows.map Grid.ofRows
private theorem box12109_12_gram18_run0_eq : (box12109_12_gram17_left.bind (run row12109Orientation.signs 16 0x72b6b2857621b8a76194917472839172a8327432643271324271213063204310)) = box12109_12_gram18_run0 := by decide +kernel

private theorem box12109_12_gram18_run : box12109_12_gram17_left.bind (run row12109Orientation.signs 16 0x72b6b2857621b8a76194917472839172a8327432643271324271213063204310) = box12109_12_gram18_run0 :=
  box12109_12_gram18_run0_eq

def box12109_12_gram18 : Tree 12 := .close 16 0x72b6b2857621b8a76194917472839172a8327432643271324271213063204310
private theorem box12109_12_gram18_checked : box12109_12_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram18_run (by decide +kernel)

private def box12109_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram17_right.bind (run row12109Orientation.signs 7 0x4296649264828452927142312130))).map Grid.toRows)
private def box12109_12_gram19_run0 : Option (Grid 12) := box12109_12_gram19_run0Rows.map Grid.ofRows
private theorem box12109_12_gram19_run0_eq : (box12109_12_gram17_right.bind (run row12109Orientation.signs 7 0x4296649264828452927142312130)) = box12109_12_gram19_run0 := by decide +kernel

private theorem box12109_12_gram19_run : box12109_12_gram17_right.bind (run row12109Orientation.signs 7 0x4296649264828452927142312130) = box12109_12_gram19_run0 :=
  box12109_12_gram19_run0_eq

def box12109_12_gram19 : Tree 12 := .close 7 0x4296649264828452927142312130
private theorem box12109_12_gram19_checked : box12109_12_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram19_run (by decide +kernel)

def box12109_12_gram17 : Tree 12 := .split 29 0x63959341403143104031431095b89582b9624031431065826382a85240314310869292714031917493724372917271324271429792b6b2857283 2 3 (33029082462117) box12109_12_gram18 box12109_12_gram19
private theorem box12109_12_gram17_checked : box12109_12_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram17_run box12109_12_gram17_left_eq box12109_12_gram17_right_eq box12109_12_gram18_checked box12109_12_gram19_checked

def box12109_12_gram15 : Tree 12 := .split 6 0x4210a25351a2a13292712130 2 8 (-151714803539834) box12109_12_gram16 box12109_12_gram17
private theorem box12109_12_gram15_checked : box12109_12_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram15_run box12109_12_gram15_left_eq box12109_12_gram15_right_eq box12109_12_gram16_checked box12109_12_gram17_checked

private def box12109_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram14_right.bind (run row12109Orientation.signs 24 0xa194a174748384738492437291728452a13271329271427197214321a9b742974296917472839172b962713292712130))).map Grid.toRows)
private def box12109_12_gram20_run0 : Option (Grid 12) := box12109_12_gram20_run0Rows.map Grid.ofRows
private theorem box12109_12_gram20_run0_eq : (box12109_12_gram14_right.bind (run row12109Orientation.signs 24 0xa194a174748384738492437291728452a13271329271427197214321a9b742974296917472839172b962713292712130)) = box12109_12_gram20_run0 := by decide +kernel

private theorem box12109_12_gram20_run : box12109_12_gram14_right.bind (run row12109Orientation.signs 24 0xa194a174748384738492437291728452a13271329271427197214321a9b742974296917472839172b962713292712130) = box12109_12_gram20_run0 :=
  box12109_12_gram20_run0_eq

def box12109_12_gram20 : Tree 12 := .close 24 0xa194a174748384738492437291728452a13271329271427197214321a9b742974296917472839172b962713292712130
private theorem box12109_12_gram20_checked : box12109_12_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram20_run (by decide +kernel)

def box12109_12_gram14 : Tree 12 := .split 4 0x92b672b6b2857283 2 3 (39470003439777) box12109_12_gram15 box12109_12_gram20
private theorem box12109_12_gram14_checked : box12109_12_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram14_run box12109_12_gram14_left_eq box12109_12_gram14_right_eq box12109_12_gram15_checked box12109_12_gram20_checked

private def box12109_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram13_right.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_12_gram21_run0 : Option (Grid 12) := box12109_12_gram21_run0Rows.map Grid.ofRows
private theorem box12109_12_gram21_run0_eq : (box12109_12_gram13_right.bind (run row12109Orientation.signs 1 0x7283)) = box12109_12_gram21_run0 := by decide +kernel

private theorem box12109_12_gram21_run : box12109_12_gram13_right.bind (run row12109Orientation.signs 1 0x7283) = box12109_12_gram21_run0 :=
  box12109_12_gram21_run0_eq

private def box12109_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram21_run0 0 0 2 3 (39470003439777) false).map Grid.toRows)
private def box12109_12_gram21_left : Option (Grid 12) := box12109_12_gram21_leftRows.map Grid.ofRows
private theorem box12109_12_gram21_left_eq : splitChild? row12109Orientation.signs box12109_12_gram21_run0 0 0 2 3 (39470003439777) false = box12109_12_gram21_left := by decide +kernel

private def box12109_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram21_run0 0 0 2 3 (39470003439777) true).map Grid.toRows)
private def box12109_12_gram21_right : Option (Grid 12) := box12109_12_gram21_rightRows.map Grid.ofRows
private theorem box12109_12_gram21_right_eq : splitChild? row12109Orientation.signs box12109_12_gram21_run0 0 0 2 3 (39470003439777) true = box12109_12_gram21_right := by decide +kernel

private def box12109_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram21_left.bind (run row12109Orientation.signs 32 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a784a792b6b2854273a8324031a8404310b8a74031a8404310a032a041403143104031649774a243a24372a1329271427142a74297a387a2857283a83292712130))).map Grid.toRows)
private def box12109_12_gram22_run0 : Option (Grid 12) := box12109_12_gram22_run0Rows.map Grid.ofRows
private theorem box12109_12_gram22_run0_eq : (box12109_12_gram21_left.bind (run row12109Orientation.signs 32 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a784a792b6b2854273a8324031a8404310b8a74031a8404310a032a041403143104031649774a243a24372a1329271427142a74297a387a2857283a83292712130)) = box12109_12_gram22_run0 := by decide +kernel

private def box12109_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram22_run0.bind (run row12109Orientation.signs 32 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a7))).map Grid.toRows)
private def box12109_12_gram22_run32 : Option (Grid 12) := box12109_12_gram22_run32Rows.map Grid.ofRows
private theorem box12109_12_gram22_run32_eq : (box12109_12_gram22_run0.bind (run row12109Orientation.signs 32 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a7)) = box12109_12_gram22_run32 := by decide +kernel

private def box12109_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram22_run32.bind (run row12109Orientation.signs 15 0x7264748384734273724376b2648286724372764284324310b2a742b6b296))).map Grid.toRows)
private def box12109_12_gram22_run64 : Option (Grid 12) := box12109_12_gram22_run64Rows.map Grid.ofRows
private theorem box12109_12_gram22_run64_eq : (box12109_12_gram22_run32.bind (run row12109Orientation.signs 15 0x7264748384734273724376b2648286724372764284324310b2a742b6b296)) = box12109_12_gram22_run64 := by decide +kernel

private theorem box12109_12_gram22_run : box12109_12_gram21_left.bind (run row12109Orientation.signs 79 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a784a792b6b2854273a8324031a8404310b8a74031a8404310a032a041403143104031649774a243a24372a1329271427142a74297a387a2857283a83292712130) = box12109_12_gram22_run64 :=
  run_from_eq row12109Orientation.signs 32 47 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a784a792b6b2854273a8324031a8404310b8a74031a8404310a032a041403143104031649774a243a24372a1329271427142a74297a387a2857283a83292712130 box12109_12_gram22_run0_eq (run_from_eq row12109Orientation.signs 32 15 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a7 box12109_12_gram22_run32_eq (box12109_12_gram22_run64_eq))

def box12109_12_gram22 : Tree 12 := .close 79 0x7264748384734273724376b2648286724372764284324310b2a742b6b296b285a2859274748384738273427372438432403143104372b96240314310b4a7429674a2648243728432403192b64296b2854273b4a26482437284324310b8a784a792b6b2854273a8324031a8404310b8a74031a8404310a032a041403143104031649774a243a24372a1329271427142a74297a387a2857283a83292712130
private theorem box12109_12_gram22_checked : box12109_12_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram22_run (by decide +kernel)

private def box12109_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram21_right.bind (run row12109Orientation.signs 32 0x21b6b1a46194a174917474a264926482b17291728452713272b19271427142a7b29672a4b1a49174b4a2a13271329271427142a742979174728386929172b962713292712130))).map Grid.toRows)
private def box12109_12_gram23_run0 : Option (Grid 12) := box12109_12_gram23_run0Rows.map Grid.ofRows
private theorem box12109_12_gram23_run0_eq : (box12109_12_gram21_right.bind (run row12109Orientation.signs 32 0x21b6b1a46194a174917474a264926482b17291728452713272b19271427142a7b29672a4b1a49174b4a2a13271329271427142a742979174728386929172b962713292712130)) = box12109_12_gram23_run0 := by decide +kernel

private def box12109_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram23_run0.bind (run row12109Orientation.signs 3 0x21b6b1a46194))).map Grid.toRows)
private def box12109_12_gram23_run32 : Option (Grid 12) := box12109_12_gram23_run32Rows.map Grid.ofRows
private theorem box12109_12_gram23_run32_eq : (box12109_12_gram23_run0.bind (run row12109Orientation.signs 3 0x21b6b1a46194)) = box12109_12_gram23_run32 := by decide +kernel

private theorem box12109_12_gram23_run : box12109_12_gram21_right.bind (run row12109Orientation.signs 35 0x21b6b1a46194a174917474a264926482b17291728452713272b19271427142a7b29672a4b1a49174b4a2a13271329271427142a742979174728386929172b962713292712130) = box12109_12_gram23_run32 :=
  run_from_eq row12109Orientation.signs 32 3 0x21b6b1a46194a174917474a264926482b17291728452713272b19271427142a7b29672a4b1a49174b4a2a13271329271427142a742979174728386929172b962713292712130 box12109_12_gram23_run0_eq (box12109_12_gram23_run32_eq)

def box12109_12_gram23 : Tree 12 := .close 35 0x21b6b1a46194a174917474a264926482b17291728452713272b19271427142a7b29672a4b1a49174b4a2a13271329271427142a742979174728386929172b962713292712130
private theorem box12109_12_gram23_checked : box12109_12_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram23_run (by decide +kernel)

def box12109_12_gram21 : Tree 12 := .split 1 0x7283 2 3 (39470003439777) box12109_12_gram22 box12109_12_gram23
private theorem box12109_12_gram21_checked : box12109_12_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram21_run box12109_12_gram21_left_eq box12109_12_gram21_right_eq box12109_12_gram22_checked box12109_12_gram23_checked

def box12109_12_gram13 : Tree 12 := .split 1 0xa253 2 8 (-140339654262072) box12109_12_gram14 box12109_12_gram21
private theorem box12109_12_gram13_checked : box12109_12_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram13_run box12109_12_gram13_left_eq box12109_12_gram13_right_eq box12109_12_gram14_checked box12109_12_gram21_checked

private def box12109_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram12_right.bind (run row12109Orientation.signs 9 0x927191724271612042974296728392712130))).map Grid.toRows)
private def box12109_12_gram24_run0 : Option (Grid 12) := box12109_12_gram24_run0Rows.map Grid.ofRows
private theorem box12109_12_gram24_run0_eq : (box12109_12_gram12_right.bind (run row12109Orientation.signs 9 0x927191724271612042974296728392712130)) = box12109_12_gram24_run0 := by decide +kernel

private theorem box12109_12_gram24_run : box12109_12_gram12_right.bind (run row12109Orientation.signs 9 0x927191724271612042974296728392712130) = box12109_12_gram24_run0 :=
  box12109_12_gram24_run0_eq

private def box12109_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram24_run0 0 0 2 8 (-140339654262072) false).map Grid.toRows)
private def box12109_12_gram24_left : Option (Grid 12) := box12109_12_gram24_leftRows.map Grid.ofRows
private theorem box12109_12_gram24_left_eq : splitChild? row12109Orientation.signs box12109_12_gram24_run0 0 0 2 8 (-140339654262072) false = box12109_12_gram24_left := by decide +kernel

private def box12109_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram24_run0 0 0 2 8 (-140339654262072) true).map Grid.toRows)
private def box12109_12_gram24_right : Option (Grid 12) := box12109_12_gram24_rightRows.map Grid.ofRows
private theorem box12109_12_gram24_right_eq : splitChild? row12109Orientation.signs box12109_12_gram24_run0 0 0 2 8 (-140339654262072) true = box12109_12_gram24_right := by decide +kernel

private def box12109_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram24_left.bind (run row12109Orientation.signs 11 0x829484738453437242714321429792b672b6b2857283))).map Grid.toRows)
private def box12109_12_gram25_run0 : Option (Grid 12) := box12109_12_gram25_run0Rows.map Grid.ofRows
private theorem box12109_12_gram25_run0_eq : (box12109_12_gram24_left.bind (run row12109Orientation.signs 11 0x829484738453437242714321429792b672b6b2857283)) = box12109_12_gram25_run0 := by decide +kernel

private theorem box12109_12_gram25_run : box12109_12_gram24_left.bind (run row12109Orientation.signs 11 0x829484738453437242714321429792b672b6b2857283) = box12109_12_gram25_run0 :=
  box12109_12_gram25_run0_eq

def box12109_12_gram25 : Tree 12 := .close 11 0x829484738453437242714321429792b672b6b2857283
private theorem box12109_12_gram25_checked : box12109_12_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram25_run (by decide +kernel)

private def box12109_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram24_right.bind (run row12109Orientation.signs 4 0x6194645265828692))).map Grid.toRows)
private def box12109_12_gram26_run0 : Option (Grid 12) := box12109_12_gram26_run0Rows.map Grid.ofRows
private theorem box12109_12_gram26_run0_eq : (box12109_12_gram24_right.bind (run row12109Orientation.signs 4 0x6194645265828692)) = box12109_12_gram26_run0 := by decide +kernel

private theorem box12109_12_gram26_run : box12109_12_gram24_right.bind (run row12109Orientation.signs 4 0x6194645265828692) = box12109_12_gram26_run0 :=
  box12109_12_gram26_run0_eq

private def box12109_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram26_run0 0 0 2 3 (65233687350415) false).map Grid.toRows)
private def box12109_12_gram26_left : Option (Grid 12) := box12109_12_gram26_leftRows.map Grid.ofRows
private theorem box12109_12_gram26_left_eq : splitChild? row12109Orientation.signs box12109_12_gram26_run0 0 0 2 3 (65233687350415) false = box12109_12_gram26_left := by decide +kernel

private def box12109_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram26_run0 0 0 2 3 (65233687350415) true).map Grid.toRows)
private def box12109_12_gram26_right : Option (Grid 12) := box12109_12_gram26_rightRows.map Grid.ofRows
private theorem box12109_12_gram26_right_eq : splitChild? row12109Orientation.signs box12109_12_gram26_run0 0 0 2 3 (65233687350415) true = box12109_12_gram26_right := by decide +kernel

private def box12109_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram26_left.bind (run row12109Orientation.signs 10 0x328772b6762172b6619491726452427176212130))).map Grid.toRows)
private def box12109_12_gram27_run0 : Option (Grid 12) := box12109_12_gram27_run0Rows.map Grid.ofRows
private theorem box12109_12_gram27_run0_eq : (box12109_12_gram26_left.bind (run row12109Orientation.signs 10 0x328772b6762172b6619491726452427176212130)) = box12109_12_gram27_run0 := by decide +kernel

private theorem box12109_12_gram27_run : box12109_12_gram26_left.bind (run row12109Orientation.signs 10 0x328772b6762172b6619491726452427176212130) = box12109_12_gram27_run0 :=
  box12109_12_gram27_run0_eq

def box12109_12_gram27 : Tree 12 := .close 10 0x328772b6762172b6619491726452427176212130
private theorem box12109_12_gram27_checked : box12109_12_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram27_run (by decide +kernel)

private def box12109_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram26_right.bind (run row12109Orientation.signs 9 0x714271324271724142a772b6728376212130))).map Grid.toRows)
private def box12109_12_gram28_run0 : Option (Grid 12) := box12109_12_gram28_run0Rows.map Grid.ofRows
private theorem box12109_12_gram28_run0_eq : (box12109_12_gram26_right.bind (run row12109Orientation.signs 9 0x714271324271724142a772b6728376212130)) = box12109_12_gram28_run0 := by decide +kernel

private theorem box12109_12_gram28_run : box12109_12_gram26_right.bind (run row12109Orientation.signs 9 0x714271324271724142a772b6728376212130) = box12109_12_gram28_run0 :=
  box12109_12_gram28_run0_eq

def box12109_12_gram28 : Tree 12 := .close 9 0x714271324271724142a772b6728376212130
private theorem box12109_12_gram28_checked : box12109_12_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram28_run (by decide +kernel)

def box12109_12_gram26 : Tree 12 := .split 4 0x6194645265828692 2 3 (65233687350415) box12109_12_gram27 box12109_12_gram28
private theorem box12109_12_gram26_checked : box12109_12_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram26_run box12109_12_gram26_left_eq box12109_12_gram26_right_eq box12109_12_gram27_checked box12109_12_gram28_checked

def box12109_12_gram24 : Tree 12 := .split 9 0x927191724271612042974296728392712130 2 8 (-140339654262072) box12109_12_gram25 box12109_12_gram26
private theorem box12109_12_gram24_checked : box12109_12_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram24_run box12109_12_gram24_left_eq box12109_12_gram24_right_eq box12109_12_gram25_checked box12109_12_gram26_checked

def box12109_12_gram12 : Tree 12 := .split 3 0x92b672b6b285 2 3 (52351845395096) box12109_12_gram13 box12109_12_gram24
private theorem box12109_12_gram12_checked : box12109_12_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram12_run box12109_12_gram12_left_eq box12109_12_gram12_right_eq box12109_12_gram13_checked box12109_12_gram24_checked

def box12109_12_gram2 : Tree 12 := .split 1 0x7283 2 8 (-163089952817595) box12109_12_gram3 box12109_12_gram12
private theorem box12109_12_gram2_checked : box12109_12_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram2_run box12109_12_gram2_left_eq box12109_12_gram2_right_eq box12109_12_gram3_checked box12109_12_gram12_checked

private def box12109_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram1_right.bind (run row12109Orientation.signs 32 0xb195b17295b872b6b296b1a4b1947283b4a29582b962a142514292714271823176212130612032104297b296619472839172b962a1328132513292712130321092b672b6b285a2857283425382312130))).map Grid.toRows)
private def box12109_12_gram29_run0 : Option (Grid 12) := box12109_12_gram29_run0Rows.map Grid.ofRows
private theorem box12109_12_gram29_run0_eq : (box12109_12_gram1_right.bind (run row12109Orientation.signs 32 0xb195b17295b872b6b296b1a4b1947283b4a29582b962a142514292714271823176212130612032104297b296619472839172b962a1328132513292712130321092b672b6b285a2857283425382312130)) = box12109_12_gram29_run0 := by decide +kernel

private def box12109_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram29_run0.bind (run row12109Orientation.signs 8 0xb195b17295b872b6b296b1a4b1947283))).map Grid.toRows)
private def box12109_12_gram29_run32 : Option (Grid 12) := box12109_12_gram29_run32Rows.map Grid.ofRows
private theorem box12109_12_gram29_run32_eq : (box12109_12_gram29_run0.bind (run row12109Orientation.signs 8 0xb195b17295b872b6b296b1a4b1947283)) = box12109_12_gram29_run32 := by decide +kernel

private theorem box12109_12_gram29_run : box12109_12_gram1_right.bind (run row12109Orientation.signs 40 0xb195b17295b872b6b296b1a4b1947283b4a29582b962a142514292714271823176212130612032104297b296619472839172b962a1328132513292712130321092b672b6b285a2857283425382312130) = box12109_12_gram29_run32 :=
  run_from_eq row12109Orientation.signs 32 8 0xb195b17295b872b6b296b1a4b1947283b4a29582b962a142514292714271823176212130612032104297b296619472839172b962a1328132513292712130321092b672b6b285a2857283425382312130 box12109_12_gram29_run0_eq (box12109_12_gram29_run32_eq)

def box12109_12_gram29 : Tree 12 := .close 40 0xb195b17295b872b6b296b1a4b1947283b4a29582b962a142514292714271823176212130612032104297b296619472839172b962a1328132513292712130321092b672b6b285a2857283425382312130
private theorem box12109_12_gram29_checked : box12109_12_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram29_run (by decide +kernel)

def box12109_12_gram1 : Tree 12 := .split 1 0x3280 2 3 (78115529305735) box12109_12_gram2 box12109_12_gram29
theorem box12109_12_gram1_checked : box12109_12_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram1_run box12109_12_gram1_left_eq box12109_12_gram1_right_eq box12109_12_gram2_checked box12109_12_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
