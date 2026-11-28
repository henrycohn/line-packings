module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.Bounds

/-! # Gram checks for row 12109 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12109_14_gram2_run : box12109_14_gram1_left.bind (run row12109Orientation.signs 0 0x0) = box12109_14_gram1_left :=
  run_from_zero row12109Orientation.signs 0 box12109_14_gram1_left

private def box12109_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram1_left 0 0 2 8 (-164191656871557) false).map Grid.toRows)
private def box12109_14_gram2_left : Option (Grid 12) := box12109_14_gram2_leftRows.map Grid.ofRows
private theorem box12109_14_gram2_left_eq : splitChild? row12109Orientation.signs box12109_14_gram1_left 0 0 2 8 (-164191656871557) false = box12109_14_gram2_left := by decide +kernel

private def box12109_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram1_left 0 0 2 8 (-164191656871557) true).map Grid.toRows)
private def box12109_14_gram2_right : Option (Grid 12) := box12109_14_gram2_rightRows.map Grid.ofRows
private theorem box12109_14_gram2_right_eq : splitChild? row12109Orientation.signs box12109_14_gram1_left 0 0 2 8 (-164191656871557) true = box12109_14_gram2_right := by decide +kernel

private theorem box12109_14_gram3_run : box12109_14_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_14_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_14_gram2_left

private def box12109_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram2_left 0 0 2 8 (-182696471377076) false).map Grid.toRows)
private def box12109_14_gram3_left : Option (Grid 12) := box12109_14_gram3_leftRows.map Grid.ofRows
private theorem box12109_14_gram3_left_eq : splitChild? row12109Orientation.signs box12109_14_gram2_left 0 0 2 8 (-182696471377076) false = box12109_14_gram3_left := by decide +kernel

private def box12109_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram2_left 0 0 2 8 (-182696471377076) true).map Grid.toRows)
private def box12109_14_gram3_right : Option (Grid 12) := box12109_14_gram3_rightRows.map Grid.ofRows
private theorem box12109_14_gram3_right_eq : splitChild? row12109Orientation.signs box12109_14_gram2_left 0 0 2 8 (-182696471377076) true = box12109_14_gram3_right := by decide +kernel

private def box12109_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram3_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_14_gram4_run0 : Option (Grid 12) := box12109_14_gram4_run0Rows.map Grid.ofRows
private theorem box12109_14_gram4_run0_eq : (box12109_14_gram3_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_14_gram4_run0 := by decide +kernel

private theorem box12109_14_gram4_run : box12109_14_gram3_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_14_gram4_run0 :=
  box12109_14_gram4_run0_eq

def box12109_14_gram4 : Tree 12 := .close 1 0x8120
private theorem box12109_14_gram4_checked : box12109_14_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram4_run (by decide +kernel)

private def box12109_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram3_right.bind (run row12109Orientation.signs 18 0x7283a253a3723280803232807283a25380323280803232808032328072b6b28580323280))).map Grid.toRows)
private def box12109_14_gram5_run0 : Option (Grid 12) := box12109_14_gram5_run0Rows.map Grid.ofRows
private theorem box12109_14_gram5_run0_eq : (box12109_14_gram3_right.bind (run row12109Orientation.signs 18 0x7283a253a3723280803232807283a25380323280803232808032328072b6b28580323280)) = box12109_14_gram5_run0 := by decide +kernel

private theorem box12109_14_gram5_run : box12109_14_gram3_right.bind (run row12109Orientation.signs 18 0x7283a253a3723280803232807283a25380323280803232808032328072b6b28580323280) = box12109_14_gram5_run0 :=
  box12109_14_gram5_run0_eq

private def box12109_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram5_run0 0 0 2 3 (39756640869429) false).map Grid.toRows)
private def box12109_14_gram5_left : Option (Grid 12) := box12109_14_gram5_leftRows.map Grid.ofRows
private theorem box12109_14_gram5_left_eq : splitChild? row12109Orientation.signs box12109_14_gram5_run0 0 0 2 3 (39756640869429) false = box12109_14_gram5_left := by decide +kernel

private def box12109_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram5_run0 0 0 2 3 (39756640869429) true).map Grid.toRows)
private def box12109_14_gram5_right : Option (Grid 12) := box12109_14_gram5_rightRows.map Grid.ofRows
private theorem box12109_14_gram5_right_eq : splitChild? row12109Orientation.signs box12109_14_gram5_run0 0 0 2 3 (39756640869429) true = box12109_14_gram5_right := by decide +kernel

private def box12109_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram5_left.bind (run row12109Orientation.signs 32 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276b285a25376b2a372a832b8a772b6b276b285a25376b2a372a832927142714071b8a7b2769174a25376b2a372a83271327032b2767283a25376b25382a3722130))).map Grid.toRows)
private def box12109_14_gram6_run0 : Option (Grid 12) := box12109_14_gram6_run0Rows.map Grid.ofRows
private theorem box12109_14_gram6_run0_eq : (box12109_14_gram5_left.bind (run row12109Orientation.signs 32 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276b285a25376b2a372a832b8a772b6b276b285a25376b2a372a832927142714071b8a7b2769174a25376b2a372a83271327032b2767283a25376b25382a3722130)) = box12109_14_gram6_run0 := by decide +kernel

private def box12109_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram6_run0.bind (run row12109Orientation.signs 32 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276))).map Grid.toRows)
private def box12109_14_gram6_run32 : Option (Grid 12) := box12109_14_gram6_run32Rows.map Grid.ofRows
private theorem box12109_14_gram6_run32_eq : (box12109_14_gram6_run0.bind (run row12109Orientation.signs 32 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276)) = box12109_14_gram6_run32 := by decide +kernel

private def box12109_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram6_run32.bind (run row12109Orientation.signs 32 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a253))).map Grid.toRows)
private def box12109_14_gram6_run64 : Option (Grid 12) := box12109_14_gram6_run64Rows.map Grid.ofRows
private theorem box12109_14_gram6_run64_eq : (box12109_14_gram6_run32.bind (run row12109Orientation.signs 32 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a253)) = box12109_14_gram6_run64 := by decide +kernel

private def box12109_14_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram6_run64.bind (run row12109Orientation.signs 13 0xa194a983a873a37291729362a342a83272616321432176baa6b7))).map Grid.toRows)
private def box12109_14_gram6_run96 : Option (Grid 12) := box12109_14_gram6_run96Rows.map Grid.ofRows
private theorem box12109_14_gram6_run96_eq : (box12109_14_gram6_run64.bind (run row12109Orientation.signs 13 0xa194a983a873a37291729362a342a83272616321432176baa6b7)) = box12109_14_gram6_run96 := by decide +kernel

private theorem box12109_14_gram6_run : box12109_14_gram5_left.bind (run row12109Orientation.signs 109 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276b285a25376b2a372a832b8a772b6b276b285a25376b2a372a832927142714071b8a7b2769174a25376b2a372a83271327032b2767283a25376b25382a3722130) = box12109_14_gram6_run96 :=
  run_from_eq row12109Orientation.signs 32 77 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276b285a25376b2a372a832b8a772b6b276b285a25376b2a372a832927142714071b8a7b2769174a25376b2a372a83271327032b2767283a25376b25382a3722130 box12109_14_gram6_run0_eq (run_from_eq row12109Orientation.signs 32 45 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276 box12109_14_gram6_run32_eq (run_from_eq row12109Orientation.signs 32 13 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a253 box12109_14_gram6_run64_eq (box12109_14_gram6_run96_eq)))

def box12109_14_gram6 : Tree 12 := .close 109 0xa194a983a873a37291729362a342a83272616321432176baa6b742976197219772b692769176b2859174a25363b26172a632a1329271427176baa6b7b8a7b3a7a37263729172a832a632713276baa6b772b6b28561949174a25376b26472a3726372a6326432713242714310b8a7429772b6b276b285a25376b2a3726372a832b8a772b6b276b285a25376b2a3729172a8326120b8a772b6b276b285a25376b2a372a832b8a772b6b276b285a25376b2a372a832927142714071b8a7b2769174a25376b2a372a83271327032b2767283a25376b25382a3722130
private theorem box12109_14_gram6_checked : box12109_14_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram6_run (by decide +kernel)

private def box12109_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram5_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_14_gram7_run0 : Option (Grid 12) := box12109_14_gram7_run0Rows.map Grid.ofRows
private theorem box12109_14_gram7_run0_eq : (box12109_14_gram5_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_14_gram7_run0 := by decide +kernel

private theorem box12109_14_gram7_run : box12109_14_gram5_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_14_gram7_run0 :=
  box12109_14_gram7_run0_eq

def box12109_14_gram7 : Tree 12 := .close 1 0x8032
private theorem box12109_14_gram7_checked : box12109_14_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram7_run (by decide +kernel)

def box12109_14_gram5 : Tree 12 := .split 18 0x7283a253a3723280803232807283a25380323280803232808032328072b6b28580323280 2 3 (39756640869429) box12109_14_gram6 box12109_14_gram7
private theorem box12109_14_gram5_checked : box12109_14_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram5_run box12109_14_gram5_left_eq box12109_14_gram5_right_eq box12109_14_gram6_checked box12109_14_gram7_checked

def box12109_14_gram3 : Tree 12 := .split 0 0x0 2 8 (-182696471377076) box12109_14_gram4 box12109_14_gram5
private theorem box12109_14_gram3_checked : box12109_14_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram3_run box12109_14_gram3_left_eq box12109_14_gram3_right_eq box12109_14_gram4_checked box12109_14_gram5_checked

private def box12109_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram2_right.bind (run row12109Orientation.signs 2 0x72b6b285))).map Grid.toRows)
private def box12109_14_gram8_run0 : Option (Grid 12) := box12109_14_gram8_run0Rows.map Grid.ofRows
private theorem box12109_14_gram8_run0_eq : (box12109_14_gram2_right.bind (run row12109Orientation.signs 2 0x72b6b285)) = box12109_14_gram8_run0 := by decide +kernel

private theorem box12109_14_gram8_run : box12109_14_gram2_right.bind (run row12109Orientation.signs 2 0x72b6b285) = box12109_14_gram8_run0 :=
  box12109_14_gram8_run0_eq

private def box12109_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram8_run0 0 0 2 3 (53423108774652) false).map Grid.toRows)
private def box12109_14_gram8_left : Option (Grid 12) := box12109_14_gram8_leftRows.map Grid.ofRows
private theorem box12109_14_gram8_left_eq : splitChild? row12109Orientation.signs box12109_14_gram8_run0 0 0 2 3 (53423108774652) false = box12109_14_gram8_left := by decide +kernel

private def box12109_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram8_run0 0 0 2 3 (53423108774652) true).map Grid.toRows)
private def box12109_14_gram8_right : Option (Grid 12) := box12109_14_gram8_rightRows.map Grid.ofRows
private theorem box12109_14_gram8_right_eq : splitChild? row12109Orientation.signs box12109_14_gram8_run0 0 0 2 3 (53423108774652) true = box12109_14_gram8_right := by decide +kernel

private def box12109_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram8_left.bind (run row12109Orientation.signs 2 0x7283a253))).map Grid.toRows)
private def box12109_14_gram9_run0 : Option (Grid 12) := box12109_14_gram9_run0Rows.map Grid.ofRows
private theorem box12109_14_gram9_run0_eq : (box12109_14_gram8_left.bind (run row12109Orientation.signs 2 0x7283a253)) = box12109_14_gram9_run0 := by decide +kernel

private theorem box12109_14_gram9_run : box12109_14_gram8_left.bind (run row12109Orientation.signs 2 0x7283a253) = box12109_14_gram9_run0 :=
  box12109_14_gram9_run0_eq

private def box12109_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram9_run0 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box12109_14_gram9_left : Option (Grid 12) := box12109_14_gram9_leftRows.map Grid.ofRows
private theorem box12109_14_gram9_left_eq : splitChild? row12109Orientation.signs box12109_14_gram9_run0 0 0 2 8 (-141622774436083) false = box12109_14_gram9_left := by decide +kernel

private def box12109_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram9_run0 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box12109_14_gram9_right : Option (Grid 12) := box12109_14_gram9_rightRows.map Grid.ofRows
private theorem box12109_14_gram9_right_eq : splitChild? row12109Orientation.signs box12109_14_gram9_run0 0 0 2 8 (-141622774436083) true = box12109_14_gram9_right := by decide +kernel

private def box12109_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram9_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283))).map Grid.toRows)
private def box12109_14_gram10_run0 : Option (Grid 12) := box12109_14_gram10_run0Rows.map Grid.ofRows
private theorem box12109_14_gram10_run0_eq : (box12109_14_gram9_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283)) = box12109_14_gram10_run0 := by decide +kernel

private theorem box12109_14_gram10_run : box12109_14_gram9_left.bind (run row12109Orientation.signs 4 0x92b672b6b2857283) = box12109_14_gram10_run0 :=
  box12109_14_gram10_run0_eq

private def box12109_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram10_run0 0 0 2 3 (41100735516681) false).map Grid.toRows)
private def box12109_14_gram10_left : Option (Grid 12) := box12109_14_gram10_leftRows.map Grid.ofRows
private theorem box12109_14_gram10_left_eq : splitChild? row12109Orientation.signs box12109_14_gram10_run0 0 0 2 3 (41100735516681) false = box12109_14_gram10_left := by decide +kernel

private def box12109_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram10_run0 0 0 2 3 (41100735516681) true).map Grid.toRows)
private def box12109_14_gram10_right : Option (Grid 12) := box12109_14_gram10_rightRows.map Grid.ofRows
private theorem box12109_14_gram10_right_eq : splitChild? row12109Orientation.signs box12109_14_gram10_run0 0 0 2 3 (41100735516681) true = box12109_14_gram10_right := by decide +kernel

private def box12109_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram10_left.bind (run row12109Orientation.signs 4 0x421051a292712130))).map Grid.toRows)
private def box12109_14_gram11_run0 : Option (Grid 12) := box12109_14_gram11_run0Rows.map Grid.ofRows
private theorem box12109_14_gram11_run0_eq : (box12109_14_gram10_left.bind (run row12109Orientation.signs 4 0x421051a292712130)) = box12109_14_gram11_run0 := by decide +kernel

private theorem box12109_14_gram11_run : box12109_14_gram10_left.bind (run row12109Orientation.signs 4 0x421051a292712130) = box12109_14_gram11_run0 :=
  box12109_14_gram11_run0_eq

private def box12109_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram11_run0 0 0 2 8 (-152907215653820) false).map Grid.toRows)
private def box12109_14_gram11_left : Option (Grid 12) := box12109_14_gram11_leftRows.map Grid.ofRows
private theorem box12109_14_gram11_left_eq : splitChild? row12109Orientation.signs box12109_14_gram11_run0 0 0 2 8 (-152907215653820) false = box12109_14_gram11_left := by decide +kernel

private def box12109_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram11_run0 0 0 2 8 (-152907215653820) true).map Grid.toRows)
private def box12109_14_gram11_right : Option (Grid 12) := box12109_14_gram11_rightRows.map Grid.ofRows
private theorem box12109_14_gram11_right_eq : splitChild? row12109Orientation.signs box12109_14_gram11_run0 0 0 2 8 (-152907215653820) true = box12109_14_gram11_right := by decide +kernel

private def box12109_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram11_left.bind (run row12109Orientation.signs 14 0x632060b2b082a372637243724271429792b672b6b276b28572836582))).map Grid.toRows)
private def box12109_14_gram12_run0 : Option (Grid 12) := box12109_14_gram12_run0Rows.map Grid.ofRows
private theorem box12109_14_gram12_run0_eq : (box12109_14_gram11_left.bind (run row12109Orientation.signs 14 0x632060b2b082a372637243724271429792b672b6b276b28572836582)) = box12109_14_gram12_run0 := by decide +kernel

private theorem box12109_14_gram12_run : box12109_14_gram11_left.bind (run row12109Orientation.signs 14 0x632060b2b082a372637243724271429792b672b6b276b28572836582) = box12109_14_gram12_run0 :=
  box12109_14_gram12_run0_eq

private def box12109_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram12_run0 0 0 2 3 (34939548887695) false).map Grid.toRows)
private def box12109_14_gram12_left : Option (Grid 12) := box12109_14_gram12_leftRows.map Grid.ofRows
private theorem box12109_14_gram12_left_eq : splitChild? row12109Orientation.signs box12109_14_gram12_run0 0 0 2 3 (34939548887695) false = box12109_14_gram12_left := by decide +kernel

private def box12109_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram12_run0 0 0 2 3 (34939548887695) true).map Grid.toRows)
private def box12109_14_gram12_right : Option (Grid 12) := box12109_14_gram12_rightRows.map Grid.ofRows
private theorem box12109_14_gram12_right_eq : splitChild? row12109Orientation.signs box12109_14_gram12_run0 0 0 2 3 (34939548887695) true = box12109_14_gram12_right := by decide +kernel

private def box12109_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram12_left.bind (run row12109Orientation.signs 32 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276a25386926382b372a372b962a6329271403163206120431076bab2769174a2538692a37263729172a63271329271427191747283a253a3729172713240312130))).map Grid.toRows)
private def box12109_14_gram13_run0 : Option (Grid 12) := box12109_14_gram13_run0Rows.map Grid.ofRows
private theorem box12109_14_gram13_run0_eq : (box12109_14_gram12_left.bind (run row12109Orientation.signs 32 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276a25386926382b372a372b962a6329271403163206120431076bab2769174a2538692a37263729172a63271329271427191747283a253a3729172713240312130)) = box12109_14_gram13_run0 := by decide +kernel

private def box12109_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram13_run0.bind (run row12109Orientation.signs 32 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276))).map Grid.toRows)
private def box12109_14_gram13_run32 : Option (Grid 12) := box12109_14_gram13_run32Rows.map Grid.ofRows
private theorem box12109_14_gram13_run32_eq : (box12109_14_gram13_run0.bind (run row12109Orientation.signs 32 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276)) = box12109_14_gram13_run32 := by decide +kernel

private def box12109_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram13_run32.bind (run row12109Orientation.signs 4 0x72b6729676919271))).map Grid.toRows)
private def box12109_14_gram13_run64 : Option (Grid 12) := box12109_14_gram13_run64Rows.map Grid.ofRows
private theorem box12109_14_gram13_run64_eq : (box12109_14_gram13_run32.bind (run row12109Orientation.signs 4 0x72b6729676919271)) = box12109_14_gram13_run64 := by decide +kernel

private theorem box12109_14_gram13_run : box12109_14_gram12_left.bind (run row12109Orientation.signs 68 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276a25386926382b372a372b962a6329271403163206120431076bab2769174a2538692a37263729172a63271329271427191747283a253a3729172713240312130) = box12109_14_gram13_run64 :=
  run_from_eq row12109Orientation.signs 32 36 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276a25386926382b372a372b962a6329271403163206120431076bab2769174a2538692a37263729172a63271329271427191747283a253a3729172713240312130 box12109_14_gram13_run0_eq (run_from_eq row12109Orientation.signs 32 4 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276 box12109_14_gram13_run32_eq (box12109_14_gram13_run64_eq))

def box12109_14_gram13 : Tree 12 := .close 68 0x72b672967691927176baa6b791a461946432a1326132431076baa9b7a6b791a463b263726172b962a632927176baa9b7a6b7b3a7b27691a46382a372b962a632a13276baa9b7b276a25386926382b372a372b962a6329271403163206120431076bab2769174a2538692a37263729172a63271329271427191747283a253a3729172713240312130
private theorem box12109_14_gram13_checked : box12109_14_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram13_run (by decide +kernel)

private def box12109_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram12_right.bind (run row12109Orientation.signs 16 0xb172b162b261b1a461949174b4a2917261526432a13271325132423143212130))).map Grid.toRows)
private def box12109_14_gram14_run0 : Option (Grid 12) := box12109_14_gram14_run0Rows.map Grid.ofRows
private theorem box12109_14_gram14_run0_eq : (box12109_14_gram12_right.bind (run row12109Orientation.signs 16 0xb172b162b261b1a461949174b4a2917261526432a13271325132423143212130)) = box12109_14_gram14_run0 := by decide +kernel

private theorem box12109_14_gram14_run : box12109_14_gram12_right.bind (run row12109Orientation.signs 16 0xb172b162b261b1a461949174b4a2917261526432a13271325132423143212130) = box12109_14_gram14_run0 :=
  box12109_14_gram14_run0_eq

def box12109_14_gram14 : Tree 12 := .close 16 0xb172b162b261b1a461949174b4a2917261526432a13271325132423143212130
private theorem box12109_14_gram14_checked : box12109_14_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram14_run (by decide +kernel)

def box12109_14_gram12 : Tree 12 := .split 14 0x632060b2b082a372637243724271429792b672b6b276b28572836582 2 3 (34939548887695) box12109_14_gram13 box12109_14_gram14
private theorem box12109_14_gram12_checked : box12109_14_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram12_run box12109_14_gram12_left_eq box12109_14_gram12_right_eq box12109_14_gram13_checked box12109_14_gram14_checked

private def box12109_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram11_right.bind (run row12109Orientation.signs 7 0xa3729174a253713292b6b2857283))).map Grid.toRows)
private def box12109_14_gram15_run0 : Option (Grid 12) := box12109_14_gram15_run0Rows.map Grid.ofRows
private theorem box12109_14_gram15_run0_eq : (box12109_14_gram11_right.bind (run row12109Orientation.signs 7 0xa3729174a253713292b6b2857283)) = box12109_14_gram15_run0 := by decide +kernel

private theorem box12109_14_gram15_run : box12109_14_gram11_right.bind (run row12109Orientation.signs 7 0xa3729174a253713292b6b2857283) = box12109_14_gram15_run0 :=
  box12109_14_gram15_run0_eq

private def box12109_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram15_run0 0 0 2 3 (34939548887695) false).map Grid.toRows)
private def box12109_14_gram15_left : Option (Grid 12) := box12109_14_gram15_leftRows.map Grid.ofRows
private theorem box12109_14_gram15_left_eq : splitChild? row12109Orientation.signs box12109_14_gram15_run0 0 0 2 3 (34939548887695) false = box12109_14_gram15_left := by decide +kernel

private def box12109_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram15_run0 0 0 2 3 (34939548887695) true).map Grid.toRows)
private def box12109_14_gram15_right : Option (Grid 12) := box12109_14_gram15_rightRows.map Grid.ofRows
private theorem box12109_14_gram15_right_eq : splitChild? row12109Orientation.signs box12109_14_gram15_run0 0 0 2 3 (34939548887695) true = box12109_14_gram15_right := by decide +kernel

private def box12109_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram15_left.bind (run row12109Orientation.signs 24 0x72b6b2857621b8a7619491746472a83276b26482a372917271324271421084ba4297a28572838692a832713292712130))).map Grid.toRows)
private def box12109_14_gram16_run0 : Option (Grid 12) := box12109_14_gram16_run0Rows.map Grid.ofRows
private theorem box12109_14_gram16_run0_eq : (box12109_14_gram15_left.bind (run row12109Orientation.signs 24 0x72b6b2857621b8a7619491746472a83276b26482a372917271324271421084ba4297a28572838692a832713292712130)) = box12109_14_gram16_run0 := by decide +kernel

private theorem box12109_14_gram16_run : box12109_14_gram15_left.bind (run row12109Orientation.signs 24 0x72b6b2857621b8a7619491746472a83276b26482a372917271324271421084ba4297a28572838692a832713292712130) = box12109_14_gram16_run0 :=
  box12109_14_gram16_run0_eq

def box12109_14_gram16 : Tree 12 := .close 24 0x72b6b2857621b8a7619491746472a83276b26482a372917271324271421084ba4297a28572838692a832713292712130
private theorem box12109_14_gram16_checked : box12109_14_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram16_run (by decide +kernel)

private def box12109_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram15_right.bind (run row12109Orientation.signs 11 0x72b6b286869292717621619491747283917271322130))).map Grid.toRows)
private def box12109_14_gram17_run0 : Option (Grid 12) := box12109_14_gram17_run0Rows.map Grid.ofRows
private theorem box12109_14_gram17_run0_eq : (box12109_14_gram15_right.bind (run row12109Orientation.signs 11 0x72b6b286869292717621619491747283917271322130)) = box12109_14_gram17_run0 := by decide +kernel

private theorem box12109_14_gram17_run : box12109_14_gram15_right.bind (run row12109Orientation.signs 11 0x72b6b286869292717621619491747283917271322130) = box12109_14_gram17_run0 :=
  box12109_14_gram17_run0_eq

def box12109_14_gram17 : Tree 12 := .close 11 0x72b6b286869292717621619491747283917271322130
private theorem box12109_14_gram17_checked : box12109_14_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram17_run (by decide +kernel)

def box12109_14_gram15 : Tree 12 := .split 7 0xa3729174a253713292b6b2857283 2 3 (34939548887695) box12109_14_gram16 box12109_14_gram17
private theorem box12109_14_gram15_checked : box12109_14_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram15_run box12109_14_gram15_left_eq box12109_14_gram15_right_eq box12109_14_gram16_checked box12109_14_gram17_checked

def box12109_14_gram11 : Tree 12 := .split 4 0x421051a292712130 2 8 (-152907215653820) box12109_14_gram12 box12109_14_gram15
private theorem box12109_14_gram11_checked : box12109_14_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram11_run box12109_14_gram11_left_eq box12109_14_gram11_right_eq box12109_14_gram12_checked box12109_14_gram15_checked

private def box12109_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram10_right.bind (run row12109Orientation.signs 27 0x21b7b19772b6b1a4a194b4a2b9627621a9b7b296619491749172b962a1327132927142714297b296917472839172b962713292712130))).map Grid.toRows)
private def box12109_14_gram18_run0 : Option (Grid 12) := box12109_14_gram18_run0Rows.map Grid.ofRows
private theorem box12109_14_gram18_run0_eq : (box12109_14_gram10_right.bind (run row12109Orientation.signs 27 0x21b7b19772b6b1a4a194b4a2b9627621a9b7b296619491749172b962a1327132927142714297b296917472839172b962713292712130)) = box12109_14_gram18_run0 := by decide +kernel

private theorem box12109_14_gram18_run : box12109_14_gram10_right.bind (run row12109Orientation.signs 27 0x21b7b19772b6b1a4a194b4a2b9627621a9b7b296619491749172b962a1327132927142714297b296917472839172b962713292712130) = box12109_14_gram18_run0 :=
  box12109_14_gram18_run0_eq

def box12109_14_gram18 : Tree 12 := .close 27 0x21b7b19772b6b1a4a194b4a2b9627621a9b7b296619491749172b962a1327132927142714297b296917472839172b962713292712130
private theorem box12109_14_gram18_checked : box12109_14_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram18_run (by decide +kernel)

def box12109_14_gram10 : Tree 12 := .split 4 0x92b672b6b2857283 2 3 (41100735516681) box12109_14_gram11 box12109_14_gram18
private theorem box12109_14_gram10_checked : box12109_14_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram10_run box12109_14_gram10_left_eq box12109_14_gram10_right_eq box12109_14_gram11_checked box12109_14_gram18_checked

private def box12109_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram9_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_14_gram19_run0 : Option (Grid 12) := box12109_14_gram19_run0Rows.map Grid.ofRows
private theorem box12109_14_gram19_run0_eq : (box12109_14_gram9_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_14_gram19_run0 := by decide +kernel

private theorem box12109_14_gram19_run : box12109_14_gram9_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_14_gram19_run0 :=
  box12109_14_gram19_run0_eq

private def box12109_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram19_run0 0 0 2 3 (41100735516681) false).map Grid.toRows)
private def box12109_14_gram19_left : Option (Grid 12) := box12109_14_gram19_leftRows.map Grid.ofRows
private theorem box12109_14_gram19_left_eq : splitChild? row12109Orientation.signs box12109_14_gram19_run0 0 0 2 3 (41100735516681) false = box12109_14_gram19_left := by decide +kernel

private def box12109_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram19_run0 0 0 2 3 (41100735516681) true).map Grid.toRows)
private def box12109_14_gram19_right : Option (Grid 12) := box12109_14_gram19_rightRows.map Grid.ofRows
private theorem box12109_14_gram19_right_eq : splitChild? row12109Orientation.signs box12109_14_gram19_run0 0 0 2 3 (41100735516681) true = box12109_14_gram19_right := by decide +kernel

private def box12109_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram19_left.bind (run row12109Orientation.signs 16 0x4031431040314310403143104031437242714297927142a7728351a2a1322130))).map Grid.toRows)
private def box12109_14_gram20_run0 : Option (Grid 12) := box12109_14_gram20_run0Rows.map Grid.ofRows
private theorem box12109_14_gram20_run0_eq : (box12109_14_gram19_left.bind (run row12109Orientation.signs 16 0x4031431040314310403143104031437242714297927142a7728351a2a1322130)) = box12109_14_gram20_run0 := by decide +kernel

private theorem box12109_14_gram20_run : box12109_14_gram19_left.bind (run row12109Orientation.signs 16 0x4031431040314310403143104031437242714297927142a7728351a2a1322130) = box12109_14_gram20_run0 :=
  box12109_14_gram20_run0_eq

private def box12109_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram20_run0 0 0 2 8 (-130338333218346) false).map Grid.toRows)
private def box12109_14_gram20_left : Option (Grid 12) := box12109_14_gram20_leftRows.map Grid.ofRows
private theorem box12109_14_gram20_left_eq : splitChild? row12109Orientation.signs box12109_14_gram20_run0 0 0 2 8 (-130338333218346) false = box12109_14_gram20_left := by decide +kernel

private def box12109_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram20_run0 0 0 2 8 (-130338333218346) true).map Grid.toRows)
private def box12109_14_gram20_right : Option (Grid 12) := box12109_14_gram20_rightRows.map Grid.ofRows
private theorem box12109_14_gram20_right_eq : splitChild? row12109Orientation.signs box12109_14_gram20_run0 0 0 2 8 (-130338333218346) true = box12109_14_gram20_right := by decide +kernel

private def box12109_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram20_left.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497a2859174b4a274a2a3724372a852a832a132427140314310a2858073a37243726152a83271325132703242714031431042a7a387a28572836582a83240314310))).map Grid.toRows)
private def box12109_14_gram21_run0 : Option (Grid 12) := box12109_14_gram21_run0Rows.map Grid.ofRows
private theorem box12109_14_gram21_run0_eq : (box12109_14_gram20_left.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497a2859174b4a274a2a3724372a852a832a132427140314310a2858073a37243726152a83271325132703242714031431042a7a387a28572836582a83240314310)) = box12109_14_gram21_run0 := by decide +kernel

private def box12109_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram21_run0.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497))).map Grid.toRows)
private def box12109_14_gram21_run32 : Option (Grid 12) := box12109_14_gram21_run32Rows.map Grid.ofRows
private theorem box12109_14_gram21_run32_eq : (box12109_14_gram21_run0.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497)) = box12109_14_gram21_run32 := by decide +kernel

private def box12109_14_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram21_run32.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a3724372))).map Grid.toRows)
private def box12109_14_gram21_run64 : Option (Grid 12) := box12109_14_gram21_run64Rows.map Grid.ofRows
private theorem box12109_14_gram21_run64_eq : (box12109_14_gram21_run32.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a3724372)) = box12109_14_gram21_run64 := by decide +kernel

private def box12109_14_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram21_run64.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285))).map Grid.toRows)
private def box12109_14_gram21_run96 : Option (Grid 12) := box12109_14_gram21_run96Rows.map Grid.ofRows
private theorem box12109_14_gram21_run96_eq : (box12109_14_gram21_run64.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285)) = box12109_14_gram21_run96 := by decide +kernel

private def box12109_14_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram21_run96.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b2858473427372437043))).map Grid.toRows)
private def box12109_14_gram21_run128 : Option (Grid 12) := box12109_14_gram21_run128Rows.map Grid.ofRows
private theorem box12109_14_gram21_run128_eq : (box12109_14_gram21_run96.bind (run row12109Orientation.signs 32 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b2858473427372437043)) = box12109_14_gram21_run128 := by decide +kernel

private def box12109_14_gram21_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram21_run128.bind (run row12109Orientation.signs 7 0xb4a7a38792b642b6b285a285b1a4))).map Grid.toRows)
private def box12109_14_gram21_run160 : Option (Grid 12) := box12109_14_gram21_run160Rows.map Grid.ofRows
private theorem box12109_14_gram21_run160_eq : (box12109_14_gram21_run128.bind (run row12109Orientation.signs 7 0xb4a7a38792b642b6b285a285b1a4)) = box12109_14_gram21_run160 := by decide +kernel

private theorem box12109_14_gram21_run : box12109_14_gram20_left.bind (run row12109Orientation.signs 167 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497a2859174b4a274a2a3724372a852a832a132427140314310a2858073a37243726152a83271325132703242714031431042a7a387a28572836582a83240314310) = box12109_14_gram21_run160 :=
  run_from_eq row12109Orientation.signs 32 135 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497a2859174b4a274a2a3724372a852a832a132427140314310a2858073a37243726152a83271325132703242714031431042a7a387a28572836582a83240314310 box12109_14_gram21_run0_eq (run_from_eq row12109Orientation.signs 32 103 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497 box12109_14_gram21_run32_eq (run_from_eq row12109Orientation.signs 32 71 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a3724372 box12109_14_gram21_run64_eq (run_from_eq row12109Orientation.signs 32 39 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285 box12109_14_gram21_run96_eq (run_from_eq row12109Orientation.signs 32 7 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b2858473427372437043 box12109_14_gram21_run128_eq (box12109_14_gram21_run160_eq)))))

private def box12109_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram21_run160 0 0 2 3 (34939548887695) false).map Grid.toRows)
private def box12109_14_gram21_left : Option (Grid 12) := box12109_14_gram21_leftRows.map Grid.ofRows
private theorem box12109_14_gram21_left_eq : splitChild? row12109Orientation.signs box12109_14_gram21_run160 0 0 2 3 (34939548887695) false = box12109_14_gram21_left := by decide +kernel

private def box12109_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram21_run160 0 0 2 3 (34939548887695) true).map Grid.toRows)
private def box12109_14_gram21_right : Option (Grid 12) := box12109_14_gram21_rightRows.map Grid.ofRows
private theorem box12109_14_gram21_right_eq : splitChild? row12109Orientation.signs box12109_14_gram21_run160 0 0 2 3 (34939548887695) true = box12109_14_gram21_right := by decide +kernel

private def box12109_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram21_left.bind (run row12109Orientation.signs 16 0xb2a7b296a285b9a49284728342838473827372434372b962a832843274324310))).map Grid.toRows)
private def box12109_14_gram22_run0 : Option (Grid 12) := box12109_14_gram22_run0Rows.map Grid.ofRows
private theorem box12109_14_gram22_run0_eq : (box12109_14_gram21_left.bind (run row12109Orientation.signs 16 0xb2a7b296a285b9a49284728342838473827372434372b962a832843274324310)) = box12109_14_gram22_run0 := by decide +kernel

private theorem box12109_14_gram22_run : box12109_14_gram21_left.bind (run row12109Orientation.signs 16 0xb2a7b296a285b9a49284728342838473827372434372b962a832843274324310) = box12109_14_gram22_run0 :=
  box12109_14_gram22_run0_eq

def box12109_14_gram22 : Tree 12 := .close 16 0xb2a7b296a285b9a49284728342838473827372434372b962a832843274324310
private theorem box12109_14_gram22_checked : box12109_14_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram22_run (by decide +kernel)

private def box12109_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram21_right.bind (run row12109Orientation.signs 10 0x7362764263427432643276b14231432121306320))).map Grid.toRows)
private def box12109_14_gram23_run0 : Option (Grid 12) := box12109_14_gram23_run0Rows.map Grid.ofRows
private theorem box12109_14_gram23_run0_eq : (box12109_14_gram21_right.bind (run row12109Orientation.signs 10 0x7362764263427432643276b14231432121306320)) = box12109_14_gram23_run0 := by decide +kernel

private theorem box12109_14_gram23_run : box12109_14_gram21_right.bind (run row12109Orientation.signs 10 0x7362764263427432643276b14231432121306320) = box12109_14_gram23_run0 :=
  box12109_14_gram23_run0_eq

def box12109_14_gram23 : Tree 12 := .close 10 0x7362764263427432643276b14231432121306320
private theorem box12109_14_gram23_checked : box12109_14_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram23_run (by decide +kernel)

def box12109_14_gram21 : Tree 12 := .split 167 0xb4a7a38792b642b6b285a285b1a461946094917490746074427372439043704376b2648293726372437284327432a13271324031a8404310b8a7b4a7a387a08792b64296b285847342737243704376b2648243726172a832843274324031a8404310b8a7a387a08792b64296b285847342738073704376b26482437284324031a8404310b8a7a08792b64296b285847342738073704364824372a832843290414031a8404310b8a7a38742968473804364824372a8328432403184a0a84092b64296b285847342736472a37243724310b8a792b64296b28576b264724031a8404310b8a792b6b285847376b26482a041403184a0a8404310b8a7b285a832a132a0329271a04140314310b8a76497a2859174b4a274a2a3724372a852a832a132427140314310a2858073a37243726152a83271325132703242714031431042a7a387a28572836582a83240314310 2 3 (34939548887695) box12109_14_gram22 box12109_14_gram23
private theorem box12109_14_gram21_checked : box12109_14_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram21_run box12109_14_gram21_left_eq box12109_14_gram21_right_eq box12109_14_gram22_checked box12109_14_gram23_checked

private def box12109_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram20_right.bind (run row12109Orientation.signs 32 0x42b7b296b9a4927474838473427372434372b96284324310b4a7b2a374a2b372423140314310b285a285b4724372a8327432427140314310b8a784a742a7a387b285a2857283a83240314310))).map Grid.toRows)
private def box12109_14_gram24_run0 : Option (Grid 12) := box12109_14_gram24_run0Rows.map Grid.ofRows
private theorem box12109_14_gram24_run0_eq : (box12109_14_gram20_right.bind (run row12109Orientation.signs 32 0x42b7b296b9a4927474838473427372434372b96284324310b4a7b2a374a2b372423140314310b285a285b4724372a8327432427140314310b8a784a742a7a387b285a2857283a83240314310)) = box12109_14_gram24_run0 := by decide +kernel

private def box12109_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram24_run0.bind (run row12109Orientation.signs 6 0x42b7b296b9a4927474838473))).map Grid.toRows)
private def box12109_14_gram24_run32 : Option (Grid 12) := box12109_14_gram24_run32Rows.map Grid.ofRows
private theorem box12109_14_gram24_run32_eq : (box12109_14_gram24_run0.bind (run row12109Orientation.signs 6 0x42b7b296b9a4927474838473)) = box12109_14_gram24_run32 := by decide +kernel

private theorem box12109_14_gram24_run : box12109_14_gram20_right.bind (run row12109Orientation.signs 38 0x42b7b296b9a4927474838473427372434372b96284324310b4a7b2a374a2b372423140314310b285a285b4724372a8327432427140314310b8a784a742a7a387b285a2857283a83240314310) = box12109_14_gram24_run32 :=
  run_from_eq row12109Orientation.signs 32 6 0x42b7b296b9a4927474838473427372434372b96284324310b4a7b2a374a2b372423140314310b285a285b4724372a8327432427140314310b8a784a742a7a387b285a2857283a83240314310 box12109_14_gram24_run0_eq (box12109_14_gram24_run32_eq)

def box12109_14_gram24 : Tree 12 := .close 38 0x42b7b296b9a4927474838473427372434372b96284324310b4a7b2a374a2b372423140314310b285a285b4724372a8327432427140314310b8a784a742a7a387b285a2857283a83240314310
private theorem box12109_14_gram24_checked : box12109_14_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram24_run (by decide +kernel)

def box12109_14_gram20 : Tree 12 := .split 16 0x4031431040314310403143104031437242714297927142a7728351a2a1322130 2 8 (-130338333218346) box12109_14_gram21 box12109_14_gram24
private theorem box12109_14_gram20_checked : box12109_14_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram20_run box12109_14_gram20_left_eq box12109_14_gram20_right_eq box12109_14_gram21_checked box12109_14_gram24_checked

private def box12109_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram19_right.bind (run row12109Orientation.signs 6 0x43a242714297728392712130))).map Grid.toRows)
private def box12109_14_gram25_run0 : Option (Grid 12) := box12109_14_gram25_run0Rows.map Grid.ofRows
private theorem box12109_14_gram25_run0_eq : (box12109_14_gram19_right.bind (run row12109Orientation.signs 6 0x43a242714297728392712130)) = box12109_14_gram25_run0 := by decide +kernel

private theorem box12109_14_gram25_run : box12109_14_gram19_right.bind (run row12109Orientation.signs 6 0x43a242714297728392712130) = box12109_14_gram25_run0 :=
  box12109_14_gram25_run0_eq

private def box12109_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram25_run0 0 0 2 8 (-130338333218346) false).map Grid.toRows)
private def box12109_14_gram25_left : Option (Grid 12) := box12109_14_gram25_leftRows.map Grid.ofRows
private theorem box12109_14_gram25_left_eq : splitChild? row12109Orientation.signs box12109_14_gram25_run0 0 0 2 8 (-130338333218346) false = box12109_14_gram25_left := by decide +kernel

private def box12109_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram25_run0 0 0 2 8 (-130338333218346) true).map Grid.toRows)
private def box12109_14_gram25_right : Option (Grid 12) := box12109_14_gram25_rightRows.map Grid.ofRows
private theorem box12109_14_gram25_right_eq : splitChild? row12109Orientation.signs box12109_14_gram25_run0 0 0 2 8 (-130338333218346) true = box12109_14_gram25_right := by decide +kernel

private def box12109_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram25_left.bind (run row12109Orientation.signs 27 0xb286b27676b2869292717621b2966194917464829172b9628452713292714271429791747283869291727132927192b672b6b2857283))).map Grid.toRows)
private def box12109_14_gram26_run0 : Option (Grid 12) := box12109_14_gram26_run0Rows.map Grid.ofRows
private theorem box12109_14_gram26_run0_eq : (box12109_14_gram25_left.bind (run row12109Orientation.signs 27 0xb286b27676b2869292717621b2966194917464829172b9628452713292714271429791747283869291727132927192b672b6b2857283)) = box12109_14_gram26_run0 := by decide +kernel

private theorem box12109_14_gram26_run : box12109_14_gram25_left.bind (run row12109Orientation.signs 27 0xb286b27676b2869292717621b2966194917464829172b9628452713292714271429791747283869291727132927192b672b6b2857283) = box12109_14_gram26_run0 :=
  box12109_14_gram26_run0_eq

def box12109_14_gram26 : Tree 12 := .close 27 0xb286b27676b2869292717621b2966194917464829172b9628452713292714271429791747283869291727132927192b672b6b2857283
private theorem box12109_14_gram26_checked : box12109_14_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram26_run (by decide +kernel)

private def box12109_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram25_right.bind (run row12109Orientation.signs 6 0x72a442737243432142a77283))).map Grid.toRows)
private def box12109_14_gram27_run0 : Option (Grid 12) := box12109_14_gram27_run0Rows.map Grid.ofRows
private theorem box12109_14_gram27_run0_eq : (box12109_14_gram25_right.bind (run row12109Orientation.signs 6 0x72a442737243432142a77283)) = box12109_14_gram27_run0 := by decide +kernel

private theorem box12109_14_gram27_run : box12109_14_gram25_right.bind (run row12109Orientation.signs 6 0x72a442737243432142a77283) = box12109_14_gram27_run0 :=
  box12109_14_gram27_run0_eq

def box12109_14_gram27 : Tree 12 := .close 6 0x72a442737243432142a77283
private theorem box12109_14_gram27_checked : box12109_14_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram27_run (by decide +kernel)

def box12109_14_gram25 : Tree 12 := .split 6 0x43a242714297728392712130 2 8 (-130338333218346) box12109_14_gram26 box12109_14_gram27
private theorem box12109_14_gram25_checked : box12109_14_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram25_run box12109_14_gram25_left_eq box12109_14_gram25_right_eq box12109_14_gram26_checked box12109_14_gram27_checked

def box12109_14_gram19 : Tree 12 := .split 1 0x4285 2 3 (41100735516681) box12109_14_gram20 box12109_14_gram25
private theorem box12109_14_gram19_checked : box12109_14_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram19_run box12109_14_gram19_left_eq box12109_14_gram19_right_eq box12109_14_gram20_checked box12109_14_gram25_checked

def box12109_14_gram9 : Tree 12 := .split 2 0x7283a253 2 8 (-141622774436083) box12109_14_gram10 box12109_14_gram19
private theorem box12109_14_gram9_checked : box12109_14_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram9_run box12109_14_gram9_left_eq box12109_14_gram9_right_eq box12109_14_gram10_checked box12109_14_gram19_checked

private def box12109_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram8_right.bind (run row12109Orientation.signs 8 0x927142979172927151a47283a1322130))).map Grid.toRows)
private def box12109_14_gram28_run0 : Option (Grid 12) := box12109_14_gram28_run0Rows.map Grid.ofRows
private theorem box12109_14_gram28_run0_eq : (box12109_14_gram8_right.bind (run row12109Orientation.signs 8 0x927142979172927151a47283a1322130)) = box12109_14_gram28_run0 := by decide +kernel

private theorem box12109_14_gram28_run : box12109_14_gram8_right.bind (run row12109Orientation.signs 8 0x927142979172927151a47283a1322130) = box12109_14_gram28_run0 :=
  box12109_14_gram28_run0_eq

private def box12109_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram28_run0 0 0 2 8 (-141622774436083) false).map Grid.toRows)
private def box12109_14_gram28_left : Option (Grid 12) := box12109_14_gram28_leftRows.map Grid.ofRows
private theorem box12109_14_gram28_left_eq : splitChild? row12109Orientation.signs box12109_14_gram28_run0 0 0 2 8 (-141622774436083) false = box12109_14_gram28_left := by decide +kernel

private def box12109_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram28_run0 0 0 2 8 (-141622774436083) true).map Grid.toRows)
private def box12109_14_gram28_right : Option (Grid 12) := box12109_14_gram28_rightRows.map Grid.ofRows
private theorem box12109_14_gram28_right_eq : splitChild? row12109Orientation.signs box12109_14_gram28_run0 0 0 2 8 (-141622774436083) true = box12109_14_gram28_right := by decide +kernel

private def box12109_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram28_left.bind (run row12109Orientation.signs 12 0xb296b9a4b4a24271a9b7b962927192b672b6b276b2857283))).map Grid.toRows)
private def box12109_14_gram29_run0 : Option (Grid 12) := box12109_14_gram29_run0Rows.map Grid.ofRows
private theorem box12109_14_gram29_run0_eq : (box12109_14_gram28_left.bind (run row12109Orientation.signs 12 0xb296b9a4b4a24271a9b7b962927192b672b6b276b2857283)) = box12109_14_gram29_run0 := by decide +kernel

private theorem box12109_14_gram29_run : box12109_14_gram28_left.bind (run row12109Orientation.signs 12 0xb296b9a4b4a24271a9b7b962927192b672b6b276b2857283) = box12109_14_gram29_run0 :=
  box12109_14_gram29_run0_eq

def box12109_14_gram29 : Tree 12 := .close 12 0xb296b9a4b4a24271a9b7b962927192b672b6b276b2857283
private theorem box12109_14_gram29_checked : box12109_14_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram29_run (by decide +kernel)

private def box12109_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram28_right.bind (run row12109Orientation.signs 2 0x65828692))).map Grid.toRows)
private def box12109_14_gram30_run0 : Option (Grid 12) := box12109_14_gram30_run0Rows.map Grid.ofRows
private theorem box12109_14_gram30_run0_eq : (box12109_14_gram28_right.bind (run row12109Orientation.signs 2 0x65828692)) = box12109_14_gram30_run0 := by decide +kernel

private theorem box12109_14_gram30_run : box12109_14_gram28_right.bind (run row12109Orientation.signs 2 0x65828692) = box12109_14_gram30_run0 :=
  box12109_14_gram30_run0_eq

private def box12109_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram30_run0 0 0 2 3 (65745482032623) false).map Grid.toRows)
private def box12109_14_gram30_left : Option (Grid 12) := box12109_14_gram30_leftRows.map Grid.ofRows
private theorem box12109_14_gram30_left_eq : splitChild? row12109Orientation.signs box12109_14_gram30_run0 0 0 2 3 (65745482032623) false = box12109_14_gram30_left := by decide +kernel

private def box12109_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram30_run0 0 0 2 3 (65745482032623) true).map Grid.toRows)
private def box12109_14_gram30_right : Option (Grid 12) := box12109_14_gram30_rightRows.map Grid.ofRows
private theorem box12109_14_gram30_right_eq : splitChild? row12109Orientation.signs box12109_14_gram30_run0 0 0 2 3 (65745482032623) true = box12109_14_gram30_right := by decide +kernel

private def box12109_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram30_left.bind (run row12109Orientation.signs 12 0x92717285b1a286929172a132927175217283a25351322130))).map Grid.toRows)
private def box12109_14_gram31_run0 : Option (Grid 12) := box12109_14_gram31_run0Rows.map Grid.ofRows
private theorem box12109_14_gram31_run0_eq : (box12109_14_gram30_left.bind (run row12109Orientation.signs 12 0x92717285b1a286929172a132927175217283a25351322130)) = box12109_14_gram31_run0 := by decide +kernel

private theorem box12109_14_gram31_run : box12109_14_gram30_left.bind (run row12109Orientation.signs 12 0x92717285b1a286929172a132927175217283a25351322130) = box12109_14_gram31_run0 :=
  box12109_14_gram31_run0_eq

private def box12109_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram31_run0 0 0 2 8 (-130338333218346) false).map Grid.toRows)
private def box12109_14_gram31_left : Option (Grid 12) := box12109_14_gram31_leftRows.map Grid.ofRows
private theorem box12109_14_gram31_left_eq : splitChild? row12109Orientation.signs box12109_14_gram31_run0 0 0 2 8 (-130338333218346) false = box12109_14_gram31_left := by decide +kernel

private def box12109_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram31_run0 0 0 2 8 (-130338333218346) true).map Grid.toRows)
private def box12109_14_gram31_right : Option (Grid 12) := box12109_14_gram31_rightRows.map Grid.ofRows
private theorem box12109_14_gram31_right_eq : splitChild? row12109Orientation.signs box12109_14_gram31_run0 0 0 2 8 (-130338333218346) true = box12109_14_gram31_right := by decide +kernel

private def box12109_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram31_left.bind (run row12109Orientation.signs 18 0xb296b28686b28692b9829271b296728591749172b96271329271752192b672b6b2857283))).map Grid.toRows)
private def box12109_14_gram32_run0 : Option (Grid 12) := box12109_14_gram32_run0Rows.map Grid.ofRows
private theorem box12109_14_gram32_run0_eq : (box12109_14_gram31_left.bind (run row12109Orientation.signs 18 0xb296b28686b28692b9829271b296728591749172b96271329271752192b672b6b2857283)) = box12109_14_gram32_run0 := by decide +kernel

private theorem box12109_14_gram32_run : box12109_14_gram31_left.bind (run row12109Orientation.signs 18 0xb296b28686b28692b9829271b296728591749172b96271329271752192b672b6b2857283) = box12109_14_gram32_run0 :=
  box12109_14_gram32_run0_eq

def box12109_14_gram32 : Tree 12 := .close 18 0xb296b28686b28692b9829271b296728591749172b96271329271752192b672b6b2857283
private theorem box12109_14_gram32_checked : box12109_14_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram32_run (by decide +kernel)

private def box12109_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram31_right.bind (run row12109Orientation.signs 27 0x21b772b6b296b16292717621b2967285b1a46194b4a2648261829172b962845264528152615275325132427172854285869265825382))).map Grid.toRows)
private def box12109_14_gram33_run0 : Option (Grid 12) := box12109_14_gram33_run0Rows.map Grid.ofRows
private theorem box12109_14_gram33_run0_eq : (box12109_14_gram31_right.bind (run row12109Orientation.signs 27 0x21b772b6b296b16292717621b2967285b1a46194b4a2648261829172b962845264528152615275325132427172854285869265825382)) = box12109_14_gram33_run0 := by decide +kernel

private theorem box12109_14_gram33_run : box12109_14_gram31_right.bind (run row12109Orientation.signs 27 0x21b772b6b296b16292717621b2967285b1a46194b4a2648261829172b962845264528152615275325132427172854285869265825382) = box12109_14_gram33_run0 :=
  box12109_14_gram33_run0_eq

def box12109_14_gram33 : Tree 12 := .close 27 0x21b772b6b296b16292717621b2967285b1a46194b4a2648261829172b962845264528152615275325132427172854285869265825382
private theorem box12109_14_gram33_checked : box12109_14_gram33.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram33_run (by decide +kernel)

def box12109_14_gram31 : Tree 12 := .split 12 0x92717285b1a286929172a132927175217283a25351322130 2 8 (-130338333218346) box12109_14_gram32 box12109_14_gram33
private theorem box12109_14_gram31_checked : box12109_14_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram31_run box12109_14_gram31_left_eq box12109_14_gram31_right_eq box12109_14_gram32_checked box12109_14_gram33_checked

private def box12109_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram30_right.bind (run row12109Orientation.signs 32 0x617476b261b274a26182b172817271324271762172b6b296b1946194b154b4a2869264829172b962645254329271427176217285b1a461948453b4a29172645242717521652143216194917472837183425343a291726452815261528132513242712130))).map Grid.toRows)
private def box12109_14_gram34_run0 : Option (Grid 12) := box12109_14_gram34_run0Rows.map Grid.ofRows
private theorem box12109_14_gram34_run0_eq : (box12109_14_gram30_right.bind (run row12109Orientation.signs 32 0x617476b261b274a26182b172817271324271762172b6b296b1946194b154b4a2869264829172b962645254329271427176217285b1a461948453b4a29172645242717521652143216194917472837183425343a291726452815261528132513242712130)) = box12109_14_gram34_run0 := by decide +kernel

private def box12109_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram34_run0.bind (run row12109Orientation.signs 18 0x617476b261b274a26182b172817271324271762172b6b296b1946194b154b4a286926482))).map Grid.toRows)
private def box12109_14_gram34_run32 : Option (Grid 12) := box12109_14_gram34_run32Rows.map Grid.ofRows
private theorem box12109_14_gram34_run32_eq : (box12109_14_gram34_run0.bind (run row12109Orientation.signs 18 0x617476b261b274a26182b172817271324271762172b6b296b1946194b154b4a286926482)) = box12109_14_gram34_run32 := by decide +kernel

private theorem box12109_14_gram34_run : box12109_14_gram30_right.bind (run row12109Orientation.signs 50 0x617476b261b274a26182b172817271324271762172b6b296b1946194b154b4a2869264829172b962645254329271427176217285b1a461948453b4a29172645242717521652143216194917472837183425343a291726452815261528132513242712130) = box12109_14_gram34_run32 :=
  run_from_eq row12109Orientation.signs 32 18 0x617476b261b274a26182b172817271324271762172b6b296b1946194b154b4a2869264829172b962645254329271427176217285b1a461948453b4a29172645242717521652143216194917472837183425343a291726452815261528132513242712130 box12109_14_gram34_run0_eq (box12109_14_gram34_run32_eq)

def box12109_14_gram34 : Tree 12 := .close 50 0x617476b261b274a26182b172817271324271762172b6b296b1946194b154b4a2869264829172b962645254329271427176217285b1a461948453b4a29172645242717521652143216194917472837183425343a291726452815261528132513242712130
private theorem box12109_14_gram34_checked : box12109_14_gram34.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram34_run (by decide +kernel)

def box12109_14_gram30 : Tree 12 := .split 2 0x65828692 2 3 (65745482032623) box12109_14_gram31 box12109_14_gram34
private theorem box12109_14_gram30_checked : box12109_14_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram30_run box12109_14_gram30_left_eq box12109_14_gram30_right_eq box12109_14_gram31_checked box12109_14_gram34_checked

def box12109_14_gram28 : Tree 12 := .split 8 0x927142979172927151a47283a1322130 2 8 (-141622774436083) box12109_14_gram29 box12109_14_gram30
private theorem box12109_14_gram28_checked : box12109_14_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram28_run box12109_14_gram28_left_eq box12109_14_gram28_right_eq box12109_14_gram29_checked box12109_14_gram30_checked

def box12109_14_gram8 : Tree 12 := .split 2 0x72b6b285 2 3 (53423108774652) box12109_14_gram9 box12109_14_gram28
private theorem box12109_14_gram8_checked : box12109_14_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram8_run box12109_14_gram8_left_eq box12109_14_gram8_right_eq box12109_14_gram9_checked box12109_14_gram28_checked

def box12109_14_gram2 : Tree 12 := .split 0 0x0 2 8 (-164191656871557) box12109_14_gram3 box12109_14_gram8
theorem box12109_14_gram2_checked : box12109_14_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram2_run box12109_14_gram2_left_eq box12109_14_gram2_right_eq box12109_14_gram3_checked box12109_14_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
