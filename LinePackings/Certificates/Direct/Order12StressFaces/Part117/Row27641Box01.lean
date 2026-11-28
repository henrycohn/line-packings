module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27641_1_start : Option (Grid 12) := box27641_1_startRows.map Grid.ofRows
private theorem box27641_1_start_eq : (some (angleStart row27641Pattern row27641Cuts (204157319045446, 204526754952379))) = box27641_1_start := by decide +kernel

private def box27641_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_start.bind (run row27641Orientation.signs 2 0x91848531))).map Grid.toRows)
private def box27641_1_gram0_run0 : Option (Grid 12) := box27641_1_gram0_run0Rows.map Grid.ofRows
private theorem box27641_1_gram0_run0_eq : (box27641_1_start.bind (run row27641Orientation.signs 2 0x91848531)) = box27641_1_gram0_run0 := by decide +kernel

private theorem box27641_1_gram0_run : box27641_1_start.bind (run row27641Orientation.signs 2 0x91848531) = box27641_1_gram0_run0 :=
  box27641_1_gram0_run0_eq

private def box27641_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram0_run0 0 0 5 9 (-103062038238759) false).map Grid.toRows)
private def box27641_1_gram0_left : Option (Grid 12) := box27641_1_gram0_leftRows.map Grid.ofRows
private theorem box27641_1_gram0_left_eq : splitChild? row27641Orientation.signs box27641_1_gram0_run0 0 0 5 9 (-103062038238759) false = box27641_1_gram0_left := by decide +kernel

private def box27641_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram0_run0 0 0 5 9 (-103062038238759) true).map Grid.toRows)
private def box27641_1_gram0_right : Option (Grid 12) := box27641_1_gram0_rightRows.map Grid.ofRows
private theorem box27641_1_gram0_right_eq : splitChild? row27641Orientation.signs box27641_1_gram0_run0 0 0 5 9 (-103062038238759) true = box27641_1_gram0_right := by decide +kernel

private def box27641_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram0_left.bind (run row27641Orientation.signs 17 0x97a8a89771a5a195a84195baa195ba53a34195ba75a9a9b5ba95a3954395a1959153))).map Grid.toRows)
private def box27641_1_gram1_run0 : Option (Grid 12) := box27641_1_gram1_run0Rows.map Grid.ofRows
private theorem box27641_1_gram1_run0_eq : (box27641_1_gram0_left.bind (run row27641Orientation.signs 17 0x97a8a89771a5a195a84195baa195ba53a34195ba75a9a9b5ba95a3954395a1959153)) = box27641_1_gram1_run0 := by decide +kernel

private theorem box27641_1_gram1_run : box27641_1_gram0_left.bind (run row27641Orientation.signs 17 0x97a8a89771a5a195a84195baa195ba53a34195ba75a9a9b5ba95a3954395a1959153) = box27641_1_gram1_run0 :=
  box27641_1_gram1_run0_eq

private def box27641_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram1_run0 0 0 1 9 (95821349413830) false).map Grid.toRows)
private def box27641_1_gram1_left : Option (Grid 12) := box27641_1_gram1_leftRows.map Grid.ofRows
private theorem box27641_1_gram1_left_eq : splitChild? row27641Orientation.signs box27641_1_gram1_run0 0 0 1 9 (95821349413830) false = box27641_1_gram1_left := by decide +kernel

private def box27641_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram1_run0 0 0 1 9 (95821349413830) true).map Grid.toRows)
private def box27641_1_gram1_right : Option (Grid 12) := box27641_1_gram1_rightRows.map Grid.ofRows
private theorem box27641_1_gram1_right_eq : splitChild? row27641Orientation.signs box27641_1_gram1_run0 0 0 1 9 (95821349413830) true = box27641_1_gram1_right := by decide +kernel

private def box27641_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram1_left.bind (run row27641Orientation.signs 15 0x95baba5397a8a3987398a897a84186b9b8a997a88193a051a8419641a341))).map Grid.toRows)
private def box27641_1_gram2_run0 : Option (Grid 12) := box27641_1_gram2_run0Rows.map Grid.ofRows
private theorem box27641_1_gram2_run0_eq : (box27641_1_gram1_left.bind (run row27641Orientation.signs 15 0x95baba5397a8a3987398a897a84186b9b8a997a88193a051a8419641a341)) = box27641_1_gram2_run0 := by decide +kernel

private theorem box27641_1_gram2_run : box27641_1_gram1_left.bind (run row27641Orientation.signs 15 0x95baba5397a8a3987398a897a84186b9b8a997a88193a051a8419641a341) = box27641_1_gram2_run0 :=
  box27641_1_gram2_run0_eq

private def box27641_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram2_run0 0 0 1 9 (70576670871026) false).map Grid.toRows)
private def box27641_1_gram2_left : Option (Grid 12) := box27641_1_gram2_leftRows.map Grid.ofRows
private theorem box27641_1_gram2_left_eq : splitChild? row27641Orientation.signs box27641_1_gram2_run0 0 0 1 9 (70576670871026) false = box27641_1_gram2_left := by decide +kernel

private def box27641_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram2_run0 0 0 1 9 (70576670871026) true).map Grid.toRows)
private def box27641_1_gram2_right : Option (Grid 12) := box27641_1_gram2_rightRows.map Grid.ofRows
private theorem box27641_1_gram2_right_eq : splitChild? row27641Orientation.signs box27641_1_gram2_run0 0 0 1 9 (70576670871026) true = box27641_1_gram2_right := by decide +kernel

private def box27641_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram2_left.bind (run row27641Orientation.signs 15 0x7062768186417190612070a9a0878194609486918491a091809196419041))).map Grid.toRows)
private def box27641_1_gram3_run0 : Option (Grid 12) := box27641_1_gram3_run0Rows.map Grid.ofRows
private theorem box27641_1_gram3_run0_eq : (box27641_1_gram2_left.bind (run row27641Orientation.signs 15 0x7062768186417190612070a9a0878194609486918491a091809196419041)) = box27641_1_gram3_run0 := by decide +kernel

private theorem box27641_1_gram3_run : box27641_1_gram2_left.bind (run row27641Orientation.signs 15 0x7062768186417190612070a9a0878194609486918491a091809196419041) = box27641_1_gram3_run0 :=
  box27641_1_gram3_run0_eq

def box27641_1_gram3 : Tree 12 := .close 15 0x7062768186417190612070a9a0878194609486918491a091809196419041
private theorem box27641_1_gram3_checked : box27641_1_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_1_gram3_run (by decide +kernel)

private def box27641_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram2_right.bind (run row27641Orientation.signs 13 0x70627691978171a970a997a8609471937183a091a841a1958193))).map Grid.toRows)
private def box27641_1_gram4_run0 : Option (Grid 12) := box27641_1_gram4_run0Rows.map Grid.ofRows
private theorem box27641_1_gram4_run0_eq : (box27641_1_gram2_right.bind (run row27641Orientation.signs 13 0x70627691978171a970a997a8609471937183a091a841a1958193)) = box27641_1_gram4_run0 := by decide +kernel

private theorem box27641_1_gram4_run : box27641_1_gram2_right.bind (run row27641Orientation.signs 13 0x70627691978171a970a997a8609471937183a091a841a1958193) = box27641_1_gram4_run0 :=
  box27641_1_gram4_run0_eq

def box27641_1_gram4 : Tree 12 := .close 13 0x70627691978171a970a997a8609471937183a091a841a1958193
private theorem box27641_1_gram4_checked : box27641_1_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram4_run (by decide +kernel)

def box27641_1_gram2 : Tree 12 := .split 15 0x95baba5397a8a3987398a897a84186b9b8a997a88193a051a8419641a341 1 9 (70576670871026) box27641_1_gram3 box27641_1_gram4
private theorem box27641_1_gram2_checked : box27641_1_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_1_gram2_run box27641_1_gram2_left_eq box27641_1_gram2_right_eq box27641_1_gram3_checked box27641_1_gram4_checked

private def box27641_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram1_right.bind (run row27641Orientation.signs 32 0x90646072706276819671762086b9b8a970a997a871a8a897609490a37193ba5360727691967171a970a997a8a3987398a897a98771937183a051a8418641a34197a87398a897a195819343915091a841))).map Grid.toRows)
private def box27641_1_gram5_run0 : Option (Grid 12) := box27641_1_gram5_run0Rows.map Grid.ofRows
private theorem box27641_1_gram5_run0_eq : (box27641_1_gram1_right.bind (run row27641Orientation.signs 32 0x90646072706276819671762086b9b8a970a997a871a8a897609490a37193ba5360727691967171a970a997a8a3987398a897a98771937183a051a8418641a34197a87398a897a195819343915091a841)) = box27641_1_gram5_run0 := by decide +kernel

private def box27641_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram5_run0.bind (run row27641Orientation.signs 8 0x90646072706276819671762086b9b8a9))).map Grid.toRows)
private def box27641_1_gram5_run32 : Option (Grid 12) := box27641_1_gram5_run32Rows.map Grid.ofRows
private theorem box27641_1_gram5_run32_eq : (box27641_1_gram5_run0.bind (run row27641Orientation.signs 8 0x90646072706276819671762086b9b8a9)) = box27641_1_gram5_run32 := by decide +kernel

private theorem box27641_1_gram5_run : box27641_1_gram1_right.bind (run row27641Orientation.signs 40 0x90646072706276819671762086b9b8a970a997a871a8a897609490a37193ba5360727691967171a970a997a8a3987398a897a98771937183a051a8418641a34197a87398a897a195819343915091a841) = box27641_1_gram5_run32 :=
  run_from_eq row27641Orientation.signs 32 8 0x90646072706276819671762086b9b8a970a997a871a8a897609490a37193ba5360727691967171a970a997a8a3987398a897a98771937183a051a8418641a34197a87398a897a195819343915091a841 box27641_1_gram5_run0_eq (box27641_1_gram5_run32_eq)

def box27641_1_gram5 : Tree 12 := .close 40 0x90646072706276819671762086b9b8a970a997a871a8a897609490a37193ba5360727691967171a970a997a8a3987398a897a98771937183a051a8418641a34197a87398a897a195819343915091a841
private theorem box27641_1_gram5_checked : box27641_1_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram5_run (by decide +kernel)

def box27641_1_gram1 : Tree 12 := .split 17 0x97a8a89771a5a195a84195baa195ba53a34195ba75a9a9b5ba95a3954395a1959153 1 9 (95821349413830) box27641_1_gram2 box27641_1_gram5
private theorem box27641_1_gram1_checked : box27641_1_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_1_gram1_run box27641_1_gram1_left_eq box27641_1_gram1_right_eq box27641_1_gram2_checked box27641_1_gram5_checked

private theorem box27641_1_gram6_run : box27641_1_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_1_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_1_gram0_right

private def box27641_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram0_right 0 0 1 9 (124929373640300) false).map Grid.toRows)
private def box27641_1_gram6_left : Option (Grid 12) := box27641_1_gram6_leftRows.map Grid.ofRows
private theorem box27641_1_gram6_left_eq : splitChild? row27641Orientation.signs box27641_1_gram0_right 0 0 1 9 (124929373640300) false = box27641_1_gram6_left := by decide +kernel

private def box27641_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram0_right 0 0 1 9 (124929373640300) true).map Grid.toRows)
private def box27641_1_gram6_right : Option (Grid 12) := box27641_1_gram6_rightRows.map Grid.ofRows
private theorem box27641_1_gram6_right_eq : splitChild? row27641Orientation.signs box27641_1_gram0_right 0 0 1 9 (124929373640300) true = box27641_1_gram6_right := by decide +kernel

private def box27641_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram6_left.bind (run row27641Orientation.signs 7 0xa89797a8a897a841a341a1944391))).map Grid.toRows)
private def box27641_1_gram7_run0 : Option (Grid 12) := box27641_1_gram7_run0Rows.map Grid.ofRows
private theorem box27641_1_gram7_run0_eq : (box27641_1_gram6_left.bind (run row27641Orientation.signs 7 0xa89797a8a897a841a341a1944391)) = box27641_1_gram7_run0 := by decide +kernel

private theorem box27641_1_gram7_run : box27641_1_gram6_left.bind (run row27641Orientation.signs 7 0xa89797a8a897a841a341a1944391) = box27641_1_gram7_run0 :=
  box27641_1_gram7_run0_eq

private def box27641_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram7_run0 0 0 5 9 (-58871386234200) false).map Grid.toRows)
private def box27641_1_gram7_left : Option (Grid 12) := box27641_1_gram7_leftRows.map Grid.ofRows
private theorem box27641_1_gram7_left_eq : splitChild? row27641Orientation.signs box27641_1_gram7_run0 0 0 5 9 (-58871386234200) false = box27641_1_gram7_left := by decide +kernel

private def box27641_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram7_run0 0 0 5 9 (-58871386234200) true).map Grid.toRows)
private def box27641_1_gram7_right : Option (Grid 12) := box27641_1_gram7_rightRows.map Grid.ofRows
private theorem box27641_1_gram7_right_eq : splitChild? row27641Orientation.signs box27641_1_gram7_run0 0 0 5 9 (-58871386234200) true = box27641_1_gram7_right := by decide +kernel

private def box27641_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram7_left.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_1_gram8_run0 : Option (Grid 12) := box27641_1_gram8_run0Rows.map Grid.ofRows
private theorem box27641_1_gram8_run0_eq : (box27641_1_gram7_left.bind (run row27641Orientation.signs 1 0x8593)) = box27641_1_gram8_run0 := by decide +kernel

private theorem box27641_1_gram8_run : box27641_1_gram7_left.bind (run row27641Orientation.signs 1 0x8593) = box27641_1_gram8_run0 :=
  box27641_1_gram8_run0_eq

private def box27641_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram8_run0 0 0 1 9 (85130682984261) false).map Grid.toRows)
private def box27641_1_gram8_left : Option (Grid 12) := box27641_1_gram8_leftRows.map Grid.ofRows
private theorem box27641_1_gram8_left_eq : splitChild? row27641Orientation.signs box27641_1_gram8_run0 0 0 1 9 (85130682984261) false = box27641_1_gram8_left := by decide +kernel

private def box27641_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram8_run0 0 0 1 9 (85130682984261) true).map Grid.toRows)
private def box27641_1_gram8_right : Option (Grid 12) := box27641_1_gram8_rightRows.map Grid.ofRows
private theorem box27641_1_gram8_right_eq : splitChild? row27641Orientation.signs box27641_1_gram8_run0 0 0 1 9 (85130682984261) true = box27641_1_gram8_right := by decide +kernel

private def box27641_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram8_left.bind (run row27641Orientation.signs 30 0x8491a8979184819371838491809196418041903140317398918481938491439186b9b8a997a8918481938491a051a8419641a1949184849381934391))).map Grid.toRows)
private def box27641_1_gram9_run0 : Option (Grid 12) := box27641_1_gram9_run0Rows.map Grid.ofRows
private theorem box27641_1_gram9_run0_eq : (box27641_1_gram8_left.bind (run row27641Orientation.signs 30 0x8491a8979184819371838491809196418041903140317398918481938491439186b9b8a997a8918481938491a051a8419641a1949184849381934391)) = box27641_1_gram9_run0 := by decide +kernel

private theorem box27641_1_gram9_run : box27641_1_gram8_left.bind (run row27641Orientation.signs 30 0x8491a8979184819371838491809196418041903140317398918481938491439186b9b8a997a8918481938491a051a8419641a1949184849381934391) = box27641_1_gram9_run0 :=
  box27641_1_gram9_run0_eq

private def box27641_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram9_run0 0 0 5 9 (-80966712236480) false).map Grid.toRows)
private def box27641_1_gram9_left : Option (Grid 12) := box27641_1_gram9_leftRows.map Grid.ofRows
private theorem box27641_1_gram9_left_eq : splitChild? row27641Orientation.signs box27641_1_gram9_run0 0 0 5 9 (-80966712236480) false = box27641_1_gram9_left := by decide +kernel

private def box27641_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram9_run0 0 0 5 9 (-80966712236480) true).map Grid.toRows)
private def box27641_1_gram9_right : Option (Grid 12) := box27641_1_gram9_rightRows.map Grid.ofRows
private theorem box27641_1_gram9_right_eq : splitChild? row27641Orientation.signs box27641_1_gram9_run0 0 0 5 9 (-80966712236480) true = box27641_1_gram9_right := by decide +kernel

private def box27641_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram9_left.bind (run row27641Orientation.signs 32 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a5609470629641612075a997a8a89760949641612097a8a8976094a6919641612097a8a89760949641612097a8a8976094964197a861a4a691a091a8417598a1958591))).map Grid.toRows)
private def box27641_1_gram10_run0 : Option (Grid 12) := box27641_1_gram10_run0Rows.map Grid.ofRows
private theorem box27641_1_gram10_run0_eq : (box27641_1_gram9_left.bind (run row27641Orientation.signs 32 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a5609470629641612075a997a8a89760949641612097a8a8976094a6919641612097a8a89760949641612097a8a8976094964197a861a4a691a091a8417598a1958591)) = box27641_1_gram10_run0 := by decide +kernel

private def box27641_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram10_run0.bind (run row27641Orientation.signs 32 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a56094))).map Grid.toRows)
private def box27641_1_gram10_run32 : Option (Grid 12) := box27641_1_gram10_run32Rows.map Grid.ofRows
private theorem box27641_1_gram10_run32_eq : (box27641_1_gram10_run0.bind (run row27641Orientation.signs 32 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a56094)) = box27641_1_gram10_run32 := by decide +kernel

private def box27641_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram10_run32.bind (run row27641Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27641_1_gram10_run64 : Option (Grid 12) := box27641_1_gram10_run64Rows.map Grid.ofRows
private theorem box27641_1_gram10_run64_eq : (box27641_1_gram10_run32.bind (run row27641Orientation.signs 2 0x60949064)) = box27641_1_gram10_run64 := by decide +kernel

private theorem box27641_1_gram10_run : box27641_1_gram9_left.bind (run row27641Orientation.signs 66 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a5609470629641612075a997a8a89760949641612097a8a8976094a6919641612097a8a89760949641612097a8a8976094964197a861a4a691a091a8417598a1958591) = box27641_1_gram10_run64 :=
  run_from_eq row27641Orientation.signs 32 34 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a5609470629641612075a997a8a89760949641612097a8a8976094a6919641612097a8a89760949641612097a8a8976094964197a861a4a691a091a8417598a1958591 box27641_1_gram10_run0_eq (run_from_eq row27641Orientation.signs 32 2 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a56094 box27641_1_gram10_run32_eq (box27641_1_gram10_run64_eq))

def box27641_1_gram10 : Tree 12 := .close 66 0x6094906460727681719070a986a7a0877062869176917190762070a9a0877062769160217190216097a8a89771a570627691602171902160612075a997a8a89771a5609470629641612075a997a8a89760949641612097a8a8976094a6919641612097a8a89760949641612097a8a8976094964197a861a4a691a091a8417598a1958591
private theorem box27641_1_gram10_checked : box27641_1_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27641_1_gram10_run (by decide +kernel)

private def box27641_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram9_right.bind (run row27641Orientation.signs 9 0x70627091768171a971a5a195609475938691))).map Grid.toRows)
private def box27641_1_gram11_run0 : Option (Grid 12) := box27641_1_gram11_run0Rows.map Grid.ofRows
private theorem box27641_1_gram11_run0_eq : (box27641_1_gram9_right.bind (run row27641Orientation.signs 9 0x70627091768171a971a5a195609475938691)) = box27641_1_gram11_run0 := by decide +kernel

private theorem box27641_1_gram11_run : box27641_1_gram9_right.bind (run row27641Orientation.signs 9 0x70627091768171a971a5a195609475938691) = box27641_1_gram11_run0 :=
  box27641_1_gram11_run0_eq

def box27641_1_gram11 : Tree 12 := .close 9 0x70627091768171a971a5a195609475938691
private theorem box27641_1_gram11_checked : box27641_1_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram11_run (by decide +kernel)

def box27641_1_gram9 : Tree 12 := .split 30 0x8491a8979184819371838491809196418041903140317398918481938491439186b9b8a997a8918481938491a051a8419641a1949184849381934391 5 9 (-80966712236480) box27641_1_gram10 box27641_1_gram11
private theorem box27641_1_gram9_checked : box27641_1_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_1_gram9_run box27641_1_gram9_left_eq box27641_1_gram9_right_eq box27641_1_gram10_checked box27641_1_gram11_checked

private def box27641_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram8_right.bind (run row27641Orientation.signs 32 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a051a84197a8a398a193a841a3413210a398a897a1937183216097a8a3987398a89797a8a841a3414031a1958193439150919031))).map Grid.toRows)
private def box27641_1_gram12_run0 : Option (Grid 12) := box27641_1_gram12_run0Rows.map Grid.ofRows
private theorem box27641_1_gram12_run0_eq : (box27641_1_gram8_right.bind (run row27641Orientation.signs 32 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a051a84197a8a398a193a841a3413210a398a897a1937183216097a8a3987398a89797a8a841a3414031a1958193439150919031)) = box27641_1_gram12_run0 := by decide +kernel

private def box27641_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram12_run0.bind (run row27641Orientation.signs 32 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193))).map Grid.toRows)
private def box27641_1_gram12_run32 : Option (Grid 12) := box27641_1_gram12_run32Rows.map Grid.ofRows
private theorem box27641_1_gram12_run32_eq : (box27641_1_gram12_run0.bind (run row27641Orientation.signs 32 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193)) = box27641_1_gram12_run32 := by decide +kernel

private def box27641_1_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram12_run32.bind (run row27641Orientation.signs 2 0x75a997a8))).map Grid.toRows)
private def box27641_1_gram12_run64 : Option (Grid 12) := box27641_1_gram12_run64Rows.map Grid.ofRows
private theorem box27641_1_gram12_run64_eq : (box27641_1_gram12_run32.bind (run row27641Orientation.signs 2 0x75a997a8)) = box27641_1_gram12_run64 := by decide +kernel

private theorem box27641_1_gram12_run : box27641_1_gram8_right.bind (run row27641Orientation.signs 66 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a051a84197a8a398a193a841a3413210a398a897a1937183216097a8a3987398a89797a8a841a3414031a1958193439150919031) = box27641_1_gram12_run64 :=
  run_from_eq row27641Orientation.signs 32 34 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a051a84197a8a398a193a841a3413210a398a897a1937183216097a8a3987398a89797a8a841a3414031a1958193439150919031 box27641_1_gram12_run0_eq (run_from_eq row27641Orientation.signs 32 2 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193 box27641_1_gram12_run32_eq (box27641_1_gram12_run64_eq))

private def box27641_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram12_run64 0 0 5 9 (-80966712236480) false).map Grid.toRows)
private def box27641_1_gram12_left : Option (Grid 12) := box27641_1_gram12_leftRows.map Grid.ofRows
private theorem box27641_1_gram12_left_eq : splitChild? row27641Orientation.signs box27641_1_gram12_run64 0 0 5 9 (-80966712236480) false = box27641_1_gram12_left := by decide +kernel

private def box27641_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram12_run64 0 0 5 9 (-80966712236480) true).map Grid.toRows)
private def box27641_1_gram12_right : Option (Grid 12) := box27641_1_gram12_rightRows.map Grid.ofRows
private theorem box27641_1_gram12_right_eq : splitChild? row27641Orientation.signs box27641_1_gram12_run64 0 0 5 9 (-80966712236480) true = box27641_1_gram12_right := by decide +kernel

private def box27641_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram12_left.bind (run row27641Orientation.signs 10 0x71a5719375a997a87398a89797a8a841a195ba53))).map Grid.toRows)
private def box27641_1_gram13_run0 : Option (Grid 12) := box27641_1_gram13_run0Rows.map Grid.ofRows
private theorem box27641_1_gram13_run0_eq : (box27641_1_gram12_left.bind (run row27641Orientation.signs 10 0x71a5719375a997a87398a89797a8a841a195ba53)) = box27641_1_gram13_run0 := by decide +kernel

private theorem box27641_1_gram13_run : box27641_1_gram12_left.bind (run row27641Orientation.signs 10 0x71a5719375a997a87398a89797a8a841a195ba53) = box27641_1_gram13_run0 :=
  box27641_1_gram13_run0_eq

private def box27641_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram13_run0 0 0 1 9 (105030028312280) false).map Grid.toRows)
private def box27641_1_gram13_left : Option (Grid 12) := box27641_1_gram13_leftRows.map Grid.ofRows
private theorem box27641_1_gram13_left_eq : splitChild? row27641Orientation.signs box27641_1_gram13_run0 0 0 1 9 (105030028312280) false = box27641_1_gram13_left := by decide +kernel

private def box27641_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram13_run0 0 0 1 9 (105030028312280) true).map Grid.toRows)
private def box27641_1_gram13_right : Option (Grid 12) := box27641_1_gram13_rightRows.map Grid.ofRows
private theorem box27641_1_gram13_right_eq : splitChild? row27641Orientation.signs box27641_1_gram13_run0 0 0 1 9 (105030028312280) true = box27641_1_gram13_right := by decide +kernel

private def box27641_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram13_left.bind (run row27641Orientation.signs 32 0x9681867171308620762086b9b8a973a971a970a9a897a987a08760946072706276919781a841a3414031719070a9a187a0878493819371934391a091809170916091978196419031))).map Grid.toRows)
private def box27641_1_gram14_run0 : Option (Grid 12) := box27641_1_gram14_run0Rows.map Grid.ofRows
private theorem box27641_1_gram14_run0_eq : (box27641_1_gram13_left.bind (run row27641Orientation.signs 32 0x9681867171308620762086b9b8a973a971a970a9a897a987a08760946072706276919781a841a3414031719070a9a187a0878493819371934391a091809170916091978196419031)) = box27641_1_gram14_run0 := by decide +kernel

private def box27641_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram14_run0.bind (run row27641Orientation.signs 4 0x9681867171308620))).map Grid.toRows)
private def box27641_1_gram14_run32 : Option (Grid 12) := box27641_1_gram14_run32Rows.map Grid.ofRows
private theorem box27641_1_gram14_run32_eq : (box27641_1_gram14_run0.bind (run row27641Orientation.signs 4 0x9681867171308620)) = box27641_1_gram14_run32 := by decide +kernel

private theorem box27641_1_gram14_run : box27641_1_gram13_left.bind (run row27641Orientation.signs 36 0x9681867171308620762086b9b8a973a971a970a9a897a987a08760946072706276919781a841a3414031719070a9a187a0878493819371934391a091809170916091978196419031) = box27641_1_gram14_run32 :=
  run_from_eq row27641Orientation.signs 32 4 0x9681867171308620762086b9b8a973a971a970a9a897a987a08760946072706276919781a841a3414031719070a9a187a0878493819371934391a091809170916091978196419031 box27641_1_gram14_run0_eq (box27641_1_gram14_run32_eq)

def box27641_1_gram14 : Tree 12 := .close 36 0x9681867171308620762086b9b8a973a971a970a9a897a987a08760946072706276919781a841a3414031719070a9a187a0878493819371934391a091809170916091978196419031
private theorem box27641_1_gram14_checked : box27641_1_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27641_1_gram14_run (by decide +kernel)

private def box27641_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram13_right.bind (run row27641Orientation.signs 30 0x906496a3a9736372607276917391a9819781a381a941a841a341403171a970a97398a897a0956394a18484938193719396b14391a091509197819031))).map Grid.toRows)
private def box27641_1_gram15_run0 : Option (Grid 12) := box27641_1_gram15_run0Rows.map Grid.ofRows
private theorem box27641_1_gram15_run0_eq : (box27641_1_gram13_right.bind (run row27641Orientation.signs 30 0x906496a3a9736372607276917391a9819781a381a941a841a341403171a970a97398a897a0956394a18484938193719396b14391a091509197819031)) = box27641_1_gram15_run0 := by decide +kernel

private theorem box27641_1_gram15_run : box27641_1_gram13_right.bind (run row27641Orientation.signs 30 0x906496a3a9736372607276917391a9819781a381a941a841a341403171a970a97398a897a0956394a18484938193719396b14391a091509197819031) = box27641_1_gram15_run0 :=
  box27641_1_gram15_run0_eq

def box27641_1_gram15 : Tree 12 := .close 30 0x906496a3a9736372607276917391a9819781a381a941a841a341403171a970a97398a897a0956394a18484938193719396b14391a091509197819031
private theorem box27641_1_gram15_checked : box27641_1_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram15_run (by decide +kernel)

def box27641_1_gram13 : Tree 12 := .split 10 0x71a5719375a997a87398a89797a8a841a195ba53 1 9 (105030028312280) box27641_1_gram14 box27641_1_gram15
private theorem box27641_1_gram13_checked : box27641_1_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27641_1_gram13_run box27641_1_gram13_left_eq box27641_1_gram13_right_eq box27641_1_gram14_checked box27641_1_gram15_checked

private def box27641_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram12_right.bind (run row27641Orientation.signs 32 0x97a1a9719761973176909670a9407130762070a97398a097a987a18771a57395609475a37193607270627691609197819671a841a34170a97398a897a387a18771a573957193a0919781a841762175a997a875987398a897a18771a5859375937193a841))).map Grid.toRows)
private def box27641_1_gram16_run0 : Option (Grid 12) := box27641_1_gram16_run0Rows.map Grid.ofRows
private theorem box27641_1_gram16_run0_eq : (box27641_1_gram12_right.bind (run row27641Orientation.signs 32 0x97a1a9719761973176909670a9407130762070a97398a097a987a18771a57395609475a37193607270627691609197819671a841a34170a97398a897a387a18771a573957193a0919781a841762175a997a875987398a897a18771a5859375937193a841)) = box27641_1_gram16_run0 := by decide +kernel

private def box27641_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram16_run0.bind (run row27641Orientation.signs 18 0x97a1a9719761973176909670a9407130762070a97398a097a987a18771a57395609475a3))).map Grid.toRows)
private def box27641_1_gram16_run32 : Option (Grid 12) := box27641_1_gram16_run32Rows.map Grid.ofRows
private theorem box27641_1_gram16_run32_eq : (box27641_1_gram16_run0.bind (run row27641Orientation.signs 18 0x97a1a9719761973176909670a9407130762070a97398a097a987a18771a57395609475a3)) = box27641_1_gram16_run32 := by decide +kernel

private theorem box27641_1_gram16_run : box27641_1_gram12_right.bind (run row27641Orientation.signs 50 0x97a1a9719761973176909670a9407130762070a97398a097a987a18771a57395609475a37193607270627691609197819671a841a34170a97398a897a387a18771a573957193a0919781a841762175a997a875987398a897a18771a5859375937193a841) = box27641_1_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 18 0x97a1a9719761973176909670a9407130762070a97398a097a987a18771a57395609475a37193607270627691609197819671a841a34170a97398a897a387a18771a573957193a0919781a841762175a997a875987398a897a18771a5859375937193a841 box27641_1_gram16_run0_eq (box27641_1_gram16_run32_eq)

def box27641_1_gram16 : Tree 12 := .close 50 0x97a1a9719761973176909670a9407130762070a97398a097a987a18771a57395609475a37193607270627691609197819671a841a34170a97398a897a387a18771a573957193a0919781a841762175a997a875987398a897a18771a5859375937193a841
private theorem box27641_1_gram16_checked : box27641_1_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram16_run (by decide +kernel)

def box27641_1_gram12 : Tree 12 := .split 66 0x75a997a87398a897a193a84197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a841a34197a8a398a897a193a051a84197a8a398a193a841a3413210a398a897a1937183216097a8a3987398a89797a8a841a3414031a1958193439150919031 5 9 (-80966712236480) box27641_1_gram13 box27641_1_gram16
private theorem box27641_1_gram12_checked : box27641_1_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_1_gram12_run box27641_1_gram12_left_eq box27641_1_gram12_right_eq box27641_1_gram13_checked box27641_1_gram16_checked

def box27641_1_gram8 : Tree 12 := .split 1 0x8593 1 9 (85130682984261) box27641_1_gram9 box27641_1_gram12
private theorem box27641_1_gram8_checked : box27641_1_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27641_1_gram8_run box27641_1_gram8_left_eq box27641_1_gram8_right_eq box27641_1_gram9_checked box27641_1_gram12_checked

private def box27641_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram7_right.bind (run row27641Orientation.signs 18 0x73a5a395a975a3757593975375a997a8a3987398a89797a5a895739585a975a975988593))).map Grid.toRows)
private def box27641_1_gram17_run0 : Option (Grid 12) := box27641_1_gram17_run0Rows.map Grid.ofRows
private theorem box27641_1_gram17_run0_eq : (box27641_1_gram7_right.bind (run row27641Orientation.signs 18 0x73a5a395a975a3757593975375a997a8a3987398a89797a5a895739585a975a975988593)) = box27641_1_gram17_run0 := by decide +kernel

private theorem box27641_1_gram17_run : box27641_1_gram7_right.bind (run row27641Orientation.signs 18 0x73a5a395a975a3757593975375a997a8a3987398a89797a5a895739585a975a975988593) = box27641_1_gram17_run0 :=
  box27641_1_gram17_run0_eq

def box27641_1_gram17 : Tree 12 := .close 18 0x73a5a395a975a3757593975375a997a8a3987398a89797a5a895739585a975a975988593
private theorem box27641_1_gram17_checked : box27641_1_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram17_run (by decide +kernel)

def box27641_1_gram7 : Tree 12 := .split 7 0xa89797a8a897a841a341a1944391 5 9 (-58871386234200) box27641_1_gram8 box27641_1_gram17
private theorem box27641_1_gram7_checked : box27641_1_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27641_1_gram7_run box27641_1_gram7_left_eq box27641_1_gram7_right_eq box27641_1_gram8_checked box27641_1_gram17_checked

private def box27641_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram6_right.bind (run row27641Orientation.signs 2 0xa89797a8))).map Grid.toRows)
private def box27641_1_gram18_run0 : Option (Grid 12) := box27641_1_gram18_run0Rows.map Grid.ofRows
private theorem box27641_1_gram18_run0_eq : (box27641_1_gram6_right.bind (run row27641Orientation.signs 2 0xa89797a8)) = box27641_1_gram18_run0 := by decide +kernel

private theorem box27641_1_gram18_run : box27641_1_gram6_right.bind (run row27641Orientation.signs 2 0xa89797a8) = box27641_1_gram18_run0 :=
  box27641_1_gram18_run0_eq

private def box27641_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram18_run0 0 0 5 9 (-58871386234200) false).map Grid.toRows)
private def box27641_1_gram18_left : Option (Grid 12) := box27641_1_gram18_leftRows.map Grid.ofRows
private theorem box27641_1_gram18_left_eq : splitChild? row27641Orientation.signs box27641_1_gram18_run0 0 0 5 9 (-58871386234200) false = box27641_1_gram18_left := by decide +kernel

private def box27641_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram18_run0 0 0 5 9 (-58871386234200) true).map Grid.toRows)
private def box27641_1_gram18_right : Option (Grid 12) := box27641_1_gram18_rightRows.map Grid.ofRows
private theorem box27641_1_gram18_right_eq : splitChild? row27641Orientation.signs box27641_1_gram18_run0 0 0 5 9 (-58871386234200) true = box27641_1_gram18_right := by decide +kernel

private def box27641_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram18_left.bind (run row27641Orientation.signs 25 0x97a8a897a184719397a87398a89771a597a8a841a184a193a398a897a34197a8a89797a8439150914381a841a19581939153))).map Grid.toRows)
private def box27641_1_gram19_run0 : Option (Grid 12) := box27641_1_gram19_run0Rows.map Grid.ofRows
private theorem box27641_1_gram19_run0_eq : (box27641_1_gram18_left.bind (run row27641Orientation.signs 25 0x97a8a897a184719397a87398a89771a597a8a841a184a193a398a897a34197a8a89797a8439150914381a841a19581939153)) = box27641_1_gram19_run0 := by decide +kernel

private theorem box27641_1_gram19_run : box27641_1_gram18_left.bind (run row27641Orientation.signs 25 0x97a8a897a184719397a87398a89771a597a8a841a184a193a398a897a34197a8a89797a8439150914381a841a19581939153) = box27641_1_gram19_run0 :=
  box27641_1_gram19_run0_eq

private def box27641_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram19_run0 0 0 1 9 (153641193941182) false).map Grid.toRows)
private def box27641_1_gram19_left : Option (Grid 12) := box27641_1_gram19_leftRows.map Grid.ofRows
private theorem box27641_1_gram19_left_eq : splitChild? row27641Orientation.signs box27641_1_gram19_run0 0 0 1 9 (153641193941182) false = box27641_1_gram19_left := by decide +kernel

private def box27641_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_1_gram19_run0 0 0 1 9 (153641193941182) true).map Grid.toRows)
private def box27641_1_gram19_right : Option (Grid 12) := box27641_1_gram19_rightRows.map Grid.ofRows
private theorem box27641_1_gram19_right_eq : splitChild? row27641Orientation.signs box27641_1_gram19_run0 0 0 1 9 (153641193941182) true = box27641_1_gram19_right := by decide +kernel

private def box27641_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram19_left.bind (run row27641Orientation.signs 29 0x873173a871a8a398739881a7a897a987a18771a5739575a39781a841a341719075a970a997a8a3987398a1848193719343917091a051a8419031))).map Grid.toRows)
private def box27641_1_gram20_run0 : Option (Grid 12) := box27641_1_gram20_run0Rows.map Grid.ofRows
private theorem box27641_1_gram20_run0_eq : (box27641_1_gram19_left.bind (run row27641Orientation.signs 29 0x873173a871a8a398739881a7a897a987a18771a5739575a39781a841a341719075a970a997a8a3987398a1848193719343917091a051a8419031)) = box27641_1_gram20_run0 := by decide +kernel

private theorem box27641_1_gram20_run : box27641_1_gram19_left.bind (run row27641Orientation.signs 29 0x873173a871a8a398739881a7a897a987a18771a5739575a39781a841a341719075a970a997a8a3987398a1848193719343917091a051a8419031) = box27641_1_gram20_run0 :=
  box27641_1_gram20_run0_eq

def box27641_1_gram20 : Tree 12 := .close 29 0x873173a871a8a398739881a7a897a987a18771a5739575a39781a841a341719075a970a997a8a3987398a1848193719343917091a051a8419031
private theorem box27641_1_gram20_checked : box27641_1_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_1_gram20_run (by decide +kernel)

private def box27641_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram19_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_1_gram21_run0 : Option (Grid 12) := box27641_1_gram21_run0Rows.map Grid.ofRows
private theorem box27641_1_gram21_run0_eq : (box27641_1_gram19_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_1_gram21_run0 := by decide +kernel

private theorem box27641_1_gram21_run : box27641_1_gram19_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_1_gram21_run0 :=
  box27641_1_gram21_run0_eq

def box27641_1_gram21 : Tree 12 := .close 1 0x9051
private theorem box27641_1_gram21_checked : box27641_1_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram21_run (by decide +kernel)

def box27641_1_gram19 : Tree 12 := .split 25 0x97a8a897a184719397a87398a89771a597a8a841a184a193a398a897a34197a8a89797a8439150914381a841a19581939153 1 9 (153641193941182) box27641_1_gram20 box27641_1_gram21
private theorem box27641_1_gram19_checked : box27641_1_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27641_1_gram19_run box27641_1_gram19_left_eq box27641_1_gram19_right_eq box27641_1_gram20_checked box27641_1_gram21_checked

private def box27641_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_1_gram18_right.bind (run row27641Orientation.signs 12 0x938797a5739575a997a87598739897a5a89585a975988593))).map Grid.toRows)
private def box27641_1_gram22_run0 : Option (Grid 12) := box27641_1_gram22_run0Rows.map Grid.ofRows
private theorem box27641_1_gram22_run0_eq : (box27641_1_gram18_right.bind (run row27641Orientation.signs 12 0x938797a5739575a997a87598739897a5a89585a975988593)) = box27641_1_gram22_run0 := by decide +kernel

private theorem box27641_1_gram22_run : box27641_1_gram18_right.bind (run row27641Orientation.signs 12 0x938797a5739575a997a87598739897a5a89585a975988593) = box27641_1_gram22_run0 :=
  box27641_1_gram22_run0_eq

def box27641_1_gram22 : Tree 12 := .close 12 0x938797a5739575a997a87598739897a5a89585a975988593
private theorem box27641_1_gram22_checked : box27641_1_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box27641_1_gram22_run (by decide +kernel)

def box27641_1_gram18 : Tree 12 := .split 2 0xa89797a8 5 9 (-58871386234200) box27641_1_gram19 box27641_1_gram22
private theorem box27641_1_gram18_checked : box27641_1_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27641_1_gram18_run box27641_1_gram18_left_eq box27641_1_gram18_right_eq box27641_1_gram19_checked box27641_1_gram22_checked

def box27641_1_gram6 : Tree 12 := .split 0 0x0 1 9 (124929373640300) box27641_1_gram7 box27641_1_gram18
private theorem box27641_1_gram6_checked : box27641_1_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_1_gram6_run box27641_1_gram6_left_eq box27641_1_gram6_right_eq box27641_1_gram7_checked box27641_1_gram18_checked

def box27641_1_gram0 : Tree 12 := .split 2 0x91848531 5 9 (-103062038238759) box27641_1_gram1 box27641_1_gram6
private theorem box27641_1_gram0_checked : box27641_1_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_1_start = true :=
  Tree.checkToFrom_split_eq box27641_1_gram0_run box27641_1_gram0_left_eq box27641_1_gram0_right_eq box27641_1_gram1_checked box27641_1_gram6_checked

def box27641_1 : CoherenceTree 12 := .box box27641_1_gram0

theorem box27641_1_checked : box27641_1.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27641_1_gram0)
    box27641_1_start_eq box27641_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
