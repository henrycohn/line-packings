module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27641_2_start : Option (Grid 12) := box27641_2_startRows.map Grid.ofRows
private theorem box27641_2_start_eq : (some (angleStart row27641Pattern row27641Cuts (204526754952379, 204896190859312))) = box27641_2_start := by decide +kernel

private def box27641_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_start.bind (run row27641Orientation.signs 2 0x91848531))).map Grid.toRows)
private def box27641_2_gram0_run0 : Option (Grid 12) := box27641_2_gram0_run0Rows.map Grid.ofRows
private theorem box27641_2_gram0_run0_eq : (box27641_2_start.bind (run row27641Orientation.signs 2 0x91848531)) = box27641_2_gram0_run0 := by decide +kernel

private theorem box27641_2_gram0_run : box27641_2_start.bind (run row27641Orientation.signs 2 0x91848531) = box27641_2_gram0_run0 :=
  box27641_2_gram0_run0_eq

private def box27641_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram0_run0 0 0 5 9 (-103223365556491) false).map Grid.toRows)
private def box27641_2_gram0_left : Option (Grid 12) := box27641_2_gram0_leftRows.map Grid.ofRows
private theorem box27641_2_gram0_left_eq : splitChild? row27641Orientation.signs box27641_2_gram0_run0 0 0 5 9 (-103223365556491) false = box27641_2_gram0_left := by decide +kernel

private def box27641_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram0_run0 0 0 5 9 (-103223365556491) true).map Grid.toRows)
private def box27641_2_gram0_right : Option (Grid 12) := box27641_2_gram0_rightRows.map Grid.ofRows
private theorem box27641_2_gram0_right_eq : splitChild? row27641Orientation.signs box27641_2_gram0_run0 0 0 5 9 (-103223365556491) true = box27641_2_gram0_right := by decide +kernel

private def box27641_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram0_left.bind (run row27641Orientation.signs 21 0x97a8a897a395a051a84197a8a897a19595baba53a841a34197a8a395a19595ba75a9a9b5ba9543959153))).map Grid.toRows)
private def box27641_2_gram1_run0 : Option (Grid 12) := box27641_2_gram1_run0Rows.map Grid.ofRows
private theorem box27641_2_gram1_run0_eq : (box27641_2_gram0_left.bind (run row27641Orientation.signs 21 0x97a8a897a395a051a84197a8a897a19595baba53a841a34197a8a395a19595ba75a9a9b5ba9543959153)) = box27641_2_gram1_run0 := by decide +kernel

private theorem box27641_2_gram1_run : box27641_2_gram0_left.bind (run row27641Orientation.signs 21 0x97a8a897a395a051a84197a8a897a19595baba53a841a34197a8a395a19595ba75a9a9b5ba9543959153) = box27641_2_gram1_run0 :=
  box27641_2_gram1_run0_eq

private def box27641_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram1_run0 0 0 1 9 (96070183234717) false).map Grid.toRows)
private def box27641_2_gram1_left : Option (Grid 12) := box27641_2_gram1_leftRows.map Grid.ofRows
private theorem box27641_2_gram1_left_eq : splitChild? row27641Orientation.signs box27641_2_gram1_run0 0 0 1 9 (96070183234717) false = box27641_2_gram1_left := by decide +kernel

private def box27641_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram1_run0 0 0 1 9 (96070183234717) true).map Grid.toRows)
private def box27641_2_gram1_right : Option (Grid 12) := box27641_2_gram1_rightRows.map Grid.ofRows
private theorem box27641_2_gram1_right_eq : splitChild? row27641Orientation.signs box27641_2_gram1_run0 0 0 1 9 (96070183234717) true = box27641_2_gram1_right := by decide +kernel

private def box27641_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram1_left.bind (run row27641Orientation.signs 7 0x86b9b8a97183a841739881939641))).map Grid.toRows)
private def box27641_2_gram2_run0 : Option (Grid 12) := box27641_2_gram2_run0Rows.map Grid.ofRows
private theorem box27641_2_gram2_run0_eq : (box27641_2_gram1_left.bind (run row27641Orientation.signs 7 0x86b9b8a97183a841739881939641)) = box27641_2_gram2_run0 := by decide +kernel

private theorem box27641_2_gram2_run : box27641_2_gram1_left.bind (run row27641Orientation.signs 7 0x86b9b8a97183a841739881939641) = box27641_2_gram2_run0 :=
  box27641_2_gram2_run0_eq

private def box27641_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram2_run0 0 0 1 9 (71147668147712) false).map Grid.toRows)
private def box27641_2_gram2_left : Option (Grid 12) := box27641_2_gram2_leftRows.map Grid.ofRows
private theorem box27641_2_gram2_left_eq : splitChild? row27641Orientation.signs box27641_2_gram2_run0 0 0 1 9 (71147668147712) false = box27641_2_gram2_left := by decide +kernel

private def box27641_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram2_run0 0 0 1 9 (71147668147712) true).map Grid.toRows)
private def box27641_2_gram2_right : Option (Grid 12) := box27641_2_gram2_rightRows.map Grid.ofRows
private theorem box27641_2_gram2_right_eq : splitChild? row27641Orientation.signs box27641_2_gram2_run0 0 0 1 9 (71147668147712) true = box27641_2_gram2_right := by decide +kernel

private def box27641_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram2_left.bind (run row27641Orientation.signs 17 0x7062768186417190612070a997a8a08781946094809386918491a091809196419041))).map Grid.toRows)
private def box27641_2_gram3_run0 : Option (Grid 12) := box27641_2_gram3_run0Rows.map Grid.ofRows
private theorem box27641_2_gram3_run0_eq : (box27641_2_gram2_left.bind (run row27641Orientation.signs 17 0x7062768186417190612070a997a8a08781946094809386918491a091809196419041)) = box27641_2_gram3_run0 := by decide +kernel

private theorem box27641_2_gram3_run : box27641_2_gram2_left.bind (run row27641Orientation.signs 17 0x7062768186417190612070a997a8a08781946094809386918491a091809196419041) = box27641_2_gram3_run0 :=
  box27641_2_gram3_run0_eq

def box27641_2_gram3 : Tree 12 := .close 17 0x7062768186417190612070a997a8a08781946094809386918491a091809196419041
private theorem box27641_2_gram3_checked : box27641_2_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_2_gram3_run (by decide +kernel)

private def box27641_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram2_right.bind (run row27641Orientation.signs 19 0x70627691978171a970a997a8609471937183a841719070a997a8a195a0958193a09150919031))).map Grid.toRows)
private def box27641_2_gram4_run0 : Option (Grid 12) := box27641_2_gram4_run0Rows.map Grid.ofRows
private theorem box27641_2_gram4_run0_eq : (box27641_2_gram2_right.bind (run row27641Orientation.signs 19 0x70627691978171a970a997a8609471937183a841719070a997a8a195a0958193a09150919031)) = box27641_2_gram4_run0 := by decide +kernel

private theorem box27641_2_gram4_run : box27641_2_gram2_right.bind (run row27641Orientation.signs 19 0x70627691978171a970a997a8609471937183a841719070a997a8a195a0958193a09150919031) = box27641_2_gram4_run0 :=
  box27641_2_gram4_run0_eq

def box27641_2_gram4 : Tree 12 := .close 19 0x70627691978171a970a997a8609471937183a841719070a997a8a195a0958193a09150919031
private theorem box27641_2_gram4_checked : box27641_2_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram4_run (by decide +kernel)

def box27641_2_gram2 : Tree 12 := .split 7 0x86b9b8a97183a841739881939641 1 9 (71147668147712) box27641_2_gram3 box27641_2_gram4
private theorem box27641_2_gram2_checked : box27641_2_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram2_run box27641_2_gram2_left_eq box27641_2_gram2_right_eq box27641_2_gram3_checked box27641_2_gram4_checked

private def box27641_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram1_right.bind (run row27641Orientation.signs 32 0x90646072706276819671762086b9b8a970a997a871a8a89791a5609490a371939783ba53607276919671a341403195bab3a973a971a970a997a8a398a98743957193ba5354a1a051a8418641a34197a87398a89771a5a1958193439150919031))).map Grid.toRows)
private def box27641_2_gram5_run0 : Option (Grid 12) := box27641_2_gram5_run0Rows.map Grid.ofRows
private theorem box27641_2_gram5_run0_eq : (box27641_2_gram1_right.bind (run row27641Orientation.signs 32 0x90646072706276819671762086b9b8a970a997a871a8a89791a5609490a371939783ba53607276919671a341403195bab3a973a971a970a997a8a398a98743957193ba5354a1a051a8418641a34197a87398a89771a5a1958193439150919031)) = box27641_2_gram5_run0 := by decide +kernel

private def box27641_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram5_run0.bind (run row27641Orientation.signs 16 0x90646072706276819671762086b9b8a970a997a871a8a89791a5609490a37193))).map Grid.toRows)
private def box27641_2_gram5_run32 : Option (Grid 12) := box27641_2_gram5_run32Rows.map Grid.ofRows
private theorem box27641_2_gram5_run32_eq : (box27641_2_gram5_run0.bind (run row27641Orientation.signs 16 0x90646072706276819671762086b9b8a970a997a871a8a89791a5609490a37193)) = box27641_2_gram5_run32 := by decide +kernel

private theorem box27641_2_gram5_run : box27641_2_gram1_right.bind (run row27641Orientation.signs 48 0x90646072706276819671762086b9b8a970a997a871a8a89791a5609490a371939783ba53607276919671a341403195bab3a973a971a970a997a8a398a98743957193ba5354a1a051a8418641a34197a87398a89771a5a1958193439150919031) = box27641_2_gram5_run32 :=
  run_from_eq row27641Orientation.signs 32 16 0x90646072706276819671762086b9b8a970a997a871a8a89791a5609490a371939783ba53607276919671a341403195bab3a973a971a970a997a8a398a98743957193ba5354a1a051a8418641a34197a87398a89771a5a1958193439150919031 box27641_2_gram5_run0_eq (box27641_2_gram5_run32_eq)

def box27641_2_gram5 : Tree 12 := .close 48 0x90646072706276819671762086b9b8a970a997a871a8a89791a5609490a371939783ba53607276919671a341403195bab3a973a971a970a997a8a398a98743957193ba5354a1a051a8418641a34197a87398a89771a5a1958193439150919031
private theorem box27641_2_gram5_checked : box27641_2_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram5_run (by decide +kernel)

def box27641_2_gram1 : Tree 12 := .split 21 0x97a8a897a395a051a84197a8a897a19595baba53a841a34197a8a395a19595ba75a9a9b5ba9543959153 1 9 (96070183234717) box27641_2_gram2 box27641_2_gram5
private theorem box27641_2_gram1_checked : box27641_2_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram1_run box27641_2_gram1_left_eq box27641_2_gram1_right_eq box27641_2_gram2_checked box27641_2_gram5_checked

private theorem box27641_2_gram6_run : box27641_2_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_2_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_2_gram0_right

private def box27641_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram0_right 0 0 1 9 (125560671960009) false).map Grid.toRows)
private def box27641_2_gram6_left : Option (Grid 12) := box27641_2_gram6_leftRows.map Grid.ofRows
private theorem box27641_2_gram6_left_eq : splitChild? row27641Orientation.signs box27641_2_gram0_right 0 0 1 9 (125560671960009) false = box27641_2_gram6_left := by decide +kernel

private def box27641_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram0_right 0 0 1 9 (125560671960009) true).map Grid.toRows)
private def box27641_2_gram6_right : Option (Grid 12) := box27641_2_gram6_rightRows.map Grid.ofRows
private theorem box27641_2_gram6_right_eq : splitChild? row27641Orientation.signs box27641_2_gram0_right 0 0 1 9 (125560671960009) true = box27641_2_gram6_right := by decide +kernel

private def box27641_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram6_left.bind (run row27641Orientation.signs 8 0xa89797a8a89797a8a841a341a1944391))).map Grid.toRows)
private def box27641_2_gram7_run0 : Option (Grid 12) := box27641_2_gram7_run0Rows.map Grid.ofRows
private theorem box27641_2_gram7_run0_eq : (box27641_2_gram6_left.bind (run row27641Orientation.signs 8 0xa89797a8a89797a8a841a341a1944391)) = box27641_2_gram7_run0 := by decide +kernel

private theorem box27641_2_gram7_run : box27641_2_gram6_left.bind (run row27641Orientation.signs 8 0xa89797a8a89797a8a841a341a1944391) = box27641_2_gram7_run0 :=
  box27641_2_gram7_run0_eq

private def box27641_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram7_run0 0 0 5 9 (-59488447740189) false).map Grid.toRows)
private def box27641_2_gram7_left : Option (Grid 12) := box27641_2_gram7_leftRows.map Grid.ofRows
private theorem box27641_2_gram7_left_eq : splitChild? row27641Orientation.signs box27641_2_gram7_run0 0 0 5 9 (-59488447740189) false = box27641_2_gram7_left := by decide +kernel

private def box27641_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram7_run0 0 0 5 9 (-59488447740189) true).map Grid.toRows)
private def box27641_2_gram7_right : Option (Grid 12) := box27641_2_gram7_rightRows.map Grid.ofRows
private theorem box27641_2_gram7_right_eq : splitChild? row27641Orientation.signs box27641_2_gram7_run0 0 0 5 9 (-59488447740189) true = box27641_2_gram7_right := by decide +kernel

private theorem box27641_2_gram8_run : box27641_2_gram7_left.bind (run row27641Orientation.signs 0 0x0) = box27641_2_gram7_left :=
  run_from_zero row27641Orientation.signs 0 box27641_2_gram7_left

private def box27641_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram7_left 0 0 1 9 (85892912510358) false).map Grid.toRows)
private def box27641_2_gram8_left : Option (Grid 12) := box27641_2_gram8_leftRows.map Grid.ofRows
private theorem box27641_2_gram8_left_eq : splitChild? row27641Orientation.signs box27641_2_gram7_left 0 0 1 9 (85892912510358) false = box27641_2_gram8_left := by decide +kernel

private def box27641_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram7_left 0 0 1 9 (85892912510358) true).map Grid.toRows)
private def box27641_2_gram8_right : Option (Grid 12) := box27641_2_gram8_rightRows.map Grid.ofRows
private theorem box27641_2_gram8_right_eq : splitChild? row27641Orientation.signs box27641_2_gram7_left 0 0 1 9 (85892912510358) true = box27641_2_gram8_right := by decide +kernel

private def box27641_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram8_left.bind (run row27641Orientation.signs 12 0x6094718386b9b8a975a997a87398a051a8419641a1948193))).map Grid.toRows)
private def box27641_2_gram9_run0 : Option (Grid 12) := box27641_2_gram9_run0Rows.map Grid.ofRows
private theorem box27641_2_gram9_run0_eq : (box27641_2_gram8_left.bind (run row27641Orientation.signs 12 0x6094718386b9b8a975a997a87398a051a8419641a1948193)) = box27641_2_gram9_run0 := by decide +kernel

private theorem box27641_2_gram9_run : box27641_2_gram8_left.bind (run row27641Orientation.signs 12 0x6094718386b9b8a975a997a87398a051a8419641a1948193) = box27641_2_gram9_run0 :=
  box27641_2_gram9_run0_eq

private def box27641_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram9_run0 0 0 5 9 (-81355906648340) false).map Grid.toRows)
private def box27641_2_gram9_left : Option (Grid 12) := box27641_2_gram9_leftRows.map Grid.ofRows
private theorem box27641_2_gram9_left_eq : splitChild? row27641Orientation.signs box27641_2_gram9_run0 0 0 5 9 (-81355906648340) false = box27641_2_gram9_left := by decide +kernel

private def box27641_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram9_run0 0 0 5 9 (-81355906648340) true).map Grid.toRows)
private def box27641_2_gram9_right : Option (Grid 12) := box27641_2_gram9_rightRows.map Grid.ofRows
private theorem box27641_2_gram9_right_eq : splitChild? row27641Orientation.signs box27641_2_gram9_run0 0 0 5 9 (-81355906648340) true = box27641_2_gram9_right := by decide +kernel

private def box27641_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram9_left.bind (run row27641Orientation.signs 7 0x739897a8a89797a8a89797a8a897))).map Grid.toRows)
private def box27641_2_gram10_run0 : Option (Grid 12) := box27641_2_gram10_run0Rows.map Grid.ofRows
private theorem box27641_2_gram10_run0_eq : (box27641_2_gram9_left.bind (run row27641Orientation.signs 7 0x739897a8a89797a8a89797a8a897)) = box27641_2_gram10_run0 := by decide +kernel

private theorem box27641_2_gram10_run : box27641_2_gram9_left.bind (run row27641Orientation.signs 7 0x739897a8a89797a8a89797a8a897) = box27641_2_gram10_run0 :=
  box27641_2_gram10_run0_eq

private def box27641_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram10_run0 0 0 1 9 (66518613428062) false).map Grid.toRows)
private def box27641_2_gram10_left : Option (Grid 12) := box27641_2_gram10_leftRows.map Grid.ofRows
private theorem box27641_2_gram10_left_eq : splitChild? row27641Orientation.signs box27641_2_gram10_run0 0 0 1 9 (66518613428062) false = box27641_2_gram10_left := by decide +kernel

private def box27641_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram10_run0 0 0 1 9 (66518613428062) true).map Grid.toRows)
private def box27641_2_gram10_right : Option (Grid 12) := box27641_2_gram10_rightRows.map Grid.ofRows
private theorem box27641_2_gram10_right_eq : splitChild? row27641Orientation.signs box27641_2_gram10_run0 0 0 1 9 (66518613428062) true = box27641_2_gram10_right := by decide +kernel

private def box27641_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram10_left.bind (run row27641Orientation.signs 24 0x867171907620612071a970a9a08771a5a195a095a1948194609491848493809386914391a09180915091409196419041))).map Grid.toRows)
private def box27641_2_gram11_run0 : Option (Grid 12) := box27641_2_gram11_run0Rows.map Grid.ofRows
private theorem box27641_2_gram11_run0_eq : (box27641_2_gram10_left.bind (run row27641Orientation.signs 24 0x867171907620612071a970a9a08771a5a195a095a1948194609491848493809386914391a09180915091409196419041)) = box27641_2_gram11_run0 := by decide +kernel

private theorem box27641_2_gram11_run : box27641_2_gram10_left.bind (run row27641Orientation.signs 24 0x867171907620612071a970a9a08771a5a195a095a1948194609491848493809386914391a09180915091409196419041) = box27641_2_gram11_run0 :=
  box27641_2_gram11_run0_eq

def box27641_2_gram11 : Tree 12 := .close 24 0x867171907620612071a970a9a08771a5a195a095a1948194609491848493809386914391a09180915091409196419041
private theorem box27641_2_gram11_checked : box27641_2_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27641_2_gram11_run (by decide +kernel)

private def box27641_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram10_right.bind (run row27641Orientation.signs 24 0x7062768170a997a8a08771a5609486547193718386918591849154918091a84154907598859381935391a09150919031))).map Grid.toRows)
private def box27641_2_gram12_run0 : Option (Grid 12) := box27641_2_gram12_run0Rows.map Grid.ofRows
private theorem box27641_2_gram12_run0_eq : (box27641_2_gram10_right.bind (run row27641Orientation.signs 24 0x7062768170a997a8a08771a5609486547193718386918591849154918091a84154907598859381935391a09150919031)) = box27641_2_gram12_run0 := by decide +kernel

private theorem box27641_2_gram12_run : box27641_2_gram10_right.bind (run row27641Orientation.signs 24 0x7062768170a997a8a08771a5609486547193718386918591849154918091a84154907598859381935391a09150919031) = box27641_2_gram12_run0 :=
  box27641_2_gram12_run0_eq

def box27641_2_gram12 : Tree 12 := .close 24 0x7062768170a997a8a08771a5609486547193718386918591849154918091a84154907598859381935391a09150919031
private theorem box27641_2_gram12_checked : box27641_2_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram12_run (by decide +kernel)

def box27641_2_gram10 : Tree 12 := .split 7 0x739897a8a89797a8a89797a8a897 1 9 (66518613428062) box27641_2_gram11 box27641_2_gram12
private theorem box27641_2_gram10_checked : box27641_2_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram10_run box27641_2_gram10_left_eq box27641_2_gram10_right_eq box27641_2_gram11_checked box27641_2_gram12_checked

private def box27641_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram9_right.bind (run row27641Orientation.signs 10 0x7062769170919781719071a971a5a19570955091))).map Grid.toRows)
private def box27641_2_gram13_run0 : Option (Grid 12) := box27641_2_gram13_run0Rows.map Grid.ofRows
private theorem box27641_2_gram13_run0_eq : (box27641_2_gram9_right.bind (run row27641Orientation.signs 10 0x7062769170919781719071a971a5a19570955091)) = box27641_2_gram13_run0 := by decide +kernel

private theorem box27641_2_gram13_run : box27641_2_gram9_right.bind (run row27641Orientation.signs 10 0x7062769170919781719071a971a5a19570955091) = box27641_2_gram13_run0 :=
  box27641_2_gram13_run0_eq

def box27641_2_gram13 : Tree 12 := .close 10 0x7062769170919781719071a971a5a19570955091
private theorem box27641_2_gram13_checked : box27641_2_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram13_run (by decide +kernel)

def box27641_2_gram9 : Tree 12 := .split 12 0x6094718386b9b8a975a997a87398a051a8419641a1948193 5 9 (-81355906648340) box27641_2_gram10 box27641_2_gram13
private theorem box27641_2_gram9_checked : box27641_2_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram9_run box27641_2_gram9_left_eq box27641_2_gram9_right_eq box27641_2_gram10_checked box27641_2_gram13_checked

private def box27641_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram8_right.bind (run row27641Orientation.signs 15 0x71937398718397a87398a89797a86094a8414031a195819396b143919031))).map Grid.toRows)
private def box27641_2_gram14_run0 : Option (Grid 12) := box27641_2_gram14_run0Rows.map Grid.ofRows
private theorem box27641_2_gram14_run0_eq : (box27641_2_gram8_right.bind (run row27641Orientation.signs 15 0x71937398718397a87398a89797a86094a8414031a195819396b143919031)) = box27641_2_gram14_run0 := by decide +kernel

private theorem box27641_2_gram14_run : box27641_2_gram8_right.bind (run row27641Orientation.signs 15 0x71937398718397a87398a89797a86094a8414031a195819396b143919031) = box27641_2_gram14_run0 :=
  box27641_2_gram14_run0_eq

private def box27641_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram14_run0 0 0 5 9 (-81355906648340) false).map Grid.toRows)
private def box27641_2_gram14_left : Option (Grid 12) := box27641_2_gram14_leftRows.map Grid.ofRows
private theorem box27641_2_gram14_left_eq : splitChild? row27641Orientation.signs box27641_2_gram14_run0 0 0 5 9 (-81355906648340) false = box27641_2_gram14_left := by decide +kernel

private def box27641_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram14_run0 0 0 5 9 (-81355906648340) true).map Grid.toRows)
private def box27641_2_gram14_right : Option (Grid 12) := box27641_2_gram14_rightRows.map Grid.ofRows
private theorem box27641_2_gram14_right_eq : splitChild? row27641Orientation.signs box27641_2_gram14_run0 0 0 5 9 (-81355906648340) true = box27641_2_gram14_right := by decide +kernel

private def box27641_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram14_left.bind (run row27641Orientation.signs 10 0x71a5719375a997a87398a89797a8a051a841a195))).map Grid.toRows)
private def box27641_2_gram15_run0 : Option (Grid 12) := box27641_2_gram15_run0Rows.map Grid.ofRows
private theorem box27641_2_gram15_run0_eq : (box27641_2_gram14_left.bind (run row27641Orientation.signs 10 0x71a5719375a997a87398a89797a8a051a841a195)) = box27641_2_gram15_run0 := by decide +kernel

private theorem box27641_2_gram15_run : box27641_2_gram14_left.bind (run row27641Orientation.signs 10 0x71a5719375a997a87398a89797a8a051a841a195) = box27641_2_gram15_run0 :=
  box27641_2_gram15_run0_eq

private def box27641_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram15_run0 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27641_2_gram15_left : Option (Grid 12) := box27641_2_gram15_leftRows.map Grid.ofRows
private theorem box27641_2_gram15_left_eq : splitChild? row27641Orientation.signs box27641_2_gram15_run0 0 0 1 9 (105726792235183) false = box27641_2_gram15_left := by decide +kernel

private def box27641_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram15_run0 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27641_2_gram15_right : Option (Grid 12) := box27641_2_gram15_rightRows.map Grid.ofRows
private theorem box27641_2_gram15_right_eq : splitChild? row27641Orientation.signs box27641_2_gram15_run0 0 0 1 9 (105726792235183) true = box27641_2_gram15_right := by decide +kernel

private def box27641_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram15_left.bind (run row27641Orientation.signs 32 0x906460727691978196717190762070a9a987a087609471937062769180919781a8414031719070a97398a08760948493819371934391a09180917091978196419031))).map Grid.toRows)
private def box27641_2_gram16_run0 : Option (Grid 12) := box27641_2_gram16_run0Rows.map Grid.ofRows
private theorem box27641_2_gram16_run0_eq : (box27641_2_gram15_left.bind (run row27641Orientation.signs 32 0x906460727691978196717190762070a9a987a087609471937062769180919781a8414031719070a97398a08760948493819371934391a09180917091978196419031)) = box27641_2_gram16_run0 := by decide +kernel

private def box27641_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram16_run0.bind (run row27641Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27641_2_gram16_run32 : Option (Grid 12) := box27641_2_gram16_run32Rows.map Grid.ofRows
private theorem box27641_2_gram16_run32_eq : (box27641_2_gram16_run0.bind (run row27641Orientation.signs 1 0x9064)) = box27641_2_gram16_run32 := by decide +kernel

private theorem box27641_2_gram16_run : box27641_2_gram15_left.bind (run row27641Orientation.signs 33 0x906460727691978196717190762070a9a987a087609471937062769180919781a8414031719070a97398a08760948493819371934391a09180917091978196419031) = box27641_2_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x906460727691978196717190762070a9a987a087609471937062769180919781a8414031719070a97398a08760948493819371934391a09180917091978196419031 box27641_2_gram16_run0_eq (box27641_2_gram16_run32_eq)

def box27641_2_gram16 : Tree 12 := .close 33 0x906460727691978196717190762070a9a987a087609471937062769180919781a8414031719070a97398a08760948493819371934391a09180917091978196419031
private theorem box27641_2_gram16_checked : box27641_2_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_2_gram16_run (by decide +kernel)

private def box27641_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram15_right.bind (run row27641Orientation.signs 6 0x91a4a981a184849381934391))).map Grid.toRows)
private def box27641_2_gram17_run0 : Option (Grid 12) := box27641_2_gram17_run0Rows.map Grid.ofRows
private theorem box27641_2_gram17_run0_eq : (box27641_2_gram15_right.bind (run row27641Orientation.signs 6 0x91a4a981a184849381934391)) = box27641_2_gram17_run0 := by decide +kernel

private theorem box27641_2_gram17_run : box27641_2_gram15_right.bind (run row27641Orientation.signs 6 0x91a4a981a184849381934391) = box27641_2_gram17_run0 :=
  box27641_2_gram17_run0_eq

def box27641_2_gram17 : Tree 12 := .close 6 0x91a4a981a184849381934391
private theorem box27641_2_gram17_checked : box27641_2_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram17_run (by decide +kernel)

def box27641_2_gram15 : Tree 12 := .split 10 0x71a5719375a997a87398a89797a8a051a841a195 1 9 (105726792235183) box27641_2_gram16 box27641_2_gram17
private theorem box27641_2_gram15_checked : box27641_2_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram15_run box27641_2_gram15_left_eq box27641_2_gram15_right_eq box27641_2_gram16_checked box27641_2_gram17_checked

private def box27641_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram14_right.bind (run row27641Orientation.signs 32 0x762070a9a097a987609460727062769197819671a84170a9a097a987a18771a5719370627691a0919781a84175a971a97398a18771a5719370919781a841a18771a5a051a84175a97598a1958593))).map Grid.toRows)
private def box27641_2_gram18_run0 : Option (Grid 12) := box27641_2_gram18_run0Rows.map Grid.ofRows
private theorem box27641_2_gram18_run0_eq : (box27641_2_gram14_right.bind (run row27641Orientation.signs 32 0x762070a9a097a987609460727062769197819671a84170a9a097a987a18771a5719370627691a0919781a84175a971a97398a18771a5719370919781a841a18771a5a051a84175a97598a1958593)) = box27641_2_gram18_run0 := by decide +kernel

private def box27641_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram18_run0.bind (run row27641Orientation.signs 7 0x762070a9a097a987609460727062))).map Grid.toRows)
private def box27641_2_gram18_run32 : Option (Grid 12) := box27641_2_gram18_run32Rows.map Grid.ofRows
private theorem box27641_2_gram18_run32_eq : (box27641_2_gram18_run0.bind (run row27641Orientation.signs 7 0x762070a9a097a987609460727062)) = box27641_2_gram18_run32 := by decide +kernel

private theorem box27641_2_gram18_run : box27641_2_gram14_right.bind (run row27641Orientation.signs 39 0x762070a9a097a987609460727062769197819671a84170a9a097a987a18771a5719370627691a0919781a84175a971a97398a18771a5719370919781a841a18771a5a051a84175a97598a1958593) = box27641_2_gram18_run32 :=
  run_from_eq row27641Orientation.signs 32 7 0x762070a9a097a987609460727062769197819671a84170a9a097a987a18771a5719370627691a0919781a84175a971a97398a18771a5719370919781a841a18771a5a051a84175a97598a1958593 box27641_2_gram18_run0_eq (box27641_2_gram18_run32_eq)

def box27641_2_gram18 : Tree 12 := .close 39 0x762070a9a097a987609460727062769197819671a84170a9a097a987a18771a5719370627691a0919781a84175a971a97398a18771a5719370919781a841a18771a5a051a84175a97598a1958593
private theorem box27641_2_gram18_checked : box27641_2_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram18_run (by decide +kernel)

def box27641_2_gram14 : Tree 12 := .split 15 0x71937398718397a87398a89797a86094a8414031a195819396b143919031 5 9 (-81355906648340) box27641_2_gram15 box27641_2_gram18
private theorem box27641_2_gram14_checked : box27641_2_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_2_gram14_run box27641_2_gram14_left_eq box27641_2_gram14_right_eq box27641_2_gram15_checked box27641_2_gram18_checked

def box27641_2_gram8 : Tree 12 := .split 0 0x0 1 9 (85892912510358) box27641_2_gram9 box27641_2_gram14
private theorem box27641_2_gram8_checked : box27641_2_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram8_run box27641_2_gram8_left_eq box27641_2_gram8_right_eq box27641_2_gram9_checked box27641_2_gram14_checked

private def box27641_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram7_right.bind (run row27641Orientation.signs 26 0x73a5a395a975a3757593975375a97398a38797a59783759873987395978375a997a87398a897739575a997a8a89585a975988593))).map Grid.toRows)
private def box27641_2_gram19_run0 : Option (Grid 12) := box27641_2_gram19_run0Rows.map Grid.ofRows
private theorem box27641_2_gram19_run0_eq : (box27641_2_gram7_right.bind (run row27641Orientation.signs 26 0x73a5a395a975a3757593975375a97398a38797a59783759873987395978375a997a87398a897739575a997a8a89585a975988593)) = box27641_2_gram19_run0 := by decide +kernel

private theorem box27641_2_gram19_run : box27641_2_gram7_right.bind (run row27641Orientation.signs 26 0x73a5a395a975a3757593975375a97398a38797a59783759873987395978375a997a87398a897739575a997a8a89585a975988593) = box27641_2_gram19_run0 :=
  box27641_2_gram19_run0_eq

def box27641_2_gram19 : Tree 12 := .close 26 0x73a5a395a975a3757593975375a97398a38797a59783759873987395978375a997a87398a897739575a997a8a89585a975988593
private theorem box27641_2_gram19_checked : box27641_2_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram19_run (by decide +kernel)

def box27641_2_gram7 : Tree 12 := .split 8 0xa89797a8a89797a8a841a341a1944391 5 9 (-59488447740189) box27641_2_gram8 box27641_2_gram19
private theorem box27641_2_gram7_checked : box27641_2_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram7_run box27641_2_gram7_left_eq box27641_2_gram7_right_eq box27641_2_gram8_checked box27641_2_gram19_checked

private def box27641_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram6_right.bind (run row27641Orientation.signs 8 0xa89797a8a89797a8a841a195819396b1))).map Grid.toRows)
private def box27641_2_gram20_run0 : Option (Grid 12) := box27641_2_gram20_run0Rows.map Grid.ofRows
private theorem box27641_2_gram20_run0_eq : (box27641_2_gram6_right.bind (run row27641Orientation.signs 8 0xa89797a8a89797a8a841a195819396b1)) = box27641_2_gram20_run0 := by decide +kernel

private theorem box27641_2_gram20_run : box27641_2_gram6_right.bind (run row27641Orientation.signs 8 0xa89797a8a89797a8a841a195819396b1) = box27641_2_gram20_run0 :=
  box27641_2_gram20_run0_eq

private def box27641_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram20_run0 0 0 5 9 (-59488447740189) false).map Grid.toRows)
private def box27641_2_gram20_left : Option (Grid 12) := box27641_2_gram20_leftRows.map Grid.ofRows
private theorem box27641_2_gram20_left_eq : splitChild? row27641Orientation.signs box27641_2_gram20_run0 0 0 5 9 (-59488447740189) false = box27641_2_gram20_left := by decide +kernel

private def box27641_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram20_run0 0 0 5 9 (-59488447740189) true).map Grid.toRows)
private def box27641_2_gram20_right : Option (Grid 12) := box27641_2_gram20_rightRows.map Grid.ofRows
private theorem box27641_2_gram20_right_eq : splitChild? row27641Orientation.signs box27641_2_gram20_run0 0 0 5 9 (-59488447740189) true = box27641_2_gram20_right := by decide +kernel

private def box27641_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram20_left.bind (run row27641Orientation.signs 29 0x97a8a3987398a89771a5a19375a997a8a398a897a84197a8a193a841a398a897a193a34197a8a398a89797a843914381a841b195a19581939153))).map Grid.toRows)
private def box27641_2_gram21_run0 : Option (Grid 12) := box27641_2_gram21_run0Rows.map Grid.ofRows
private theorem box27641_2_gram21_run0_eq : (box27641_2_gram20_left.bind (run row27641Orientation.signs 29 0x97a8a3987398a89771a5a19375a997a8a398a897a84197a8a193a841a398a897a193a34197a8a398a89797a843914381a841b195a19581939153)) = box27641_2_gram21_run0 := by decide +kernel

private theorem box27641_2_gram21_run : box27641_2_gram20_left.bind (run row27641Orientation.signs 29 0x97a8a3987398a89771a5a19375a997a8a398a897a84197a8a193a841a398a897a193a34197a8a398a89797a843914381a841b195a19581939153) = box27641_2_gram21_run0 :=
  box27641_2_gram21_run0_eq

private def box27641_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram21_run0 0 0 1 9 (153633401135546) false).map Grid.toRows)
private def box27641_2_gram21_left : Option (Grid 12) := box27641_2_gram21_leftRows.map Grid.ofRows
private theorem box27641_2_gram21_left_eq : splitChild? row27641Orientation.signs box27641_2_gram21_run0 0 0 1 9 (153633401135546) false = box27641_2_gram21_left := by decide +kernel

private def box27641_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_2_gram21_run0 0 0 1 9 (153633401135546) true).map Grid.toRows)
private def box27641_2_gram21_right : Option (Grid 12) := box27641_2_gram21_rightRows.map Grid.ofRows
private theorem box27641_2_gram21_right_eq : splitChild? row27641Orientation.signs box27641_2_gram21_run0 0 0 1 9 (153633401135546) true = box27641_2_gram21_right := by decide +kernel

private def box27641_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram21_left.bind (run row27641Orientation.signs 32 0xa18771b6b17571a476b3b7a375a37193ba5363727481a841a3418490749076206120321071bab7a975a973a970a997a8b798a3987398a897a98763946094a184b8a38493ba5380437062b8914381a051a841a3418031403176216021216097a8a398a89761946094a19381937193439150914091a8419031))).map Grid.toRows)
private def box27641_2_gram22_run0 : Option (Grid 12) := box27641_2_gram22_run0Rows.map Grid.ofRows
private theorem box27641_2_gram22_run0_eq : (box27641_2_gram21_left.bind (run row27641Orientation.signs 32 0xa18771b6b17571a476b3b7a375a37193ba5363727481a841a3418490749076206120321071bab7a975a973a970a997a8b798a3987398a897a98763946094a184b8a38493ba5380437062b8914381a051a841a3418031403176216021216097a8a398a89761946094a19381937193439150914091a8419031)) = box27641_2_gram22_run0 := by decide +kernel

private def box27641_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram22_run0.bind (run row27641Orientation.signs 28 0xa18771b6b17571a476b3b7a375a37193ba5363727481a841a3418490749076206120321071bab7a975a973a970a997a8b798a3987398a897))).map Grid.toRows)
private def box27641_2_gram22_run32 : Option (Grid 12) := box27641_2_gram22_run32Rows.map Grid.ofRows
private theorem box27641_2_gram22_run32_eq : (box27641_2_gram22_run0.bind (run row27641Orientation.signs 28 0xa18771b6b17571a476b3b7a375a37193ba5363727481a841a3418490749076206120321071bab7a975a973a970a997a8b798a3987398a897)) = box27641_2_gram22_run32 := by decide +kernel

private theorem box27641_2_gram22_run : box27641_2_gram21_left.bind (run row27641Orientation.signs 60 0xa18771b6b17571a476b3b7a375a37193ba5363727481a841a3418490749076206120321071bab7a975a973a970a997a8b798a3987398a897a98763946094a184b8a38493ba5380437062b8914381a051a841a3418031403176216021216097a8a398a89761946094a19381937193439150914091a8419031) = box27641_2_gram22_run32 :=
  run_from_eq row27641Orientation.signs 32 28 0xa18771b6b17571a476b3b7a375a37193ba5363727481a841a3418490749076206120321071bab7a975a973a970a997a8b798a3987398a897a98763946094a184b8a38493ba5380437062b8914381a051a841a3418031403176216021216097a8a398a89761946094a19381937193439150914091a8419031 box27641_2_gram22_run0_eq (box27641_2_gram22_run32_eq)

def box27641_2_gram22 : Tree 12 := .close 60 0xa18771b6b17571a476b3b7a375a37193ba5363727481a841a3418490749076206120321071bab7a975a973a970a997a8b798a3987398a897a98763946094a184b8a38493ba5380437062b8914381a051a841a3418031403176216021216097a8a398a89761946094a19381937193439150914091a8419031
private theorem box27641_2_gram22_checked : box27641_2_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27641_2_gram22_run (by decide +kernel)

private def box27641_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram21_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_2_gram23_run0 : Option (Grid 12) := box27641_2_gram23_run0Rows.map Grid.ofRows
private theorem box27641_2_gram23_run0_eq : (box27641_2_gram21_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_2_gram23_run0 := by decide +kernel

private theorem box27641_2_gram23_run : box27641_2_gram21_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_2_gram23_run0 :=
  box27641_2_gram23_run0_eq

def box27641_2_gram23 : Tree 12 := .close 1 0x9051
private theorem box27641_2_gram23_checked : box27641_2_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram23_run (by decide +kernel)

def box27641_2_gram21 : Tree 12 := .split 29 0x97a8a3987398a89771a5a19375a997a8a398a897a84197a8a193a841a398a897a193a34197a8a398a89797a843914381a841b195a19581939153 1 9 (153633401135546) box27641_2_gram22 box27641_2_gram23
private theorem box27641_2_gram21_checked : box27641_2_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27641_2_gram21_run box27641_2_gram21_left_eq box27641_2_gram21_right_eq box27641_2_gram22_checked box27641_2_gram23_checked

private def box27641_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_2_gram20_right.bind (run row27641Orientation.signs 26 0x71a5a195a9757593719371839573975375a9739897a57395978375a975987398739597837398739575a997a8a89585a975988593))).map Grid.toRows)
private def box27641_2_gram24_run0 : Option (Grid 12) := box27641_2_gram24_run0Rows.map Grid.ofRows
private theorem box27641_2_gram24_run0_eq : (box27641_2_gram20_right.bind (run row27641Orientation.signs 26 0x71a5a195a9757593719371839573975375a9739897a57395978375a975987398739597837398739575a997a8a89585a975988593)) = box27641_2_gram24_run0 := by decide +kernel

private theorem box27641_2_gram24_run : box27641_2_gram20_right.bind (run row27641Orientation.signs 26 0x71a5a195a9757593719371839573975375a9739897a57395978375a975987398739597837398739575a997a8a89585a975988593) = box27641_2_gram24_run0 :=
  box27641_2_gram24_run0_eq

def box27641_2_gram24 : Tree 12 := .close 26 0x71a5a195a9757593719371839573975375a9739897a57395978375a975987398739597837398739575a997a8a89585a975988593
private theorem box27641_2_gram24_checked : box27641_2_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box27641_2_gram24_run (by decide +kernel)

def box27641_2_gram20 : Tree 12 := .split 8 0xa89797a8a89797a8a841a195819396b1 5 9 (-59488447740189) box27641_2_gram21 box27641_2_gram24
private theorem box27641_2_gram20_checked : box27641_2_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27641_2_gram20_run box27641_2_gram20_left_eq box27641_2_gram20_right_eq box27641_2_gram21_checked box27641_2_gram24_checked

def box27641_2_gram6 : Tree 12 := .split 0 0x0 1 9 (125560671960009) box27641_2_gram7 box27641_2_gram20
private theorem box27641_2_gram6_checked : box27641_2_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_2_gram6_run box27641_2_gram6_left_eq box27641_2_gram6_right_eq box27641_2_gram7_checked box27641_2_gram20_checked

def box27641_2_gram0 : Tree 12 := .split 2 0x91848531 5 9 (-103223365556491) box27641_2_gram1 box27641_2_gram6
private theorem box27641_2_gram0_checked : box27641_2_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_2_start = true :=
  Tree.checkToFrom_split_eq box27641_2_gram0_run box27641_2_gram0_left_eq box27641_2_gram0_right_eq box27641_2_gram1_checked box27641_2_gram6_checked

def box27641_2 : CoherenceTree 12 := .box box27641_2_gram0

theorem box27641_2_checked : box27641_2.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27641_2_gram0)
    box27641_2_start_eq box27641_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
