module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27641_3_start : Option (Grid 12) := box27641_3_startRows.map Grid.ofRows
private theorem box27641_3_start_eq : (some (angleStart row27641Pattern row27641Cuts (204896190859312, 205265626766245))) = box27641_3_start := by decide +kernel

private def box27641_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_start.bind (run row27641Orientation.signs 2 0x91848531))).map Grid.toRows)
private def box27641_3_gram0_run0 : Option (Grid 12) := box27641_3_gram0_run0Rows.map Grid.ofRows
private theorem box27641_3_gram0_run0_eq : (box27641_3_start.bind (run row27641Orientation.signs 2 0x91848531)) = box27641_3_gram0_run0 := by decide +kernel

private theorem box27641_3_gram0_run : box27641_3_start.bind (run row27641Orientation.signs 2 0x91848531) = box27641_3_gram0_run0 :=
  box27641_3_gram0_run0_eq

private def box27641_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram0_run0 0 0 5 9 (-103380827798759) false).map Grid.toRows)
private def box27641_3_gram0_left : Option (Grid 12) := box27641_3_gram0_leftRows.map Grid.ofRows
private theorem box27641_3_gram0_left_eq : splitChild? row27641Orientation.signs box27641_3_gram0_run0 0 0 5 9 (-103380827798759) false = box27641_3_gram0_left := by decide +kernel

private def box27641_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram0_run0 0 0 5 9 (-103380827798759) true).map Grid.toRows)
private def box27641_3_gram0_right : Option (Grid 12) := box27641_3_gram0_rightRows.map Grid.ofRows
private theorem box27641_3_gram0_right_eq : splitChild? row27641Orientation.signs box27641_3_gram0_run0 0 0 5 9 (-103380827798759) true = box27641_3_gram0_right := by decide +kernel

private def box27641_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram0_left.bind (run row27641Orientation.signs 22 0x97a87398a89797a8a897a395a84197a8a195a051504195baba53a34175a9a9b5ba95a3954395a19554939153))).map Grid.toRows)
private def box27641_3_gram1_run0 : Option (Grid 12) := box27641_3_gram1_run0Rows.map Grid.ofRows
private theorem box27641_3_gram1_run0_eq : (box27641_3_gram0_left.bind (run row27641Orientation.signs 22 0x97a87398a89797a8a897a395a84197a8a195a051504195baba53a34175a9a9b5ba95a3954395a19554939153)) = box27641_3_gram1_run0 := by decide +kernel

private theorem box27641_3_gram1_run : box27641_3_gram0_left.bind (run row27641Orientation.signs 22 0x97a87398a89797a8a897a395a84197a8a195a051504195baba53a34175a9a9b5ba95a3954395a19554939153) = box27641_3_gram1_run0 :=
  box27641_3_gram1_run0_eq

private def box27641_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram1_run0 0 0 1 9 (96317658479016) false).map Grid.toRows)
private def box27641_3_gram1_left : Option (Grid 12) := box27641_3_gram1_leftRows.map Grid.ofRows
private theorem box27641_3_gram1_left_eq : splitChild? row27641Orientation.signs box27641_3_gram1_run0 0 0 1 9 (96317658479016) false = box27641_3_gram1_left := by decide +kernel

private def box27641_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram1_run0 0 0 1 9 (96317658479016) true).map Grid.toRows)
private def box27641_3_gram1_right : Option (Grid 12) := box27641_3_gram1_rightRows.map Grid.ofRows
private theorem box27641_3_gram1_right_eq : splitChild? row27641Orientation.signs box27641_3_gram1_run0 0 0 1 9 (96317658479016) true = box27641_3_gram1_right := by decide +kernel

private def box27641_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram1_left.bind (run row27641Orientation.signs 15 0x97a8a897a84197a8a897a19595ba86b9b8a997a8ba53a841a34181939641))).map Grid.toRows)
private def box27641_3_gram2_run0 : Option (Grid 12) := box27641_3_gram2_run0Rows.map Grid.ofRows
private theorem box27641_3_gram2_run0_eq : (box27641_3_gram1_left.bind (run row27641Orientation.signs 15 0x97a8a897a84197a8a897a19595ba86b9b8a997a8ba53a841a34181939641)) = box27641_3_gram2_run0 := by decide +kernel

private theorem box27641_3_gram2_run : box27641_3_gram1_left.bind (run row27641Orientation.signs 15 0x97a8a897a84197a8a897a19595ba86b9b8a997a8ba53a841a34181939641) = box27641_3_gram2_run0 :=
  box27641_3_gram2_run0_eq

private def box27641_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram2_run0 0 0 1 9 (71718816050340) false).map Grid.toRows)
private def box27641_3_gram2_left : Option (Grid 12) := box27641_3_gram2_leftRows.map Grid.ofRows
private theorem box27641_3_gram2_left_eq : splitChild? row27641Orientation.signs box27641_3_gram2_run0 0 0 1 9 (71718816050340) false = box27641_3_gram2_left := by decide +kernel

private def box27641_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram2_run0 0 0 1 9 (71718816050340) true).map Grid.toRows)
private def box27641_3_gram2_right : Option (Grid 12) := box27641_3_gram2_rightRows.map Grid.ofRows
private theorem box27641_3_gram2_right_eq : splitChild? row27641Orientation.signs box27641_3_gram2_run0 0 0 1 9 (71718816050340) true = box27641_3_gram2_right := by decide +kernel

private def box27641_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram2_left.bind (run row27641Orientation.signs 20 0x7062768186417190612071a970a9a0878194609491848493809386914391a0918091409196419041))).map Grid.toRows)
private def box27641_3_gram3_run0 : Option (Grid 12) := box27641_3_gram3_run0Rows.map Grid.ofRows
private theorem box27641_3_gram3_run0_eq : (box27641_3_gram2_left.bind (run row27641Orientation.signs 20 0x7062768186417190612071a970a9a0878194609491848493809386914391a0918091409196419041)) = box27641_3_gram3_run0 := by decide +kernel

private theorem box27641_3_gram3_run : box27641_3_gram2_left.bind (run row27641Orientation.signs 20 0x7062768186417190612071a970a9a0878194609491848493809386914391a0918091409196419041) = box27641_3_gram3_run0 :=
  box27641_3_gram3_run0_eq

def box27641_3_gram3 : Tree 12 := .close 20 0x7062768186417190612071a970a9a0878194609491848493809386914391a0918091409196419041
private theorem box27641_3_gram3_checked : box27641_3_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_3_gram3_run (by decide +kernel)

private def box27641_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram2_right.bind (run row27641Orientation.signs 16 0x70627691978171a970a997a8609471937183a841719070a9a1958193a0919031))).map Grid.toRows)
private def box27641_3_gram4_run0 : Option (Grid 12) := box27641_3_gram4_run0Rows.map Grid.ofRows
private theorem box27641_3_gram4_run0_eq : (box27641_3_gram2_right.bind (run row27641Orientation.signs 16 0x70627691978171a970a997a8609471937183a841719070a9a1958193a0919031)) = box27641_3_gram4_run0 := by decide +kernel

private theorem box27641_3_gram4_run : box27641_3_gram2_right.bind (run row27641Orientation.signs 16 0x70627691978171a970a997a8609471937183a841719070a9a1958193a0919031) = box27641_3_gram4_run0 :=
  box27641_3_gram4_run0_eq

def box27641_3_gram4 : Tree 12 := .close 16 0x70627691978171a970a997a8609471937183a841719070a9a1958193a0919031
private theorem box27641_3_gram4_checked : box27641_3_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram4_run (by decide +kernel)

def box27641_3_gram2 : Tree 12 := .split 15 0x97a8a897a84197a8a897a19595ba86b9b8a997a8ba53a841a34181939641 1 9 (71718816050340) box27641_3_gram3 box27641_3_gram4
private theorem box27641_3_gram2_checked : box27641_3_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram2_run box27641_3_gram2_left_eq box27641_3_gram2_right_eq box27641_3_gram3_checked box27641_3_gram4_checked

private def box27641_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram1_right.bind (run row27641Orientation.signs 32 0x946096409610609490a36072706276919671762070a997a871a8a398a89791a5609490a37193978360727691a341403195ba73a971a970a997a8a398a987439596547193ba5354a1a051a841a34171a5a1958193439150919031))).map Grid.toRows)
private def box27641_3_gram5_run0 : Option (Grid 12) := box27641_3_gram5_run0Rows.map Grid.ofRows
private theorem box27641_3_gram5_run0_eq : (box27641_3_gram1_right.bind (run row27641Orientation.signs 32 0x946096409610609490a36072706276919671762070a997a871a8a398a89791a5609490a37193978360727691a341403195ba73a971a970a997a8a398a987439596547193ba5354a1a051a841a34171a5a1958193439150919031)) = box27641_3_gram5_run0 := by decide +kernel

private def box27641_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram5_run0.bind (run row27641Orientation.signs 13 0x946096409610609490a36072706276919671762070a997a871a8))).map Grid.toRows)
private def box27641_3_gram5_run32 : Option (Grid 12) := box27641_3_gram5_run32Rows.map Grid.ofRows
private theorem box27641_3_gram5_run32_eq : (box27641_3_gram5_run0.bind (run row27641Orientation.signs 13 0x946096409610609490a36072706276919671762070a997a871a8)) = box27641_3_gram5_run32 := by decide +kernel

private theorem box27641_3_gram5_run : box27641_3_gram1_right.bind (run row27641Orientation.signs 45 0x946096409610609490a36072706276919671762070a997a871a8a398a89791a5609490a37193978360727691a341403195ba73a971a970a997a8a398a987439596547193ba5354a1a051a841a34171a5a1958193439150919031) = box27641_3_gram5_run32 :=
  run_from_eq row27641Orientation.signs 32 13 0x946096409610609490a36072706276919671762070a997a871a8a398a89791a5609490a37193978360727691a341403195ba73a971a970a997a8a398a987439596547193ba5354a1a051a841a34171a5a1958193439150919031 box27641_3_gram5_run0_eq (box27641_3_gram5_run32_eq)

def box27641_3_gram5 : Tree 12 := .close 45 0x946096409610609490a36072706276919671762070a997a871a8a398a89791a5609490a37193978360727691a341403195ba73a971a970a997a8a398a987439596547193ba5354a1a051a841a34171a5a1958193439150919031
private theorem box27641_3_gram5_checked : box27641_3_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram5_run (by decide +kernel)

def box27641_3_gram1 : Tree 12 := .split 22 0x97a87398a89797a8a897a395a84197a8a195a051504195baba53a34175a9a9b5ba95a3954395a19554939153 1 9 (96317658479016) box27641_3_gram2 box27641_3_gram5
private theorem box27641_3_gram1_checked : box27641_3_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram1_run box27641_3_gram1_left_eq box27641_3_gram1_right_eq box27641_3_gram2_checked box27641_3_gram5_checked

private theorem box27641_3_gram6_run : box27641_3_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_3_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_3_gram0_right

private def box27641_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram0_right 0 0 1 9 (126192800193955) false).map Grid.toRows)
private def box27641_3_gram6_left : Option (Grid 12) := box27641_3_gram6_leftRows.map Grid.ofRows
private theorem box27641_3_gram6_left_eq : splitChild? row27641Orientation.signs box27641_3_gram0_right 0 0 1 9 (126192800193955) false = box27641_3_gram6_left := by decide +kernel

private def box27641_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram0_right 0 0 1 9 (126192800193955) true).map Grid.toRows)
private def box27641_3_gram6_right : Option (Grid 12) := box27641_3_gram6_rightRows.map Grid.ofRows
private theorem box27641_3_gram6_right_eq : splitChild? row27641Orientation.signs box27641_3_gram0_right 0 0 1 9 (126192800193955) true = box27641_3_gram6_right := by decide +kernel

private def box27641_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram6_left.bind (run row27641Orientation.signs 2 0xa897a194))).map Grid.toRows)
private def box27641_3_gram7_run0 : Option (Grid 12) := box27641_3_gram7_run0Rows.map Grid.ofRows
private theorem box27641_3_gram7_run0_eq : (box27641_3_gram6_left.bind (run row27641Orientation.signs 2 0xa897a194)) = box27641_3_gram7_run0 := by decide +kernel

private theorem box27641_3_gram7_run : box27641_3_gram6_left.bind (run row27641Orientation.signs 2 0xa897a194) = box27641_3_gram7_run0 :=
  box27641_3_gram7_run0_eq

private def box27641_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram7_run0 0 0 5 9 (-60104546477701) false).map Grid.toRows)
private def box27641_3_gram7_left : Option (Grid 12) := box27641_3_gram7_leftRows.map Grid.ofRows
private theorem box27641_3_gram7_left_eq : splitChild? row27641Orientation.signs box27641_3_gram7_run0 0 0 5 9 (-60104546477701) false = box27641_3_gram7_left := by decide +kernel

private def box27641_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram7_run0 0 0 5 9 (-60104546477701) true).map Grid.toRows)
private def box27641_3_gram7_right : Option (Grid 12) := box27641_3_gram7_rightRows.map Grid.ofRows
private theorem box27641_3_gram7_right_eq : splitChild? row27641Orientation.signs box27641_3_gram7_run0 0 0 5 9 (-60104546477701) true = box27641_3_gram7_right := by decide +kernel

private theorem box27641_3_gram8_run : box27641_3_gram7_left.bind (run row27641Orientation.signs 0 0x0) = box27641_3_gram7_left :=
  run_from_zero row27641Orientation.signs 0 box27641_3_gram7_left

private def box27641_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram7_left 0 0 1 9 (86656386907810) false).map Grid.toRows)
private def box27641_3_gram8_left : Option (Grid 12) := box27641_3_gram8_leftRows.map Grid.ofRows
private theorem box27641_3_gram8_left_eq : splitChild? row27641Orientation.signs box27641_3_gram7_left 0 0 1 9 (86656386907810) false = box27641_3_gram8_left := by decide +kernel

private def box27641_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram7_left 0 0 1 9 (86656386907810) true).map Grid.toRows)
private def box27641_3_gram8_right : Option (Grid 12) := box27641_3_gram8_rightRows.map Grid.ofRows
private theorem box27641_3_gram8_right_eq : splitChild? row27641Orientation.signs box27641_3_gram7_left 0 0 1 9 (86656386907810) true = box27641_3_gram8_right := by decide +kernel

private def box27641_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram8_left.bind (run row27641Orientation.signs 18 0x75a997a87398a89760947183869186b9b8a997a87398a897a051a841964197a8a1948193))).map Grid.toRows)
private def box27641_3_gram9_run0 : Option (Grid 12) := box27641_3_gram9_run0Rows.map Grid.ofRows
private theorem box27641_3_gram9_run0_eq : (box27641_3_gram8_left.bind (run row27641Orientation.signs 18 0x75a997a87398a89760947183869186b9b8a997a87398a897a051a841964197a8a1948193)) = box27641_3_gram9_run0 := by decide +kernel

private theorem box27641_3_gram9_run : box27641_3_gram8_left.bind (run row27641Orientation.signs 18 0x75a997a87398a89760947183869186b9b8a997a87398a897a051a841964197a8a1948193) = box27641_3_gram9_run0 :=
  box27641_3_gram9_run0_eq

private def box27641_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram9_run0 0 0 5 9 (-81742687138230) false).map Grid.toRows)
private def box27641_3_gram9_left : Option (Grid 12) := box27641_3_gram9_leftRows.map Grid.ofRows
private theorem box27641_3_gram9_left_eq : splitChild? row27641Orientation.signs box27641_3_gram9_run0 0 0 5 9 (-81742687138230) false = box27641_3_gram9_left := by decide +kernel

private def box27641_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram9_run0 0 0 5 9 (-81742687138230) true).map Grid.toRows)
private def box27641_3_gram9_right : Option (Grid 12) := box27641_3_gram9_rightRows.map Grid.ofRows
private theorem box27641_3_gram9_right_eq : splitChild? row27641Orientation.signs box27641_3_gram9_run0 0 0 5 9 (-81742687138230) true = box27641_3_gram9_right := by decide +kernel

private theorem box27641_3_gram10_run : box27641_3_gram9_left.bind (run row27641Orientation.signs 0 0x0) = box27641_3_gram9_left :=
  run_from_zero row27641Orientation.signs 0 box27641_3_gram9_left

private def box27641_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram9_left 0 0 1 9 (67359591407578) false).map Grid.toRows)
private def box27641_3_gram10_left : Option (Grid 12) := box27641_3_gram10_leftRows.map Grid.ofRows
private theorem box27641_3_gram10_left_eq : splitChild? row27641Orientation.signs box27641_3_gram9_left 0 0 1 9 (67359591407578) false = box27641_3_gram10_left := by decide +kernel

private def box27641_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram9_left 0 0 1 9 (67359591407578) true).map Grid.toRows)
private def box27641_3_gram10_right : Option (Grid 12) := box27641_3_gram10_rightRows.map Grid.ofRows
private theorem box27641_3_gram10_right_eq : splitChild? row27641Orientation.signs box27641_3_gram9_left 0 0 1 9 (67359591407578) true = box27641_3_gram10_right := by decide +kernel

private def box27641_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram10_left.bind (run row27641Orientation.signs 16 0x7062768171908620612070a9a095709581946094a09180915091409196419041))).map Grid.toRows)
private def box27641_3_gram11_run0 : Option (Grid 12) := box27641_3_gram11_run0Rows.map Grid.ofRows
private theorem box27641_3_gram11_run0_eq : (box27641_3_gram10_left.bind (run row27641Orientation.signs 16 0x7062768171908620612070a9a095709581946094a09180915091409196419041)) = box27641_3_gram11_run0 := by decide +kernel

private theorem box27641_3_gram11_run : box27641_3_gram10_left.bind (run row27641Orientation.signs 16 0x7062768171908620612070a9a095709581946094a09180915091409196419041) = box27641_3_gram11_run0 :=
  box27641_3_gram11_run0_eq

def box27641_3_gram11 : Tree 12 := .close 16 0x7062768171908620612070a9a095709581946094a09180915091409196419041
private theorem box27641_3_gram11_checked : box27641_3_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27641_3_gram11_run (by decide +kernel)

private def box27641_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram10_right.bind (run row27641Orientation.signs 31 0x906460727681965196418641612070a997a8a08771a56094965465b371838691849154918091a84140315490759863948593819353914391a09150919031))).map Grid.toRows)
private def box27641_3_gram12_run0 : Option (Grid 12) := box27641_3_gram12_run0Rows.map Grid.ofRows
private theorem box27641_3_gram12_run0_eq : (box27641_3_gram10_right.bind (run row27641Orientation.signs 31 0x906460727681965196418641612070a997a8a08771a56094965465b371838691849154918091a84140315490759863948593819353914391a09150919031)) = box27641_3_gram12_run0 := by decide +kernel

private theorem box27641_3_gram12_run : box27641_3_gram10_right.bind (run row27641Orientation.signs 31 0x906460727681965196418641612070a997a8a08771a56094965465b371838691849154918091a84140315490759863948593819353914391a09150919031) = box27641_3_gram12_run0 :=
  box27641_3_gram12_run0_eq

def box27641_3_gram12 : Tree 12 := .close 31 0x906460727681965196418641612070a997a8a08771a56094965465b371838691849154918091a84140315490759863948593819353914391a09150919031
private theorem box27641_3_gram12_checked : box27641_3_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram12_run (by decide +kernel)

def box27641_3_gram10 : Tree 12 := .split 0 0x0 1 9 (67359591407578) box27641_3_gram11 box27641_3_gram12
private theorem box27641_3_gram10_checked : box27641_3_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram10_run box27641_3_gram10_left_eq box27641_3_gram10_right_eq box27641_3_gram11_checked box27641_3_gram12_checked

private def box27641_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram9_right.bind (run row27641Orientation.signs 10 0x7062709197817681719071a971a5a19570955091))).map Grid.toRows)
private def box27641_3_gram13_run0 : Option (Grid 12) := box27641_3_gram13_run0Rows.map Grid.ofRows
private theorem box27641_3_gram13_run0_eq : (box27641_3_gram9_right.bind (run row27641Orientation.signs 10 0x7062709197817681719071a971a5a19570955091)) = box27641_3_gram13_run0 := by decide +kernel

private theorem box27641_3_gram13_run : box27641_3_gram9_right.bind (run row27641Orientation.signs 10 0x7062709197817681719071a971a5a19570955091) = box27641_3_gram13_run0 :=
  box27641_3_gram13_run0_eq

def box27641_3_gram13 : Tree 12 := .close 10 0x7062709197817681719071a971a5a19570955091
private theorem box27641_3_gram13_checked : box27641_3_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram13_run (by decide +kernel)

def box27641_3_gram9 : Tree 12 := .split 18 0x75a997a87398a89760947183869186b9b8a997a87398a897a051a841964197a8a1948193 5 9 (-81742687138230) box27641_3_gram10 box27641_3_gram13
private theorem box27641_3_gram9_checked : box27641_3_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram9_run box27641_3_gram9_left_eq box27641_3_gram9_right_eq box27641_3_gram10_checked box27641_3_gram13_checked

private def box27641_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram8_right.bind (run row27641Orientation.signs 17 0x719397a87398a897718397a87398a89797a86091a051a8414031a195819396b14391))).map Grid.toRows)
private def box27641_3_gram14_run0 : Option (Grid 12) := box27641_3_gram14_run0Rows.map Grid.ofRows
private theorem box27641_3_gram14_run0_eq : (box27641_3_gram8_right.bind (run row27641Orientation.signs 17 0x719397a87398a897718397a87398a89797a86091a051a8414031a195819396b14391)) = box27641_3_gram14_run0 := by decide +kernel

private theorem box27641_3_gram14_run : box27641_3_gram8_right.bind (run row27641Orientation.signs 17 0x719397a87398a897718397a87398a89797a86091a051a8414031a195819396b14391) = box27641_3_gram14_run0 :=
  box27641_3_gram14_run0_eq

private def box27641_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram14_run0 0 0 5 9 (-81742687138230) false).map Grid.toRows)
private def box27641_3_gram14_left : Option (Grid 12) := box27641_3_gram14_leftRows.map Grid.ofRows
private theorem box27641_3_gram14_left_eq : splitChild? row27641Orientation.signs box27641_3_gram14_run0 0 0 5 9 (-81742687138230) false = box27641_3_gram14_left := by decide +kernel

private def box27641_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram14_run0 0 0 5 9 (-81742687138230) true).map Grid.toRows)
private def box27641_3_gram14_right : Option (Grid 12) := box27641_3_gram14_rightRows.map Grid.ofRows
private theorem box27641_3_gram14_right_eq : splitChild? row27641Orientation.signs box27641_3_gram14_run0 0 0 5 9 (-81742687138230) true = box27641_3_gram14_right := by decide +kernel

private def box27641_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram14_left.bind (run row27641Orientation.signs 9 0x7193739871a575a997a8a89797a8a841a195))).map Grid.toRows)
private def box27641_3_gram15_run0 : Option (Grid 12) := box27641_3_gram15_run0Rows.map Grid.ofRows
private theorem box27641_3_gram15_run0_eq : (box27641_3_gram14_left.bind (run row27641Orientation.signs 9 0x7193739871a575a997a8a89797a8a841a195)) = box27641_3_gram15_run0 := by decide +kernel

private theorem box27641_3_gram15_run : box27641_3_gram14_left.bind (run row27641Orientation.signs 9 0x7193739871a575a997a8a89797a8a841a195) = box27641_3_gram15_run0 :=
  box27641_3_gram15_run0_eq

private def box27641_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram15_run0 0 0 1 9 (106424593550882) false).map Grid.toRows)
private def box27641_3_gram15_left : Option (Grid 12) := box27641_3_gram15_leftRows.map Grid.ofRows
private theorem box27641_3_gram15_left_eq : splitChild? row27641Orientation.signs box27641_3_gram15_run0 0 0 1 9 (106424593550882) false = box27641_3_gram15_left := by decide +kernel

private def box27641_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram15_run0 0 0 1 9 (106424593550882) true).map Grid.toRows)
private def box27641_3_gram15_right : Option (Grid 12) := box27641_3_gram15_rightRows.map Grid.ofRows
private theorem box27641_3_gram15_right_eq : splitChild? row27641Orientation.signs box27641_3_gram15_run0 0 0 1 9 (106424593550882) true = box27641_3_gram15_right := by decide +kernel

private def box27641_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram15_left.bind (run row27641Orientation.signs 29 0xa980a870a94070a880a7a087706276919781719070a997a8a897a987a0876094719380919781a841403170a9849381934391a091709196419031))).map Grid.toRows)
private def box27641_3_gram16_run0 : Option (Grid 12) := box27641_3_gram16_run0Rows.map Grid.ofRows
private theorem box27641_3_gram16_run0_eq : (box27641_3_gram15_left.bind (run row27641Orientation.signs 29 0xa980a870a94070a880a7a087706276919781719070a997a8a897a987a0876094719380919781a841403170a9849381934391a091709196419031)) = box27641_3_gram16_run0 := by decide +kernel

private theorem box27641_3_gram16_run : box27641_3_gram15_left.bind (run row27641Orientation.signs 29 0xa980a870a94070a880a7a087706276919781719070a997a8a897a987a0876094719380919781a841403170a9849381934391a091709196419031) = box27641_3_gram16_run0 :=
  box27641_3_gram16_run0_eq

def box27641_3_gram16 : Tree 12 := .close 29 0xa980a870a94070a880a7a087706276919781719070a997a8a897a987a0876094719380919781a841403170a9849381934391a091709196419031
private theorem box27641_3_gram16_checked : box27641_3_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_3_gram16_run (by decide +kernel)

private def box27641_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram15_right.bind (run row27641Orientation.signs 7 0xa987a981a841a184849381934391))).map Grid.toRows)
private def box27641_3_gram17_run0 : Option (Grid 12) := box27641_3_gram17_run0Rows.map Grid.ofRows
private theorem box27641_3_gram17_run0_eq : (box27641_3_gram15_right.bind (run row27641Orientation.signs 7 0xa987a981a841a184849381934391)) = box27641_3_gram17_run0 := by decide +kernel

private theorem box27641_3_gram17_run : box27641_3_gram15_right.bind (run row27641Orientation.signs 7 0xa987a981a841a184849381934391) = box27641_3_gram17_run0 :=
  box27641_3_gram17_run0_eq

def box27641_3_gram17 : Tree 12 := .close 7 0xa987a981a841a184849381934391
private theorem box27641_3_gram17_checked : box27641_3_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram17_run (by decide +kernel)

def box27641_3_gram15 : Tree 12 := .split 9 0x7193739871a575a997a8a89797a8a841a195 1 9 (106424593550882) box27641_3_gram16 box27641_3_gram17
private theorem box27641_3_gram15_checked : box27641_3_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram15_run box27641_3_gram15_left_eq box27641_3_gram15_right_eq box27641_3_gram16_checked box27641_3_gram17_checked

private def box27641_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram14_right.bind (run row27641Orientation.signs 32 0x906490a360729671a341762070a971a8a897a097a987a387a18773956094719370627691a09197819671a8417398a897a18771a5719376919781a84175a971a97398a897a18771a571939781a841a18771a575a97598a1958593))).map Grid.toRows)
private def box27641_3_gram18_run0 : Option (Grid 12) := box27641_3_gram18_run0Rows.map Grid.ofRows
private theorem box27641_3_gram18_run0_eq : (box27641_3_gram14_right.bind (run row27641Orientation.signs 32 0x906490a360729671a341762070a971a8a897a097a987a387a18773956094719370627691a09197819671a8417398a897a18771a5719376919781a84175a971a97398a897a18771a571939781a841a18771a575a97598a1958593)) = box27641_3_gram18_run0 := by decide +kernel

private def box27641_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram18_run0.bind (run row27641Orientation.signs 13 0x906490a360729671a341762070a971a8a897a097a987a387a187))).map Grid.toRows)
private def box27641_3_gram18_run32 : Option (Grid 12) := box27641_3_gram18_run32Rows.map Grid.ofRows
private theorem box27641_3_gram18_run32_eq : (box27641_3_gram18_run0.bind (run row27641Orientation.signs 13 0x906490a360729671a341762070a971a8a897a097a987a387a187)) = box27641_3_gram18_run32 := by decide +kernel

private theorem box27641_3_gram18_run : box27641_3_gram14_right.bind (run row27641Orientation.signs 45 0x906490a360729671a341762070a971a8a897a097a987a387a18773956094719370627691a09197819671a8417398a897a18771a5719376919781a84175a971a97398a897a18771a571939781a841a18771a575a97598a1958593) = box27641_3_gram18_run32 :=
  run_from_eq row27641Orientation.signs 32 13 0x906490a360729671a341762070a971a8a897a097a987a387a18773956094719370627691a09197819671a8417398a897a18771a5719376919781a84175a971a97398a897a18771a571939781a841a18771a575a97598a1958593 box27641_3_gram18_run0_eq (box27641_3_gram18_run32_eq)

def box27641_3_gram18 : Tree 12 := .close 45 0x906490a360729671a341762070a971a8a897a097a987a387a18773956094719370627691a09197819671a8417398a897a18771a5719376919781a84175a971a97398a897a18771a571939781a841a18771a575a97598a1958593
private theorem box27641_3_gram18_checked : box27641_3_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram18_run (by decide +kernel)

def box27641_3_gram14 : Tree 12 := .split 17 0x719397a87398a897718397a87398a89797a86091a051a8414031a195819396b14391 5 9 (-81742687138230) box27641_3_gram15 box27641_3_gram18
private theorem box27641_3_gram14_checked : box27641_3_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_3_gram14_run box27641_3_gram14_left_eq box27641_3_gram14_right_eq box27641_3_gram15_checked box27641_3_gram18_checked

def box27641_3_gram8 : Tree 12 := .split 0 0x0 1 9 (86656386907810) box27641_3_gram9 box27641_3_gram14
private theorem box27641_3_gram8_checked : box27641_3_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram8_run box27641_3_gram8_left_eq box27641_3_gram8_right_eq box27641_3_gram9_checked box27641_3_gram14_checked

private def box27641_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram7_right.bind (run row27641Orientation.signs 6 0x97a8a89585a9a89797a88593))).map Grid.toRows)
private def box27641_3_gram19_run0 : Option (Grid 12) := box27641_3_gram19_run0Rows.map Grid.ofRows
private theorem box27641_3_gram19_run0_eq : (box27641_3_gram7_right.bind (run row27641Orientation.signs 6 0x97a8a89585a9a89797a88593)) = box27641_3_gram19_run0 := by decide +kernel

private theorem box27641_3_gram19_run : box27641_3_gram7_right.bind (run row27641Orientation.signs 6 0x97a8a89585a9a89797a88593) = box27641_3_gram19_run0 :=
  box27641_3_gram19_run0_eq

private def box27641_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram19_run0 0 0 1 9 (86656386907810) false).map Grid.toRows)
private def box27641_3_gram19_left : Option (Grid 12) := box27641_3_gram19_leftRows.map Grid.ofRows
private theorem box27641_3_gram19_left_eq : splitChild? row27641Orientation.signs box27641_3_gram19_run0 0 0 1 9 (86656386907810) false = box27641_3_gram19_left := by decide +kernel

private def box27641_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram19_run0 0 0 1 9 (86656386907810) true).map Grid.toRows)
private def box27641_3_gram19_right : Option (Grid 12) := box27641_3_gram19_rightRows.map Grid.ofRows
private theorem box27641_3_gram19_right_eq : splitChild? row27641Orientation.signs box27641_3_gram19_run0 0 0 1 9 (86656386907810) true = box27641_3_gram19_right := by decide +kernel

private def box27641_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram19_left.bind (run row27641Orientation.signs 16 0x65a1a691659195619651a941651091a5a195a194609465915091409196419031))).map Grid.toRows)
private def box27641_3_gram20_run0 : Option (Grid 12) := box27641_3_gram20_run0Rows.map Grid.ofRows
private theorem box27641_3_gram20_run0_eq : (box27641_3_gram19_left.bind (run row27641Orientation.signs 16 0x65a1a691659195619651a941651091a5a195a194609465915091409196419031)) = box27641_3_gram20_run0 := by decide +kernel

private theorem box27641_3_gram20_run : box27641_3_gram19_left.bind (run row27641Orientation.signs 16 0x65a1a691659195619651a941651091a5a195a194609465915091409196419031) = box27641_3_gram20_run0 :=
  box27641_3_gram20_run0_eq

def box27641_3_gram20 : Tree 12 := .close 16 0x65a1a691659195619651a941651091a5a195a194609465915091409196419031
private theorem box27641_3_gram20_checked : box27641_3_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_3_gram20_run (by decide +kernel)

private def box27641_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram19_right.bind (run row27641Orientation.signs 30 0x9051503153a953a75097a387739575a3a893975375a97398a897a38773a5a8939783a38773a5a395a841a34175a97598a3987398a897819343919031))).map Grid.toRows)
private def box27641_3_gram21_run0 : Option (Grid 12) := box27641_3_gram21_run0Rows.map Grid.ofRows
private theorem box27641_3_gram21_run0_eq : (box27641_3_gram19_right.bind (run row27641Orientation.signs 30 0x9051503153a953a75097a387739575a3a893975375a97398a897a38773a5a8939783a38773a5a395a841a34175a97598a3987398a897819343919031)) = box27641_3_gram21_run0 := by decide +kernel

private theorem box27641_3_gram21_run : box27641_3_gram19_right.bind (run row27641Orientation.signs 30 0x9051503153a953a75097a387739575a3a893975375a97398a897a38773a5a8939783a38773a5a395a841a34175a97598a3987398a897819343919031) = box27641_3_gram21_run0 :=
  box27641_3_gram21_run0_eq

def box27641_3_gram21 : Tree 12 := .close 30 0x9051503153a953a75097a387739575a3a893975375a97398a897a38773a5a8939783a38773a5a395a841a34175a97598a3987398a897819343919031
private theorem box27641_3_gram21_checked : box27641_3_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram21_run (by decide +kernel)

def box27641_3_gram19 : Tree 12 := .split 6 0x97a8a89585a9a89797a88593 1 9 (86656386907810) box27641_3_gram20 box27641_3_gram21
private theorem box27641_3_gram19_checked : box27641_3_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box27641_3_gram19_run box27641_3_gram19_left_eq box27641_3_gram19_right_eq box27641_3_gram20_checked box27641_3_gram21_checked

def box27641_3_gram7 : Tree 12 := .split 2 0xa897a194 5 9 (-60104546477701) box27641_3_gram8 box27641_3_gram19
private theorem box27641_3_gram7_checked : box27641_3_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram7_run box27641_3_gram7_left_eq box27641_3_gram7_right_eq box27641_3_gram8_checked box27641_3_gram19_checked

private def box27641_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram6_right.bind (run row27641Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box27641_3_gram22_run0 : Option (Grid 12) := box27641_3_gram22_run0Rows.map Grid.ofRows
private theorem box27641_3_gram22_run0_eq : (box27641_3_gram6_right.bind (run row27641Orientation.signs 2 0x32102160)) = box27641_3_gram22_run0 := by decide +kernel

private theorem box27641_3_gram22_run : box27641_3_gram6_right.bind (run row27641Orientation.signs 2 0x32102160) = box27641_3_gram22_run0 :=
  box27641_3_gram22_run0_eq

private def box27641_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram22_run0 0 0 5 9 (-60104546477701) false).map Grid.toRows)
private def box27641_3_gram22_left : Option (Grid 12) := box27641_3_gram22_leftRows.map Grid.ofRows
private theorem box27641_3_gram22_left_eq : splitChild? row27641Orientation.signs box27641_3_gram22_run0 0 0 5 9 (-60104546477701) false = box27641_3_gram22_left := by decide +kernel

private def box27641_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram22_run0 0 0 5 9 (-60104546477701) true).map Grid.toRows)
private def box27641_3_gram22_right : Option (Grid 12) := box27641_3_gram22_rightRows.map Grid.ofRows
private theorem box27641_3_gram22_right_eq : splitChild? row27641Orientation.signs box27641_3_gram22_run0 0 0 5 9 (-60104546477701) true = box27641_3_gram22_right := by decide +kernel

private def box27641_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram22_left.bind (run row27641Orientation.signs 3 0xa89797a8a195))).map Grid.toRows)
private def box27641_3_gram23_run0 : Option (Grid 12) := box27641_3_gram23_run0Rows.map Grid.ofRows
private theorem box27641_3_gram23_run0_eq : (box27641_3_gram22_left.bind (run row27641Orientation.signs 3 0xa89797a8a195)) = box27641_3_gram23_run0 := by decide +kernel

private theorem box27641_3_gram23_run : box27641_3_gram22_left.bind (run row27641Orientation.signs 3 0xa89797a8a195) = box27641_3_gram23_run0 :=
  box27641_3_gram23_run0_eq

private def box27641_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram23_run0 0 0 1 9 (153621664103330) false).map Grid.toRows)
private def box27641_3_gram23_left : Option (Grid 12) := box27641_3_gram23_leftRows.map Grid.ofRows
private theorem box27641_3_gram23_left_eq : splitChild? row27641Orientation.signs box27641_3_gram23_run0 0 0 1 9 (153621664103330) false = box27641_3_gram23_left := by decide +kernel

private def box27641_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram23_run0 0 0 1 9 (153621664103330) true).map Grid.toRows)
private def box27641_3_gram23_right : Option (Grid 12) := box27641_3_gram23_rightRows.map Grid.ofRows
private theorem box27641_3_gram23_right_eq : splitChild? row27641Orientation.signs box27641_3_gram23_run0 0 0 1 9 (153621664103330) true = box27641_3_gram23_right := by decide +kernel

private def box27641_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram23_left.bind (run row27641Orientation.signs 12 0x93a8a398a897a987a841a34197a8a1848493438181934391))).map Grid.toRows)
private def box27641_3_gram24_run0 : Option (Grid 12) := box27641_3_gram24_run0Rows.map Grid.ofRows
private theorem box27641_3_gram24_run0_eq : (box27641_3_gram23_left.bind (run row27641Orientation.signs 12 0x93a8a398a897a987a841a34197a8a1848493438181934391)) = box27641_3_gram24_run0 := by decide +kernel

private theorem box27641_3_gram24_run : box27641_3_gram23_left.bind (run row27641Orientation.signs 12 0x93a8a398a897a987a841a34197a8a1848493438181934391) = box27641_3_gram24_run0 :=
  box27641_3_gram24_run0_eq

def box27641_3_gram24 : Tree 12 := .close 12 0x93a8a398a897a987a841a34197a8a1848493438181934391
private theorem box27641_3_gram24_checked : box27641_3_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box27641_3_gram24_run (by decide +kernel)

private def box27641_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram23_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_3_gram25_run0 : Option (Grid 12) := box27641_3_gram25_run0Rows.map Grid.ofRows
private theorem box27641_3_gram25_run0_eq : (box27641_3_gram23_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_3_gram25_run0 := by decide +kernel

private theorem box27641_3_gram25_run : box27641_3_gram23_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_3_gram25_run0 :=
  box27641_3_gram25_run0_eq

def box27641_3_gram25 : Tree 12 := .close 1 0x9051
private theorem box27641_3_gram25_checked : box27641_3_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram25_run (by decide +kernel)

def box27641_3_gram23 : Tree 12 := .split 3 0xa89797a8a195 1 9 (153621664103330) box27641_3_gram24 box27641_3_gram25
private theorem box27641_3_gram23_checked : box27641_3_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_3_gram23_run box27641_3_gram23_left_eq box27641_3_gram23_right_eq box27641_3_gram24_checked box27641_3_gram25_checked

private def box27641_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram22_right.bind (run row27641Orientation.signs 11 0x75a997a87598a89585a9a89797a8a897a841a1958593))).map Grid.toRows)
private def box27641_3_gram26_run0 : Option (Grid 12) := box27641_3_gram26_run0Rows.map Grid.ofRows
private theorem box27641_3_gram26_run0_eq : (box27641_3_gram22_right.bind (run row27641Orientation.signs 11 0x75a997a87598a89585a9a89797a8a897a841a1958593)) = box27641_3_gram26_run0 := by decide +kernel

private theorem box27641_3_gram26_run : box27641_3_gram22_right.bind (run row27641Orientation.signs 11 0x75a997a87598a89585a9a89797a8a897a841a1958593) = box27641_3_gram26_run0 :=
  box27641_3_gram26_run0_eq

private def box27641_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram26_run0 0 0 1 9 (165729213480100) false).map Grid.toRows)
private def box27641_3_gram26_left : Option (Grid 12) := box27641_3_gram26_leftRows.map Grid.ofRows
private theorem box27641_3_gram26_left_eq : splitChild? row27641Orientation.signs box27641_3_gram26_run0 0 0 1 9 (165729213480100) false = box27641_3_gram26_left := by decide +kernel

private def box27641_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_3_gram26_run0 0 0 1 9 (165729213480100) true).map Grid.toRows)
private def box27641_3_gram26_right : Option (Grid 12) := box27641_3_gram26_rightRows.map Grid.ofRows
private theorem box27641_3_gram26_right_eq : splitChild? row27641Orientation.signs box27641_3_gram26_run0 0 0 1 9 (165729213480100) true = box27641_3_gram26_right := by decide +kernel

private def box27641_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram26_left.bind (run row27641Orientation.signs 29 0x71a575a37593719375a97398a38773a59781a84175a997a8a387a18773a571a5a395a19371937183a841a3417598a3987398a897739581934391))).map Grid.toRows)
private def box27641_3_gram27_run0 : Option (Grid 12) := box27641_3_gram27_run0Rows.map Grid.ofRows
private theorem box27641_3_gram27_run0_eq : (box27641_3_gram26_left.bind (run row27641Orientation.signs 29 0x71a575a37593719375a97398a38773a59781a84175a997a8a387a18773a571a5a395a19371937183a841a3417598a3987398a897739581934391)) = box27641_3_gram27_run0 := by decide +kernel

private theorem box27641_3_gram27_run : box27641_3_gram26_left.bind (run row27641Orientation.signs 29 0x71a575a37593719375a97398a38773a59781a84175a997a8a387a18773a571a5a395a19371937183a841a3417598a3987398a897739581934391) = box27641_3_gram27_run0 :=
  box27641_3_gram27_run0_eq

def box27641_3_gram27 : Tree 12 := .close 29 0x71a575a37593719375a97398a38773a59781a84175a997a8a387a18773a571a5a395a19371937183a841a3417598a3987398a897739581934391
private theorem box27641_3_gram27_checked : box27641_3_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27641_3_gram27_run (by decide +kernel)

private def box27641_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_3_gram26_right.bind (run row27641Orientation.signs 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031))).map Grid.toRows)
private def box27641_3_gram28_run0 : Option (Grid 12) := box27641_3_gram28_run0Rows.map Grid.ofRows
private theorem box27641_3_gram28_run0_eq : (box27641_3_gram26_right.bind (run row27641Orientation.signs 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031)) = box27641_3_gram28_run0 := by decide +kernel

private theorem box27641_3_gram28_run : box27641_3_gram26_right.bind (run row27641Orientation.signs 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031) = box27641_3_gram28_run0 :=
  box27641_3_gram28_run0_eq

def box27641_3_gram28 : Tree 12 := .close 22 0x8061602121306120321086b9609432b1b8914081b2618031849021808230b19381938093804396b143919031
private theorem box27641_3_gram28_checked : box27641_3_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27641_3_gram28_run (by decide +kernel)

def box27641_3_gram26 : Tree 12 := .split 11 0x75a997a87598a89585a9a89797a8a897a841a1958593 1 9 (165729213480100) box27641_3_gram27 box27641_3_gram28
private theorem box27641_3_gram26_checked : box27641_3_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_3_gram26_run box27641_3_gram26_left_eq box27641_3_gram26_right_eq box27641_3_gram27_checked box27641_3_gram28_checked

def box27641_3_gram22 : Tree 12 := .split 2 0x32102160 5 9 (-60104546477701) box27641_3_gram23 box27641_3_gram26
private theorem box27641_3_gram22_checked : box27641_3_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27641_3_gram22_run box27641_3_gram22_left_eq box27641_3_gram22_right_eq box27641_3_gram23_checked box27641_3_gram26_checked

def box27641_3_gram6 : Tree 12 := .split 0 0x0 1 9 (126192800193955) box27641_3_gram7 box27641_3_gram22
private theorem box27641_3_gram6_checked : box27641_3_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_3_gram6_run box27641_3_gram6_left_eq box27641_3_gram6_right_eq box27641_3_gram7_checked box27641_3_gram22_checked

def box27641_3_gram0 : Tree 12 := .split 2 0x91848531 5 9 (-103380827798759) box27641_3_gram1 box27641_3_gram6
private theorem box27641_3_gram0_checked : box27641_3_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_3_start = true :=
  Tree.checkToFrom_split_eq box27641_3_gram0_run box27641_3_gram0_left_eq box27641_3_gram0_right_eq box27641_3_gram1_checked box27641_3_gram6_checked

def box27641_3 : CoherenceTree 12 := .box box27641_3_gram0

theorem box27641_3_checked : box27641_3.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27641_3_gram0)
    box27641_3_start_eq box27641_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
