module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27775_8_start : Option (Grid 12) := box27775_8_startRows.map Grid.ofRows
private theorem box27775_8_start_eq : (some (angleStart row27775Pattern row27775Cuts (208221114021707, 208590549928640))) = box27775_8_start := by decide +kernel

private def box27775_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_start.bind (run row27775Orientation.signs 3 0xa69543818741))).map Grid.toRows)
private def box27775_8_gram0_run0 : Option (Grid 12) := box27775_8_gram0_run0Rows.map Grid.ofRows
private theorem box27775_8_gram0_run0_eq : (box27775_8_start.bind (run row27775Orientation.signs 3 0xa69543818741)) = box27775_8_gram0_run0 := by decide +kernel

private theorem box27775_8_gram0_run : box27775_8_start.bind (run row27775Orientation.signs 3 0xa69543818741) = box27775_8_gram0_run0 :=
  box27775_8_gram0_run0_eq

private def box27775_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram0_run0 0 0 3 4 (131919912123289) false).map Grid.toRows)
private def box27775_8_gram0_left : Option (Grid 12) := box27775_8_gram0_leftRows.map Grid.ofRows
private theorem box27775_8_gram0_left_eq : splitChild? row27775Orientation.signs box27775_8_gram0_run0 0 0 3 4 (131919912123289) false = box27775_8_gram0_left := by decide +kernel

private def box27775_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram0_run0 0 0 3 4 (131919912123289) true).map Grid.toRows)
private def box27775_8_gram0_right : Option (Grid 12) := box27775_8_gram0_rightRows.map Grid.ofRows
private theorem box27775_8_gram0_right_eq : splitChild? row27775Orientation.signs box27775_8_gram0_run0 0 0 3 4 (131919912123289) true = box27775_8_gram0_right := by decide +kernel

private theorem box27775_8_gram1_run : box27775_8_gram0_left.bind (run row27775Orientation.signs 0 0x0) = box27775_8_gram0_left :=
  run_from_zero row27775Orientation.signs 0 box27775_8_gram0_left

private def box27775_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram0_left 0 0 3 4 (93584593220613) false).map Grid.toRows)
private def box27775_8_gram1_left : Option (Grid 12) := box27775_8_gram1_leftRows.map Grid.ofRows
private theorem box27775_8_gram1_left_eq : splitChild? row27775Orientation.signs box27775_8_gram0_left 0 0 3 4 (93584593220613) false = box27775_8_gram1_left := by decide +kernel

private def box27775_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram0_left 0 0 3 4 (93584593220613) true).map Grid.toRows)
private def box27775_8_gram1_right : Option (Grid 12) := box27775_8_gram1_rightRows.map Grid.ofRows
private theorem box27775_8_gram1_right_eq : splitChild? row27775Orientation.signs box27775_8_gram0_left 0 0 3 4 (93584593220613) true = box27775_8_gram1_right := by decide +kernel

private def box27775_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram1_left.bind (run row27775Orientation.signs 32 0x706276818670613076206120619460947184708464b3b4536072706287a176a161b5a69561946094b384b1847184708465b364b3b45353418490a6b8ba85b38486439143804387a1438140818541849081939143904380434031))).map Grid.toRows)
private def box27775_8_gram2_run0 : Option (Grid 12) := box27775_8_gram2_run0Rows.map Grid.ofRows
private theorem box27775_8_gram2_run0_eq : (box27775_8_gram1_left.bind (run row27775Orientation.signs 32 0x706276818670613076206120619460947184708464b3b4536072706287a176a161b5a69561946094b384b1847184708465b364b3b45353418490a6b8ba85b38486439143804387a1438140818541849081939143904380434031)) = box27775_8_gram2_run0 := by decide +kernel

private def box27775_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram2_run0.bind (run row27775Orientation.signs 13 0x706276818670613076206120619460947184708464b3b4536072))).map Grid.toRows)
private def box27775_8_gram2_run32 : Option (Grid 12) := box27775_8_gram2_run32Rows.map Grid.ofRows
private theorem box27775_8_gram2_run32_eq : (box27775_8_gram2_run0.bind (run row27775Orientation.signs 13 0x706276818670613076206120619460947184708464b3b4536072)) = box27775_8_gram2_run32 := by decide +kernel

private theorem box27775_8_gram2_run : box27775_8_gram1_left.bind (run row27775Orientation.signs 45 0x706276818670613076206120619460947184708464b3b4536072706287a176a161b5a69561946094b384b1847184708465b364b3b45353418490a6b8ba85b38486439143804387a1438140818541849081939143904380434031) = box27775_8_gram2_run32 :=
  run_from_eq row27775Orientation.signs 32 13 0x706276818670613076206120619460947184708464b3b4536072706287a176a161b5a69561946094b384b1847184708465b364b3b45353418490a6b8ba85b38486439143804387a1438140818541849081939143904380434031 box27775_8_gram2_run0_eq (box27775_8_gram2_run32_eq)

def box27775_8_gram2 : Tree 12 := .close 45 0x706276818670613076206120619460947184708464b3b4536072706287a176a161b5a69561946094b384b1847184708465b364b3b45353418490a6b8ba85b38486439143804387a1438140818541849081939143904380434031
private theorem box27775_8_gram2_checked : box27775_8_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_8_gram2_run (by decide +kernel)

private def box27775_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram1_right.bind (run row27775Orientation.signs 7 0x645387a1a6b5ba8565b385935341))).map Grid.toRows)
private def box27775_8_gram3_run0 : Option (Grid 12) := box27775_8_gram3_run0Rows.map Grid.ofRows
private theorem box27775_8_gram3_run0_eq : (box27775_8_gram1_right.bind (run row27775Orientation.signs 7 0x645387a1a6b5ba8565b385935341)) = box27775_8_gram3_run0 := by decide +kernel

private theorem box27775_8_gram3_run : box27775_8_gram1_right.bind (run row27775Orientation.signs 7 0x645387a1a6b5ba8565b385935341) = box27775_8_gram3_run0 :=
  box27775_8_gram3_run0_eq

private def box27775_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram3_run0 0 0 3 4 (112752252671951) false).map Grid.toRows)
private def box27775_8_gram3_left : Option (Grid 12) := box27775_8_gram3_leftRows.map Grid.ofRows
private theorem box27775_8_gram3_left_eq : splitChild? row27775Orientation.signs box27775_8_gram3_run0 0 0 3 4 (112752252671951) false = box27775_8_gram3_left := by decide +kernel

private def box27775_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram3_run0 0 0 3 4 (112752252671951) true).map Grid.toRows)
private def box27775_8_gram3_right : Option (Grid 12) := box27775_8_gram3_rightRows.map Grid.ofRows
private theorem box27775_8_gram3_right_eq : splitChild? row27775Orientation.signs box27775_8_gram3_run0 0 0 3 4 (112752252671951) true = box27775_8_gram3_right := by decide +kernel

private def box27775_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram3_left.bind (run row27775Orientation.signs 23 0x5096906565b35063607276a1a6b8ba8561946094b384718470848593849381936453864391438043504353414031))).map Grid.toRows)
private def box27775_8_gram4_run0 : Option (Grid 12) := box27775_8_gram4_run0Rows.map Grid.ofRows
private theorem box27775_8_gram4_run0_eq : (box27775_8_gram3_left.bind (run row27775Orientation.signs 23 0x5096906565b35063607276a1a6b8ba8561946094b384718470848593849381936453864391438043504353414031)) = box27775_8_gram4_run0 := by decide +kernel

private theorem box27775_8_gram4_run : box27775_8_gram3_left.bind (run row27775Orientation.signs 23 0x5096906565b35063607276a1a6b8ba8561946094b384718470848593849381936453864391438043504353414031) = box27775_8_gram4_run0 :=
  box27775_8_gram4_run0_eq

def box27775_8_gram4 : Tree 12 := .close 23 0x5096906565b35063607276a1a6b8ba8561946094b384718470848593849381936453864391438043504353414031
private theorem box27775_8_gram4_checked : box27775_8_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27775_8_gram4_run (by decide +kernel)

private def box27775_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram3_right.bind (run row27775Orientation.signs 19 0x706276a1a6717620a69561947184708465b38493819364536053954391438043504353414031))).map Grid.toRows)
private def box27775_8_gram5_run0 : Option (Grid 12) := box27775_8_gram5_run0Rows.map Grid.ofRows
private theorem box27775_8_gram5_run0_eq : (box27775_8_gram3_right.bind (run row27775Orientation.signs 19 0x706276a1a6717620a69561947184708465b38493819364536053954391438043504353414031)) = box27775_8_gram5_run0 := by decide +kernel

private theorem box27775_8_gram5_run : box27775_8_gram3_right.bind (run row27775Orientation.signs 19 0x706276a1a6717620a69561947184708465b38493819364536053954391438043504353414031) = box27775_8_gram5_run0 :=
  box27775_8_gram5_run0_eq

def box27775_8_gram5 : Tree 12 := .close 19 0x706276a1a6717620a69561947184708465b38493819364536053954391438043504353414031
private theorem box27775_8_gram5_checked : box27775_8_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27775_8_gram5_run (by decide +kernel)

def box27775_8_gram3 : Tree 12 := .split 7 0x645387a1a6b5ba8565b385935341 3 4 (112752252671951) box27775_8_gram4 box27775_8_gram5
private theorem box27775_8_gram3_checked : box27775_8_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27775_8_gram3_run box27775_8_gram3_left_eq box27775_8_gram3_right_eq box27775_8_gram4_checked box27775_8_gram5_checked

def box27775_8_gram1 : Tree 12 := .split 0 0x0 3 4 (93584593220613) box27775_8_gram2 box27775_8_gram3
private theorem box27775_8_gram1_checked : box27775_8_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_8_gram1_run box27775_8_gram1_left_eq box27775_8_gram1_right_eq box27775_8_gram2_checked box27775_8_gram3_checked

private theorem box27775_8_gram6_run : box27775_8_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_8_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_8_gram0_right

private def box27775_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram0_right 0 0 3 4 (170255231025964) false).map Grid.toRows)
private def box27775_8_gram6_left : Option (Grid 12) := box27775_8_gram6_leftRows.map Grid.ofRows
private theorem box27775_8_gram6_left_eq : splitChild? row27775Orientation.signs box27775_8_gram0_right 0 0 3 4 (170255231025964) false = box27775_8_gram6_left := by decide +kernel

private def box27775_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram0_right 0 0 3 4 (170255231025964) true).map Grid.toRows)
private def box27775_8_gram6_right : Option (Grid 12) := box27775_8_gram6_rightRows.map Grid.ofRows
private theorem box27775_8_gram6_right_eq : splitChild? row27775Orientation.signs box27775_8_gram0_right 0 0 3 4 (170255231025964) true = box27775_8_gram6_right := by decide +kernel

private def box27775_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram6_left.bind (run row27775Orientation.signs 8 0x87a165b3819391539143504353414031))).map Grid.toRows)
private def box27775_8_gram7_run0 : Option (Grid 12) := box27775_8_gram7_run0Rows.map Grid.ofRows
private theorem box27775_8_gram7_run0_eq : (box27775_8_gram6_left.bind (run row27775Orientation.signs 8 0x87a165b3819391539143504353414031)) = box27775_8_gram7_run0 := by decide +kernel

private theorem box27775_8_gram7_run : box27775_8_gram6_left.bind (run row27775Orientation.signs 8 0x87a165b3819391539143504353414031) = box27775_8_gram7_run0 :=
  box27775_8_gram7_run0_eq

private def box27775_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram7_run0 0 0 3 4 (151087571574626) false).map Grid.toRows)
private def box27775_8_gram7_left : Option (Grid 12) := box27775_8_gram7_leftRows.map Grid.ofRows
private theorem box27775_8_gram7_left_eq : splitChild? row27775Orientation.signs box27775_8_gram7_run0 0 0 3 4 (151087571574626) false = box27775_8_gram7_left := by decide +kernel

private def box27775_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_8_gram7_run0 0 0 3 4 (151087571574626) true).map Grid.toRows)
private def box27775_8_gram7_right : Option (Grid 12) := box27775_8_gram7_rightRows.map Grid.ofRows
private theorem box27775_8_gram7_right_eq : splitChild? row27775Orientation.signs box27775_8_gram7_run0 0 0 3 4 (151087571574626) true = box27775_8_gram7_right := by decide +kernel

private def box27775_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram7_left.bind (run row27775Orientation.signs 26 0x60536072706276a1a67150317620a6b56195ba8561947184708465b3859384938193645361536053954391438043504353414031))).map Grid.toRows)
private def box27775_8_gram8_run0 : Option (Grid 12) := box27775_8_gram8_run0Rows.map Grid.ofRows
private theorem box27775_8_gram8_run0_eq : (box27775_8_gram7_left.bind (run row27775Orientation.signs 26 0x60536072706276a1a67150317620a6b56195ba8561947184708465b3859384938193645361536053954391438043504353414031)) = box27775_8_gram8_run0 := by decide +kernel

private theorem box27775_8_gram8_run : box27775_8_gram7_left.bind (run row27775Orientation.signs 26 0x60536072706276a1a67150317620a6b56195ba8561947184708465b3859384938193645361536053954391438043504353414031) = box27775_8_gram8_run0 :=
  box27775_8_gram8_run0_eq

def box27775_8_gram8 : Tree 12 := .close 26 0x60536072706276a1a67150317620a6b56195ba8561947184708465b3859384938193645361536053954391438043504353414031
private theorem box27775_8_gram8_checked : box27775_8_gram8.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27775_8_gram8_run (by decide +kernel)

private def box27775_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram7_right.bind (run row27775Orientation.signs 28 0x705450636072706276a1a6717620a6b886956395a1956195ba85619475847184708485938493645361536053954391438043534150414031))).map Grid.toRows)
private def box27775_8_gram9_run0 : Option (Grid 12) := box27775_8_gram9_run0Rows.map Grid.ofRows
private theorem box27775_8_gram9_run0_eq : (box27775_8_gram7_right.bind (run row27775Orientation.signs 28 0x705450636072706276a1a6717620a6b886956395a1956195ba85619475847184708485938493645361536053954391438043534150414031)) = box27775_8_gram9_run0 := by decide +kernel

private theorem box27775_8_gram9_run : box27775_8_gram7_right.bind (run row27775Orientation.signs 28 0x705450636072706276a1a6717620a6b886956395a1956195ba85619475847184708485938493645361536053954391438043534150414031) = box27775_8_gram9_run0 :=
  box27775_8_gram9_run0_eq

def box27775_8_gram9 : Tree 12 := .close 28 0x705450636072706276a1a6717620a6b886956395a1956195ba85619475847184708485938493645361536053954391438043534150414031
private theorem box27775_8_gram9_checked : box27775_8_gram9.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27775_8_gram9_run (by decide +kernel)

def box27775_8_gram7 : Tree 12 := .split 8 0x87a165b3819391539143504353414031 3 4 (151087571574626) box27775_8_gram8 box27775_8_gram9
private theorem box27775_8_gram7_checked : box27775_8_gram7.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27775_8_gram7_run box27775_8_gram7_left_eq box27775_8_gram7_right_eq box27775_8_gram8_checked box27775_8_gram9_checked

private def box27775_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram6_right.bind (run row27775Orientation.signs 32 0x509665b3607276a1a6717620b398a69563956095705465b37563b9536153706276a176207320b398a6956395a19561956095705465b3b953b950954061a9a6b8b3988695ba8575848593b9539153b0539053b95061509540b08480939053b0515031b1848493914350437341534180414031))).map Grid.toRows)
private def box27775_8_gram10_run0 : Option (Grid 12) := box27775_8_gram10_run0Rows.map Grid.ofRows
private theorem box27775_8_gram10_run0_eq : (box27775_8_gram6_right.bind (run row27775Orientation.signs 32 0x509665b3607276a1a6717620b398a69563956095705465b37563b9536153706276a176207320b398a6956395a19561956095705465b3b953b950954061a9a6b8b3988695ba8575848593b9539153b0539053b95061509540b08480939053b0515031b1848493914350437341534180414031)) = box27775_8_gram10_run0 := by decide +kernel

private def box27775_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_8_gram10_run0.bind (run row27775Orientation.signs 25 0x509665b3607276a1a6717620b398a69563956095705465b37563b9536153706276a176207320b398a6956395a19561956095))).map Grid.toRows)
private def box27775_8_gram10_run32 : Option (Grid 12) := box27775_8_gram10_run32Rows.map Grid.ofRows
private theorem box27775_8_gram10_run32_eq : (box27775_8_gram10_run0.bind (run row27775Orientation.signs 25 0x509665b3607276a1a6717620b398a69563956095705465b37563b9536153706276a176207320b398a6956395a19561956095)) = box27775_8_gram10_run32 := by decide +kernel

private theorem box27775_8_gram10_run : box27775_8_gram6_right.bind (run row27775Orientation.signs 57 0x509665b3607276a1a6717620b398a69563956095705465b37563b9536153706276a176207320b398a6956395a19561956095705465b3b953b950954061a9a6b8b3988695ba8575848593b9539153b0539053b95061509540b08480939053b0515031b1848493914350437341534180414031) = box27775_8_gram10_run32 :=
  run_from_eq row27775Orientation.signs 32 25 0x509665b3607276a1a6717620b398a69563956095705465b37563b9536153706276a176207320b398a6956395a19561956095705465b3b953b950954061a9a6b8b3988695ba8575848593b9539153b0539053b95061509540b08480939053b0515031b1848493914350437341534180414031 box27775_8_gram10_run0_eq (box27775_8_gram10_run32_eq)

def box27775_8_gram10 : Tree 12 := .close 57 0x509665b3607276a1a6717620b398a69563956095705465b37563b9536153706276a176207320b398a6956395a19561956095705465b3b953b950954061a9a6b8b3988695ba8575848593b9539153b0539053b95061509540b08480939053b0515031b1848493914350437341534180414031
private theorem box27775_8_gram10_checked : box27775_8_gram10.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27775_8_gram10_run (by decide +kernel)

def box27775_8_gram6 : Tree 12 := .split 0 0x0 3 4 (170255231025964) box27775_8_gram7 box27775_8_gram10
private theorem box27775_8_gram6_checked : box27775_8_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_8_gram6_run box27775_8_gram6_left_eq box27775_8_gram6_right_eq box27775_8_gram7_checked box27775_8_gram10_checked

def box27775_8_gram0 : Tree 12 := .split 3 0xa69543818741 3 4 (131919912123289) box27775_8_gram1 box27775_8_gram6
private theorem box27775_8_gram0_checked : box27775_8_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_8_start = true :=
  Tree.checkToFrom_split_eq box27775_8_gram0_run box27775_8_gram0_left_eq box27775_8_gram0_right_eq box27775_8_gram1_checked box27775_8_gram6_checked

def box27775_8 : CoherenceTree 12 := .box box27775_8_gram0

theorem box27775_8_checked : box27775_8.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27775_8_gram0)
    box27775_8_start_eq box27775_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
