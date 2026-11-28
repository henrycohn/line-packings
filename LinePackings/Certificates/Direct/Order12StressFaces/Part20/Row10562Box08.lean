module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10562_8_start : Option (Grid 12) := box10562_8_startRows.map Grid.ofRows
private theorem box10562_8_start_eq : (some (angleStart row10562Pattern row10562Cuts (206743370393976, 207112806300908))) = box10562_8_start := by decide +kernel

private def box10562_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_start.bind (run row10562Orientation.signs 13 0x213065b8a38785b687a370833260a38772a887a3a0836582a382))).map Grid.toRows)
private def box10562_8_gram0_run0 : Option (Grid 12) := box10562_8_gram0_run0Rows.map Grid.ofRows
private theorem box10562_8_gram0_run0_eq : (box10562_8_start.bind (run row10562Orientation.signs 13 0x213065b8a38785b687a370833260a38772a887a3a0836582a382)) = box10562_8_gram0_run0 := by decide +kernel

private theorem box10562_8_gram0_run : box10562_8_start.bind (run row10562Orientation.signs 13 0x213065b8a38785b687a370833260a38772a887a3a0836582a382) = box10562_8_gram0_run0 :=
  box10562_8_gram0_run0_eq

private def box10562_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram0_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box10562_8_gram0_left : Option (Grid 12) := box10562_8_gram0_leftRows.map Grid.ofRows
private theorem box10562_8_gram0_left_eq : splitChild? row10562Orientation.signs box10562_8_gram0_run0 0 0 4 7 (-114671920349500) false = box10562_8_gram0_left := by decide +kernel

private def box10562_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram0_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box10562_8_gram0_right : Option (Grid 12) := box10562_8_gram0_rightRows.map Grid.ofRows
private theorem box10562_8_gram0_right_eq : splitChild? row10562Orientation.signs box10562_8_gram0_run0 0 0 4 7 (-114671920349500) true = box10562_8_gram0_right := by decide +kernel

private def box10562_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram0_left.bind (run row10562Orientation.signs 5 0x65b885b665b885b64371))).map Grid.toRows)
private def box10562_8_gram1_run0 : Option (Grid 12) := box10562_8_gram1_run0Rows.map Grid.ofRows
private theorem box10562_8_gram1_run0_eq : (box10562_8_gram0_left.bind (run row10562Orientation.signs 5 0x65b885b665b885b64371)) = box10562_8_gram1_run0 := by decide +kernel

private theorem box10562_8_gram1_run : box10562_8_gram0_left.bind (run row10562Orientation.signs 5 0x65b885b665b885b64371) = box10562_8_gram1_run0 :=
  box10562_8_gram1_run0_eq

private def box10562_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram1_run0 0 0 3 4 (89642597248768) false).map Grid.toRows)
private def box10562_8_gram1_left : Option (Grid 12) := box10562_8_gram1_leftRows.map Grid.ofRows
private theorem box10562_8_gram1_left_eq : splitChild? row10562Orientation.signs box10562_8_gram1_run0 0 0 3 4 (89642597248768) false = box10562_8_gram1_left := by decide +kernel

private def box10562_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram1_run0 0 0 3 4 (89642597248768) true).map Grid.toRows)
private def box10562_8_gram1_right : Option (Grid 12) := box10562_8_gram1_rightRows.map Grid.ofRows
private theorem box10562_8_gram1_right_eq : splitChild? row10562Orientation.signs box10562_8_gram1_run0 0 0 3 4 (89642597248768) true = box10562_8_gram1_right := by decide +kernel

private def box10562_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram1_left.bind (run row10562Orientation.signs 9 0x60324031438085b665b885b6403165b885b6))).map Grid.toRows)
private def box10562_8_gram2_run0 : Option (Grid 12) := box10562_8_gram2_run0Rows.map Grid.ofRows
private theorem box10562_8_gram2_run0_eq : (box10562_8_gram1_left.bind (run row10562Orientation.signs 9 0x60324031438085b665b885b6403165b885b6)) = box10562_8_gram2_run0 := by decide +kernel

private theorem box10562_8_gram2_run : box10562_8_gram1_left.bind (run row10562Orientation.signs 9 0x60324031438085b665b885b6403165b885b6) = box10562_8_gram2_run0 :=
  box10562_8_gram2_run0_eq

private def box10562_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram2_run0 0 0 4 7 (-147247790781595) false).map Grid.toRows)
private def box10562_8_gram2_left : Option (Grid 12) := box10562_8_gram2_leftRows.map Grid.ofRows
private theorem box10562_8_gram2_left_eq : splitChild? row10562Orientation.signs box10562_8_gram2_run0 0 0 4 7 (-147247790781595) false = box10562_8_gram2_left := by decide +kernel

private def box10562_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram2_run0 0 0 4 7 (-147247790781595) true).map Grid.toRows)
private def box10562_8_gram2_right : Option (Grid 12) := box10562_8_gram2_rightRows.map Grid.ofRows
private theorem box10562_8_gram2_right_eq : splitChild? row10562Orientation.signs box10562_8_gram2_run0 0 0 4 7 (-147247790781595) true = box10562_8_gram2_right := by decide +kernel

private def box10562_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram2_left.bind (run row10562Orientation.signs 6 0x704343804031438080318174))).map Grid.toRows)
private def box10562_8_gram3_run0 : Option (Grid 12) := box10562_8_gram3_run0Rows.map Grid.ofRows
private theorem box10562_8_gram3_run0_eq : (box10562_8_gram2_left.bind (run row10562Orientation.signs 6 0x704343804031438080318174)) = box10562_8_gram3_run0 := by decide +kernel

private theorem box10562_8_gram3_run : box10562_8_gram2_left.bind (run row10562Orientation.signs 6 0x704343804031438080318174) = box10562_8_gram3_run0 :=
  box10562_8_gram3_run0_eq

def box10562_8_gram3 : Tree 12 := .close 6 0x704343804031438080318174
private theorem box10562_8_gram3_checked : box10562_8_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_8_gram3_run (by decide +kernel)

private def box10562_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram2_right.bind (run row10562Orientation.signs 7 0xa08242a8a8b5a2b5ba94a194a974))).map Grid.toRows)
private def box10562_8_gram4_run0 : Option (Grid 12) := box10562_8_gram4_run0Rows.map Grid.ofRows
private theorem box10562_8_gram4_run0_eq : (box10562_8_gram2_right.bind (run row10562Orientation.signs 7 0xa08242a8a8b5a2b5ba94a194a974)) = box10562_8_gram4_run0 := by decide +kernel

private theorem box10562_8_gram4_run : box10562_8_gram2_right.bind (run row10562Orientation.signs 7 0xa08242a8a8b5a2b5ba94a194a974) = box10562_8_gram4_run0 :=
  box10562_8_gram4_run0_eq

private def box10562_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram4_run0 0 0 3 4 (69592565956486) false).map Grid.toRows)
private def box10562_8_gram4_left : Option (Grid 12) := box10562_8_gram4_leftRows.map Grid.ofRows
private theorem box10562_8_gram4_left_eq : splitChild? row10562Orientation.signs box10562_8_gram4_run0 0 0 3 4 (69592565956486) false = box10562_8_gram4_left := by decide +kernel

private def box10562_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram4_run0 0 0 3 4 (69592565956486) true).map Grid.toRows)
private def box10562_8_gram4_right : Option (Grid 12) := box10562_8_gram4_rightRows.map Grid.ofRows
private theorem box10562_8_gram4_right_eq : splitChild? row10562Orientation.signs box10562_8_gram4_run0 0 0 3 4 (69592565956486) true = box10562_8_gram4_right := by decide +kernel

private def box10562_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram4_left.bind (run row10562Orientation.signs 10 0x2180213032102183328032404210408381438043))).map Grid.toRows)
private def box10562_8_gram5_run0 : Option (Grid 12) := box10562_8_gram5_run0Rows.map Grid.ofRows
private theorem box10562_8_gram5_run0_eq : (box10562_8_gram4_left.bind (run row10562Orientation.signs 10 0x2180213032102183328032404210408381438043)) = box10562_8_gram5_run0 := by decide +kernel

private theorem box10562_8_gram5_run : box10562_8_gram4_left.bind (run row10562Orientation.signs 10 0x2180213032102183328032404210408381438043) = box10562_8_gram5_run0 :=
  box10562_8_gram5_run0_eq

def box10562_8_gram5 : Tree 12 := .close 10 0x2180213032102183328032404210408381438043
private theorem box10562_8_gram5_checked : box10562_8_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_8_gram5_run (by decide +kernel)

private def box10562_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram4_right.bind (run row10562Orientation.signs 32 0x40828231423142a021303210a09790b490a42183b062603232404210a09790b490a4b0626032a04142502130a0b5b0435082b06250623260b086b384608464838143804370434031))).map Grid.toRows)
private def box10562_8_gram6_run0 : Option (Grid 12) := box10562_8_gram6_run0Rows.map Grid.ofRows
private theorem box10562_8_gram6_run0_eq : (box10562_8_gram4_right.bind (run row10562Orientation.signs 32 0x40828231423142a021303210a09790b490a42183b062603232404210a09790b490a4b0626032a04142502130a0b5b0435082b06250623260b086b384608464838143804370434031)) = box10562_8_gram6_run0 := by decide +kernel

private def box10562_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram6_run0.bind (run row10562Orientation.signs 4 0x40828231423142a0))).map Grid.toRows)
private def box10562_8_gram6_run32 : Option (Grid 12) := box10562_8_gram6_run32Rows.map Grid.ofRows
private theorem box10562_8_gram6_run32_eq : (box10562_8_gram6_run0.bind (run row10562Orientation.signs 4 0x40828231423142a0)) = box10562_8_gram6_run32 := by decide +kernel

private theorem box10562_8_gram6_run : box10562_8_gram4_right.bind (run row10562Orientation.signs 36 0x40828231423142a021303210a09790b490a42183b062603232404210a09790b490a4b0626032a04142502130a0b5b0435082b06250623260b086b384608464838143804370434031) = box10562_8_gram6_run32 :=
  run_from_eq row10562Orientation.signs 32 4 0x40828231423142a021303210a09790b490a42183b062603232404210a09790b490a4b0626032a04142502130a0b5b0435082b06250623260b086b384608464838143804370434031 box10562_8_gram6_run0_eq (box10562_8_gram6_run32_eq)

def box10562_8_gram6 : Tree 12 := .close 36 0x40828231423142a021303210a09790b490a42183b062603232404210a09790b490a4b0626032a04142502130a0b5b0435082b06250623260b086b384608464838143804370434031
private theorem box10562_8_gram6_checked : box10562_8_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_8_gram6_run (by decide +kernel)

def box10562_8_gram4 : Tree 12 := .split 7 0xa08242a8a8b5a2b5ba94a194a974 3 4 (69592565956486) box10562_8_gram5 box10562_8_gram6
private theorem box10562_8_gram4_checked : box10562_8_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_8_gram4_run box10562_8_gram4_left_eq box10562_8_gram4_right_eq box10562_8_gram5_checked box10562_8_gram6_checked

def box10562_8_gram2 : Tree 12 := .split 9 0x60324031438085b665b885b6403165b885b6 4 7 (-147247790781595) box10562_8_gram3 box10562_8_gram4
private theorem box10562_8_gram2_checked : box10562_8_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_8_gram2_run box10562_8_gram2_left_eq box10562_8_gram2_right_eq box10562_8_gram3_checked box10562_8_gram4_checked

private def box10562_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram1_right.bind (run row10562Orientation.signs 22 0x4082807272818271423140318721728071302130431042103210218787438143704340317230431070434031))).map Grid.toRows)
private def box10562_8_gram7_run0 : Option (Grid 12) := box10562_8_gram7_run0Rows.map Grid.ofRows
private theorem box10562_8_gram7_run0_eq : (box10562_8_gram1_right.bind (run row10562Orientation.signs 22 0x4082807272818271423140318721728071302130431042103210218787438143704340317230431070434031)) = box10562_8_gram7_run0 := by decide +kernel

private theorem box10562_8_gram7_run : box10562_8_gram1_right.bind (run row10562Orientation.signs 22 0x4082807272818271423140318721728071302130431042103210218787438143704340317230431070434031) = box10562_8_gram7_run0 :=
  box10562_8_gram7_run0_eq

def box10562_8_gram7 : Tree 12 := .close 22 0x4082807272818271423140318721728071302130431042103210218787438143704340317230431070434031
private theorem box10562_8_gram7_checked : box10562_8_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_8_gram7_run (by decide +kernel)

def box10562_8_gram1 : Tree 12 := .split 5 0x65b885b665b885b64371 3 4 (89642597248768) box10562_8_gram2 box10562_8_gram7
private theorem box10562_8_gram1_checked : box10562_8_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_8_gram1_run box10562_8_gram1_left_eq box10562_8_gram1_right_eq box10562_8_gram2_checked box10562_8_gram7_checked

private def box10562_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram0_right.bind (run row10562Orientation.signs 32 0x65b885b665b885b640314380431065b885b640314380431065b885b665b885b640314380431065b885b64031438065b885b665b885b6403165b885b665b885b665b885b665b8b7a885b6ba94a974))).map Grid.toRows)
private def box10562_8_gram8_run0 : Option (Grid 12) := box10562_8_gram8_run0Rows.map Grid.ofRows
private theorem box10562_8_gram8_run0_eq : (box10562_8_gram0_right.bind (run row10562Orientation.signs 32 0x65b885b665b885b640314380431065b885b640314380431065b885b665b885b640314380431065b885b64031438065b885b665b885b6403165b885b665b885b665b885b665b8b7a885b6ba94a974)) = box10562_8_gram8_run0 := by decide +kernel

private def box10562_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram8_run0.bind (run row10562Orientation.signs 7 0x65b885b665b885b6403143804310))).map Grid.toRows)
private def box10562_8_gram8_run32 : Option (Grid 12) := box10562_8_gram8_run32Rows.map Grid.ofRows
private theorem box10562_8_gram8_run32_eq : (box10562_8_gram8_run0.bind (run row10562Orientation.signs 7 0x65b885b665b885b6403143804310)) = box10562_8_gram8_run32 := by decide +kernel

private theorem box10562_8_gram8_run : box10562_8_gram0_right.bind (run row10562Orientation.signs 39 0x65b885b665b885b640314380431065b885b640314380431065b885b665b885b640314380431065b885b64031438065b885b665b885b6403165b885b665b885b665b885b665b8b7a885b6ba94a974) = box10562_8_gram8_run32 :=
  run_from_eq row10562Orientation.signs 32 7 0x65b885b665b885b640314380431065b885b640314380431065b885b665b885b640314380431065b885b64031438065b885b665b885b6403165b885b665b885b665b885b665b8b7a885b6ba94a974 box10562_8_gram8_run0_eq (box10562_8_gram8_run32_eq)

private def box10562_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram8_run32 0 0 3 4 (94565615824648) false).map Grid.toRows)
private def box10562_8_gram8_left : Option (Grid 12) := box10562_8_gram8_leftRows.map Grid.ofRows
private theorem box10562_8_gram8_left_eq : splitChild? row10562Orientation.signs box10562_8_gram8_run32 0 0 3 4 (94565615824648) false = box10562_8_gram8_left := by decide +kernel

private def box10562_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram8_run32 0 0 3 4 (94565615824648) true).map Grid.toRows)
private def box10562_8_gram8_right : Option (Grid 12) := box10562_8_gram8_rightRows.map Grid.ofRows
private theorem box10562_8_gram8_right_eq : splitChild? row10562Orientation.signs box10562_8_gram8_run32 0 0 3 4 (94565615824648) true = box10562_8_gram8_right := by decide +kernel

private def box10562_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram8_left.bind (run row10562Orientation.signs 22 0x43806032b791803140314380a6b561846483b18381434031438065b885b6ba85b3844031438065b885b64031))).map Grid.toRows)
private def box10562_8_gram9_run0 : Option (Grid 12) := box10562_8_gram9_run0Rows.map Grid.ofRows
private theorem box10562_8_gram9_run0_eq : (box10562_8_gram8_left.bind (run row10562Orientation.signs 22 0x43806032b791803140314380a6b561846483b18381434031438065b885b6ba85b3844031438065b885b64031)) = box10562_8_gram9_run0 := by decide +kernel

private theorem box10562_8_gram9_run : box10562_8_gram8_left.bind (run row10562Orientation.signs 22 0x43806032b791803140314380a6b561846483b18381434031438065b885b6ba85b3844031438065b885b64031) = box10562_8_gram9_run0 :=
  box10562_8_gram9_run0_eq

private def box10562_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram9_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box10562_8_gram9_left : Option (Grid 12) := box10562_8_gram9_leftRows.map Grid.ofRows
private theorem box10562_8_gram9_left_eq : splitChild? row10562Orientation.signs box10562_8_gram9_run0 0 0 4 7 (-68451477373796) false = box10562_8_gram9_left := by decide +kernel

private def box10562_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram9_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box10562_8_gram9_right : Option (Grid 12) := box10562_8_gram9_rightRows.map Grid.ofRows
private theorem box10562_8_gram9_right_eq : splitChild? row10562Orientation.signs box10562_8_gram9_run0 0 0 4 7 (-68451477373796) true = box10562_8_gram9_right := by decide +kernel

private theorem box10562_8_gram10_run : box10562_8_gram9_left.bind (run row10562Orientation.signs 0 0x0) = box10562_8_gram9_left :=
  run_from_zero row10562Orientation.signs 0 box10562_8_gram9_left

private def box10562_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram9_left 0 0 3 4 (71353859417947) false).map Grid.toRows)
private def box10562_8_gram10_left : Option (Grid 12) := box10562_8_gram10_leftRows.map Grid.ofRows
private theorem box10562_8_gram10_left_eq : splitChild? row10562Orientation.signs box10562_8_gram9_left 0 0 3 4 (71353859417947) false = box10562_8_gram10_left := by decide +kernel

private def box10562_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_8_gram9_left 0 0 3 4 (71353859417947) true).map Grid.toRows)
private def box10562_8_gram10_right : Option (Grid 12) := box10562_8_gram10_rightRows.map Grid.ofRows
private theorem box10562_8_gram10_right_eq : splitChild? row10562Orientation.signs box10562_8_gram9_left 0 0 3 4 (71353859417947) true = box10562_8_gram10_right := by decide +kernel

private def box10562_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram10_left.bind (run row10562Orientation.signs 25 0x40a7a076a0b5b0a5a69460846483a073b04370435082506260327691438032803260b0867694618460846483408381438043))).map Grid.toRows)
private def box10562_8_gram11_run0 : Option (Grid 12) := box10562_8_gram11_run0Rows.map Grid.ofRows
private theorem box10562_8_gram11_run0_eq : (box10562_8_gram10_left.bind (run row10562Orientation.signs 25 0x40a7a076a0b5b0a5a69460846483a073b04370435082506260327691438032803260b0867694618460846483408381438043)) = box10562_8_gram11_run0 := by decide +kernel

private theorem box10562_8_gram11_run : box10562_8_gram10_left.bind (run row10562Orientation.signs 25 0x40a7a076a0b5b0a5a69460846483a073b04370435082506260327691438032803260b0867694618460846483408381438043) = box10562_8_gram11_run0 :=
  box10562_8_gram11_run0_eq

def box10562_8_gram11 : Tree 12 := .close 25 0x40a7a076a0b5b0a5a69460846483a073b04370435082506260327691438032803260b0867694618460846483408381438043
private theorem box10562_8_gram11_checked : box10562_8_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box10562_8_gram11_run (by decide +kernel)

private def box10562_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram10_right.bind (run row10562Orientation.signs 16 0x2084428382314231213032102183324042104250213050825062326060434031))).map Grid.toRows)
private def box10562_8_gram12_run0 : Option (Grid 12) := box10562_8_gram12_run0Rows.map Grid.ofRows
private theorem box10562_8_gram12_run0_eq : (box10562_8_gram10_right.bind (run row10562Orientation.signs 16 0x2084428382314231213032102183324042104250213050825062326060434031)) = box10562_8_gram12_run0 := by decide +kernel

private theorem box10562_8_gram12_run : box10562_8_gram10_right.bind (run row10562Orientation.signs 16 0x2084428382314231213032102183324042104250213050825062326060434031) = box10562_8_gram12_run0 :=
  box10562_8_gram12_run0_eq

def box10562_8_gram12 : Tree 12 := .close 16 0x2084428382314231213032102183324042104250213050825062326060434031
private theorem box10562_8_gram12_checked : box10562_8_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box10562_8_gram12_run (by decide +kernel)

def box10562_8_gram10 : Tree 12 := .split 0 0x0 3 4 (71353859417947) box10562_8_gram11 box10562_8_gram12
private theorem box10562_8_gram10_checked : box10562_8_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box10562_8_gram10_run box10562_8_gram10_left_eq box10562_8_gram10_right_eq box10562_8_gram11_checked box10562_8_gram12_checked

private def box10562_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram9_right.bind (run row10562Orientation.signs 29 0x20a8a2b682b6b2a6a076b2a5a694a674607464736073764376914380a28064706170713074a976b8a09790a4a9749074a0738073764370438741))).map Grid.toRows)
private def box10562_8_gram13_run0 : Option (Grid 12) := box10562_8_gram13_run0Rows.map Grid.ofRows
private theorem box10562_8_gram13_run0_eq : (box10562_8_gram9_right.bind (run row10562Orientation.signs 29 0x20a8a2b682b6b2a6a076b2a5a694a674607464736073764376914380a28064706170713074a976b8a09790a4a9749074a0738073764370438741)) = box10562_8_gram13_run0 := by decide +kernel

private theorem box10562_8_gram13_run : box10562_8_gram9_right.bind (run row10562Orientation.signs 29 0x20a8a2b682b6b2a6a076b2a5a694a674607464736073764376914380a28064706170713074a976b8a09790a4a9749074a0738073764370438741) = box10562_8_gram13_run0 :=
  box10562_8_gram13_run0_eq

def box10562_8_gram13 : Tree 12 := .close 29 0x20a8a2b682b6b2a6a076b2a5a694a674607464736073764376914380a28064706170713074a976b8a09790a4a9749074a0738073764370438741
private theorem box10562_8_gram13_checked : box10562_8_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box10562_8_gram13_run (by decide +kernel)

def box10562_8_gram9 : Tree 12 := .split 22 0x43806032b791803140314380a6b561846483b18381434031438065b885b6ba85b3844031438065b885b64031 4 7 (-68451477373796) box10562_8_gram10 box10562_8_gram13
private theorem box10562_8_gram9_checked : box10562_8_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box10562_8_gram9_run box10562_8_gram9_left_eq box10562_8_gram9_right_eq box10562_8_gram10_checked box10562_8_gram13_checked

private def box10562_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_8_gram8_right.bind (run row10562Orientation.signs 21 0x428042508043508242314031213043108043506240313260431042106043603240314310649340314310))).map Grid.toRows)
private def box10562_8_gram14_run0 : Option (Grid 12) := box10562_8_gram14_run0Rows.map Grid.ofRows
private theorem box10562_8_gram14_run0_eq : (box10562_8_gram8_right.bind (run row10562Orientation.signs 21 0x428042508043508242314031213043108043506240313260431042106043603240314310649340314310)) = box10562_8_gram14_run0 := by decide +kernel

private theorem box10562_8_gram14_run : box10562_8_gram8_right.bind (run row10562Orientation.signs 21 0x428042508043508242314031213043108043506240313260431042106043603240314310649340314310) = box10562_8_gram14_run0 :=
  box10562_8_gram14_run0_eq

def box10562_8_gram14 : Tree 12 := .close 21 0x428042508043508242314031213043108043506240313260431042106043603240314310649340314310
private theorem box10562_8_gram14_checked : box10562_8_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box10562_8_gram14_run (by decide +kernel)

def box10562_8_gram8 : Tree 12 := .split 39 0x65b885b665b885b640314380431065b885b640314380431065b885b665b885b640314380431065b885b64031438065b885b665b885b6403165b885b665b885b665b885b665b8b7a885b6ba94a974 3 4 (94565615824648) box10562_8_gram9 box10562_8_gram14
private theorem box10562_8_gram8_checked : box10562_8_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_8_gram8_run box10562_8_gram8_left_eq box10562_8_gram8_right_eq box10562_8_gram9_checked box10562_8_gram14_checked

def box10562_8_gram0 : Tree 12 := .split 13 0x213065b8a38785b687a370833260a38772a887a3a0836582a382 4 7 (-114671920349500) box10562_8_gram1 box10562_8_gram8
private theorem box10562_8_gram0_checked : box10562_8_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_8_start = true :=
  Tree.checkToFrom_split_eq box10562_8_gram0_run box10562_8_gram0_left_eq box10562_8_gram0_right_eq box10562_8_gram1_checked box10562_8_gram8_checked

def box10562_8 : CoherenceTree 12 := .box box10562_8_gram0

theorem box10562_8_checked : box10562_8.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10562_8_gram0)
    box10562_8_start_eq box10562_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
