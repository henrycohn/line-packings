module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11136_10_start : Option (Grid 12) := box11136_10_startRows.map Grid.ofRows
private theorem box11136_10_start_eq : (some (angleStart row11136Pattern row11136Cuts (208590549928640, 208959985835573))) = box11136_10_start := by decide +kernel

private def box11136_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_start.bind (run row11136Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box11136_10_gram0_run0 : Option (Grid 12) := box11136_10_gram0_run0Rows.map Grid.ofRows
private theorem box11136_10_gram0_run0_eq : (box11136_10_start.bind (run row11136Orientation.signs 1 0x86b9)) = box11136_10_gram0_run0 := by decide +kernel

private theorem box11136_10_gram0_run : box11136_10_start.bind (run row11136Orientation.signs 1 0x86b9) = box11136_10_gram0_run0 :=
  box11136_10_gram0_run0_eq

private def box11136_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram0_run0 0 0 4 7 (-137823440522263) false).map Grid.toRows)
private def box11136_10_gram0_left : Option (Grid 12) := box11136_10_gram0_leftRows.map Grid.ofRows
private theorem box11136_10_gram0_left_eq : splitChild? row11136Orientation.signs box11136_10_gram0_run0 0 0 4 7 (-137823440522263) false = box11136_10_gram0_left := by decide +kernel

private def box11136_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram0_run0 0 0 4 7 (-137823440522263) true).map Grid.toRows)
private def box11136_10_gram0_right : Option (Grid 12) := box11136_10_gram0_rightRows.map Grid.ofRows
private theorem box11136_10_gram0_right_eq : splitChild? row11136Orientation.signs box11136_10_gram0_run0 0 0 4 7 (-137823440522263) true = box11136_10_gram0_right := by decide +kernel

private theorem box11136_10_gram1_run : box11136_10_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_10_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_10_gram0_left

private def box11136_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram0_left 0 0 4 7 (-173391713178918) false).map Grid.toRows)
private def box11136_10_gram1_left : Option (Grid 12) := box11136_10_gram1_leftRows.map Grid.ofRows
private theorem box11136_10_gram1_left_eq : splitChild? row11136Orientation.signs box11136_10_gram0_left 0 0 4 7 (-173391713178918) false = box11136_10_gram1_left := by decide +kernel

private def box11136_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram0_left 0 0 4 7 (-173391713178918) true).map Grid.toRows)
private def box11136_10_gram1_right : Option (Grid 12) := box11136_10_gram1_rightRows.map Grid.ofRows
private theorem box11136_10_gram1_right_eq : splitChild? row11136Orientation.signs box11136_10_gram0_left 0 0 4 7 (-173391713178918) true = box11136_10_gram1_right := by decide +kernel

private def box11136_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram1_left.bind (run row11136Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11136_10_gram2_run0 : Option (Grid 12) := box11136_10_gram2_run0Rows.map Grid.ofRows
private theorem box11136_10_gram2_run0_eq : (box11136_10_gram1_left.bind (run row11136Orientation.signs 1 0x7041)) = box11136_10_gram2_run0 := by decide +kernel

private theorem box11136_10_gram2_run : box11136_10_gram1_left.bind (run row11136Orientation.signs 1 0x7041) = box11136_10_gram2_run0 :=
  box11136_10_gram2_run0_eq

def box11136_10_gram2 : Tree 12 := .close 1 0x7041
private theorem box11136_10_gram2_checked : box11136_10_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_10_gram2_run (by decide +kernel)

private def box11136_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram1_right.bind (run row11136Orientation.signs 10 0x32108193214093a8a964403143b7b4a7a6749174))).map Grid.toRows)
private def box11136_10_gram3_run0 : Option (Grid 12) := box11136_10_gram3_run0Rows.map Grid.ofRows
private theorem box11136_10_gram3_run0_eq : (box11136_10_gram1_right.bind (run row11136Orientation.signs 10 0x32108193214093a8a964403143b7b4a7a6749174)) = box11136_10_gram3_run0 := by decide +kernel

private theorem box11136_10_gram3_run : box11136_10_gram1_right.bind (run row11136Orientation.signs 10 0x32108193214093a8a964403143b7b4a7a6749174) = box11136_10_gram3_run0 :=
  box11136_10_gram3_run0_eq

private def box11136_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram3_run0 0 0 4 7 (-155607576850591) false).map Grid.toRows)
private def box11136_10_gram3_left : Option (Grid 12) := box11136_10_gram3_leftRows.map Grid.ofRows
private theorem box11136_10_gram3_left_eq : splitChild? row11136Orientation.signs box11136_10_gram3_run0 0 0 4 7 (-155607576850591) false = box11136_10_gram3_left := by decide +kernel

private def box11136_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram3_run0 0 0 4 7 (-155607576850591) true).map Grid.toRows)
private def box11136_10_gram3_right : Option (Grid 12) := box11136_10_gram3_rightRows.map Grid.ofRows
private theorem box11136_10_gram3_right_eq : splitChild? row11136Orientation.signs box11136_10_gram3_run0 0 0 4 7 (-155607576850591) true = box11136_10_gram3_right := by decide +kernel

private def box11136_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram3_left.bind (run row11136Orientation.signs 23 0xb398b9a7b37553b4b374a9649743536263a993b8b398b9a765a7b4a754a7439763a4a974a674b374937497644371))).map Grid.toRows)
private def box11136_10_gram4_run0 : Option (Grid 12) := box11136_10_gram4_run0Rows.map Grid.ofRows
private theorem box11136_10_gram4_run0_eq : (box11136_10_gram3_left.bind (run row11136Orientation.signs 23 0xb398b9a7b37553b4b374a9649743536263a993b8b398b9a765a7b4a754a7439763a4a974a674b374937497644371)) = box11136_10_gram4_run0 := by decide +kernel

private theorem box11136_10_gram4_run : box11136_10_gram3_left.bind (run row11136Orientation.signs 23 0xb398b9a7b37553b4b374a9649743536263a993b8b398b9a765a7b4a754a7439763a4a974a674b374937497644371) = box11136_10_gram4_run0 :=
  box11136_10_gram4_run0_eq

def box11136_10_gram4 : Tree 12 := .close 23 0xb398b9a7b37553b4b374a9649743536263a993b8b398b9a765a7b4a754a7439763a4a974a674b374937497644371
private theorem box11136_10_gram4_checked : box11136_10_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11136_10_gram4_run (by decide +kernel)

private def box11136_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram3_right.bind (run row11136Orientation.signs 32 0x21b6b18686948194619491849164b25484b261b2b2618241213032a8b698a39784b682b642b68496b186b174b964a964b254a2548193b18386a993a8b698b398b9a7b4a754a7a974a674b37491749764))).map Grid.toRows)
private def box11136_10_gram5_run0 : Option (Grid 12) := box11136_10_gram5_run0Rows.map Grid.ofRows
private theorem box11136_10_gram5_run0_eq : (box11136_10_gram3_right.bind (run row11136Orientation.signs 32 0x21b6b18686948194619491849164b25484b261b2b2618241213032a8b698a39784b682b642b68496b186b174b964a964b254a2548193b18386a993a8b698b398b9a7b4a754a7a974a674b37491749764)) = box11136_10_gram5_run0 := by decide +kernel

private def box11136_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram5_run0.bind (run row11136Orientation.signs 8 0x21b6b18686948194619491849164b254))).map Grid.toRows)
private def box11136_10_gram5_run32 : Option (Grid 12) := box11136_10_gram5_run32Rows.map Grid.ofRows
private theorem box11136_10_gram5_run32_eq : (box11136_10_gram5_run0.bind (run row11136Orientation.signs 8 0x21b6b18686948194619491849164b254)) = box11136_10_gram5_run32 := by decide +kernel

private theorem box11136_10_gram5_run : box11136_10_gram3_right.bind (run row11136Orientation.signs 40 0x21b6b18686948194619491849164b25484b261b2b2618241213032a8b698a39784b682b642b68496b186b174b964a964b254a2548193b18386a993a8b698b398b9a7b4a754a7a974a674b37491749764) = box11136_10_gram5_run32 :=
  run_from_eq row11136Orientation.signs 32 8 0x21b6b18686948194619491849164b25484b261b2b2618241213032a8b698a39784b682b642b68496b186b174b964a964b254a2548193b18386a993a8b698b398b9a7b4a754a7a974a674b37491749764 box11136_10_gram5_run0_eq (box11136_10_gram5_run32_eq)

def box11136_10_gram5 : Tree 12 := .close 40 0x21b6b18686948194619491849164b25484b261b2b2618241213032a8b698a39784b682b642b68496b186b174b964a964b254a2548193b18386a993a8b698b398b9a7b4a754a7a974a674b37491749764
private theorem box11136_10_gram5_checked : box11136_10_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box11136_10_gram5_run (by decide +kernel)

def box11136_10_gram3 : Tree 12 := .split 10 0x32108193214093a8a964403143b7b4a7a6749174 4 7 (-155607576850591) box11136_10_gram4 box11136_10_gram5
private theorem box11136_10_gram3_checked : box11136_10_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11136_10_gram3_run box11136_10_gram3_left_eq box11136_10_gram3_right_eq box11136_10_gram4_checked box11136_10_gram5_checked

def box11136_10_gram1 : Tree 12 := .split 0 0x0 4 7 (-173391713178918) box11136_10_gram2 box11136_10_gram3
private theorem box11136_10_gram1_checked : box11136_10_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_10_gram1_run box11136_10_gram1_left_eq box11136_10_gram1_right_eq box11136_10_gram2_checked box11136_10_gram3_checked

private def box11136_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram0_right.bind (run row11136Orientation.signs 12 0xa96454a7a6757465a67465a754a7746554a774655476a674))).map Grid.toRows)
private def box11136_10_gram6_run0 : Option (Grid 12) := box11136_10_gram6_run0Rows.map Grid.ofRows
private theorem box11136_10_gram6_run0_eq : (box11136_10_gram0_right.bind (run row11136Orientation.signs 12 0xa96454a7a6757465a67465a754a7746554a774655476a674)) = box11136_10_gram6_run0 := by decide +kernel

private theorem box11136_10_gram6_run : box11136_10_gram0_right.bind (run row11136Orientation.signs 12 0xa96454a7a6757465a67465a754a7746554a774655476a674) = box11136_10_gram6_run0 :=
  box11136_10_gram6_run0_eq

private def box11136_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram6_run0 0 0 4 7 (-107407288892676) false).map Grid.toRows)
private def box11136_10_gram6_left : Option (Grid 12) := box11136_10_gram6_leftRows.map Grid.ofRows
private theorem box11136_10_gram6_left_eq : splitChild? row11136Orientation.signs box11136_10_gram6_run0 0 0 4 7 (-107407288892676) false = box11136_10_gram6_left := by decide +kernel

private def box11136_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_10_gram6_run0 0 0 4 7 (-107407288892676) true).map Grid.toRows)
private def box11136_10_gram6_right : Option (Grid 12) := box11136_10_gram6_rightRows.map Grid.ofRows
private theorem box11136_10_gram6_right_eq : splitChild? row11136Orientation.signs box11136_10_gram6_run0 0 0 4 7 (-107407288892676) true = box11136_10_gram6_right := by decide +kernel

private def box11136_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram6_left.bind (run row11136Orientation.signs 19 0xb496b986b47686b9b698b986b96486a9b698a6b7b964a964b698b964b698b9a7b4a7a6749764))).map Grid.toRows)
private def box11136_10_gram7_run0 : Option (Grid 12) := box11136_10_gram7_run0Rows.map Grid.ofRows
private theorem box11136_10_gram7_run0_eq : (box11136_10_gram6_left.bind (run row11136Orientation.signs 19 0xb496b986b47686b9b698b986b96486a9b698a6b7b964a964b698b964b698b9a7b4a7a6749764)) = box11136_10_gram7_run0 := by decide +kernel

private theorem box11136_10_gram7_run : box11136_10_gram6_left.bind (run row11136Orientation.signs 19 0xb496b986b47686b9b698b986b96486a9b698a6b7b964a964b698b964b698b9a7b4a7a6749764) = box11136_10_gram7_run0 :=
  box11136_10_gram7_run0_eq

def box11136_10_gram7 : Tree 12 := .close 19 0xb496b986b47686b9b698b986b96486a9b698a6b7b964a964b698b964b698b9a7b4a7a6749764
private theorem box11136_10_gram7_checked : box11136_10_gram7.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box11136_10_gram7_run (by decide +kernel)

private def box11136_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_10_gram6_right.bind (run row11136Orientation.signs 8 0xb698b9a7b6a797a4a964a67565a4a674))).map Grid.toRows)
private def box11136_10_gram8_run0 : Option (Grid 12) := box11136_10_gram8_run0Rows.map Grid.ofRows
private theorem box11136_10_gram8_run0_eq : (box11136_10_gram6_right.bind (run row11136Orientation.signs 8 0xb698b9a7b6a797a4a964a67565a4a674)) = box11136_10_gram8_run0 := by decide +kernel

private theorem box11136_10_gram8_run : box11136_10_gram6_right.bind (run row11136Orientation.signs 8 0xb698b9a7b6a797a4a964a67565a4a674) = box11136_10_gram8_run0 :=
  box11136_10_gram8_run0_eq

def box11136_10_gram8 : Tree 12 := .close 8 0xb698b9a7b6a797a4a964a67565a4a674
private theorem box11136_10_gram8_checked : box11136_10_gram8.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box11136_10_gram8_run (by decide +kernel)

def box11136_10_gram6 : Tree 12 := .split 12 0xa96454a7a6757465a67465a754a7746554a774655476a674 4 7 (-107407288892676) box11136_10_gram7 box11136_10_gram8
private theorem box11136_10_gram6_checked : box11136_10_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_10_gram6_run box11136_10_gram6_left_eq box11136_10_gram6_right_eq box11136_10_gram7_checked box11136_10_gram8_checked

def box11136_10_gram0 : Tree 12 := .split 1 0x86b9 4 7 (-137823440522263) box11136_10_gram1 box11136_10_gram6
private theorem box11136_10_gram0_checked : box11136_10_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_10_start = true :=
  Tree.checkToFrom_split_eq box11136_10_gram0_run box11136_10_gram0_left_eq box11136_10_gram0_right_eq box11136_10_gram1_checked box11136_10_gram6_checked

def box11136_10 : CoherenceTree 12 := .box box11136_10_gram0

theorem box11136_10_checked : box11136_10.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11136_10_gram0)
    box11136_10_start_eq box11136_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
