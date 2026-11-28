module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12135_9_start : Option (Grid 12) := box12135_9_startRows.map Grid.ofRows
private theorem box12135_9_start_eq : (some (angleStart row12135Pattern row12135Cuts (207112806300908, 207482242207841))) = box12135_9_start := by decide +kernel

private def box12135_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_start.bind (run row12135Orientation.signs 23 0xb865b765826565b8759864979586b28696b582b59285b8652130321095b865b8b7869586b286b385b86591746582))).map Grid.toRows)
private def box12135_9_gram0_run0 : Option (Grid 12) := box12135_9_gram0_run0Rows.map Grid.ofRows
private theorem box12135_9_gram0_run0_eq : (box12135_9_start.bind (run row12135Orientation.signs 23 0xb865b765826565b8759864979586b28696b582b59285b8652130321095b865b8b7869586b286b385b86591746582)) = box12135_9_gram0_run0 := by decide +kernel

private theorem box12135_9_gram0_run : box12135_9_start.bind (run row12135Orientation.signs 23 0xb865b765826565b8759864979586b28696b582b59285b8652130321095b865b8b7869586b286b385b86591746582) = box12135_9_gram0_run0 :=
  box12135_9_gram0_run0_eq

private def box12135_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram0_run0 0 0 7 11 (128810906056259) false).map Grid.toRows)
private def box12135_9_gram0_left : Option (Grid 12) := box12135_9_gram0_leftRows.map Grid.ofRows
private theorem box12135_9_gram0_left_eq : splitChild? row12135Orientation.signs box12135_9_gram0_run0 0 0 7 11 (128810906056259) false = box12135_9_gram0_left := by decide +kernel

private def box12135_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram0_run0 0 0 7 11 (128810906056259) true).map Grid.toRows)
private def box12135_9_gram0_right : Option (Grid 12) := box12135_9_gram0_rightRows.map Grid.ofRows
private theorem box12135_9_gram0_right_eq : splitChild? row12135Orientation.signs box12135_9_gram0_run0 0 0 7 11 (128810906056259) true = box12135_9_gram0_right := by decide +kernel

private def box12135_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram0_left.bind (run row12135Orientation.signs 32 0xb375b574b35454a354734310b398b486408684656084934140316480431064bab486408643a58465608440316480431064bab486548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba43a5b49584654031a6b754b743a5b76575ba54b7548775b6))).map Grid.toRows)
private def box12135_9_gram1_run0 : Option (Grid 12) := box12135_9_gram1_run0Rows.map Grid.ofRows
private theorem box12135_9_gram1_run0_eq : (box12135_9_gram0_left.bind (run row12135Orientation.signs 32 0xb375b574b35454a354734310b398b486408684656084934140316480431064bab486408643a58465608440316480431064bab486548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba43a5b49584654031a6b754b743a5b76575ba54b7548775b6)) = box12135_9_gram1_run0 := by decide +kernel

private def box12135_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram1_run0.bind (run row12135Orientation.signs 30 0xb375b574b35454a354734310b398b486408684656084934140316480431064bab486408643a58465608440316480431064bab486548643a5b4758465))).map Grid.toRows)
private def box12135_9_gram1_run32 : Option (Grid 12) := box12135_9_gram1_run32Rows.map Grid.ofRows
private theorem box12135_9_gram1_run32_eq : (box12135_9_gram1_run0.bind (run row12135Orientation.signs 30 0xb375b574b35454a354734310b398b486408684656084934140316480431064bab486408643a58465608440316480431064bab486548643a5b4758465)) = box12135_9_gram1_run32 := by decide +kernel

private theorem box12135_9_gram1_run : box12135_9_gram0_left.bind (run row12135Orientation.signs 62 0xb375b574b35454a354734310b398b486408684656084934140316480431064bab486408643a58465608440316480431064bab486548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba43a5b49584654031a6b754b743a5b76575ba54b7548775b6) = box12135_9_gram1_run32 :=
  run_from_eq row12135Orientation.signs 32 30 0xb375b574b35454a354734310b398b486408684656084934140316480431064bab486408643a58465608440316480431064bab486548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba43a5b49584654031a6b754b743a5b76575ba54b7548775b6 box12135_9_gram1_run0_eq (box12135_9_gram1_run32_eq)

def box12135_9_gram1 : Tree 12 := .close 62 0xb375b574b35454a354734310b398b486408684656084934140316480431064bab486408643a58465608440316480431064bab486548643a5b4758465608440316480431064ba548643a5b4758465608440316480431054868465608440316480431064ba43a5b49584654031a6b754b743a5b76575ba54b7548775b6
private theorem box12135_9_gram1_checked : box12135_9_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_9_gram1_run (by decide +kernel)

private def box12135_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_9_gram2_run0 : Option (Grid 12) := box12135_9_gram2_run0Rows.map Grid.ofRows
private theorem box12135_9_gram2_run0_eq : (box12135_9_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_9_gram2_run0 := by decide +kernel

private theorem box12135_9_gram2_run : box12135_9_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_9_gram2_run0 :=
  box12135_9_gram2_run0_eq

private def box12135_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram2_run0 0 0 7 11 (167619106969126) false).map Grid.toRows)
private def box12135_9_gram2_left : Option (Grid 12) := box12135_9_gram2_leftRows.map Grid.ofRows
private theorem box12135_9_gram2_left_eq : splitChild? row12135Orientation.signs box12135_9_gram2_run0 0 0 7 11 (167619106969126) false = box12135_9_gram2_left := by decide +kernel

private def box12135_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram2_run0 0 0 7 11 (167619106969126) true).map Grid.toRows)
private def box12135_9_gram2_right : Option (Grid 12) := box12135_9_gram2_rightRows.map Grid.ofRows
private theorem box12135_9_gram2_right_eq : splitChild? row12135Orientation.signs box12135_9_gram2_run0 0 0 7 11 (167619106969126) true = box12135_9_gram2_right := by decide +kernel

private def box12135_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram2_left.bind (run row12135Orientation.signs 4 0xb194917474ba72b6))).map Grid.toRows)
private def box12135_9_gram3_run0 : Option (Grid 12) := box12135_9_gram3_run0Rows.map Grid.ofRows
private theorem box12135_9_gram3_run0_eq : (box12135_9_gram2_left.bind (run row12135Orientation.signs 4 0xb194917474ba72b6)) = box12135_9_gram3_run0 := by decide +kernel

private theorem box12135_9_gram3_run : box12135_9_gram2_left.bind (run row12135Orientation.signs 4 0xb194917474ba72b6) = box12135_9_gram3_run0 :=
  box12135_9_gram3_run0_eq

private def box12135_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram3_run0 0 0 8 11 (-53777430443848) false).map Grid.toRows)
private def box12135_9_gram3_left : Option (Grid 12) := box12135_9_gram3_leftRows.map Grid.ofRows
private theorem box12135_9_gram3_left_eq : splitChild? row12135Orientation.signs box12135_9_gram3_run0 0 0 8 11 (-53777430443848) false = box12135_9_gram3_left := by decide +kernel

private def box12135_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram3_run0 0 0 8 11 (-53777430443848) true).map Grid.toRows)
private def box12135_9_gram3_right : Option (Grid 12) := box12135_9_gram3_rightRows.map Grid.ofRows
private theorem box12135_9_gram3_right_eq : splitChild? row12135Orientation.signs box12135_9_gram3_run0 0 0 8 11 (-53777430443848) true = box12135_9_gram3_right := by decide +kernel

private def box12135_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram3_left.bind (run row12135Orientation.signs 15 0x965292712130321096b895b821b7b19772b6b786b586b28686b582b5b285))).map Grid.toRows)
private def box12135_9_gram4_run0 : Option (Grid 12) := box12135_9_gram4_run0Rows.map Grid.ofRows
private theorem box12135_9_gram4_run0_eq : (box12135_9_gram3_left.bind (run row12135Orientation.signs 15 0x965292712130321096b895b821b7b19772b6b786b586b28686b582b5b285)) = box12135_9_gram4_run0 := by decide +kernel

private theorem box12135_9_gram4_run : box12135_9_gram3_left.bind (run row12135Orientation.signs 15 0x965292712130321096b895b821b7b19772b6b786b586b28686b582b5b285) = box12135_9_gram4_run0 :=
  box12135_9_gram4_run0_eq

def box12135_9_gram4 : Tree 12 := .close 15 0x965292712130321096b895b821b7b19772b6b786b586b28686b582b5b285
private theorem box12135_9_gram4_checked : box12135_9_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12135_9_gram4_run (by decide +kernel)

private def box12135_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram3_right.bind (run row12135Orientation.signs 2 0xb26565b8))).map Grid.toRows)
private def box12135_9_gram5_run0 : Option (Grid 12) := box12135_9_gram5_run0Rows.map Grid.ofRows
private theorem box12135_9_gram5_run0_eq : (box12135_9_gram3_right.bind (run row12135Orientation.signs 2 0xb26565b8)) = box12135_9_gram5_run0 := by decide +kernel

private theorem box12135_9_gram5_run : box12135_9_gram3_right.bind (run row12135Orientation.signs 2 0xb26565b8) = box12135_9_gram5_run0 :=
  box12135_9_gram5_run0_eq

private def box12135_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram5_run0 0 0 7 11 (148215006512692) false).map Grid.toRows)
private def box12135_9_gram5_left : Option (Grid 12) := box12135_9_gram5_leftRows.map Grid.ofRows
private theorem box12135_9_gram5_left_eq : splitChild? row12135Orientation.signs box12135_9_gram5_run0 0 0 7 11 (148215006512692) false = box12135_9_gram5_left := by decide +kernel

private def box12135_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_9_gram5_run0 0 0 7 11 (148215006512692) true).map Grid.toRows)
private def box12135_9_gram5_right : Option (Grid 12) := box12135_9_gram5_rightRows.map Grid.ofRows
private theorem box12135_9_gram5_right_eq : splitChild? row12135Orientation.signs box12135_9_gram5_run0 0 0 7 11 (148215006512692) true = box12135_9_gram5_right := by decide +kernel

private def box12135_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram5_left.bind (run row12135Orientation.signs 12 0x742142b721b742a7429772b6b27192712130321021b7b174))).map Grid.toRows)
private def box12135_9_gram6_run0 : Option (Grid 12) := box12135_9_gram6_run0Rows.map Grid.ofRows
private theorem box12135_9_gram6_run0_eq : (box12135_9_gram5_left.bind (run row12135Orientation.signs 12 0x742142b721b742a7429772b6b27192712130321021b7b174)) = box12135_9_gram6_run0 := by decide +kernel

private theorem box12135_9_gram6_run : box12135_9_gram5_left.bind (run row12135Orientation.signs 12 0x742142b721b742a7429772b6b27192712130321021b7b174) = box12135_9_gram6_run0 :=
  box12135_9_gram6_run0_eq

def box12135_9_gram6 : Tree 12 := .close 12 0x742142b721b742a7429772b6b27192712130321021b7b174
private theorem box12135_9_gram6_checked : box12135_9_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_9_gram6_run (by decide +kernel)

private def box12135_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram5_right.bind (run row12135Orientation.signs 19 0x74212130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b497b19772b6))).map Grid.toRows)
private def box12135_9_gram7_run0 : Option (Grid 12) := box12135_9_gram7_run0Rows.map Grid.ofRows
private theorem box12135_9_gram7_run0_eq : (box12135_9_gram5_right.bind (run row12135Orientation.signs 19 0x74212130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b497b19772b6)) = box12135_9_gram7_run0 := by decide +kernel

private theorem box12135_9_gram7_run : box12135_9_gram5_right.bind (run row12135Orientation.signs 19 0x74212130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b497b19772b6) = box12135_9_gram7_run0 :=
  box12135_9_gram7_run0_eq

def box12135_9_gram7 : Tree 12 := .close 19 0x74212130321042b721b742a7429772b6b1949174b27192712130321074ba21b7b497b19772b6
private theorem box12135_9_gram7_checked : box12135_9_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box12135_9_gram7_run (by decide +kernel)

def box12135_9_gram5 : Tree 12 := .split 2 0xb26565b8 7 11 (148215006512692) box12135_9_gram6 box12135_9_gram7
private theorem box12135_9_gram5_checked : box12135_9_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12135_9_gram5_run box12135_9_gram5_left_eq box12135_9_gram5_right_eq box12135_9_gram6_checked box12135_9_gram7_checked

def box12135_9_gram3 : Tree 12 := .split 4 0xb194917474ba72b6 8 11 (-53777430443848) box12135_9_gram4 box12135_9_gram5
private theorem box12135_9_gram3_checked : box12135_9_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12135_9_gram3_run box12135_9_gram3_left_eq box12135_9_gram3_right_eq box12135_9_gram4_checked box12135_9_gram5_checked

private def box12135_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram2_right.bind (run row12135Orientation.signs 32 0x431040b880b6b086b876b476b0848064403164808460431074ba64ba84b960b886a7a6874086b476b0846084b06240316480431074ba64baa8b7a6b7b097b7864086b876608490414031431064ba86a7a687b276403143ba84b9a8b7a6b7b497b38772b6b876))).map Grid.toRows)
private def box12135_9_gram8_run0 : Option (Grid 12) := box12135_9_gram8_run0Rows.map Grid.ofRows
private theorem box12135_9_gram8_run0_eq : (box12135_9_gram2_right.bind (run row12135Orientation.signs 32 0x431040b880b6b086b876b476b0848064403164808460431074ba64ba84b960b886a7a6874086b476b0846084b06240316480431074ba64baa8b7a6b7b097b7864086b876608490414031431064ba86a7a687b276403143ba84b9a8b7a6b7b497b38772b6b876)) = box12135_9_gram8_run0 := by decide +kernel

private def box12135_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_9_gram8_run0.bind (run row12135Orientation.signs 19 0x431040b880b6b086b876b476b0848064403164808460431074ba64ba84b960b886a7a6874086))).map Grid.toRows)
private def box12135_9_gram8_run32 : Option (Grid 12) := box12135_9_gram8_run32Rows.map Grid.ofRows
private theorem box12135_9_gram8_run32_eq : (box12135_9_gram8_run0.bind (run row12135Orientation.signs 19 0x431040b880b6b086b876b476b0848064403164808460431074ba64ba84b960b886a7a6874086)) = box12135_9_gram8_run32 := by decide +kernel

private theorem box12135_9_gram8_run : box12135_9_gram2_right.bind (run row12135Orientation.signs 51 0x431040b880b6b086b876b476b0848064403164808460431074ba64ba84b960b886a7a6874086b476b0846084b06240316480431074ba64baa8b7a6b7b097b7864086b876608490414031431064ba86a7a687b276403143ba84b9a8b7a6b7b497b38772b6b876) = box12135_9_gram8_run32 :=
  run_from_eq row12135Orientation.signs 32 19 0x431040b880b6b086b876b476b0848064403164808460431074ba64ba84b960b886a7a6874086b476b0846084b06240316480431074ba64baa8b7a6b7b097b7864086b876608490414031431064ba86a7a687b276403143ba84b9a8b7a6b7b497b38772b6b876 box12135_9_gram8_run0_eq (box12135_9_gram8_run32_eq)

def box12135_9_gram8 : Tree 12 := .close 51 0x431040b880b6b086b876b476b0848064403164808460431074ba64ba84b960b886a7a6874086b476b0846084b06240316480431074ba64baa8b7a6b7b097b7864086b876608490414031431064ba86a7a687b276403143ba84b9a8b7a6b7b497b38772b6b876
private theorem box12135_9_gram8_checked : box12135_9_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_9_gram8_run (by decide +kernel)

def box12135_9_gram2 : Tree 12 := .split 1 0xb497 7 11 (167619106969126) box12135_9_gram3 box12135_9_gram8
private theorem box12135_9_gram2_checked : box12135_9_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_9_gram2_run box12135_9_gram2_left_eq box12135_9_gram2_right_eq box12135_9_gram3_checked box12135_9_gram8_checked

def box12135_9_gram0 : Tree 12 := .split 23 0xb865b765826565b8759864979586b28696b582b59285b8652130321095b865b8b7869586b286b385b86591746582 7 11 (128810906056259) box12135_9_gram1 box12135_9_gram2
private theorem box12135_9_gram0_checked : box12135_9_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_9_start = true :=
  Tree.checkToFrom_split_eq box12135_9_gram0_run box12135_9_gram0_left_eq box12135_9_gram0_right_eq box12135_9_gram1_checked box12135_9_gram2_checked

def box12135_9 : CoherenceTree 12 := .box box12135_9_gram0

theorem box12135_9_checked : box12135_9.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12135_9_gram0)
    box12135_9_start_eq box12135_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
