module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12135_8_start : Option (Grid 12) := box12135_8_startRows.map Grid.ofRows
private theorem box12135_8_start_eq : (some (angleStart row12135Pattern row12135Cuts (206743370393976, 207112806300908))) = box12135_8_start := by decide +kernel

private def box12135_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_start.bind (run row12135Orientation.signs 24 0x2130321065b8759864979586b28696b582b5b865b765826595b865b87598b86595b865b8b86565b8b3859285b8656582))).map Grid.toRows)
private def box12135_8_gram0_run0 : Option (Grid 12) := box12135_8_gram0_run0Rows.map Grid.ofRows
private theorem box12135_8_gram0_run0_eq : (box12135_8_start.bind (run row12135Orientation.signs 24 0x2130321065b8759864979586b28696b582b5b865b765826595b865b87598b86595b865b8b86565b8b3859285b8656582)) = box12135_8_gram0_run0 := by decide +kernel

private theorem box12135_8_gram0_run : box12135_8_start.bind (run row12135Orientation.signs 24 0x2130321065b8759864979586b28696b582b5b865b765826595b865b87598b86595b865b8b86565b8b3859285b8656582) = box12135_8_gram0_run0 :=
  box12135_8_gram0_run0_eq

private def box12135_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram0_run0 0 0 7 11 (127535921059626) false).map Grid.toRows)
private def box12135_8_gram0_left : Option (Grid 12) := box12135_8_gram0_leftRows.map Grid.ofRows
private theorem box12135_8_gram0_left_eq : splitChild? row12135Orientation.signs box12135_8_gram0_run0 0 0 7 11 (127535921059626) false = box12135_8_gram0_left := by decide +kernel

private def box12135_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram0_run0 0 0 7 11 (127535921059626) true).map Grid.toRows)
private def box12135_8_gram0_right : Option (Grid 12) := box12135_8_gram0_rightRows.map Grid.ofRows
private theorem box12135_8_gram0_right_eq : splitChild? row12135Orientation.signs box12135_8_gram0_run0 0 0 7 11 (127535921059626) true = box12135_8_gram0_right := by decide +kernel

private def box12135_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram0_left.bind (run row12135Orientation.signs 32 0xb75454a374838473547384534310b486408643a58465608440316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6))).map Grid.toRows)
private def box12135_8_gram1_run0 : Option (Grid 12) := box12135_8_gram1_run0Rows.map Grid.ofRows
private theorem box12135_8_gram1_run0_eq : (box12135_8_gram0_left.bind (run row12135Orientation.signs 32 0xb75454a374838473547384534310b486408643a58465608440316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6)) = box12135_8_gram1_run0 := by decide +kernel

private def box12135_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram1_run0.bind (run row12135Orientation.signs 30 0xb75454a374838473547384534310b486408643a58465608440316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465))).map Grid.toRows)
private def box12135_8_gram1_run32 : Option (Grid 12) := box12135_8_gram1_run32Rows.map Grid.ofRows
private theorem box12135_8_gram1_run32_eq : (box12135_8_gram1_run0.bind (run row12135Orientation.signs 30 0xb75454a374838473547384534310b486408643a58465608440316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465)) = box12135_8_gram1_run32 := by decide +kernel

private theorem box12135_8_gram1_run : box12135_8_gram0_left.bind (run row12135Orientation.signs 62 0xb75454a374838473547384534310b486408643a58465608440316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6) = box12135_8_gram1_run32 :=
  run_from_eq row12135Orientation.signs 32 30 0xb75454a374838473547384534310b486408643a58465608440316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6 box12135_8_gram1_run0_eq (box12135_8_gram1_run32_eq)

def box12135_8_gram1 : Tree 12 := .close 62 0xb75454a374838473547384534310b486408643a58465608440316480431064bab4865486408643a58465608440316480431064ba548643a5b4758465608440316480431064ba548643a5b475846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6
private theorem box12135_8_gram1_checked : box12135_8_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_8_gram1_run (by decide +kernel)

private def box12135_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_8_gram2_run0 : Option (Grid 12) := box12135_8_gram2_run0Rows.map Grid.ofRows
private theorem box12135_8_gram2_run0_eq : (box12135_8_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_8_gram2_run0 := by decide +kernel

private theorem box12135_8_gram2_run : box12135_8_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_8_gram2_run0 :=
  box12135_8_gram2_run0_eq

private def box12135_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram2_run0 0 0 7 11 (167324363680267) false).map Grid.toRows)
private def box12135_8_gram2_left : Option (Grid 12) := box12135_8_gram2_leftRows.map Grid.ofRows
private theorem box12135_8_gram2_left_eq : splitChild? row12135Orientation.signs box12135_8_gram2_run0 0 0 7 11 (167324363680267) false = box12135_8_gram2_left := by decide +kernel

private def box12135_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram2_run0 0 0 7 11 (167324363680267) true).map Grid.toRows)
private def box12135_8_gram2_right : Option (Grid 12) := box12135_8_gram2_rightRows.map Grid.ofRows
private theorem box12135_8_gram2_right_eq : splitChild? row12135Orientation.signs box12135_8_gram2_run0 0 0 7 11 (167324363680267) true = box12135_8_gram2_right := by decide +kernel

private def box12135_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram2_left.bind (run row12135Orientation.signs 5 0xb1945194917474ba72b6))).map Grid.toRows)
private def box12135_8_gram3_run0 : Option (Grid 12) := box12135_8_gram3_run0Rows.map Grid.ofRows
private theorem box12135_8_gram3_run0_eq : (box12135_8_gram2_left.bind (run row12135Orientation.signs 5 0xb1945194917474ba72b6)) = box12135_8_gram3_run0 := by decide +kernel

private theorem box12135_8_gram3_run : box12135_8_gram2_left.bind (run row12135Orientation.signs 5 0xb1945194917474ba72b6) = box12135_8_gram3_run0 :=
  box12135_8_gram3_run0_eq

private def box12135_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram3_run0 0 0 8 11 (-55743935098614) false).map Grid.toRows)
private def box12135_8_gram3_left : Option (Grid 12) := box12135_8_gram3_leftRows.map Grid.ofRows
private theorem box12135_8_gram3_left_eq : splitChild? row12135Orientation.signs box12135_8_gram3_run0 0 0 8 11 (-55743935098614) false = box12135_8_gram3_left := by decide +kernel

private def box12135_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram3_run0 0 0 8 11 (-55743935098614) true).map Grid.toRows)
private def box12135_8_gram3_right : Option (Grid 12) := box12135_8_gram3_rightRows.map Grid.ofRows
private theorem box12135_8_gram3_right_eq : splitChild? row12135Orientation.signs box12135_8_gram3_run0 0 0 8 11 (-55743935098614) true = box12135_8_gram3_right := by decide +kernel

private def box12135_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram3_left.bind (run row12135Orientation.signs 16 0xb895956292712130321096b895b821b7b19772b6b786b586b28686b582b5b285))).map Grid.toRows)
private def box12135_8_gram4_run0 : Option (Grid 12) := box12135_8_gram4_run0Rows.map Grid.ofRows
private theorem box12135_8_gram4_run0_eq : (box12135_8_gram3_left.bind (run row12135Orientation.signs 16 0xb895956292712130321096b895b821b7b19772b6b786b586b28686b582b5b285)) = box12135_8_gram4_run0 := by decide +kernel

private theorem box12135_8_gram4_run : box12135_8_gram3_left.bind (run row12135Orientation.signs 16 0xb895956292712130321096b895b821b7b19772b6b786b586b28686b582b5b285) = box12135_8_gram4_run0 :=
  box12135_8_gram4_run0_eq

def box12135_8_gram4 : Tree 12 := .close 16 0xb895956292712130321096b895b821b7b19772b6b786b586b28686b582b5b285
private theorem box12135_8_gram4_checked : box12135_8_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box12135_8_gram4_run (by decide +kernel)

private def box12135_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram3_right.bind (run row12135Orientation.signs 4 0x75b69285b26565b8))).map Grid.toRows)
private def box12135_8_gram5_run0 : Option (Grid 12) := box12135_8_gram5_run0Rows.map Grid.ofRows
private theorem box12135_8_gram5_run0_eq : (box12135_8_gram3_right.bind (run row12135Orientation.signs 4 0x75b69285b26565b8)) = box12135_8_gram5_run0 := by decide +kernel

private theorem box12135_8_gram5_run : box12135_8_gram3_right.bind (run row12135Orientation.signs 4 0x75b69285b26565b8) = box12135_8_gram5_run0 :=
  box12135_8_gram5_run0_eq

private def box12135_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram5_run0 0 0 7 11 (147430142369946) false).map Grid.toRows)
private def box12135_8_gram5_left : Option (Grid 12) := box12135_8_gram5_leftRows.map Grid.ofRows
private theorem box12135_8_gram5_left_eq : splitChild? row12135Orientation.signs box12135_8_gram5_run0 0 0 7 11 (147430142369946) false = box12135_8_gram5_left := by decide +kernel

private def box12135_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_8_gram5_run0 0 0 7 11 (147430142369946) true).map Grid.toRows)
private def box12135_8_gram5_right : Option (Grid 12) := box12135_8_gram5_rightRows.map Grid.ofRows
private theorem box12135_8_gram5_right_eq : splitChild? row12135Orientation.signs box12135_8_gram5_run0 0 0 7 11 (147430142369946) true = box12135_8_gram5_right := by decide +kernel

private def box12135_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram5_left.bind (run row12135Orientation.signs 19 0x74212130321042b721b742a7429772b6b271927121303210b1522130321021b7b197519775b6))).map Grid.toRows)
private def box12135_8_gram6_run0 : Option (Grid 12) := box12135_8_gram6_run0Rows.map Grid.ofRows
private theorem box12135_8_gram6_run0_eq : (box12135_8_gram5_left.bind (run row12135Orientation.signs 19 0x74212130321042b721b742a7429772b6b271927121303210b1522130321021b7b197519775b6)) = box12135_8_gram6_run0 := by decide +kernel

private theorem box12135_8_gram6_run : box12135_8_gram5_left.bind (run row12135Orientation.signs 19 0x74212130321042b721b742a7429772b6b271927121303210b1522130321021b7b197519775b6) = box12135_8_gram6_run0 :=
  box12135_8_gram6_run0_eq

def box12135_8_gram6 : Tree 12 := .close 19 0x74212130321042b721b742a7429772b6b271927121303210b1522130321021b7b197519775b6
private theorem box12135_8_gram6_checked : box12135_8_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_8_gram6_run (by decide +kernel)

private def box12135_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram5_right.bind (run row12135Orientation.signs 32 0x431043bab3984086b476b37680646054548384738453934140316480431043ba54a763a74086b3769174403174ba64ba43ba84b975b863a8a8b7a6b7b497b387))).map Grid.toRows)
private def box12135_8_gram7_run0 : Option (Grid 12) := box12135_8_gram7_run0Rows.map Grid.ofRows
private theorem box12135_8_gram7_run0_eq : (box12135_8_gram5_right.bind (run row12135Orientation.signs 32 0x431043bab3984086b476b37680646054548384738453934140316480431043ba54a763a74086b3769174403174ba64ba43ba84b975b863a8a8b7a6b7b497b387)) = box12135_8_gram7_run0 := by decide +kernel

private theorem box12135_8_gram7_run : box12135_8_gram5_right.bind (run row12135Orientation.signs 32 0x431043bab3984086b476b37680646054548384738453934140316480431043ba54a763a74086b3769174403174ba64ba43ba84b975b863a8a8b7a6b7b497b387) = box12135_8_gram7_run0 :=
  box12135_8_gram7_run0_eq

def box12135_8_gram7 : Tree 12 := .close 32 0x431043bab3984086b476b37680646054548384738453934140316480431043ba54a763a74086b3769174403174ba64ba43ba84b975b863a8a8b7a6b7b497b387
private theorem box12135_8_gram7_checked : box12135_8_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12135_8_gram7_run (by decide +kernel)

def box12135_8_gram5 : Tree 12 := .split 4 0x75b69285b26565b8 7 11 (147430142369946) box12135_8_gram6 box12135_8_gram7
private theorem box12135_8_gram5_checked : box12135_8_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12135_8_gram5_run box12135_8_gram5_left_eq box12135_8_gram5_right_eq box12135_8_gram6_checked box12135_8_gram7_checked

def box12135_8_gram3 : Tree 12 := .split 5 0xb1945194917474ba72b6 8 11 (-55743935098614) box12135_8_gram4 box12135_8_gram5
private theorem box12135_8_gram3_checked : box12135_8_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12135_8_gram3_run box12135_8_gram3_left_eq box12135_8_gram3_right_eq box12135_8_gram4_checked box12135_8_gram5_checked

private def box12135_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram2_right.bind (run row12135Orientation.signs 32 0x40b880b6b086b876b476b08460848064847340316480431064ba84b94086b476a674403164808460431074ba64ba84b9b476a67440316480431084b960b886a7b476b084b062403164804310b097608490414031431064baa687b27672859174403143ba84b997b875b8a8b7a6b7b497b387b876))).map Grid.toRows)
private def box12135_8_gram8_run0 : Option (Grid 12) := box12135_8_gram8_run0Rows.map Grid.ofRows
private theorem box12135_8_gram8_run0_eq : (box12135_8_gram2_right.bind (run row12135Orientation.signs 32 0x40b880b6b086b876b476b08460848064847340316480431064ba84b94086b476a674403164808460431074ba64ba84b9b476a67440316480431084b960b886a7b476b084b062403164804310b097608490414031431064baa687b27672859174403143ba84b997b875b8a8b7a6b7b497b387b876)) = box12135_8_gram8_run0 := by decide +kernel

private def box12135_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_8_gram8_run0.bind (run row12135Orientation.signs 26 0x40b880b6b086b876b476b08460848064847340316480431064ba84b94086b476a674403164808460431074ba64ba84b9b476a674))).map Grid.toRows)
private def box12135_8_gram8_run32 : Option (Grid 12) := box12135_8_gram8_run32Rows.map Grid.ofRows
private theorem box12135_8_gram8_run32_eq : (box12135_8_gram8_run0.bind (run row12135Orientation.signs 26 0x40b880b6b086b876b476b08460848064847340316480431064ba84b94086b476a674403164808460431074ba64ba84b9b476a674)) = box12135_8_gram8_run32 := by decide +kernel

private theorem box12135_8_gram8_run : box12135_8_gram2_right.bind (run row12135Orientation.signs 58 0x40b880b6b086b876b476b08460848064847340316480431064ba84b94086b476a674403164808460431074ba64ba84b9b476a67440316480431084b960b886a7b476b084b062403164804310b097608490414031431064baa687b27672859174403143ba84b997b875b8a8b7a6b7b497b387b876) = box12135_8_gram8_run32 :=
  run_from_eq row12135Orientation.signs 32 26 0x40b880b6b086b876b476b08460848064847340316480431064ba84b94086b476a674403164808460431074ba64ba84b9b476a67440316480431084b960b886a7b476b084b062403164804310b097608490414031431064baa687b27672859174403143ba84b997b875b8a8b7a6b7b497b387b876 box12135_8_gram8_run0_eq (box12135_8_gram8_run32_eq)

def box12135_8_gram8 : Tree 12 := .close 58 0x40b880b6b086b876b476b08460848064847340316480431064ba84b94086b476a674403164808460431074ba64ba84b9b476a67440316480431084b960b886a7b476b084b062403164804310b097608490414031431064baa687b27672859174403143ba84b997b875b8a8b7a6b7b497b387b876
private theorem box12135_8_gram8_checked : box12135_8_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_8_gram8_run (by decide +kernel)

def box12135_8_gram2 : Tree 12 := .split 1 0xb497 7 11 (167324363680267) box12135_8_gram3 box12135_8_gram8
private theorem box12135_8_gram2_checked : box12135_8_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_8_gram2_run box12135_8_gram2_left_eq box12135_8_gram2_right_eq box12135_8_gram3_checked box12135_8_gram8_checked

def box12135_8_gram0 : Tree 12 := .split 24 0x2130321065b8759864979586b28696b582b5b865b765826595b865b87598b86595b865b8b86565b8b3859285b8656582 7 11 (127535921059626) box12135_8_gram1 box12135_8_gram2
private theorem box12135_8_gram0_checked : box12135_8_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_8_start = true :=
  Tree.checkToFrom_split_eq box12135_8_gram0_run box12135_8_gram0_left_eq box12135_8_gram0_right_eq box12135_8_gram1_checked box12135_8_gram2_checked

def box12135_8 : CoherenceTree 12 := .box box12135_8_gram0

theorem box12135_8_checked : box12135_8.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12135_8_gram0)
    box12135_8_start_eq box12135_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
