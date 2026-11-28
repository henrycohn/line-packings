module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

/-! # Gram checks for row 13231 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram23_left.bind (run row13231Orientation.signs 3 0x6497a3b4ba74))).map Grid.toRows)
private def box13231_13_gram24_run0 : Option (Grid 12) := box13231_13_gram24_run0Rows.map Grid.ofRows
private theorem box13231_13_gram24_run0_eq : (box13231_13_gram23_left.bind (run row13231Orientation.signs 3 0x6497a3b4ba74)) = box13231_13_gram24_run0 := by decide +kernel

private theorem box13231_13_gram24_run : box13231_13_gram23_left.bind (run row13231Orientation.signs 3 0x6497a3b4ba74) = box13231_13_gram24_run0 :=
  box13231_13_gram24_run0_eq

private def box13231_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram24_run0 0 0 3 4 (49213705954008) false).map Grid.toRows)
private def box13231_13_gram24_left : Option (Grid 12) := box13231_13_gram24_leftRows.map Grid.ofRows
private theorem box13231_13_gram24_left_eq : splitChild? row13231Orientation.signs box13231_13_gram24_run0 0 0 3 4 (49213705954008) false = box13231_13_gram24_left := by decide +kernel

private def box13231_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram24_run0 0 0 3 4 (49213705954008) true).map Grid.toRows)
private def box13231_13_gram24_right : Option (Grid 12) := box13231_13_gram24_rightRows.map Grid.ofRows
private theorem box13231_13_gram24_right_eq : splitChild? row13231Orientation.signs box13231_13_gram24_run0 0 0 3 4 (49213705954008) true = box13231_13_gram24_right := by decide +kernel

private def box13231_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram24_left.bind (run row13231Orientation.signs 12 0x704370b3b043b3a7a374b05454b3a3b4b374504390414031))).map Grid.toRows)
private def box13231_13_gram25_run0 : Option (Grid 12) := box13231_13_gram25_run0Rows.map Grid.ofRows
private theorem box13231_13_gram25_run0_eq : (box13231_13_gram24_left.bind (run row13231Orientation.signs 12 0x704370b3b043b3a7a374b05454b3a3b4b374504390414031)) = box13231_13_gram25_run0 := by decide +kernel

private theorem box13231_13_gram25_run : box13231_13_gram24_left.bind (run row13231Orientation.signs 12 0x704370b3b043b3a7a374b05454b3a3b4b374504390414031) = box13231_13_gram25_run0 :=
  box13231_13_gram25_run0_eq

private def box13231_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram25_run0 0 0 4 7 (-104280172048346) false).map Grid.toRows)
private def box13231_13_gram25_left : Option (Grid 12) := box13231_13_gram25_leftRows.map Grid.ofRows
private theorem box13231_13_gram25_left_eq : splitChild? row13231Orientation.signs box13231_13_gram25_run0 0 0 4 7 (-104280172048346) false = box13231_13_gram25_left := by decide +kernel

private def box13231_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram25_run0 0 0 4 7 (-104280172048346) true).map Grid.toRows)
private def box13231_13_gram25_right : Option (Grid 12) := box13231_13_gram25_rightRows.map Grid.ofRows
private theorem box13231_13_gram25_right_eq : splitChild? row13231Orientation.signs box13231_13_gram25_run0 0 0 4 7 (-104280172048346) true = box13231_13_gram25_right := by decide +kernel

private def box13231_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram25_left.bind (run row13231Orientation.signs 32 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4a1b4b9a465a454b37543514350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497ba74a974a374b174a174917484737543))).map Grid.toRows)
private def box13231_13_gram26_run0 : Option (Grid 12) := box13231_13_gram26_run0Rows.map Grid.ofRows
private theorem box13231_13_gram26_run0_eq : (box13231_13_gram25_left.bind (run row13231Orientation.signs 32 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4a1b4b9a465a454b37543514350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497ba74a974a374b174a174917484737543)) = box13231_13_gram26_run0 := by decide +kernel

private def box13231_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram26_run0.bind (run row13231Orientation.signs 32 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4))).map Grid.toRows)
private def box13231_13_gram26_run32 : Option (Grid 12) := box13231_13_gram26_run32Rows.map Grid.ofRows
private theorem box13231_13_gram26_run32_eq : (box13231_13_gram26_run0.bind (run row13231Orientation.signs 32 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4)) = box13231_13_gram26_run32 := by decide +kernel

private def box13231_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram26_run32.bind (run row13231Orientation.signs 26 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6))).map Grid.toRows)
private def box13231_13_gram26_run64 : Option (Grid 12) := box13231_13_gram26_run64Rows.map Grid.ofRows
private theorem box13231_13_gram26_run64_eq : (box13231_13_gram26_run32.bind (run row13231Orientation.signs 26 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6)) = box13231_13_gram26_run64 := by decide +kernel

private theorem box13231_13_gram26_run : box13231_13_gram25_left.bind (run row13231Orientation.signs 90 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4a1b4b9a465a454b37543514350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497ba74a974a374b174a174917484737543) = box13231_13_gram26_run64 :=
  run_from_eq row13231Orientation.signs 32 58 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4a1b4b9a465a454b37543514350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497ba74a974a374b174a174917484737543 box13231_13_gram26_run0_eq (run_from_eq row13231Orientation.signs 32 26 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4 box13231_13_gram26_run32_eq (box13231_13_gram26_run64_eq))

def box13231_13_gram26 : Tree 12 := .close 90 0x7096605276a165a19041978061705140512040986197609791a69076704350435062605276a190716071617040986197609791a6907665a4605276a1647061706197609791a6907665a4605276a16470617090a6a1b4a0b465a4a974b17454b3b0435043605276a16170a9b7a5b7b3a7b1a7a3b4a1b4b9a465a454b37543514350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497ba74a974a374b174a174917484737543
private theorem box13231_13_gram26_checked : box13231_13_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram26_run (by decide +kernel)

private def box13231_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram25_right.bind (run row13231Orientation.signs 19 0x605265a45043a5b7754351b45384a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473))).map Grid.toRows)
private def box13231_13_gram27_run0 : Option (Grid 12) := box13231_13_gram27_run0Rows.map Grid.ofRows
private theorem box13231_13_gram27_run0_eq : (box13231_13_gram25_right.bind (run row13231Orientation.signs 19 0x605265a45043a5b7754351b45384a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473)) = box13231_13_gram27_run0 := by decide +kernel

private theorem box13231_13_gram27_run : box13231_13_gram25_right.bind (run row13231Orientation.signs 19 0x605265a45043a5b7754351b45384a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473) = box13231_13_gram27_run0 :=
  box13231_13_gram27_run0_eq

private def box13231_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram27_run0 0 0 3 4 (38447999028168) false).map Grid.toRows)
private def box13231_13_gram27_left : Option (Grid 12) := box13231_13_gram27_leftRows.map Grid.ofRows
private theorem box13231_13_gram27_left_eq : splitChild? row13231Orientation.signs box13231_13_gram27_run0 0 0 3 4 (38447999028168) false = box13231_13_gram27_left := by decide +kernel

private def box13231_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram27_run0 0 0 3 4 (38447999028168) true).map Grid.toRows)
private def box13231_13_gram27_right : Option (Grid 12) := box13231_13_gram27_rightRows.map Grid.ofRows
private theorem box13231_13_gram27_right_eq : splitChild? row13231Orientation.signs box13231_13_gram27_run0 0 0 3 4 (38447999028168) true = box13231_13_gram27_right := by decide +kernel

private def box13231_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram27_left.bind (run row13231Orientation.signs 29 0x8374849090a6605265a1a071617061a8a5b7a1b4a0b471837543b1438143514390435043605265a461949384538454b384739143704350434031))).map Grid.toRows)
private def box13231_13_gram28_run0 : Option (Grid 12) := box13231_13_gram28_run0Rows.map Grid.ofRows
private theorem box13231_13_gram28_run0_eq : (box13231_13_gram27_left.bind (run row13231Orientation.signs 29 0x8374849090a6605265a1a071617061a8a5b7a1b4a0b471837543b1438143514390435043605265a461949384538454b384739143704350434031)) = box13231_13_gram28_run0 := by decide +kernel

private theorem box13231_13_gram28_run : box13231_13_gram27_left.bind (run row13231Orientation.signs 29 0x8374849090a6605265a1a071617061a8a5b7a1b4a0b471837543b1438143514390435043605265a461949384538454b384739143704350434031) = box13231_13_gram28_run0 :=
  box13231_13_gram28_run0_eq

def box13231_13_gram28 : Tree 12 := .close 29 0x8374849090a6605265a1a071617061a8a5b7a1b4a0b471837543b1438143514390435043605265a461949384538454b384739143704350434031
private theorem box13231_13_gram28_checked : box13231_13_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram28_run (by decide +kernel)

private def box13231_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram27_right.bind (run row13231Orientation.signs 32 0xa096a0b46074b0439043605276a165a16170934060b961a8a5b7b3a790a6a1b4a0b4619493849084a37491745174907484737543b143814371435143b0438043704350434031))).map Grid.toRows)
private def box13231_13_gram29_run0 : Option (Grid 12) := box13231_13_gram29_run0Rows.map Grid.ofRows
private theorem box13231_13_gram29_run0_eq : (box13231_13_gram27_right.bind (run row13231Orientation.signs 32 0xa096a0b46074b0439043605276a165a16170934060b961a8a5b7b3a790a6a1b4a0b4619493849084a37491745174907484737543b143814371435143b0438043704350434031)) = box13231_13_gram29_run0 := by decide +kernel

private def box13231_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram29_run0.bind (run row13231Orientation.signs 3 0xa096a0b46074))).map Grid.toRows)
private def box13231_13_gram29_run32 : Option (Grid 12) := box13231_13_gram29_run32Rows.map Grid.ofRows
private theorem box13231_13_gram29_run32_eq : (box13231_13_gram29_run0.bind (run row13231Orientation.signs 3 0xa096a0b46074)) = box13231_13_gram29_run32 := by decide +kernel

private theorem box13231_13_gram29_run : box13231_13_gram27_right.bind (run row13231Orientation.signs 35 0xa096a0b46074b0439043605276a165a16170934060b961a8a5b7b3a790a6a1b4a0b4619493849084a37491745174907484737543b143814371435143b0438043704350434031) = box13231_13_gram29_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0xa096a0b46074b0439043605276a165a16170934060b961a8a5b7b3a790a6a1b4a0b4619493849084a37491745174907484737543b143814371435143b0438043704350434031 box13231_13_gram29_run0_eq (box13231_13_gram29_run32_eq)

def box13231_13_gram29 : Tree 12 := .close 35 0xa096a0b46074b0439043605276a165a16170934060b961a8a5b7b3a790a6a1b4a0b4619493849084a37491745174907484737543b143814371435143b0438043704350434031
private theorem box13231_13_gram29_checked : box13231_13_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram29_run (by decide +kernel)

def box13231_13_gram27 : Tree 12 := .split 19 0x605265a45043a5b7754351b45384a974b17454b3a9b7b3a7b1a7b6a476a4ba74b974a3748473 3 4 (38447999028168) box13231_13_gram28 box13231_13_gram29
private theorem box13231_13_gram27_checked : box13231_13_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram27_run box13231_13_gram27_left_eq box13231_13_gram27_right_eq box13231_13_gram28_checked box13231_13_gram29_checked

def box13231_13_gram25 : Tree 12 := .split 12 0x704370b3b043b3a7a374b05454b3a3b4b374504390414031 4 7 (-104280172048346) box13231_13_gram26 box13231_13_gram27
private theorem box13231_13_gram25_checked : box13231_13_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram25_run box13231_13_gram25_left_eq box13231_13_gram25_right_eq box13231_13_gram26_checked box13231_13_gram27_checked

private def box13231_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram24_right.bind (run row13231Orientation.signs 8 0x7083b04380438473b053504390414031))).map Grid.toRows)
private def box13231_13_gram30_run0 : Option (Grid 12) := box13231_13_gram30_run0Rows.map Grid.ofRows
private theorem box13231_13_gram30_run0_eq : (box13231_13_gram24_right.bind (run row13231Orientation.signs 8 0x7083b04380438473b053504390414031)) = box13231_13_gram30_run0 := by decide +kernel

private theorem box13231_13_gram30_run : box13231_13_gram24_right.bind (run row13231Orientation.signs 8 0x7083b04380438473b053504390414031) = box13231_13_gram30_run0 :=
  box13231_13_gram30_run0_eq

private def box13231_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram30_run0 0 0 4 7 (-104280172048346) false).map Grid.toRows)
private def box13231_13_gram30_left : Option (Grid 12) := box13231_13_gram30_leftRows.map Grid.ofRows
private theorem box13231_13_gram30_left_eq : splitChild? row13231Orientation.signs box13231_13_gram30_run0 0 0 4 7 (-104280172048346) false = box13231_13_gram30_left := by decide +kernel

private def box13231_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram30_run0 0 0 4 7 (-104280172048346) true).map Grid.toRows)
private def box13231_13_gram30_right : Option (Grid 12) := box13231_13_gram30_rightRows.map Grid.ofRows
private theorem box13231_13_gram30_right_eq : splitChild? row13231Orientation.signs box13231_13_gram30_run0 0 0 4 7 (-104280172048346) true = box13231_13_gram30_right := by decide +kernel

private def box13231_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram30_left.bind (run row13231Orientation.signs 30 0x605265a4a974a9b7a5b7b9a4a5b375435043a9b7a3b4b9a4b6a476a46194b17454b39071b140a9b7a5b7b3a76497ba74a974a3749174b07484737043))).map Grid.toRows)
private def box13231_13_gram31_run0 : Option (Grid 12) := box13231_13_gram31_run0Rows.map Grid.ofRows
private theorem box13231_13_gram31_run0_eq : (box13231_13_gram30_left.bind (run row13231Orientation.signs 30 0x605265a4a974a9b7a5b7b9a4a5b375435043a9b7a3b4b9a4b6a476a46194b17454b39071b140a9b7a5b7b3a76497ba74a974a3749174b07484737043)) = box13231_13_gram31_run0 := by decide +kernel

private theorem box13231_13_gram31_run : box13231_13_gram30_left.bind (run row13231Orientation.signs 30 0x605265a4a974a9b7a5b7b9a4a5b375435043a9b7a3b4b9a4b6a476a46194b17454b39071b140a9b7a5b7b3a76497ba74a974a3749174b07484737043) = box13231_13_gram31_run0 :=
  box13231_13_gram31_run0_eq

private def box13231_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram31_run0 0 0 3 4 (59979412879848) false).map Grid.toRows)
private def box13231_13_gram31_left : Option (Grid 12) := box13231_13_gram31_leftRows.map Grid.ofRows
private theorem box13231_13_gram31_left_eq : splitChild? row13231Orientation.signs box13231_13_gram31_run0 0 0 3 4 (59979412879848) false = box13231_13_gram31_left := by decide +kernel

private def box13231_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram31_run0 0 0 3 4 (59979412879848) true).map Grid.toRows)
private def box13231_13_gram31_right : Option (Grid 12) := box13231_13_gram31_rightRows.map Grid.ofRows
private theorem box13231_13_gram31_right_eq : splitChild? row13231Orientation.signs box13231_13_gram31_run0 0 0 3 4 (59979412879848) true = box13231_13_gram31_right := by decide +kernel

private def box13231_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram31_left.bind (run row13231Orientation.signs 28 0x9076609490848043605276a184909780617090a6a1b4a0b465a46094a58490849074607454b371838473b1438143b0438043704350434031))).map Grid.toRows)
private def box13231_13_gram32_run0 : Option (Grid 12) := box13231_13_gram32_run0Rows.map Grid.ofRows
private theorem box13231_13_gram32_run0_eq : (box13231_13_gram31_left.bind (run row13231Orientation.signs 28 0x9076609490848043605276a184909780617090a6a1b4a0b465a46094a58490849074607454b371838473b1438143b0438043704350434031)) = box13231_13_gram32_run0 := by decide +kernel

private theorem box13231_13_gram32_run : box13231_13_gram31_left.bind (run row13231Orientation.signs 28 0x9076609490848043605276a184909780617090a6a1b4a0b465a46094a58490849074607454b371838473b1438143b0438043704350434031) = box13231_13_gram32_run0 :=
  box13231_13_gram32_run0_eq

def box13231_13_gram32 : Tree 12 := .close 28 0x9076609490848043605276a184909780617090a6a1b4a0b465a46094a58490849074607454b371838473b1438143b0438043704350434031
private theorem box13231_13_gram32_checked : box13231_13_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram32_run (by decide +kernel)

private def box13231_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram31_right.bind (run row13231Orientation.signs 27 0x409890768043605276a184906170607465b371438043504376a163a063a790a6a3b4a1b4a0b4a374907471838473b1438143b0434031))).map Grid.toRows)
private def box13231_13_gram33_run0 : Option (Grid 12) := box13231_13_gram33_run0Rows.map Grid.ofRows
private theorem box13231_13_gram33_run0_eq : (box13231_13_gram31_right.bind (run row13231Orientation.signs 27 0x409890768043605276a184906170607465b371438043504376a163a063a790a6a3b4a1b4a0b4a374907471838473b1438143b0434031)) = box13231_13_gram33_run0 := by decide +kernel

private theorem box13231_13_gram33_run : box13231_13_gram31_right.bind (run row13231Orientation.signs 27 0x409890768043605276a184906170607465b371438043504376a163a063a790a6a3b4a1b4a0b4a374907471838473b1438143b0434031) = box13231_13_gram33_run0 :=
  box13231_13_gram33_run0_eq

def box13231_13_gram33 : Tree 12 := .close 27 0x409890768043605276a184906170607465b371438043504376a163a063a790a6a3b4a1b4a0b4a374907471838473b1438143b0434031
private theorem box13231_13_gram33_checked : box13231_13_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram33_run (by decide +kernel)

def box13231_13_gram31 : Tree 12 := .split 30 0x605265a4a974a9b7a5b7b9a4a5b375435043a9b7a3b4b9a4b6a476a46194b17454b39071b140a9b7a5b7b3a76497ba74a974a3749174b07484737043 3 4 (59979412879848) box13231_13_gram32 box13231_13_gram33
private theorem box13231_13_gram31_checked : box13231_13_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram31_run box13231_13_gram31_left_eq box13231_13_gram31_right_eq box13231_13_gram32_checked box13231_13_gram33_checked

private def box13231_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram30_right.bind (run row13231Orientation.signs 11 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374))).map Grid.toRows)
private def box13231_13_gram34_run0 : Option (Grid 12) := box13231_13_gram34_run0Rows.map Grid.ofRows
private theorem box13231_13_gram34_run0_eq : (box13231_13_gram30_right.bind (run row13231Orientation.signs 11 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374)) = box13231_13_gram34_run0 := by decide +kernel

private theorem box13231_13_gram34_run : box13231_13_gram30_right.bind (run row13231Orientation.signs 11 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374) = box13231_13_gram34_run0 :=
  box13231_13_gram34_run0_eq

private def box13231_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram34_run0 0 0 3 4 (59979412879848) false).map Grid.toRows)
private def box13231_13_gram34_left : Option (Grid 12) := box13231_13_gram34_leftRows.map Grid.ofRows
private theorem box13231_13_gram34_left_eq : splitChild? row13231Orientation.signs box13231_13_gram34_run0 0 0 3 4 (59979412879848) false = box13231_13_gram34_left := by decide +kernel

private def box13231_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram34_run0 0 0 3 4 (59979412879848) true).map Grid.toRows)
private def box13231_13_gram34_right : Option (Grid 12) := box13231_13_gram34_rightRows.map Grid.ofRows
private theorem box13231_13_gram34_right_eq : splitChild? row13231Orientation.signs box13231_13_gram34_run0 0 0 3 4 (59979412879848) true = box13231_13_gram34_right := by decide +kernel

private def box13231_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram34_left.bind (run row13231Orientation.signs 32 0xa096605265a1617060b961a851a8a5b790a6a0b461949084a8737543914381435143b0438043605276a160b9b3a7a1b4619493849084a374b17491749074847371438043704350434031))).map Grid.toRows)
private def box13231_13_gram35_run0 : Option (Grid 12) := box13231_13_gram35_run0Rows.map Grid.ofRows
private theorem box13231_13_gram35_run0_eq : (box13231_13_gram34_left.bind (run row13231Orientation.signs 32 0xa096605265a1617060b961a851a8a5b790a6a0b461949084a8737543914381435143b0438043605276a160b9b3a7a1b4619493849084a374b17491749074847371438043704350434031)) = box13231_13_gram35_run0 := by decide +kernel

private def box13231_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram35_run0.bind (run row13231Orientation.signs 5 0xa096605265a1617060b9))).map Grid.toRows)
private def box13231_13_gram35_run32 : Option (Grid 12) := box13231_13_gram35_run32Rows.map Grid.ofRows
private theorem box13231_13_gram35_run32_eq : (box13231_13_gram35_run0.bind (run row13231Orientation.signs 5 0xa096605265a1617060b9)) = box13231_13_gram35_run32 := by decide +kernel

private theorem box13231_13_gram35_run : box13231_13_gram34_left.bind (run row13231Orientation.signs 37 0xa096605265a1617060b961a851a8a5b790a6a0b461949084a8737543914381435143b0438043605276a160b9b3a7a1b4619493849084a374b17491749074847371438043704350434031) = box13231_13_gram35_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0xa096605265a1617060b961a851a8a5b790a6a0b461949084a8737543914381435143b0438043605276a160b9b3a7a1b4619493849084a374b17491749074847371438043704350434031 box13231_13_gram35_run0_eq (box13231_13_gram35_run32_eq)

def box13231_13_gram35 : Tree 12 := .close 37 0xa096605265a1617060b961a851a8a5b790a6a0b461949084a8737543914381435143b0438043605276a160b9b3a7a1b4619493849084a374b17491749074847371438043704350434031
private theorem box13231_13_gram35_checked : box13231_13_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram35_run (by decide +kernel)

private def box13231_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram34_right.bind (run row13231Orientation.signs 32 0x21bab2a7219792a6a29672b5a2b392b3b2a3b253754372a1a25172a032a02130a296a0b4a5b3b14391435143b04392b032b0b250b3a790a6a1b4a0b493849084a374b1749074607484737143b0438043704350434031))).map Grid.toRows)
private def box13231_13_gram36_run0 : Option (Grid 12) := box13231_13_gram36_run0Rows.map Grid.ofRows
private theorem box13231_13_gram36_run0_eq : (box13231_13_gram34_right.bind (run row13231Orientation.signs 32 0x21bab2a7219792a6a29672b5a2b392b3b2a3b253754372a1a25172a032a02130a296a0b4a5b3b14391435143b04392b032b0b250b3a790a6a1b4a0b493849084a374b1749074607484737143b0438043704350434031)) = box13231_13_gram36_run0 := by decide +kernel

private def box13231_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram36_run0.bind (run row13231Orientation.signs 11 0x21bab2a7219792a6a29672b5a2b392b3b2a3b2537543))).map Grid.toRows)
private def box13231_13_gram36_run32 : Option (Grid 12) := box13231_13_gram36_run32Rows.map Grid.ofRows
private theorem box13231_13_gram36_run32_eq : (box13231_13_gram36_run0.bind (run row13231Orientation.signs 11 0x21bab2a7219792a6a29672b5a2b392b3b2a3b2537543)) = box13231_13_gram36_run32 := by decide +kernel

private theorem box13231_13_gram36_run : box13231_13_gram34_right.bind (run row13231Orientation.signs 43 0x21bab2a7219792a6a29672b5a2b392b3b2a3b253754372a1a25172a032a02130a296a0b4a5b3b14391435143b04392b032b0b250b3a790a6a1b4a0b493849084a374b1749074607484737143b0438043704350434031) = box13231_13_gram36_run32 :=
  run_from_eq row13231Orientation.signs 32 11 0x21bab2a7219792a6a29672b5a2b392b3b2a3b253754372a1a25172a032a02130a296a0b4a5b3b14391435143b04392b032b0b250b3a790a6a1b4a0b493849084a374b1749074607484737143b0438043704350434031 box13231_13_gram36_run0_eq (box13231_13_gram36_run32_eq)

def box13231_13_gram36 : Tree 12 := .close 43 0x21bab2a7219792a6a29672b5a2b392b3b2a3b253754372a1a25172a032a02130a296a0b4a5b3b14391435143b04392b032b0b250b3a790a6a1b4a0b493849084a374b1749074607484737143b0438043704350434031
private theorem box13231_13_gram36_checked : box13231_13_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram36_run (by decide +kernel)

def box13231_13_gram34 : Tree 12 := .split 11 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374 3 4 (59979412879848) box13231_13_gram35 box13231_13_gram36
private theorem box13231_13_gram34_checked : box13231_13_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram34_run box13231_13_gram34_left_eq box13231_13_gram34_right_eq box13231_13_gram35_checked box13231_13_gram36_checked

def box13231_13_gram30 : Tree 12 := .split 8 0x7083b04380438473b053504390414031 4 7 (-104280172048346) box13231_13_gram31 box13231_13_gram34
private theorem box13231_13_gram30_checked : box13231_13_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram30_run box13231_13_gram30_left_eq box13231_13_gram30_right_eq box13231_13_gram31_checked box13231_13_gram34_checked

def box13231_13_gram24 : Tree 12 := .split 3 0x6497a3b4ba74 3 4 (49213705954008) box13231_13_gram25 box13231_13_gram30
theorem box13231_13_gram24_checked : box13231_13_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram24_run box13231_13_gram24_left_eq box13231_13_gram24_right_eq box13231_13_gram25_checked box13231_13_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
