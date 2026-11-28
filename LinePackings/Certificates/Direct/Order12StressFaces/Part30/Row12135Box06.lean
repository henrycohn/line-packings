module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12135_6_start : Option (Grid 12) := box12135_6_startRows.map Grid.ofRows
private theorem box12135_6_start_eq : (some (angleStart row12135Pattern row12135Cuts (206004498580110, 206373934487043))) = box12135_6_start := by decide +kernel

private def box12135_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_start.bind (run row12135Orientation.signs 23 0x65b8649796b5b865b7652130321065b87598958696b5b86521303210a6b895b865b8b3859285b8659174a8536582))).map Grid.toRows)
private def box12135_6_gram0_run0 : Option (Grid 12) := box12135_6_gram0_run0Rows.map Grid.ofRows
private theorem box12135_6_gram0_run0_eq : (box12135_6_start.bind (run row12135Orientation.signs 23 0x65b8649796b5b865b7652130321065b87598958696b5b86521303210a6b895b865b8b3859285b8659174a8536582)) = box12135_6_gram0_run0 := by decide +kernel

private theorem box12135_6_gram0_run : box12135_6_start.bind (run row12135Orientation.signs 23 0x65b8649796b5b865b7652130321065b87598958696b5b86521303210a6b895b865b8b3859285b8659174a8536582) = box12135_6_gram0_run0 :=
  box12135_6_gram0_run0_eq

private def box12135_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram0_run0 0 0 7 11 (124105862651774) false).map Grid.toRows)
private def box12135_6_gram0_left : Option (Grid 12) := box12135_6_gram0_leftRows.map Grid.ofRows
private theorem box12135_6_gram0_left_eq : splitChild? row12135Orientation.signs box12135_6_gram0_run0 0 0 7 11 (124105862651774) false = box12135_6_gram0_left := by decide +kernel

private def box12135_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram0_run0 0 0 7 11 (124105862651774) true).map Grid.toRows)
private def box12135_6_gram0_right : Option (Grid 12) := box12135_6_gram0_rightRows.map Grid.ofRows
private theorem box12135_6_gram0_right_eq : splitChild? row12135Orientation.signs box12135_6_gram0_run0 0 0 7 11 (124105862651774) true = box12135_6_gram0_right := by decide +kernel

private def box12135_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram0_left.bind (run row12135Orientation.signs 32 0x43b5b475b375b3947584b574b75454a3847393414310b4864086b47643a58465608440316480431064ba548643a5b47584656084403164804310548643a5846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6))).map Grid.toRows)
private def box12135_6_gram1_run0 : Option (Grid 12) := box12135_6_gram1_run0Rows.map Grid.ofRows
private theorem box12135_6_gram1_run0_eq : (box12135_6_gram0_left.bind (run row12135Orientation.signs 32 0x43b5b475b375b3947584b574b75454a3847393414310b4864086b47643a58465608440316480431064ba548643a5b47584656084403164804310548643a5846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6)) = box12135_6_gram1_run0 := by decide +kernel

private def box12135_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram1_run0.bind (run row12135Orientation.signs 23 0x43b5b475b375b3947584b574b75454a3847393414310b4864086b47643a58465608440316480431064ba548643a5))).map Grid.toRows)
private def box12135_6_gram1_run32 : Option (Grid 12) := box12135_6_gram1_run32Rows.map Grid.ofRows
private theorem box12135_6_gram1_run32_eq : (box12135_6_gram1_run0.bind (run row12135Orientation.signs 23 0x43b5b475b375b3947584b574b75454a3847393414310b4864086b47643a58465608440316480431064ba548643a5)) = box12135_6_gram1_run32 := by decide +kernel

private theorem box12135_6_gram1_run : box12135_6_gram0_left.bind (run row12135Orientation.signs 55 0x43b5b475b375b3947584b574b75454a3847393414310b4864086b47643a58465608440316480431064ba548643a5b47584656084403164804310548643a5846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6) = box12135_6_gram1_run32 :=
  run_from_eq row12135Orientation.signs 32 23 0x43b5b475b375b3947584b574b75454a3847393414310b4864086b47643a58465608440316480431064ba548643a5b47584656084403164804310548643a5846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6 box12135_6_gram1_run0_eq (box12135_6_gram1_run32_eq)

def box12135_6_gram1 : Tree 12 := .close 55 0x43b5b475b375b3947584b574b75454a3847393414310b4864086b47643a58465608440316480431064ba548643a5b47584656084403164804310548643a5846560844031648043105486846540316480431064ba84a543a5b495a8654031a6b754b743a5b76575ba54b7548775b6
private theorem box12135_6_gram1_checked : box12135_6_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_6_gram1_run (by decide +kernel)

private def box12135_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_6_gram2_run0 : Option (Grid 12) := box12135_6_gram2_run0Rows.map Grid.ofRows
private theorem box12135_6_gram2_run0_eq : (box12135_6_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_6_gram2_run0 := by decide +kernel

private theorem box12135_6_gram2_run : box12135_6_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_6_gram2_run0 :=
  box12135_6_gram2_run0_eq

private def box12135_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram2_run0 0 0 7 11 (165239898569408) false).map Grid.toRows)
private def box12135_6_gram2_left : Option (Grid 12) := box12135_6_gram2_leftRows.map Grid.ofRows
private theorem box12135_6_gram2_left_eq : splitChild? row12135Orientation.signs box12135_6_gram2_run0 0 0 7 11 (165239898569408) false = box12135_6_gram2_left := by decide +kernel

private def box12135_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram2_run0 0 0 7 11 (165239898569408) true).map Grid.toRows)
private def box12135_6_gram2_right : Option (Grid 12) := box12135_6_gram2_rightRows.map Grid.ofRows
private theorem box12135_6_gram2_right_eq : splitChild? row12135Orientation.signs box12135_6_gram2_run0 0 0 7 11 (165239898569408) true = box12135_6_gram2_right := by decide +kernel

private def box12135_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram2_left.bind (run row12135Orientation.signs 3 0xb194917474ba))).map Grid.toRows)
private def box12135_6_gram3_run0 : Option (Grid 12) := box12135_6_gram3_run0Rows.map Grid.ofRows
private theorem box12135_6_gram3_run0_eq : (box12135_6_gram2_left.bind (run row12135Orientation.signs 3 0xb194917474ba)) = box12135_6_gram3_run0 := by decide +kernel

private theorem box12135_6_gram3_run : box12135_6_gram2_left.bind (run row12135Orientation.signs 3 0xb194917474ba) = box12135_6_gram3_run0 :=
  box12135_6_gram3_run0_eq

private def box12135_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram3_run0 0 0 8 11 (-59975782314162) false).map Grid.toRows)
private def box12135_6_gram3_left : Option (Grid 12) := box12135_6_gram3_leftRows.map Grid.ofRows
private theorem box12135_6_gram3_left_eq : splitChild? row12135Orientation.signs box12135_6_gram3_run0 0 0 8 11 (-59975782314162) false = box12135_6_gram3_left := by decide +kernel

private def box12135_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram3_run0 0 0 8 11 (-59975782314162) true).map Grid.toRows)
private def box12135_6_gram3_right : Option (Grid 12) := box12135_6_gram3_rightRows.map Grid.ofRows
private theorem box12135_6_gram3_right_eq : splitChild? row12135Orientation.signs box12135_6_gram3_run0 0 0 8 11 (-59975782314162) true = box12135_6_gram3_right := by decide +kernel

private def box12135_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram3_left.bind (run row12135Orientation.signs 16 0x82b992b8b29882959285b865b2658265927195b865b872b6b586b28686b582b5))).map Grid.toRows)
private def box12135_6_gram4_run0 : Option (Grid 12) := box12135_6_gram4_run0Rows.map Grid.ofRows
private theorem box12135_6_gram4_run0_eq : (box12135_6_gram3_left.bind (run row12135Orientation.signs 16 0x82b992b8b29882959285b865b2658265927195b865b872b6b586b28686b582b5)) = box12135_6_gram4_run0 := by decide +kernel

private theorem box12135_6_gram4_run : box12135_6_gram3_left.bind (run row12135Orientation.signs 16 0x82b992b8b29882959285b865b2658265927195b865b872b6b586b28686b582b5) = box12135_6_gram4_run0 :=
  box12135_6_gram4_run0_eq

def box12135_6_gram4 : Tree 12 := .close 16 0x82b992b8b29882959285b865b2658265927195b865b872b6b586b28686b582b5
private theorem box12135_6_gram4_checked : box12135_6_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12135_6_gram4_run (by decide +kernel)

private def box12135_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram3_right.bind (run row12135Orientation.signs 3 0x75b6b26565b8))).map Grid.toRows)
private def box12135_6_gram5_run0 : Option (Grid 12) := box12135_6_gram5_run0Rows.map Grid.ofRows
private theorem box12135_6_gram5_run0_eq : (box12135_6_gram3_right.bind (run row12135Orientation.signs 3 0x75b6b26565b8)) = box12135_6_gram5_run0 := by decide +kernel

private theorem box12135_6_gram5_run : box12135_6_gram3_right.bind (run row12135Orientation.signs 3 0x75b6b26565b8) = box12135_6_gram5_run0 :=
  box12135_6_gram5_run0_eq

private def box12135_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram5_run0 0 0 7 11 (144672880610591) false).map Grid.toRows)
private def box12135_6_gram5_left : Option (Grid 12) := box12135_6_gram5_leftRows.map Grid.ofRows
private theorem box12135_6_gram5_left_eq : splitChild? row12135Orientation.signs box12135_6_gram5_run0 0 0 7 11 (144672880610591) false = box12135_6_gram5_left := by decide +kernel

private def box12135_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram5_run0 0 0 7 11 (144672880610591) true).map Grid.toRows)
private def box12135_6_gram5_right : Option (Grid 12) := box12135_6_gram5_rightRows.map Grid.ofRows
private theorem box12135_6_gram5_right_eq : splitChild? row12135Orientation.signs box12135_6_gram5_run0 0 0 7 11 (144672880610591) true = box12135_6_gram5_right := by decide +kernel

private def box12135_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram5_left.bind (run row12135Orientation.signs 5 0xb17342a5b375a6b775b6))).map Grid.toRows)
private def box12135_6_gram6_run0 : Option (Grid 12) := box12135_6_gram6_run0Rows.map Grid.ofRows
private theorem box12135_6_gram6_run0_eq : (box12135_6_gram5_left.bind (run row12135Orientation.signs 5 0xb17342a5b375a6b775b6)) = box12135_6_gram6_run0 := by decide +kernel

private theorem box12135_6_gram6_run : box12135_6_gram5_left.bind (run row12135Orientation.signs 5 0xb17342a5b375a6b775b6) = box12135_6_gram6_run0 :=
  box12135_6_gram6_run0_eq

private def box12135_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram6_run0 0 0 8 11 (-40019945200070) false).map Grid.toRows)
private def box12135_6_gram6_left : Option (Grid 12) := box12135_6_gram6_leftRows.map Grid.ofRows
private theorem box12135_6_gram6_left_eq : splitChild? row12135Orientation.signs box12135_6_gram6_run0 0 0 8 11 (-40019945200070) false = box12135_6_gram6_left := by decide +kernel

private def box12135_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_6_gram6_run0 0 0 8 11 (-40019945200070) true).map Grid.toRows)
private def box12135_6_gram6_right : Option (Grid 12) := box12135_6_gram6_rightRows.map Grid.ofRows
private theorem box12135_6_gram6_right_eq : splitChild? row12135Orientation.signs box12135_6_gram6_run0 0 0 8 11 (-40019945200070) true = box12135_6_gram6_right := by decide +kernel

private def box12135_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram6_left.bind (run row12135Orientation.signs 19 0x74212130321042b74297219772b692858265b27192712130321095b865b821b772b6b28682b5))).map Grid.toRows)
private def box12135_6_gram7_run0 : Option (Grid 12) := box12135_6_gram7_run0Rows.map Grid.ofRows
private theorem box12135_6_gram7_run0_eq : (box12135_6_gram6_left.bind (run row12135Orientation.signs 19 0x74212130321042b74297219772b692858265b27192712130321095b865b821b772b6b28682b5)) = box12135_6_gram7_run0 := by decide +kernel

private theorem box12135_6_gram7_run : box12135_6_gram6_left.bind (run row12135Orientation.signs 19 0x74212130321042b74297219772b692858265b27192712130321095b865b821b772b6b28682b5) = box12135_6_gram7_run0 :=
  box12135_6_gram7_run0_eq

def box12135_6_gram7 : Tree 12 := .close 19 0x74212130321042b74297219772b692858265b27192712130321095b865b821b772b6b28682b5
private theorem box12135_6_gram7_checked : box12135_6_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box12135_6_gram7_run (by decide +kernel)

private def box12135_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram6_right.bind (run row12135Orientation.signs 14 0x431043b884a74387408684ba74ba64ba84b9b4a8a8b7b387a8b64031))).map Grid.toRows)
private def box12135_6_gram8_run0 : Option (Grid 12) := box12135_6_gram8_run0Rows.map Grid.ofRows
private theorem box12135_6_gram8_run0_eq : (box12135_6_gram6_right.bind (run row12135Orientation.signs 14 0x431043b884a74387408684ba74ba64ba84b9b4a8a8b7b387a8b64031)) = box12135_6_gram8_run0 := by decide +kernel

private theorem box12135_6_gram8_run : box12135_6_gram6_right.bind (run row12135Orientation.signs 14 0x431043b884a74387408684ba74ba64ba84b9b4a8a8b7b387a8b64031) = box12135_6_gram8_run0 :=
  box12135_6_gram8_run0_eq

def box12135_6_gram8 : Tree 12 := .close 14 0x431043b884a74387408684ba74ba64ba84b9b4a8a8b7b387a8b64031
private theorem box12135_6_gram8_checked : box12135_6_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box12135_6_gram8_run (by decide +kernel)

def box12135_6_gram6 : Tree 12 := .split 5 0xb17342a5b375a6b775b6 8 11 (-40019945200070) box12135_6_gram7 box12135_6_gram8
private theorem box12135_6_gram6_checked : box12135_6_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box12135_6_gram6_run box12135_6_gram6_left_eq box12135_6_gram6_right_eq box12135_6_gram7_checked box12135_6_gram8_checked

private def box12135_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram5_right.bind (run row12135Orientation.signs 29 0xb35454b354838473431043bab3984086b3766084845393414031431054a763a74086847660849174403174ba64ba43ba84b975b8a6b7b497b387))).map Grid.toRows)
private def box12135_6_gram9_run0 : Option (Grid 12) := box12135_6_gram9_run0Rows.map Grid.ofRows
private theorem box12135_6_gram9_run0_eq : (box12135_6_gram5_right.bind (run row12135Orientation.signs 29 0xb35454b354838473431043bab3984086b3766084845393414031431054a763a74086847660849174403174ba64ba43ba84b975b8a6b7b497b387)) = box12135_6_gram9_run0 := by decide +kernel

private theorem box12135_6_gram9_run : box12135_6_gram5_right.bind (run row12135Orientation.signs 29 0xb35454b354838473431043bab3984086b3766084845393414031431054a763a74086847660849174403174ba64ba43ba84b975b8a6b7b497b387) = box12135_6_gram9_run0 :=
  box12135_6_gram9_run0_eq

def box12135_6_gram9 : Tree 12 := .close 29 0xb35454b354838473431043bab3984086b3766084845393414031431054a763a74086847660849174403174ba64ba43ba84b975b8a6b7b497b387
private theorem box12135_6_gram9_checked : box12135_6_gram9.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12135_6_gram9_run (by decide +kernel)

def box12135_6_gram5 : Tree 12 := .split 3 0x75b6b26565b8 7 11 (144672880610591) box12135_6_gram6 box12135_6_gram9
private theorem box12135_6_gram5_checked : box12135_6_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12135_6_gram5_run box12135_6_gram5_left_eq box12135_6_gram5_right_eq box12135_6_gram6_checked box12135_6_gram9_checked

def box12135_6_gram3 : Tree 12 := .split 3 0xb194917474ba 8 11 (-59975782314162) box12135_6_gram4 box12135_6_gram5
private theorem box12135_6_gram3_checked : box12135_6_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12135_6_gram3_run box12135_6_gram3_left_eq box12135_6_gram3_right_eq box12135_6_gram4_checked box12135_6_gram5_checked

private def box12135_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram2_right.bind (run row12135Orientation.signs 32 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a67440316480431060844031431040314310403164ba43ba84b9a6b7b497b387b876))).map Grid.toRows)
private def box12135_6_gram10_run0 : Option (Grid 12) := box12135_6_gram10_run0Rows.map Grid.ofRows
private theorem box12135_6_gram10_run0_eq : (box12135_6_gram2_right.bind (run row12135Orientation.signs 32 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a67440316480431060844031431040314310403164ba43ba84b9a6b7b497b387b876)) = box12135_6_gram10_run0 := by decide +kernel

private def box12135_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram10_run0.bind (run row12135Orientation.signs 32 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b476))).map Grid.toRows)
private def box12135_6_gram10_run32 : Option (Grid 12) := box12135_6_gram10_run32Rows.map Grid.ofRows
private theorem box12135_6_gram10_run32_eq : (box12135_6_gram10_run0.bind (run row12135Orientation.signs 32 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b476)) = box12135_6_gram10_run32 := by decide +kernel

private def box12135_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_6_gram10_run32.bind (run row12135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12135_6_gram10_run64 : Option (Grid 12) := box12135_6_gram10_run64Rows.map Grid.ofRows
private theorem box12135_6_gram10_run64_eq : (box12135_6_gram10_run32.bind (run row12135Orientation.signs 1 0x3041)) = box12135_6_gram10_run64 := by decide +kernel

private theorem box12135_6_gram10_run : box12135_6_gram2_right.bind (run row12135Orientation.signs 65 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a67440316480431060844031431040314310403164ba43ba84b9a6b7b497b387b876) = box12135_6_gram10_run64 :=
  run_from_eq row12135Orientation.signs 32 33 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a67440316480431060844031431040314310403164ba43ba84b9a6b7b497b387b876 box12135_6_gram10_run0_eq (run_from_eq row12135Orientation.signs 32 1 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b476 box12135_6_gram10_run32_eq (box12135_6_gram10_run64_eq))

def box12135_6_gram10 : Tree 12 := .close 65 0x30414086608480644031431064ba84b94086b4766084a6746480846064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba84b9b4766084a67440316480431064ba6084a67440316480431060844031431040314310403164ba43ba84b9a6b7b497b387b876
private theorem box12135_6_gram10_checked : box12135_6_gram10.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_6_gram10_run (by decide +kernel)

def box12135_6_gram2 : Tree 12 := .split 1 0xb497 7 11 (165239898569408) box12135_6_gram3 box12135_6_gram10
private theorem box12135_6_gram2_checked : box12135_6_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_6_gram2_run box12135_6_gram2_left_eq box12135_6_gram2_right_eq box12135_6_gram3_checked box12135_6_gram10_checked

def box12135_6_gram0 : Tree 12 := .split 23 0x65b8649796b5b865b7652130321065b87598958696b5b86521303210a6b895b865b8b3859285b8659174a8536582 7 11 (124105862651774) box12135_6_gram1 box12135_6_gram2
private theorem box12135_6_gram0_checked : box12135_6_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_6_start = true :=
  Tree.checkToFrom_split_eq box12135_6_gram0_run box12135_6_gram0_left_eq box12135_6_gram0_right_eq box12135_6_gram1_checked box12135_6_gram2_checked

def box12135_6 : CoherenceTree 12 := .box box12135_6_gram0

theorem box12135_6_checked : box12135_6.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12135_6_gram0)
    box12135_6_start_eq box12135_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
