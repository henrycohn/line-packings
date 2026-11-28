module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box9456_12_start : Option (Grid 12) := box9456_12_startRows.map Grid.ofRows
private theorem box9456_12_start_eq : (some (angleStart row9456Pattern row9456Cuts (208590549928640, 208959985835573))) = box9456_12_start := by decide +kernel

private def box9456_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_start.bind (run row9456Orientation.signs 7 0x6574759872949674908390425042))).map Grid.toRows)
private def box9456_12_gram0_run0 : Option (Grid 12) := box9456_12_gram0_run0Rows.map Grid.ofRows
private theorem box9456_12_gram0_run0_eq : (box9456_12_start.bind (run row9456Orientation.signs 7 0x6574759872949674908390425042)) = box9456_12_gram0_run0 := by decide +kernel

private theorem box9456_12_gram0_run : box9456_12_start.bind (run row9456Orientation.signs 7 0x6574759872949674908390425042) = box9456_12_gram0_run0 :=
  box9456_12_gram0_run0_eq

private def box9456_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram0_run0 0 0 5 6 (112334494637703) false).map Grid.toRows)
private def box9456_12_gram0_left : Option (Grid 12) := box9456_12_gram0_leftRows.map Grid.ofRows
private theorem box9456_12_gram0_left_eq : splitChild? row9456Orientation.signs box9456_12_gram0_run0 0 0 5 6 (112334494637703) false = box9456_12_gram0_left := by decide +kernel

private def box9456_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram0_run0 0 0 5 6 (112334494637703) true).map Grid.toRows)
private def box9456_12_gram0_right : Option (Grid 12) := box9456_12_gram0_rightRows.map Grid.ofRows
private theorem box9456_12_gram0_right_eq : splitChild? row9456Orientation.signs box9456_12_gram0_run0 0 0 5 6 (112334494637703) true = box9456_12_gram0_right := by decide +kernel

private def box9456_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram0_left.bind (run row9456Orientation.signs 17 0x76b94031438043104031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box9456_12_gram1_run0 : Option (Grid 12) := box9456_12_gram1_run0Rows.map Grid.ofRows
private theorem box9456_12_gram1_run0_eq : (box9456_12_gram0_left.bind (run row9456Orientation.signs 17 0x76b94031438043104031438043104031438043104031438043104031438040314380)) = box9456_12_gram1_run0 := by decide +kernel

private theorem box9456_12_gram1_run : box9456_12_gram0_left.bind (run row9456Orientation.signs 17 0x76b94031438043104031438043104031438043104031438043104031438040314380) = box9456_12_gram1_run0 :=
  box9456_12_gram1_run0_eq

private def box9456_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram1_run0 0 0 6 9 (-119356729648638) false).map Grid.toRows)
private def box9456_12_gram1_left : Option (Grid 12) := box9456_12_gram1_leftRows.map Grid.ofRows
private theorem box9456_12_gram1_left_eq : splitChild? row9456Orientation.signs box9456_12_gram1_run0 0 0 6 9 (-119356729648638) false = box9456_12_gram1_left := by decide +kernel

private def box9456_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram1_run0 0 0 6 9 (-119356729648638) true).map Grid.toRows)
private def box9456_12_gram1_right : Option (Grid 12) := box9456_12_gram1_rightRows.map Grid.ofRows
private theorem box9456_12_gram1_right_eq : splitChild? row9456Orientation.signs box9456_12_gram1_run0 0 0 6 9 (-119356729648638) true = box9456_12_gram1_right := by decide +kernel

private def box9456_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_12_gram2_run0 : Option (Grid 12) := box9456_12_gram2_run0Rows.map Grid.ofRows
private theorem box9456_12_gram2_run0_eq : (box9456_12_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_12_gram2_run0 := by decide +kernel

private theorem box9456_12_gram2_run : box9456_12_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_12_gram2_run0 :=
  box9456_12_gram2_run0_eq

def box9456_12_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_12_gram2_checked : box9456_12_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_12_gram2_run (by decide +kernel)

private def box9456_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram1_right.bind (run row9456Orientation.signs 6 0x814321404310403143804310))).map Grid.toRows)
private def box9456_12_gram3_run0 : Option (Grid 12) := box9456_12_gram3_run0Rows.map Grid.ofRows
private theorem box9456_12_gram3_run0_eq : (box9456_12_gram1_right.bind (run row9456Orientation.signs 6 0x814321404310403143804310)) = box9456_12_gram3_run0 := by decide +kernel

private theorem box9456_12_gram3_run : box9456_12_gram1_right.bind (run row9456Orientation.signs 6 0x814321404310403143804310) = box9456_12_gram3_run0 :=
  box9456_12_gram3_run0_eq

private def box9456_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram3_run0 0 0 5 6 (70008393370015) false).map Grid.toRows)
private def box9456_12_gram3_left : Option (Grid 12) := box9456_12_gram3_leftRows.map Grid.ofRows
private theorem box9456_12_gram3_left_eq : splitChild? row9456Orientation.signs box9456_12_gram3_run0 0 0 5 6 (70008393370015) false = box9456_12_gram3_left := by decide +kernel

private def box9456_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram3_run0 0 0 5 6 (70008393370015) true).map Grid.toRows)
private def box9456_12_gram3_right : Option (Grid 12) := box9456_12_gram3_rightRows.map Grid.ofRows
private theorem box9456_12_gram3_right_eq : splitChild? row9456Orientation.signs box9456_12_gram3_run0 0 0 5 6 (70008393370015) true = box9456_12_gram3_right := by decide +kernel

private def box9456_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9456_12_gram4_run0 : Option (Grid 12) := box9456_12_gram4_run0Rows.map Grid.ofRows
private theorem box9456_12_gram4_run0_eq : (box9456_12_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265)) = box9456_12_gram4_run0 := by decide +kernel

private theorem box9456_12_gram4_run : box9456_12_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265) = box9456_12_gram4_run0 :=
  box9456_12_gram4_run0_eq

def box9456_12_gram4 : Tree 12 := .close 2 0xa652a265
private theorem box9456_12_gram4_checked : box9456_12_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_12_gram4_run (by decide +kernel)

private def box9456_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram3_right.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_12_gram5_run0 : Option (Grid 12) := box9456_12_gram5_run0Rows.map Grid.ofRows
private theorem box9456_12_gram5_run0_eq : (box9456_12_gram3_right.bind (run row9456Orientation.signs 1 0xa265)) = box9456_12_gram5_run0 := by decide +kernel

private theorem box9456_12_gram5_run : box9456_12_gram3_right.bind (run row9456Orientation.signs 1 0xa265) = box9456_12_gram5_run0 :=
  box9456_12_gram5_run0_eq

private def box9456_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram5_run0 0 0 6 9 (-87837834180093) false).map Grid.toRows)
private def box9456_12_gram5_left : Option (Grid 12) := box9456_12_gram5_leftRows.map Grid.ofRows
private theorem box9456_12_gram5_left_eq : splitChild? row9456Orientation.signs box9456_12_gram5_run0 0 0 6 9 (-87837834180093) false = box9456_12_gram5_left := by decide +kernel

private def box9456_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram5_run0 0 0 6 9 (-87837834180093) true).map Grid.toRows)
private def box9456_12_gram5_right : Option (Grid 12) := box9456_12_gram5_rightRows.map Grid.ofRows
private theorem box9456_12_gram5_right_eq : splitChild? row9456Orientation.signs box9456_12_gram5_run0 0 0 6 9 (-87837834180093) true = box9456_12_gram5_right := by decide +kernel

private def box9456_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram5_left.bind (run row9456Orientation.signs 23 0x8793938787648793867193878764879386719387876487938671938787648793867193878793b09476b974b9b496))).map Grid.toRows)
private def box9456_12_gram6_run0 : Option (Grid 12) := box9456_12_gram6_run0Rows.map Grid.ofRows
private theorem box9456_12_gram6_run0_eq : (box9456_12_gram5_left.bind (run row9456Orientation.signs 23 0x8793938787648793867193878764879386719387876487938671938787648793867193878793b09476b974b9b496)) = box9456_12_gram6_run0 := by decide +kernel

private theorem box9456_12_gram6_run : box9456_12_gram5_left.bind (run row9456Orientation.signs 23 0x8793938787648793867193878764879386719387876487938671938787648793867193878793b09476b974b9b496) = box9456_12_gram6_run0 :=
  box9456_12_gram6_run0_eq

private def box9456_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram6_run0 0 0 5 6 (91171444003859) false).map Grid.toRows)
private def box9456_12_gram6_left : Option (Grid 12) := box9456_12_gram6_leftRows.map Grid.ofRows
private theorem box9456_12_gram6_left_eq : splitChild? row9456Orientation.signs box9456_12_gram6_run0 0 0 5 6 (91171444003859) false = box9456_12_gram6_left := by decide +kernel

private def box9456_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram6_run0 0 0 5 6 (91171444003859) true).map Grid.toRows)
private def box9456_12_gram6_right : Option (Grid 12) := box9456_12_gram6_rightRows.map Grid.ofRows
private theorem box9456_12_gram6_right_eq : splitChild? row9456Orientation.signs box9456_12_gram6_run0 0 0 5 6 (91171444003859) true = box9456_12_gram6_right := by decide +kernel

private def box9456_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram6_left.bind (run row9456Orientation.signs 2 0xa965a265))).map Grid.toRows)
private def box9456_12_gram7_run0 : Option (Grid 12) := box9456_12_gram7_run0Rows.map Grid.ofRows
private theorem box9456_12_gram7_run0_eq : (box9456_12_gram6_left.bind (run row9456Orientation.signs 2 0xa965a265)) = box9456_12_gram7_run0 := by decide +kernel

private theorem box9456_12_gram7_run : box9456_12_gram6_left.bind (run row9456Orientation.signs 2 0xa965a265) = box9456_12_gram7_run0 :=
  box9456_12_gram7_run0_eq

private def box9456_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram7_run0 0 0 6 9 (-103597281914366) false).map Grid.toRows)
private def box9456_12_gram7_left : Option (Grid 12) := box9456_12_gram7_leftRows.map Grid.ofRows
private theorem box9456_12_gram7_left_eq : splitChild? row9456Orientation.signs box9456_12_gram7_run0 0 0 6 9 (-103597281914366) false = box9456_12_gram7_left := by decide +kernel

private def box9456_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram7_run0 0 0 6 9 (-103597281914366) true).map Grid.toRows)
private def box9456_12_gram7_right : Option (Grid 12) := box9456_12_gram7_rightRows.map Grid.ofRows
private theorem box9456_12_gram7_right_eq : splitChild? row9456Orientation.signs box9456_12_gram7_run0 0 0 6 9 (-103597281914366) true = box9456_12_gram7_right := by decide +kernel

private def box9456_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram7_left.bind (run row9456Orientation.signs 24 0x63b993b8639896b7b3979387b896b8768674876487939873867176b996b7938781748764867176b974b9b49681969176))).map Grid.toRows)
private def box9456_12_gram8_run0 : Option (Grid 12) := box9456_12_gram8_run0Rows.map Grid.ofRows
private theorem box9456_12_gram8_run0_eq : (box9456_12_gram7_left.bind (run row9456Orientation.signs 24 0x63b993b8639896b7b3979387b896b8768674876487939873867176b996b7938781748764867176b974b9b49681969176)) = box9456_12_gram8_run0 := by decide +kernel

private theorem box9456_12_gram8_run : box9456_12_gram7_left.bind (run row9456Orientation.signs 24 0x63b993b8639896b7b3979387b896b8768674876487939873867176b996b7938781748764867176b974b9b49681969176) = box9456_12_gram8_run0 :=
  box9456_12_gram8_run0_eq

def box9456_12_gram8 : Tree 12 := .close 24 0x63b993b8639896b7b3979387b896b8768674876487939873867176b996b7938781748764867176b974b9b49681969176
private theorem box9456_12_gram8_checked : box9456_12_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box9456_12_gram8_run (by decide +kernel)

private def box9456_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram7_right.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a6937692a52184867487938293987386739263a980321063b9b398639893b7b39782a69376218487648673a0626032904160312130321063b9b3986398b897b397938782a6917686942184b864876487937183987386716320938782a68196917660848764867176b974b9b49681969176))).map Grid.toRows)
private def box9456_12_gram9_run0 : Option (Grid 12) := box9456_12_gram9_run0Rows.map Grid.ofRows
private theorem box9456_12_gram9_run0_eq : (box9456_12_gram7_right.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a6937692a52184867487938293987386739263a980321063b9b398639893b7b39782a69376218487648673a0626032904160312130321063b9b3986398b897b397938782a6917686942184b864876487937183987386716320938782a68196917660848764867176b974b9b49681969176)) = box9456_12_gram9_run0 := by decide +kernel

private def box9456_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram9_run0.bind (run row9456Orientation.signs 29 0x3120329893b7b39782a6937692a52184867487938293987386739263a980321063b9b398639893b7b39782a69376218487648673a06260329041))).map Grid.toRows)
private def box9456_12_gram9_run32 : Option (Grid 12) := box9456_12_gram9_run32Rows.map Grid.ofRows
private theorem box9456_12_gram9_run32_eq : (box9456_12_gram9_run0.bind (run row9456Orientation.signs 29 0x3120329893b7b39782a6937692a52184867487938293987386739263a980321063b9b398639893b7b39782a69376218487648673a06260329041)) = box9456_12_gram9_run32 := by decide +kernel

private theorem box9456_12_gram9_run : box9456_12_gram7_right.bind (run row9456Orientation.signs 61 0x3120329893b7b39782a6937692a52184867487938293987386739263a980321063b9b398639893b7b39782a69376218487648673a0626032904160312130321063b9b3986398b897b397938782a6917686942184b864876487937183987386716320938782a68196917660848764867176b974b9b49681969176) = box9456_12_gram9_run32 :=
  run_from_eq row9456Orientation.signs 32 29 0x3120329893b7b39782a6937692a52184867487938293987386739263a980321063b9b398639893b7b39782a69376218487648673a0626032904160312130321063b9b3986398b897b397938782a6917686942184b864876487937183987386716320938782a68196917660848764867176b974b9b49681969176 box9456_12_gram9_run0_eq (box9456_12_gram9_run32_eq)

def box9456_12_gram9 : Tree 12 := .close 61 0x3120329893b7b39782a6937692a52184867487938293987386739263a980321063b9b398639893b7b39782a69376218487648673a0626032904160312130321063b9b3986398b897b397938782a6917686942184b864876487937183987386716320938782a68196917660848764867176b974b9b49681969176
private theorem box9456_12_gram9_checked : box9456_12_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box9456_12_gram9_run (by decide +kernel)

def box9456_12_gram7 : Tree 12 := .split 2 0xa965a265 6 9 (-103597281914366) box9456_12_gram8 box9456_12_gram9
private theorem box9456_12_gram7_checked : box9456_12_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box9456_12_gram7_run box9456_12_gram7_left_eq box9456_12_gram7_right_eq box9456_12_gram8_checked box9456_12_gram9_checked

private def box9456_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram6_right.bind (run row9456Orientation.signs 6 0x723082a6a965a26592657083))).map Grid.toRows)
private def box9456_12_gram10_run0 : Option (Grid 12) := box9456_12_gram10_run0Rows.map Grid.ofRows
private theorem box9456_12_gram10_run0_eq : (box9456_12_gram6_right.bind (run row9456Orientation.signs 6 0x723082a6a965a26592657083)) = box9456_12_gram10_run0 := by decide +kernel

private theorem box9456_12_gram10_run : box9456_12_gram6_right.bind (run row9456Orientation.signs 6 0x723082a6a965a26592657083) = box9456_12_gram10_run0 :=
  box9456_12_gram10_run0_eq

private def box9456_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram10_run0 0 0 6 9 (-103597281914366) false).map Grid.toRows)
private def box9456_12_gram10_left : Option (Grid 12) := box9456_12_gram10_leftRows.map Grid.ofRows
private theorem box9456_12_gram10_left_eq : splitChild? row9456Orientation.signs box9456_12_gram10_run0 0 0 6 9 (-103597281914366) false = box9456_12_gram10_left := by decide +kernel

private def box9456_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram10_run0 0 0 6 9 (-103597281914366) true).map Grid.toRows)
private def box9456_12_gram10_right : Option (Grid 12) := box9456_12_gram10_rightRows.map Grid.ofRows
private theorem box9456_12_gram10_right_eq : splitChild? row9456Orientation.signs box9456_12_gram10_run0 0 0 6 9 (-103597281914366) true = box9456_12_gram10_right := by decide +kernel

private def box9456_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram10_left.bind (run row9456Orientation.signs 26 0xa286827672848674876487937283867182312130321076b996b7938782a62184817487648671829076b974b9b496819691769265))).map Grid.toRows)
private def box9456_12_gram11_run0 : Option (Grid 12) := box9456_12_gram11_run0Rows.map Grid.ofRows
private theorem box9456_12_gram11_run0_eq : (box9456_12_gram10_left.bind (run row9456Orientation.signs 26 0xa286827672848674876487937283867182312130321076b996b7938782a62184817487648671829076b974b9b496819691769265)) = box9456_12_gram11_run0 := by decide +kernel

private theorem box9456_12_gram11_run : box9456_12_gram10_left.bind (run row9456Orientation.signs 26 0xa286827672848674876487937283867182312130321076b996b7938782a62184817487648671829076b974b9b496819691769265) = box9456_12_gram11_run0 :=
  box9456_12_gram11_run0_eq

def box9456_12_gram11 : Tree 12 := .close 26 0xa286827672848674876487937283867182312130321076b996b7938782a62184817487648671829076b974b9b496819691769265
private theorem box9456_12_gram11_checked : box9456_12_gram11.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box9456_12_gram11_run (by decide +kernel)

private def box9456_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram10_right.bind (run row9456Orientation.signs 32 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b3986398b897b397938782a69176817686942184b864876487937183987386716320938782a6729681969176608491748764867176b974b9b4968196917686949164))).map Grid.toRows)
private def box9456_12_gram12_run0 : Option (Grid 12) := box9456_12_gram12_run0Rows.map Grid.ofRows
private theorem box9456_12_gram12_run0_eq : (box9456_12_gram10_right.bind (run row9456Orientation.signs 32 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b3986398b897b397938782a69176817686942184b864876487937183987386716320938782a6729681969176608491748764867176b974b9b4968196917686949164)) = box9456_12_gram12_run0 := by decide +kernel

private def box9456_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram12_run0.bind (run row9456Orientation.signs 32 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b398))).map Grid.toRows)
private def box9456_12_gram12_run32 : Option (Grid 12) := box9456_12_gram12_run32Rows.map Grid.ofRows
private theorem box9456_12_gram12_run32_eq : (box9456_12_gram12_run0.bind (run row9456Orientation.signs 32 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b398)) = box9456_12_gram12_run32 := by decide +kernel

private def box9456_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram12_run32.bind (run row9456Orientation.signs 18 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263))).map Grid.toRows)
private def box9456_12_gram12_run64 : Option (Grid 12) := box9456_12_gram12_run64Rows.map Grid.ofRows
private theorem box9456_12_gram12_run64_eq : (box9456_12_gram12_run32.bind (run row9456Orientation.signs 18 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263)) = box9456_12_gram12_run64 := by decide +kernel

private theorem box9456_12_gram12_run : box9456_12_gram10_right.bind (run row9456Orientation.signs 82 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b3986398b897b397938782a69176817686942184b864876487937183987386716320938782a6729681969176608491748764867176b974b9b4968196917686949164) = box9456_12_gram12_run64 :=
  run_from_eq row9456Orientation.signs 32 50 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b3986398b897b397938782a69176817686942184b864876487937183987386716320938782a6729681969176608491748764867176b974b9b4968196917686949164 box9456_12_gram12_run0_eq (run_from_eq row9456Orientation.signs 32 18 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b398 box9456_12_gram12_run32_eq (box9456_12_gram12_run64_eq))

def box9456_12_gram12 : Tree 12 := .close 82 0x3210329893b7b397218772b682a6937692a5867463748793829372837183987386739263814343828231a980b2302130321063b943b9b0a8b398639893b7b897b39782a693768176218487648793987386739082a0626032827190416031321063b9b3986398b897b397938782a69176817686942184b864876487937183987386716320938782a6729681969176608491748764867176b974b9b4968196917686949164
private theorem box9456_12_gram12_checked : box9456_12_gram12.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box9456_12_gram12_run (by decide +kernel)

def box9456_12_gram10 : Tree 12 := .split 6 0x723082a6a965a26592657083 6 9 (-103597281914366) box9456_12_gram11 box9456_12_gram12
private theorem box9456_12_gram10_checked : box9456_12_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box9456_12_gram10_run box9456_12_gram10_left_eq box9456_12_gram10_right_eq box9456_12_gram11_checked box9456_12_gram12_checked

def box9456_12_gram6 : Tree 12 := .split 23 0x8793938787648793867193878764879386719387876487938671938787648793867193878793b09476b974b9b496 5 6 (91171444003859) box9456_12_gram7 box9456_12_gram10
private theorem box9456_12_gram6_checked : box9456_12_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box9456_12_gram6_run box9456_12_gram6_left_eq box9456_12_gram6_right_eq box9456_12_gram7_checked box9456_12_gram10_checked

private def box9456_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram5_right.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674917487648793987382312130321076b974b9b49621849674876476b974b9938782a6b496819686949674917487939873876474b9a7b685a6b496869476949164))).map Grid.toRows)
private def box9456_12_gram13_run0 : Option (Grid 12) := box9456_12_gram13_run0Rows.map Grid.ofRows
private theorem box9456_12_gram13_run0_eq : (box9456_12_gram5_right.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674917487648793987382312130321076b974b9b49621849674876476b974b9938782a6b496819686949674917487939873876474b9a7b685a6b496869476949164)) = box9456_12_gram13_run0 := by decide +kernel

private def box9456_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram13_run0.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674))).map Grid.toRows)
private def box9456_12_gram13_run32 : Option (Grid 12) := box9456_12_gram13_run32Rows.map Grid.ofRows
private theorem box9456_12_gram13_run32_eq : (box9456_12_gram13_run0.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674)) = box9456_12_gram13_run32 := by decide +kernel

private def box9456_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram13_run32.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694))).map Grid.toRows)
private def box9456_12_gram13_run64 : Option (Grid 12) := box9456_12_gram13_run64Rows.map Grid.ofRows
private theorem box9456_12_gram13_run64_eq : (box9456_12_gram13_run32.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694)) = box9456_12_gram13_run64 := by decide +kernel

private def box9456_12_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram13_run64.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285))).map Grid.toRows)
private def box9456_12_gram13_run96 : Option (Grid 12) := box9456_12_gram13_run96Rows.map Grid.ofRows
private theorem box9456_12_gram13_run96_eq : (box9456_12_gram13_run64.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285)) = box9456_12_gram13_run96 := by decide +kernel

private def box9456_12_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram13_run96.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b243828132))).map Grid.toRows)
private def box9456_12_gram13_run128 : Option (Grid 12) := box9456_12_gram13_run128Rows.map Grid.ofRows
private theorem box9456_12_gram13_run128_eq : (box9456_12_gram13_run96.bind (run row9456Orientation.signs 32 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b243828132)) = box9456_12_gram13_run128 := by decide +kernel

private def box9456_12_gram13_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram13_run128.bind (run row9456Orientation.signs 13 0xa0b8b2a8a08721a6a496b19491746174879371837083b0738073))).map Grid.toRows)
private def box9456_12_gram13_run160 : Option (Grid 12) := box9456_12_gram13_run160Rows.map Grid.ofRows
private theorem box9456_12_gram13_run160_eq : (box9456_12_gram13_run128.bind (run row9456Orientation.signs 13 0xa0b8b2a8a08721a6a496b19491746174879371837083b0738073)) = box9456_12_gram13_run160 := by decide +kernel

private theorem box9456_12_gram13_run : box9456_12_gram5_right.bind (run row9456Orientation.signs 173 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674917487648793987382312130321076b974b9b49621849674876476b974b9938782a6b496819686949674917487939873876474b9a7b685a6b496869476949164) = box9456_12_gram13_run160 :=
  run_from_eq row9456Orientation.signs 32 141 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674917487648793987382312130321076b974b9b49621849674876476b974b9938782a6b496819686949674917487939873876474b9a7b685a6b496869476949164 box9456_12_gram13_run0_eq (run_from_eq row9456Orientation.signs 32 109 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674 box9456_12_gram13_run32_eq (run_from_eq row9456Orientation.signs 32 77 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694 box9456_12_gram13_run64_eq (run_from_eq row9456Orientation.signs 32 45 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285 box9456_12_gram13_run96_eq (run_from_eq row9456Orientation.signs 32 13 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b243828132 box9456_12_gram13_run128_eq (box9456_12_gram13_run160_eq)))))

private def box9456_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram13_run160 0 0 5 6 (91171444003859) false).map Grid.toRows)
private def box9456_12_gram13_left : Option (Grid 12) := box9456_12_gram13_leftRows.map Grid.ofRows
private theorem box9456_12_gram13_left_eq : splitChild? row9456Orientation.signs box9456_12_gram13_run160 0 0 5 6 (91171444003859) false = box9456_12_gram13_left := by decide +kernel

private def box9456_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram13_run160 0 0 5 6 (91171444003859) true).map Grid.toRows)
private def box9456_12_gram13_right : Option (Grid 12) := box9456_12_gram13_rightRows.map Grid.ofRows
private theorem box9456_12_gram13_right_eq : splitChild? row9456Orientation.signs box9456_12_gram13_run160 0 0 5 6 (91171444003859) true = box9456_12_gram13_right := by decide +kernel

private def box9456_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram13_left.bind (run row9456Orientation.signs 14 0x428082a686a480737043a4b243824071b2618231a480438021303210))).map Grid.toRows)
private def box9456_12_gram14_run0 : Option (Grid 12) := box9456_12_gram14_run0Rows.map Grid.ofRows
private theorem box9456_12_gram14_run0_eq : (box9456_12_gram13_left.bind (run row9456Orientation.signs 14 0x428082a686a480737043a4b243824071b2618231a480438021303210)) = box9456_12_gram14_run0 := by decide +kernel

private theorem box9456_12_gram14_run : box9456_12_gram13_left.bind (run row9456Orientation.signs 14 0x428082a686a480737043a4b243824071b2618231a480438021303210) = box9456_12_gram14_run0 :=
  box9456_12_gram14_run0_eq

def box9456_12_gram14 : Tree 12 := .close 14 0x428082a686a480737043a4b243824071b2618231a480438021303210
private theorem box9456_12_gram14_checked : box9456_12_gram14.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box9456_12_gram14_run (by decide +kernel)

private def box9456_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram13_right.bind (run row9456Orientation.signs 8 0xa28686a5a26585628652823121303210))).map Grid.toRows)
private def box9456_12_gram15_run0 : Option (Grid 12) := box9456_12_gram15_run0Rows.map Grid.ofRows
private theorem box9456_12_gram15_run0_eq : (box9456_12_gram13_right.bind (run row9456Orientation.signs 8 0xa28686a5a26585628652823121303210)) = box9456_12_gram15_run0 := by decide +kernel

private theorem box9456_12_gram15_run : box9456_12_gram13_right.bind (run row9456Orientation.signs 8 0xa28686a5a26585628652823121303210) = box9456_12_gram15_run0 :=
  box9456_12_gram15_run0_eq

def box9456_12_gram15 : Tree 12 := .close 8 0xa28686a5a26585628652823121303210
private theorem box9456_12_gram15_checked : box9456_12_gram15.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box9456_12_gram15_run (by decide +kernel)

def box9456_12_gram13 : Tree 12 := .split 173 0xa0b8b2a8a08721a6a496b19491746174879371837083b07380737043a1b2b3824382a062b83281326071a761b26182314031438021303210a1b8b397938721a6b285b19491746174607487937183708380737043a1b2438281327032b2617261403143808240723021303210a1b8938721a6b285b19491746174879371837083a1b2438280428132b26140314380824021303210a1b89387b285b19491746174b8648793a1837183438281324031438082402130321085baa398938786942184b86487939873438240314380824021303210938782a6b2768694218487648793728398734382823140312130321076b9938782a6869421849674876487939873438282312130321076b974b9938782a6b4968196869421849674917487648793987382312130321076b974b9b49621849674876476b974b9938782a6b496819686949674917487939873876474b9a7b685a6b496869476949164 5 6 (91171444003859) box9456_12_gram14 box9456_12_gram15
private theorem box9456_12_gram13_checked : box9456_12_gram13.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box9456_12_gram13_run box9456_12_gram13_left_eq box9456_12_gram13_right_eq box9456_12_gram14_checked box9456_12_gram15_checked

def box9456_12_gram5 : Tree 12 := .split 1 0xa265 6 9 (-87837834180093) box9456_12_gram6 box9456_12_gram13
private theorem box9456_12_gram5_checked : box9456_12_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_12_gram5_run box9456_12_gram5_left_eq box9456_12_gram5_right_eq box9456_12_gram6_checked box9456_12_gram13_checked

def box9456_12_gram3 : Tree 12 := .split 6 0x814321404310403143804310 5 6 (70008393370015) box9456_12_gram4 box9456_12_gram5
private theorem box9456_12_gram3_checked : box9456_12_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_12_gram3_run box9456_12_gram3_left_eq box9456_12_gram3_right_eq box9456_12_gram4_checked box9456_12_gram5_checked

def box9456_12_gram1 : Tree 12 := .split 17 0x76b94031438043104031438043104031438043104031438043104031438040314380 6 9 (-119356729648638) box9456_12_gram2 box9456_12_gram3
private theorem box9456_12_gram1_checked : box9456_12_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_12_gram1_run box9456_12_gram1_left_eq box9456_12_gram1_right_eq box9456_12_gram2_checked box9456_12_gram3_checked

private def box9456_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram0_right.bind (run row9456Orientation.signs 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380))).map Grid.toRows)
private def box9456_12_gram16_run0 : Option (Grid 12) := box9456_12_gram16_run0Rows.map Grid.ofRows
private theorem box9456_12_gram16_run0_eq : (box9456_12_gram0_right.bind (run row9456Orientation.signs 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380)) = box9456_12_gram16_run0 := by decide +kernel

private theorem box9456_12_gram16_run : box9456_12_gram0_right.bind (run row9456Orientation.signs 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380) = box9456_12_gram16_run0 :=
  box9456_12_gram16_run0_eq

private def box9456_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram16_run0 0 0 6 9 (-108507354119235) false).map Grid.toRows)
private def box9456_12_gram16_left : Option (Grid 12) := box9456_12_gram16_leftRows.map Grid.ofRows
private theorem box9456_12_gram16_left_eq : splitChild? row9456Orientation.signs box9456_12_gram16_run0 0 0 6 9 (-108507354119235) false = box9456_12_gram16_left := by decide +kernel

private def box9456_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram16_run0 0 0 6 9 (-108507354119235) true).map Grid.toRows)
private def box9456_12_gram16_right : Option (Grid 12) := box9456_12_gram16_rightRows.map Grid.ofRows
private theorem box9456_12_gram16_right_eq : splitChild? row9456Orientation.signs box9456_12_gram16_run0 0 0 6 9 (-108507354119235) true = box9456_12_gram16_right := by decide +kernel

private def box9456_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram16_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_12_gram17_run0 : Option (Grid 12) := box9456_12_gram17_run0Rows.map Grid.ofRows
private theorem box9456_12_gram17_run0_eq : (box9456_12_gram16_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_12_gram17_run0 := by decide +kernel

private theorem box9456_12_gram17_run : box9456_12_gram16_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_12_gram17_run0 :=
  box9456_12_gram17_run0_eq

def box9456_12_gram17 : Tree 12 := .close 1 0x9065
private theorem box9456_12_gram17_checked : box9456_12_gram17.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box9456_12_gram17_run (by decide +kernel)

private def box9456_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram16_right.bind (run row9456Orientation.signs 7 0x8241403121404310403143804310))).map Grid.toRows)
private def box9456_12_gram18_run0 : Option (Grid 12) := box9456_12_gram18_run0Rows.map Grid.ofRows
private theorem box9456_12_gram18_run0_eq : (box9456_12_gram16_right.bind (run row9456Orientation.signs 7 0x8241403121404310403143804310)) = box9456_12_gram18_run0 := by decide +kernel

private theorem box9456_12_gram18_run : box9456_12_gram16_right.bind (run row9456Orientation.signs 7 0x8241403121404310403143804310) = box9456_12_gram18_run0 :=
  box9456_12_gram18_run0_eq

private def box9456_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram18_run0 0 0 5 6 (146277629225033) false).map Grid.toRows)
private def box9456_12_gram18_left : Option (Grid 12) := box9456_12_gram18_leftRows.map Grid.ofRows
private theorem box9456_12_gram18_left_eq : splitChild? row9456Orientation.signs box9456_12_gram18_run0 0 0 5 6 (146277629225033) false = box9456_12_gram18_left := by decide +kernel

private def box9456_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram18_run0 0 0 5 6 (146277629225033) true).map Grid.toRows)
private def box9456_12_gram18_right : Option (Grid 12) := box9456_12_gram18_rightRows.map Grid.ofRows
private theorem box9456_12_gram18_right_eq : splitChild? row9456Orientation.signs box9456_12_gram18_run0 0 0 5 6 (146277629225033) true = box9456_12_gram18_right := by decide +kernel

private def box9456_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram18_left.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_12_gram19_run0 : Option (Grid 12) := box9456_12_gram19_run0Rows.map Grid.ofRows
private theorem box9456_12_gram19_run0_eq : (box9456_12_gram18_left.bind (run row9456Orientation.signs 1 0xa265)) = box9456_12_gram19_run0 := by decide +kernel

private theorem box9456_12_gram19_run : box9456_12_gram18_left.bind (run row9456Orientation.signs 1 0xa265) = box9456_12_gram19_run0 :=
  box9456_12_gram19_run0_eq

private def box9456_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram19_run0 0 0 6 9 (-83210831142100) false).map Grid.toRows)
private def box9456_12_gram19_left : Option (Grid 12) := box9456_12_gram19_leftRows.map Grid.ofRows
private theorem box9456_12_gram19_left_eq : splitChild? row9456Orientation.signs box9456_12_gram19_run0 0 0 6 9 (-83210831142100) false = box9456_12_gram19_left := by decide +kernel

private def box9456_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_12_gram19_run0 0 0 6 9 (-83210831142100) true).map Grid.toRows)
private def box9456_12_gram19_right : Option (Grid 12) := box9456_12_gram19_rightRows.map Grid.ofRows
private theorem box9456_12_gram19_right_eq : splitChild? row9456Orientation.signs box9456_12_gram19_run0 0 0 6 9 (-83210831142100) true = box9456_12_gram19_right := by decide +kernel

private def box9456_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram19_left.bind (run row9456Orientation.signs 32 0x824040a8a09882a6a496a0968096a486908686a59082a06260529042504286908290a980548092808540609885a682a686a5a06598739082a062506286908540609885a682a6876498735062869060988764908276b974b982a6b4965496a96592658690))).map Grid.toRows)
private def box9456_12_gram20_run0 : Option (Grid 12) := box9456_12_gram20_run0Rows.map Grid.ofRows
private theorem box9456_12_gram20_run0_eq : (box9456_12_gram19_left.bind (run row9456Orientation.signs 32 0x824040a8a09882a6a496a0968096a486908686a59082a06260529042504286908290a980548092808540609885a682a686a5a06598739082a062506286908540609885a682a6876498735062869060988764908276b974b982a6b4965496a96592658690)) = box9456_12_gram20_run0 := by decide +kernel

private def box9456_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram20_run0.bind (run row9456Orientation.signs 18 0x824040a8a09882a6a496a0968096a486908686a59082a06260529042504286908290a980))).map Grid.toRows)
private def box9456_12_gram20_run32 : Option (Grid 12) := box9456_12_gram20_run32Rows.map Grid.ofRows
private theorem box9456_12_gram20_run32_eq : (box9456_12_gram20_run0.bind (run row9456Orientation.signs 18 0x824040a8a09882a6a496a0968096a486908686a59082a06260529042504286908290a980)) = box9456_12_gram20_run32 := by decide +kernel

private theorem box9456_12_gram20_run : box9456_12_gram19_left.bind (run row9456Orientation.signs 50 0x824040a8a09882a6a496a0968096a486908686a59082a06260529042504286908290a980548092808540609885a682a686a5a06598739082a062506286908540609885a682a6876498735062869060988764908276b974b982a6b4965496a96592658690) = box9456_12_gram20_run32 :=
  run_from_eq row9456Orientation.signs 32 18 0x824040a8a09882a6a496a0968096a486908686a59082a06260529042504286908290a980548092808540609885a682a686a5a06598739082a062506286908540609885a682a6876498735062869060988764908276b974b982a6b4965496a96592658690 box9456_12_gram20_run0_eq (box9456_12_gram20_run32_eq)

def box9456_12_gram20 : Tree 12 := .close 50 0x824040a8a09882a6a496a0968096a486908686a59082a06260529042504286908290a980548092808540609885a682a686a5a06598739082a062506286908540609885a682a6876498735062869060988764908276b974b982a6b4965496a96592658690
private theorem box9456_12_gram20_checked : box9456_12_gram20.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box9456_12_gram20_run (by decide +kernel)

private def box9456_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram19_right.bind (run row9456Orientation.signs 23 0x508686a5506260525042869085905480609890859873506285ba6098b8648764904185a6b4967496769491648690))).map Grid.toRows)
private def box9456_12_gram21_run0 : Option (Grid 12) := box9456_12_gram21_run0Rows.map Grid.ofRows
private theorem box9456_12_gram21_run0_eq : (box9456_12_gram19_right.bind (run row9456Orientation.signs 23 0x508686a5506260525042869085905480609890859873506285ba6098b8648764904185a6b4967496769491648690)) = box9456_12_gram21_run0 := by decide +kernel

private theorem box9456_12_gram21_run : box9456_12_gram19_right.bind (run row9456Orientation.signs 23 0x508686a5506260525042869085905480609890859873506285ba6098b8648764904185a6b4967496769491648690) = box9456_12_gram21_run0 :=
  box9456_12_gram21_run0_eq

def box9456_12_gram21 : Tree 12 := .close 23 0x508686a5506260525042869085905480609890859873506285ba6098b8648764904185a6b4967496769491648690
private theorem box9456_12_gram21_checked : box9456_12_gram21.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box9456_12_gram21_run (by decide +kernel)

def box9456_12_gram19 : Tree 12 := .split 1 0xa265 6 9 (-83210831142100) box9456_12_gram20 box9456_12_gram21
private theorem box9456_12_gram19_checked : box9456_12_gram19.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box9456_12_gram19_run box9456_12_gram19_left_eq box9456_12_gram19_right_eq box9456_12_gram20_checked box9456_12_gram21_checked

private def box9456_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_12_gram18_right.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_12_gram22_run0 : Option (Grid 12) := box9456_12_gram22_run0Rows.map Grid.ofRows
private theorem box9456_12_gram22_run0_eq : (box9456_12_gram18_right.bind (run row9456Orientation.signs 1 0x9065)) = box9456_12_gram22_run0 := by decide +kernel

private theorem box9456_12_gram22_run : box9456_12_gram18_right.bind (run row9456Orientation.signs 1 0x9065) = box9456_12_gram22_run0 :=
  box9456_12_gram22_run0_eq

def box9456_12_gram22 : Tree 12 := .close 1 0x9065
private theorem box9456_12_gram22_checked : box9456_12_gram22.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box9456_12_gram22_run (by decide +kernel)

def box9456_12_gram18 : Tree 12 := .split 7 0x8241403121404310403143804310 5 6 (146277629225033) box9456_12_gram19 box9456_12_gram22
private theorem box9456_12_gram18_checked : box9456_12_gram18.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box9456_12_gram18_run box9456_12_gram18_left_eq box9456_12_gram18_right_eq box9456_12_gram19_checked box9456_12_gram22_checked

def box9456_12_gram16 : Tree 12 := .split 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380 6 9 (-108507354119235) box9456_12_gram17 box9456_12_gram18
private theorem box9456_12_gram16_checked : box9456_12_gram16.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_12_gram16_run box9456_12_gram16_left_eq box9456_12_gram16_right_eq box9456_12_gram17_checked box9456_12_gram18_checked

def box9456_12_gram0 : Tree 12 := .split 7 0x6574759872949674908390425042 5 6 (112334494637703) box9456_12_gram1 box9456_12_gram16
private theorem box9456_12_gram0_checked : box9456_12_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_12_start = true :=
  Tree.checkToFrom_split_eq box9456_12_gram0_run box9456_12_gram0_left_eq box9456_12_gram0_right_eq box9456_12_gram1_checked box9456_12_gram16_checked

def box9456_12 : CoherenceTree 12 := .box box9456_12_gram0

theorem box9456_12_checked : box9456_12.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box9456_12_gram0)
    box9456_12_start_eq box9456_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
