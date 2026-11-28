module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box9456_13_start : Option (Grid 12) := box9456_13_startRows.map Grid.ofRows
private theorem box9456_13_start_eq : (some (angleStart row9456Pattern row9456Cuts (208959985835573, 209329421742506))) = box9456_13_start := by decide +kernel

private def box9456_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_start.bind (run row9456Orientation.signs 6 0x729496746574908390425042))).map Grid.toRows)
private def box9456_13_gram0_run0 : Option (Grid 12) := box9456_13_gram0_run0Rows.map Grid.ofRows
private theorem box9456_13_gram0_run0_eq : (box9456_13_start.bind (run row9456Orientation.signs 6 0x729496746574908390425042)) = box9456_13_gram0_run0 := by decide +kernel

private theorem box9456_13_gram0_run : box9456_13_start.bind (run row9456Orientation.signs 6 0x729496746574908390425042) = box9456_13_gram0_run0 :=
  box9456_13_gram0_run0_eq

private def box9456_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram0_run0 0 0 5 6 (112160178575037) false).map Grid.toRows)
private def box9456_13_gram0_left : Option (Grid 12) := box9456_13_gram0_leftRows.map Grid.ofRows
private theorem box9456_13_gram0_left_eq : splitChild? row9456Orientation.signs box9456_13_gram0_run0 0 0 5 6 (112160178575037) false = box9456_13_gram0_left := by decide +kernel

private def box9456_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram0_run0 0 0 5 6 (112160178575037) true).map Grid.toRows)
private def box9456_13_gram0_right : Option (Grid 12) := box9456_13_gram0_rightRows.map Grid.ofRows
private theorem box9456_13_gram0_right_eq : splitChild? row9456Orientation.signs box9456_13_gram0_run0 0 0 5 6 (112160178575037) true = box9456_13_gram0_right := by decide +kernel

private def box9456_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram0_left.bind (run row9456Orientation.signs 14 0x76b94031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box9456_13_gram1_run0 : Option (Grid 12) := box9456_13_gram1_run0Rows.map Grid.ofRows
private theorem box9456_13_gram1_run0_eq : (box9456_13_gram0_left.bind (run row9456Orientation.signs 14 0x76b94031438043104031438043104031438043104031438040314380)) = box9456_13_gram1_run0 := by decide +kernel

private theorem box9456_13_gram1_run : box9456_13_gram0_left.bind (run row9456Orientation.signs 14 0x76b94031438043104031438043104031438043104031438040314380) = box9456_13_gram1_run0 :=
  box9456_13_gram1_run0_eq

private def box9456_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram1_run0 0 0 6 9 (-120337813672801) false).map Grid.toRows)
private def box9456_13_gram1_left : Option (Grid 12) := box9456_13_gram1_leftRows.map Grid.ofRows
private theorem box9456_13_gram1_left_eq : splitChild? row9456Orientation.signs box9456_13_gram1_run0 0 0 6 9 (-120337813672801) false = box9456_13_gram1_left := by decide +kernel

private def box9456_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram1_run0 0 0 6 9 (-120337813672801) true).map Grid.toRows)
private def box9456_13_gram1_right : Option (Grid 12) := box9456_13_gram1_rightRows.map Grid.ofRows
private theorem box9456_13_gram1_right_eq : splitChild? row9456Orientation.signs box9456_13_gram1_run0 0 0 6 9 (-120337813672801) true = box9456_13_gram1_right := by decide +kernel

private def box9456_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_13_gram2_run0 : Option (Grid 12) := box9456_13_gram2_run0Rows.map Grid.ofRows
private theorem box9456_13_gram2_run0_eq : (box9456_13_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_13_gram2_run0 := by decide +kernel

private theorem box9456_13_gram2_run : box9456_13_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_13_gram2_run0 :=
  box9456_13_gram2_run0_eq

def box9456_13_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_13_gram2_checked : box9456_13_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_13_gram2_run (by decide +kernel)

private def box9456_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram1_right.bind (run row9456Orientation.signs 3 0x814321404310))).map Grid.toRows)
private def box9456_13_gram3_run0 : Option (Grid 12) := box9456_13_gram3_run0Rows.map Grid.ofRows
private theorem box9456_13_gram3_run0_eq : (box9456_13_gram1_right.bind (run row9456Orientation.signs 3 0x814321404310)) = box9456_13_gram3_run0 := by decide +kernel

private theorem box9456_13_gram3_run : box9456_13_gram1_right.bind (run row9456Orientation.signs 3 0x814321404310) = box9456_13_gram3_run0 :=
  box9456_13_gram3_run0_eq

private def box9456_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram3_run0 0 0 5 6 (70469270416873) false).map Grid.toRows)
private def box9456_13_gram3_left : Option (Grid 12) := box9456_13_gram3_leftRows.map Grid.ofRows
private theorem box9456_13_gram3_left_eq : splitChild? row9456Orientation.signs box9456_13_gram3_run0 0 0 5 6 (70469270416873) false = box9456_13_gram3_left := by decide +kernel

private def box9456_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram3_run0 0 0 5 6 (70469270416873) true).map Grid.toRows)
private def box9456_13_gram3_right : Option (Grid 12) := box9456_13_gram3_rightRows.map Grid.ofRows
private theorem box9456_13_gram3_right_eq : splitChild? row9456Orientation.signs box9456_13_gram3_run0 0 0 5 6 (70469270416873) true = box9456_13_gram3_right := by decide +kernel

private def box9456_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box9456_13_gram4_run0 : Option (Grid 12) := box9456_13_gram4_run0Rows.map Grid.ofRows
private theorem box9456_13_gram4_run0_eq : (box9456_13_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265)) = box9456_13_gram4_run0 := by decide +kernel

private theorem box9456_13_gram4_run : box9456_13_gram3_left.bind (run row9456Orientation.signs 2 0xa652a265) = box9456_13_gram4_run0 :=
  box9456_13_gram4_run0_eq

def box9456_13_gram4 : Tree 12 := .close 2 0xa652a265
private theorem box9456_13_gram4_checked : box9456_13_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_13_gram4_run (by decide +kernel)

private def box9456_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram3_right.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_13_gram5_run0 : Option (Grid 12) := box9456_13_gram5_run0Rows.map Grid.ofRows
private theorem box9456_13_gram5_run0_eq : (box9456_13_gram3_right.bind (run row9456Orientation.signs 1 0xa265)) = box9456_13_gram5_run0 := by decide +kernel

private theorem box9456_13_gram5_run : box9456_13_gram3_right.bind (run row9456Orientation.signs 1 0xa265) = box9456_13_gram5_run0 :=
  box9456_13_gram5_run0_eq

private def box9456_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram5_run0 0 0 6 9 (-88769210140326) false).map Grid.toRows)
private def box9456_13_gram5_left : Option (Grid 12) := box9456_13_gram5_leftRows.map Grid.ofRows
private theorem box9456_13_gram5_left_eq : splitChild? row9456Orientation.signs box9456_13_gram5_run0 0 0 6 9 (-88769210140326) false = box9456_13_gram5_left := by decide +kernel

private def box9456_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram5_run0 0 0 6 9 (-88769210140326) true).map Grid.toRows)
private def box9456_13_gram5_right : Option (Grid 12) := box9456_13_gram5_rightRows.map Grid.ofRows
private theorem box9456_13_gram5_right_eq : splitChild? row9456Orientation.signs box9456_13_gram5_run0 0 0 6 9 (-88769210140326) true = box9456_13_gram5_right := by decide +kernel

private def box9456_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram5_left.bind (run row9456Orientation.signs 22 0x938787648793867193878764879386719387876487938671938787648793867193878793938776b974b9b496))).map Grid.toRows)
private def box9456_13_gram6_run0 : Option (Grid 12) := box9456_13_gram6_run0Rows.map Grid.ofRows
private theorem box9456_13_gram6_run0_eq : (box9456_13_gram5_left.bind (run row9456Orientation.signs 22 0x938787648793867193878764879386719387876487938671938787648793867193878793938776b974b9b496)) = box9456_13_gram6_run0 := by decide +kernel

private theorem box9456_13_gram6_run : box9456_13_gram5_left.bind (run row9456Orientation.signs 22 0x938787648793867193878764879386719387876487938671938787648793867193878793938776b974b9b496) = box9456_13_gram6_run0 :=
  box9456_13_gram6_run0_eq

private def box9456_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram6_run0 0 0 5 6 (91314724495955) false).map Grid.toRows)
private def box9456_13_gram6_left : Option (Grid 12) := box9456_13_gram6_leftRows.map Grid.ofRows
private theorem box9456_13_gram6_left_eq : splitChild? row9456Orientation.signs box9456_13_gram6_run0 0 0 5 6 (91314724495955) false = box9456_13_gram6_left := by decide +kernel

private def box9456_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram6_run0 0 0 5 6 (91314724495955) true).map Grid.toRows)
private def box9456_13_gram6_right : Option (Grid 12) := box9456_13_gram6_rightRows.map Grid.ofRows
private theorem box9456_13_gram6_right_eq : splitChild? row9456Orientation.signs box9456_13_gram6_run0 0 0 5 6 (91314724495955) true = box9456_13_gram6_right := by decide +kernel

private def box9456_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram6_left.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_13_gram7_run0 : Option (Grid 12) := box9456_13_gram7_run0Rows.map Grid.ofRows
private theorem box9456_13_gram7_run0_eq : (box9456_13_gram6_left.bind (run row9456Orientation.signs 1 0xa265)) = box9456_13_gram7_run0 := by decide +kernel

private theorem box9456_13_gram7_run : box9456_13_gram6_left.bind (run row9456Orientation.signs 1 0xa265) = box9456_13_gram7_run0 :=
  box9456_13_gram7_run0_eq

private def box9456_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram7_run0 0 0 6 9 (-104553511906564) false).map Grid.toRows)
private def box9456_13_gram7_left : Option (Grid 12) := box9456_13_gram7_leftRows.map Grid.ofRows
private theorem box9456_13_gram7_left_eq : splitChild? row9456Orientation.signs box9456_13_gram7_run0 0 0 6 9 (-104553511906564) false = box9456_13_gram7_left := by decide +kernel

private def box9456_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram7_run0 0 0 6 9 (-104553511906564) true).map Grid.toRows)
private def box9456_13_gram7_right : Option (Grid 12) := box9456_13_gram7_rightRows.map Grid.ofRows
private theorem box9456_13_gram7_right_eq : splitChild? row9456Orientation.signs box9456_13_gram7_run0 0 0 6 9 (-104553511906564) true = box9456_13_gram7_right := by decide +kernel

private def box9456_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram7_left.bind (run row9456Orientation.signs 20 0x304143b993b8b897b3979387b496b86487649873867176b996b78764867176b974b9b49681969176))).map Grid.toRows)
private def box9456_13_gram8_run0 : Option (Grid 12) := box9456_13_gram8_run0Rows.map Grid.ofRows
private theorem box9456_13_gram8_run0_eq : (box9456_13_gram7_left.bind (run row9456Orientation.signs 20 0x304143b993b8b897b3979387b496b86487649873867176b996b78764867176b974b9b49681969176)) = box9456_13_gram8_run0 := by decide +kernel

private theorem box9456_13_gram8_run : box9456_13_gram7_left.bind (run row9456Orientation.signs 20 0x304143b993b8b897b3979387b496b86487649873867176b996b78764867176b974b9b49681969176) = box9456_13_gram8_run0 :=
  box9456_13_gram8_run0_eq

def box9456_13_gram8 : Tree 12 := .close 20 0x304143b993b8b897b3979387b496b86487649873867176b996b78764867176b974b9b49681969176
private theorem box9456_13_gram8_checked : box9456_13_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box9456_13_gram8_run (by decide +kernel)

private def box9456_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram7_right.bind (run row9456Orientation.signs 32 0x4280824042b682a6b276b2a48674879372838673804282314031a4804310321063b943b993b7b39782a6937687648673a0626032603140312130321063b943b9b398639893b721846320b3986098b897b397938782a68694b86487648793987386719387819691768764867176b974b9b496a496819691768694))).map Grid.toRows)
private def box9456_13_gram9_run0 : Option (Grid 12) := box9456_13_gram9_run0Rows.map Grid.ofRows
private theorem box9456_13_gram9_run0_eq : (box9456_13_gram7_right.bind (run row9456Orientation.signs 32 0x4280824042b682a6b276b2a48674879372838673804282314031a4804310321063b943b993b7b39782a6937687648673a0626032603140312130321063b943b9b398639893b721846320b3986098b897b397938782a68694b86487648793987386719387819691768764867176b974b9b496a496819691768694)) = box9456_13_gram9_run0 := by decide +kernel

private def box9456_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram9_run0.bind (run row9456Orientation.signs 29 0x4280824042b682a6b276b2a48674879372838673804282314031a4804310321063b943b993b7b39782a6937687648673a0626032603140312130))).map Grid.toRows)
private def box9456_13_gram9_run32 : Option (Grid 12) := box9456_13_gram9_run32Rows.map Grid.ofRows
private theorem box9456_13_gram9_run32_eq : (box9456_13_gram9_run0.bind (run row9456Orientation.signs 29 0x4280824042b682a6b276b2a48674879372838673804282314031a4804310321063b943b993b7b39782a6937687648673a0626032603140312130)) = box9456_13_gram9_run32 := by decide +kernel

private theorem box9456_13_gram9_run : box9456_13_gram7_right.bind (run row9456Orientation.signs 61 0x4280824042b682a6b276b2a48674879372838673804282314031a4804310321063b943b993b7b39782a6937687648673a0626032603140312130321063b943b9b398639893b721846320b3986098b897b397938782a68694b86487648793987386719387819691768764867176b974b9b496a496819691768694) = box9456_13_gram9_run32 :=
  run_from_eq row9456Orientation.signs 32 29 0x4280824042b682a6b276b2a48674879372838673804282314031a4804310321063b943b993b7b39782a6937687648673a0626032603140312130321063b943b9b398639893b721846320b3986098b897b397938782a68694b86487648793987386719387819691768764867176b974b9b496a496819691768694 box9456_13_gram9_run0_eq (box9456_13_gram9_run32_eq)

def box9456_13_gram9 : Tree 12 := .close 61 0x4280824042b682a6b276b2a48674879372838673804282314031a4804310321063b943b993b7b39782a6937687648673a0626032603140312130321063b943b9b398639893b721846320b3986098b897b397938782a68694b86487648793987386719387819691768764867176b974b9b496a496819691768694
private theorem box9456_13_gram9_checked : box9456_13_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box9456_13_gram9_run (by decide +kernel)

def box9456_13_gram7 : Tree 12 := .split 1 0xa265 6 9 (-104553511906564) box9456_13_gram8 box9456_13_gram9
private theorem box9456_13_gram7_checked : box9456_13_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box9456_13_gram7_run box9456_13_gram7_left_eq box9456_13_gram7_right_eq box9456_13_gram8_checked box9456_13_gram9_checked

private def box9456_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram6_right.bind (run row9456Orientation.signs 4 0x7230a26587937083))).map Grid.toRows)
private def box9456_13_gram10_run0 : Option (Grid 12) := box9456_13_gram10_run0Rows.map Grid.ofRows
private theorem box9456_13_gram10_run0_eq : (box9456_13_gram6_right.bind (run row9456Orientation.signs 4 0x7230a26587937083)) = box9456_13_gram10_run0 := by decide +kernel

private theorem box9456_13_gram10_run : box9456_13_gram6_right.bind (run row9456Orientation.signs 4 0x7230a26587937083) = box9456_13_gram10_run0 :=
  box9456_13_gram10_run0_eq

private def box9456_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram10_run0 0 0 6 9 (-104553511906564) false).map Grid.toRows)
private def box9456_13_gram10_left : Option (Grid 12) := box9456_13_gram10_leftRows.map Grid.ofRows
private theorem box9456_13_gram10_left_eq : splitChild? row9456Orientation.signs box9456_13_gram10_run0 0 0 6 9 (-104553511906564) false = box9456_13_gram10_left := by decide +kernel

private def box9456_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram10_run0 0 0 6 9 (-104553511906564) true).map Grid.toRows)
private def box9456_13_gram10_right : Option (Grid 12) := box9456_13_gram10_rightRows.map Grid.ofRows
private theorem box9456_13_gram10_right_eq : splitChild? row9456Orientation.signs box9456_13_gram10_run0 0 0 6 9 (-104553511906564) true = box9456_13_gram10_right := by decide +kernel

private def box9456_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram10_left.bind (run row9456Orientation.signs 29 0x321032a9a9b893b8a398b897b397938721848174b8648764879398738671829076b996b7938782a68764867176b974b9b49681969176a9659265))).map Grid.toRows)
private def box9456_13_gram11_run0 : Option (Grid 12) := box9456_13_gram11_run0Rows.map Grid.ofRows
private theorem box9456_13_gram11_run0_eq : (box9456_13_gram10_left.bind (run row9456Orientation.signs 29 0x321032a9a9b893b8a398b897b397938721848174b8648764879398738671829076b996b7938782a68764867176b974b9b49681969176a9659265)) = box9456_13_gram11_run0 := by decide +kernel

private theorem box9456_13_gram11_run : box9456_13_gram10_left.bind (run row9456Orientation.signs 29 0x321032a9a9b893b8a398b897b397938721848174b8648764879398738671829076b996b7938782a68764867176b974b9b49681969176a9659265) = box9456_13_gram11_run0 :=
  box9456_13_gram11_run0_eq

def box9456_13_gram11 : Tree 12 := .close 29 0x321032a9a9b893b8a398b897b397938721848174b8648764879398738671829076b996b7938782a68764867176b974b9b49681969176a9659265
private theorem box9456_13_gram11_checked : box9456_13_gram11.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box9456_13_gram11_run (by decide +kernel)

private def box9456_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram10_right.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694218487648793987382716320b3986098b897938782a681968694b8648764879398738671938772968196917691748764867176b974b9b4968196917686949164))).map Grid.toRows)
private def box9456_13_gram12_run0 : Option (Grid 12) := box9456_13_gram12_run0Rows.map Grid.ofRows
private theorem box9456_13_gram12_run0_eq : (box9456_13_gram10_right.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694218487648793987382716320b3986098b897938782a681968694b8648764879398738671938772968196917691748764867176b974b9b4968196917686949164)) = box9456_13_gram12_run0 := by decide +kernel

private def box9456_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram12_run0.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694))).map Grid.toRows)
private def box9456_13_gram12_run32 : Option (Grid 12) := box9456_13_gram12_run32Rows.map Grid.ofRows
private theorem box9456_13_gram12_run32_eq : (box9456_13_gram12_run0.bind (run row9456Orientation.signs 32 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694)) = box9456_13_gram12_run32 := by decide +kernel

private def box9456_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram12_run32.bind (run row9456Orientation.signs 1 0x4082))).map Grid.toRows)
private def box9456_13_gram12_run64 : Option (Grid 12) := box9456_13_gram12_run64Rows.map Grid.ofRows
private theorem box9456_13_gram12_run64_eq : (box9456_13_gram12_run32.bind (run row9456Orientation.signs 1 0x4082)) = box9456_13_gram12_run64 := by decide +kernel

private theorem box9456_13_gram12_run : box9456_13_gram10_right.bind (run row9456Orientation.signs 65 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694218487648793987382716320b3986098b897938782a681968694b8648764879398738671938772968196917691748764867176b974b9b4968196917686949164) = box9456_13_gram12_run64 :=
  run_from_eq row9456Orientation.signs 32 33 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694218487648793987382716320b3986098b897938782a681968694b8648764879398738671938772968196917691748764867176b974b9b4968196917686949164 box9456_13_gram12_run0_eq (run_from_eq row9456Orientation.signs 32 1 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694 box9456_13_gram12_run32_eq (box9456_13_gram12_run64_eq))

def box9456_13_gram12 : Tree 12 := .close 65 0x40828042823140312130321043b993b7b39782a69376427681762184876487937283718386737263438282312130321063b9b398639893b7b397938782a681768694218487648793987382716320b3986098b897938782a681968694b8648764879398738671938772968196917691748764867176b974b9b4968196917686949164
private theorem box9456_13_gram12_checked : box9456_13_gram12.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box9456_13_gram12_run (by decide +kernel)

def box9456_13_gram10 : Tree 12 := .split 4 0x7230a26587937083 6 9 (-104553511906564) box9456_13_gram11 box9456_13_gram12
private theorem box9456_13_gram10_checked : box9456_13_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box9456_13_gram10_run box9456_13_gram10_left_eq box9456_13_gram10_right_eq box9456_13_gram11_checked box9456_13_gram12_checked

def box9456_13_gram6 : Tree 12 := .split 22 0x938787648793867193878764879386719387876487938671938787648793867193878793938776b974b9b496 5 6 (91314724495955) box9456_13_gram7 box9456_13_gram10
private theorem box9456_13_gram6_checked : box9456_13_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box9456_13_gram6_run box9456_13_gram6_left_eq box9456_13_gram6_right_eq box9456_13_gram7_checked box9456_13_gram10_checked

private def box9456_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram5_right.bind (run row9456Orientation.signs 32 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a68694218498732130321082a681968694218491748764987382312130321076b974b9b49621849674876476b974b982a6b49681968694967491749873876474b985a6b496869476949164))).map Grid.toRows)
private def box9456_13_gram13_run0 : Option (Grid 12) := box9456_13_gram13_run0Rows.map Grid.ofRows
private theorem box9456_13_gram13_run0_eq : (box9456_13_gram5_right.bind (run row9456Orientation.signs 32 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a68694218498732130321082a681968694218491748764987382312130321076b974b9b49621849674876476b974b982a6b49681968694967491749873876474b985a6b496869476949164)) = box9456_13_gram13_run0 := by decide +kernel

private def box9456_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram13_run0.bind (run row9456Orientation.signs 32 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a686942184987321303210))).map Grid.toRows)
private def box9456_13_gram13_run32 : Option (Grid 12) := box9456_13_gram13_run32Rows.map Grid.ofRows
private theorem box9456_13_gram13_run32_eq : (box9456_13_gram13_run0.bind (run row9456Orientation.signs 32 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a686942184987321303210)) = box9456_13_gram13_run32 := by decide +kernel

private def box9456_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram13_run32.bind (run row9456Orientation.signs 14 0x21844382403182403210218443828231403143802130321021844382))).map Grid.toRows)
private def box9456_13_gram13_run64 : Option (Grid 12) := box9456_13_gram13_run64Rows.map Grid.ofRows
private theorem box9456_13_gram13_run64_eq : (box9456_13_gram13_run32.bind (run row9456Orientation.signs 14 0x21844382403182403210218443828231403143802130321021844382)) = box9456_13_gram13_run64 := by decide +kernel

private theorem box9456_13_gram13_run : box9456_13_gram5_right.bind (run row9456Orientation.signs 78 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a68694218498732130321082a681968694218491748764987382312130321076b974b9b49621849674876476b974b982a6b49681968694967491749873876474b985a6b496869476949164) = box9456_13_gram13_run64 :=
  run_from_eq row9456Orientation.signs 32 46 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a68694218498732130321082a681968694218491748764987382312130321076b974b9b49621849674876476b974b982a6b49681968694967491749873876474b985a6b496869476949164 box9456_13_gram13_run0_eq (run_from_eq row9456Orientation.signs 32 14 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a686942184987321303210 box9456_13_gram13_run32_eq (box9456_13_gram13_run64_eq))

private def box9456_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram13_run64 0 0 5 6 (91314724495955) false).map Grid.toRows)
private def box9456_13_gram13_left : Option (Grid 12) := box9456_13_gram13_leftRows.map Grid.ofRows
private theorem box9456_13_gram13_left_eq : splitChild? row9456Orientation.signs box9456_13_gram13_run64 0 0 5 6 (91314724495955) false = box9456_13_gram13_left := by decide +kernel

private def box9456_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram13_run64 0 0 5 6 (91314724495955) true).map Grid.toRows)
private def box9456_13_gram13_right : Option (Grid 12) := box9456_13_gram13_rightRows.map Grid.ofRows
private theorem box9456_13_gram13_right_eq : splitChild? row9456Orientation.signs box9456_13_gram13_run64 0 0 5 6 (91314724495955) true = box9456_13_gram13_right := by decide +kernel

private def box9456_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram13_left.bind (run row9456Orientation.signs 3 0xa26572833210))).map Grid.toRows)
private def box9456_13_gram14_run0 : Option (Grid 12) := box9456_13_gram14_run0Rows.map Grid.ofRows
private theorem box9456_13_gram14_run0_eq : (box9456_13_gram13_left.bind (run row9456Orientation.signs 3 0xa26572833210)) = box9456_13_gram14_run0 := by decide +kernel

private theorem box9456_13_gram14_run : box9456_13_gram13_left.bind (run row9456Orientation.signs 3 0xa26572833210) = box9456_13_gram14_run0 :=
  box9456_13_gram14_run0_eq

private def box9456_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram14_run0 0 0 6 9 (-75915374084328) false).map Grid.toRows)
private def box9456_13_gram14_left : Option (Grid 12) := box9456_13_gram14_leftRows.map Grid.ofRows
private theorem box9456_13_gram14_left_eq : splitChild? row9456Orientation.signs box9456_13_gram14_run0 0 0 6 9 (-75915374084328) false = box9456_13_gram14_left := by decide +kernel

private def box9456_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram14_run0 0 0 6 9 (-75915374084328) true).map Grid.toRows)
private def box9456_13_gram14_right : Option (Grid 12) := box9456_13_gram14_rightRows.map Grid.ofRows
private theorem box9456_13_gram14_right_eq : splitChild? row9456Orientation.signs box9456_13_gram14_run0 0 0 6 9 (-75915374084328) true = box9456_13_gram14_right := by decide +kernel

private def box9456_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram14_left.bind (run row9456Orientation.signs 14 0x312021767265718375628132824072b642b67596b276b2a576b9b596))).map Grid.toRows)
private def box9456_13_gram15_run0 : Option (Grid 12) := box9456_13_gram15_run0Rows.map Grid.ofRows
private theorem box9456_13_gram15_run0_eq : (box9456_13_gram14_left.bind (run row9456Orientation.signs 14 0x312021767265718375628132824072b642b67596b276b2a576b9b596)) = box9456_13_gram15_run0 := by decide +kernel

private theorem box9456_13_gram15_run : box9456_13_gram14_left.bind (run row9456Orientation.signs 14 0x312021767265718375628132824072b642b67596b276b2a576b9b596) = box9456_13_gram15_run0 :=
  box9456_13_gram15_run0_eq

def box9456_13_gram15 : Tree 12 := .close 14 0x312021767265718375628132824072b642b67596b276b2a576b9b596
private theorem box9456_13_gram15_checked : box9456_13_gram15.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box9456_13_gram15_run (by decide +kernel)

private def box9456_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram14_right.bind (run row9456Orientation.signs 3 0x759885967596))).map Grid.toRows)
private def box9456_13_gram16_run0 : Option (Grid 12) := box9456_13_gram16_run0Rows.map Grid.ofRows
private theorem box9456_13_gram16_run0_eq : (box9456_13_gram14_right.bind (run row9456Orientation.signs 3 0x759885967596)) = box9456_13_gram16_run0 := by decide +kernel

private theorem box9456_13_gram16_run : box9456_13_gram14_right.bind (run row9456Orientation.signs 3 0x759885967596) = box9456_13_gram16_run0 :=
  box9456_13_gram16_run0_eq

def box9456_13_gram16 : Tree 12 := .close 3 0x759885967596
private theorem box9456_13_gram16_checked : box9456_13_gram16.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box9456_13_gram16_run (by decide +kernel)

def box9456_13_gram14 : Tree 12 := .split 3 0xa26572833210 6 9 (-75915374084328) box9456_13_gram15 box9456_13_gram16
private theorem box9456_13_gram14_checked : box9456_13_gram14.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box9456_13_gram14_run box9456_13_gram14_left_eq box9456_13_gram14_right_eq box9456_13_gram15_checked box9456_13_gram16_checked

private def box9456_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram13_right.bind (run row9456Orientation.signs 21 0x10844083804343824082804281324031438042808240321082a6a2654382865240314380824021303210))).map Grid.toRows)
private def box9456_13_gram17_run0 : Option (Grid 12) := box9456_13_gram17_run0Rows.map Grid.ofRows
private theorem box9456_13_gram17_run0_eq : (box9456_13_gram13_right.bind (run row9456Orientation.signs 21 0x10844083804343824082804281324031438042808240321082a6a2654382865240314380824021303210)) = box9456_13_gram17_run0 := by decide +kernel

private theorem box9456_13_gram17_run : box9456_13_gram13_right.bind (run row9456Orientation.signs 21 0x10844083804343824082804281324031438042808240321082a6a2654382865240314380824021303210) = box9456_13_gram17_run0 :=
  box9456_13_gram17_run0_eq

def box9456_13_gram17 : Tree 12 := .close 21 0x10844083804343824082804281324031438042808240321082a6a2654382865240314380824021303210
private theorem box9456_13_gram17_checked : box9456_13_gram17.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box9456_13_gram17_run (by decide +kernel)

def box9456_13_gram13 : Tree 12 := .split 78 0x2184438240318240321021844382823140314380213032102184438282314031438021303210218443828231403143802130321085ba81962184b864438282314031213032102184438282312130321082a68694218498732130321082a681968694218491748764987382312130321076b974b9b49621849674876476b974b982a6b49681968694967491749873876474b985a6b496869476949164 5 6 (91314724495955) box9456_13_gram14 box9456_13_gram17
private theorem box9456_13_gram13_checked : box9456_13_gram13.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box9456_13_gram13_run box9456_13_gram13_left_eq box9456_13_gram13_right_eq box9456_13_gram14_checked box9456_13_gram17_checked

def box9456_13_gram5 : Tree 12 := .split 1 0xa265 6 9 (-88769210140326) box9456_13_gram6 box9456_13_gram13
private theorem box9456_13_gram5_checked : box9456_13_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_13_gram5_run box9456_13_gram5_left_eq box9456_13_gram5_right_eq box9456_13_gram6_checked box9456_13_gram13_checked

def box9456_13_gram3 : Tree 12 := .split 3 0x814321404310 5 6 (70469270416873) box9456_13_gram4 box9456_13_gram5
private theorem box9456_13_gram3_checked : box9456_13_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_13_gram3_run box9456_13_gram3_left_eq box9456_13_gram3_right_eq box9456_13_gram4_checked box9456_13_gram5_checked

def box9456_13_gram1 : Tree 12 := .split 14 0x76b94031438043104031438043104031438043104031438040314380 6 9 (-120337813672801) box9456_13_gram2 box9456_13_gram3
private theorem box9456_13_gram1_checked : box9456_13_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_13_gram1_run box9456_13_gram1_left_eq box9456_13_gram1_right_eq box9456_13_gram2_checked box9456_13_gram3_checked

private def box9456_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram0_right.bind (run row9456Orientation.signs 32 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380))).map Grid.toRows)
private def box9456_13_gram18_run0 : Option (Grid 12) := box9456_13_gram18_run0Rows.map Grid.ofRows
private theorem box9456_13_gram18_run0_eq : (box9456_13_gram0_right.bind (run row9456Orientation.signs 32 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380)) = box9456_13_gram18_run0 := by decide +kernel

private def box9456_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram18_run0.bind (run row9456Orientation.signs 3 0x403143804310))).map Grid.toRows)
private def box9456_13_gram18_run32 : Option (Grid 12) := box9456_13_gram18_run32Rows.map Grid.ofRows
private theorem box9456_13_gram18_run32_eq : (box9456_13_gram18_run0.bind (run row9456Orientation.signs 3 0x403143804310)) = box9456_13_gram18_run32 := by decide +kernel

private theorem box9456_13_gram18_run : box9456_13_gram0_right.bind (run row9456Orientation.signs 35 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380) = box9456_13_gram18_run32 :=
  run_from_eq row9456Orientation.signs 32 3 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380 box9456_13_gram18_run0_eq (box9456_13_gram18_run32_eq)

private def box9456_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram18_run32 0 0 6 9 (-108970742401269) false).map Grid.toRows)
private def box9456_13_gram18_left : Option (Grid 12) := box9456_13_gram18_leftRows.map Grid.ofRows
private theorem box9456_13_gram18_left_eq : splitChild? row9456Orientation.signs box9456_13_gram18_run32 0 0 6 9 (-108970742401269) false = box9456_13_gram18_left := by decide +kernel

private def box9456_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram18_run32 0 0 6 9 (-108970742401269) true).map Grid.toRows)
private def box9456_13_gram18_right : Option (Grid 12) := box9456_13_gram18_rightRows.map Grid.ofRows
private theorem box9456_13_gram18_right_eq : splitChild? row9456Orientation.signs box9456_13_gram18_run32 0 0 6 9 (-108970742401269) true = box9456_13_gram18_right := by decide +kernel

private def box9456_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram18_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_13_gram19_run0 : Option (Grid 12) := box9456_13_gram19_run0Rows.map Grid.ofRows
private theorem box9456_13_gram19_run0_eq : (box9456_13_gram18_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_13_gram19_run0 := by decide +kernel

private theorem box9456_13_gram19_run : box9456_13_gram18_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_13_gram19_run0 :=
  box9456_13_gram19_run0_eq

def box9456_13_gram19 : Tree 12 := .close 1 0x9065
private theorem box9456_13_gram19_checked : box9456_13_gram19.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box9456_13_gram19_run (by decide +kernel)

private def box9456_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram18_right.bind (run row9456Orientation.signs 27 0x72307083879393878764879376b9938796748764879376b974b99387b496967487644031431076b974b9b49640318690438021404310))).map Grid.toRows)
private def box9456_13_gram20_run0 : Option (Grid 12) := box9456_13_gram20_run0Rows.map Grid.ofRows
private theorem box9456_13_gram20_run0_eq : (box9456_13_gram18_right.bind (run row9456Orientation.signs 27 0x72307083879393878764879376b9938796748764879376b974b99387b496967487644031431076b974b9b49640318690438021404310)) = box9456_13_gram20_run0 := by decide +kernel

private theorem box9456_13_gram20_run : box9456_13_gram18_right.bind (run row9456Orientation.signs 27 0x72307083879393878764879376b9938796748764879376b974b99387b496967487644031431076b974b9b49640318690438021404310) = box9456_13_gram20_run0 :=
  box9456_13_gram20_run0_eq

private def box9456_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram20_run0 0 0 5 6 (145439861535566) false).map Grid.toRows)
private def box9456_13_gram20_left : Option (Grid 12) := box9456_13_gram20_leftRows.map Grid.ofRows
private theorem box9456_13_gram20_left_eq : splitChild? row9456Orientation.signs box9456_13_gram20_run0 0 0 5 6 (145439861535566) false = box9456_13_gram20_left := by decide +kernel

private def box9456_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram20_run0 0 0 5 6 (145439861535566) true).map Grid.toRows)
private def box9456_13_gram20_right : Option (Grid 12) := box9456_13_gram20_rightRows.map Grid.ofRows
private theorem box9456_13_gram20_right_eq : splitChild? row9456Orientation.signs box9456_13_gram20_run0 0 0 5 6 (145439861535566) true = box9456_13_gram20_right := by decide +kernel

private def box9456_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram20_left.bind (run row9456Orientation.signs 3 0x825454b6a265))).map Grid.toRows)
private def box9456_13_gram21_run0 : Option (Grid 12) := box9456_13_gram21_run0Rows.map Grid.ofRows
private theorem box9456_13_gram21_run0_eq : (box9456_13_gram20_left.bind (run row9456Orientation.signs 3 0x825454b6a265)) = box9456_13_gram21_run0 := by decide +kernel

private theorem box9456_13_gram21_run : box9456_13_gram20_left.bind (run row9456Orientation.signs 3 0x825454b6a265) = box9456_13_gram21_run0 :=
  box9456_13_gram21_run0_eq

private def box9456_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram21_run0 0 0 6 9 (-83938988062571) false).map Grid.toRows)
private def box9456_13_gram21_left : Option (Grid 12) := box9456_13_gram21_leftRows.map Grid.ofRows
private theorem box9456_13_gram21_left_eq : splitChild? row9456Orientation.signs box9456_13_gram21_run0 0 0 6 9 (-83938988062571) false = box9456_13_gram21_left := by decide +kernel

private def box9456_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_13_gram21_run0 0 0 6 9 (-83938988062571) true).map Grid.toRows)
private def box9456_13_gram21_right : Option (Grid 12) := box9456_13_gram21_rightRows.map Grid.ofRows
private theorem box9456_13_gram21_right_eq : splitChild? row9456Orientation.signs box9456_13_gram21_run0 0 0 6 9 (-83938988062571) true = box9456_13_gram21_right := by decide +kernel

private def box9456_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram21_left.bind (run row9456Orientation.signs 32 0x4083438240828042823140312130321082a686a5218481434382869082908540321085a682a6218498738172506286908290609872968764908276b982a6549692658690))).map Grid.toRows)
private def box9456_13_gram22_run0 : Option (Grid 12) := box9456_13_gram22_run0Rows.map Grid.ofRows
private theorem box9456_13_gram22_run0_eq : (box9456_13_gram21_left.bind (run row9456Orientation.signs 32 0x4083438240828042823140312130321082a686a5218481434382869082908540321085a682a6218498738172506286908290609872968764908276b982a6549692658690)) = box9456_13_gram22_run0 := by decide +kernel

private def box9456_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram22_run0.bind (run row9456Orientation.signs 2 0x40834382))).map Grid.toRows)
private def box9456_13_gram22_run32 : Option (Grid 12) := box9456_13_gram22_run32Rows.map Grid.ofRows
private theorem box9456_13_gram22_run32_eq : (box9456_13_gram22_run0.bind (run row9456Orientation.signs 2 0x40834382)) = box9456_13_gram22_run32 := by decide +kernel

private theorem box9456_13_gram22_run : box9456_13_gram21_left.bind (run row9456Orientation.signs 34 0x4083438240828042823140312130321082a686a5218481434382869082908540321085a682a6218498738172506286908290609872968764908276b982a6549692658690) = box9456_13_gram22_run32 :=
  run_from_eq row9456Orientation.signs 32 2 0x4083438240828042823140312130321082a686a5218481434382869082908540321085a682a6218498738172506286908290609872968764908276b982a6549692658690 box9456_13_gram22_run0_eq (box9456_13_gram22_run32_eq)

def box9456_13_gram22 : Tree 12 := .close 34 0x4083438240828042823140312130321082a686a5218481434382869082908540321085a682a6218498738172506286908290609872968764908276b982a6549692658690
private theorem box9456_13_gram22_checked : box9456_13_gram22.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box9456_13_gram22_run (by decide +kernel)

private def box9456_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram21_right.bind (run row9456Orientation.signs 32 0x40828052405250428231859054802130321085a682a686a59085218450628690859082909240609882a6819690858694987385ba96749174b86487645062904174b9609885a6b496769491648690))).map Grid.toRows)
private def box9456_13_gram23_run0 : Option (Grid 12) := box9456_13_gram23_run0Rows.map Grid.ofRows
private theorem box9456_13_gram23_run0_eq : (box9456_13_gram21_right.bind (run row9456Orientation.signs 32 0x40828052405250428231859054802130321085a682a686a59085218450628690859082909240609882a6819690858694987385ba96749174b86487645062904174b9609885a6b496769491648690)) = box9456_13_gram23_run0 := by decide +kernel

private def box9456_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram23_run0.bind (run row9456Orientation.signs 7 0x4082805240525042823185905480))).map Grid.toRows)
private def box9456_13_gram23_run32 : Option (Grid 12) := box9456_13_gram23_run32Rows.map Grid.ofRows
private theorem box9456_13_gram23_run32_eq : (box9456_13_gram23_run0.bind (run row9456Orientation.signs 7 0x4082805240525042823185905480)) = box9456_13_gram23_run32 := by decide +kernel

private theorem box9456_13_gram23_run : box9456_13_gram21_right.bind (run row9456Orientation.signs 39 0x40828052405250428231859054802130321085a682a686a59085218450628690859082909240609882a6819690858694987385ba96749174b86487645062904174b9609885a6b496769491648690) = box9456_13_gram23_run32 :=
  run_from_eq row9456Orientation.signs 32 7 0x40828052405250428231859054802130321085a682a686a59085218450628690859082909240609882a6819690858694987385ba96749174b86487645062904174b9609885a6b496769491648690 box9456_13_gram23_run0_eq (box9456_13_gram23_run32_eq)

def box9456_13_gram23 : Tree 12 := .close 39 0x40828052405250428231859054802130321085a682a686a59085218450628690859082909240609882a6819690858694987385ba96749174b86487645062904174b9609885a6b496769491648690
private theorem box9456_13_gram23_checked : box9456_13_gram23.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box9456_13_gram23_run (by decide +kernel)

def box9456_13_gram21 : Tree 12 := .split 3 0x825454b6a265 6 9 (-83938988062571) box9456_13_gram22 box9456_13_gram23
private theorem box9456_13_gram21_checked : box9456_13_gram21.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box9456_13_gram21_run box9456_13_gram21_left_eq box9456_13_gram21_right_eq box9456_13_gram22_checked box9456_13_gram23_checked

private def box9456_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_13_gram20_right.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_13_gram24_run0 : Option (Grid 12) := box9456_13_gram24_run0Rows.map Grid.ofRows
private theorem box9456_13_gram24_run0_eq : (box9456_13_gram20_right.bind (run row9456Orientation.signs 1 0x9065)) = box9456_13_gram24_run0 := by decide +kernel

private theorem box9456_13_gram24_run : box9456_13_gram20_right.bind (run row9456Orientation.signs 1 0x9065) = box9456_13_gram24_run0 :=
  box9456_13_gram24_run0_eq

def box9456_13_gram24 : Tree 12 := .close 1 0x9065
private theorem box9456_13_gram24_checked : box9456_13_gram24.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box9456_13_gram24_run (by decide +kernel)

def box9456_13_gram20 : Tree 12 := .split 27 0x72307083879393878764879376b9938796748764879376b974b99387b496967487644031431076b974b9b49640318690438021404310 5 6 (145439861535566) box9456_13_gram21 box9456_13_gram24
private theorem box9456_13_gram20_checked : box9456_13_gram20.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box9456_13_gram20_run box9456_13_gram20_left_eq box9456_13_gram20_right_eq box9456_13_gram21_checked box9456_13_gram24_checked

def box9456_13_gram18 : Tree 12 := .split 35 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380605240314380 6 9 (-108970742401269) box9456_13_gram19 box9456_13_gram20
private theorem box9456_13_gram18_checked : box9456_13_gram18.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_13_gram18_run box9456_13_gram18_left_eq box9456_13_gram18_right_eq box9456_13_gram19_checked box9456_13_gram20_checked

def box9456_13_gram0 : Tree 12 := .split 6 0x729496746574908390425042 5 6 (112160178575037) box9456_13_gram1 box9456_13_gram18
private theorem box9456_13_gram0_checked : box9456_13_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_13_start = true :=
  Tree.checkToFrom_split_eq box9456_13_gram0_run box9456_13_gram0_left_eq box9456_13_gram0_right_eq box9456_13_gram1_checked box9456_13_gram18_checked

def box9456_13 : CoherenceTree 12 := .box box9456_13_gram0

theorem box9456_13_checked : box9456_13.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9456_13_gram0)
    box9456_13_start_eq box9456_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
