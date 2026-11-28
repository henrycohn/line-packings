module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07.Bounds

/-! # Gram checks for row 14881 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_7_gram1_run : box14881_7_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram0_left

private def box14881_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram0_left 0 0 3 11 (-126354659257550) false).map Grid.toRows)
private def box14881_7_gram1_left : Option (Grid 12) := box14881_7_gram1_leftRows.map Grid.ofRows
private theorem box14881_7_gram1_left_eq : splitChild? row14881Orientation.signs box14881_7_gram0_left 0 0 3 11 (-126354659257550) false = box14881_7_gram1_left := by decide +kernel

private def box14881_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram0_left 0 0 3 11 (-126354659257550) true).map Grid.toRows)
private def box14881_7_gram1_right : Option (Grid 12) := box14881_7_gram1_rightRows.map Grid.ofRows
private theorem box14881_7_gram1_right_eq : splitChild? row14881Orientation.signs box14881_7_gram0_left 0 0 3 11 (-126354659257550) true = box14881_7_gram1_right := by decide +kernel

private def box14881_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram1_left.bind (run row14881Orientation.signs 32 0x312032b821b882b5b28582b1b281213032b882b5b28582b0b250324050b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b180b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b097b093b98070b9b093))).map Grid.toRows)
private def box14881_7_gram2_run0 : Option (Grid 12) := box14881_7_gram2_run0Rows.map Grid.ofRows
private theorem box14881_7_gram2_run0_eq : (box14881_7_gram1_left.bind (run row14881Orientation.signs 32 0x312032b821b882b5b28582b1b281213032b882b5b28582b0b250324050b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b180b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b097b093b98070b9b093)) = box14881_7_gram2_run0 := by decide +kernel

private def box14881_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram2_run0.bind (run row14881Orientation.signs 27 0x312032b821b882b5b28582b1b281213032b882b5b28582b0b250324050b8b097b38782b587b3b0939783807350b2408184b043b042b0))).map Grid.toRows)
private def box14881_7_gram2_run32 : Option (Grid 12) := box14881_7_gram2_run32Rows.map Grid.ofRows
private theorem box14881_7_gram2_run32_eq : (box14881_7_gram2_run0.bind (run row14881Orientation.signs 27 0x312032b821b882b5b28582b1b281213032b882b5b28582b0b250324050b8b097b38782b587b3b0939783807350b2408184b043b042b0)) = box14881_7_gram2_run32 := by decide +kernel

private theorem box14881_7_gram2_run : box14881_7_gram1_left.bind (run row14881Orientation.signs 59 0x312032b821b882b5b28582b1b281213032b882b5b28582b0b250324050b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b180b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b097b093b98070b9b093) = box14881_7_gram2_run32 :=
  run_from_eq row14881Orientation.signs 32 27 0x312032b821b882b5b28582b1b281213032b882b5b28582b0b250324050b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b180b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b097b093b98070b9b093 box14881_7_gram2_run0_eq (box14881_7_gram2_run32_eq)

def box14881_7_gram2 : Tree 12 := .close 59 0x312032b821b882b5b28582b1b281213032b882b5b28582b0b250324050b8b097b38782b587b3b0939783807350b2408184b043b042b0b390b980b180b25070b950b8b09787b3b0939783807350b2b390b980b09787b3b09397838073b390b98070b9b09787b3b093b390b980b097b093b98070b9b093
private theorem box14881_7_gram2_checked : box14881_7_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram2_run (by decide +kernel)

private theorem box14881_7_gram3_run : box14881_7_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram1_right

private def box14881_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram1_right 0 0 3 11 (-88920527513106) false).map Grid.toRows)
private def box14881_7_gram3_left : Option (Grid 12) := box14881_7_gram3_leftRows.map Grid.ofRows
private theorem box14881_7_gram3_left_eq : splitChild? row14881Orientation.signs box14881_7_gram1_right 0 0 3 11 (-88920527513106) false = box14881_7_gram3_left := by decide +kernel

private def box14881_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram1_right 0 0 3 11 (-88920527513106) true).map Grid.toRows)
private def box14881_7_gram3_right : Option (Grid 12) := box14881_7_gram3_rightRows.map Grid.ofRows
private theorem box14881_7_gram3_right_eq : splitChild? row14881Orientation.signs box14881_7_gram1_right 0 0 3 11 (-88920527513106) true = box14881_7_gram3_right := by decide +kernel

private theorem box14881_7_gram4_run : box14881_7_gram3_left.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram3_left :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram3_left

private def box14881_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram3_left 0 0 1 11 (73190003370005) false).map Grid.toRows)
private def box14881_7_gram4_left : Option (Grid 12) := box14881_7_gram4_leftRows.map Grid.ofRows
private theorem box14881_7_gram4_left_eq : splitChild? row14881Orientation.signs box14881_7_gram3_left 0 0 1 11 (73190003370005) false = box14881_7_gram4_left := by decide +kernel

private def box14881_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram3_left 0 0 1 11 (73190003370005) true).map Grid.toRows)
private def box14881_7_gram4_right : Option (Grid 12) := box14881_7_gram4_rightRows.map Grid.ofRows
private theorem box14881_7_gram4_right_eq : splitChild? row14881Orientation.signs box14881_7_gram3_left 0 0 1 11 (73190003370005) true = box14881_7_gram4_right := by decide +kernel

private def box14881_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram4_left.bind (run row14881Orientation.signs 13 0x753075b853b850b8b097b987b3879783807350b287b1b081b041))).map Grid.toRows)
private def box14881_7_gram5_run0 : Option (Grid 12) := box14881_7_gram5_run0Rows.map Grid.ofRows
private theorem box14881_7_gram5_run0_eq : (box14881_7_gram4_left.bind (run row14881Orientation.signs 13 0x753075b853b850b8b097b987b3879783807350b287b1b081b041)) = box14881_7_gram5_run0 := by decide +kernel

private theorem box14881_7_gram5_run : box14881_7_gram4_left.bind (run row14881Orientation.signs 13 0x753075b853b850b8b097b987b3879783807350b287b1b081b041) = box14881_7_gram5_run0 :=
  box14881_7_gram5_run0_eq

def box14881_7_gram5 : Tree 12 := .close 13 0x753075b853b850b8b097b987b3879783807350b287b1b081b041
private theorem box14881_7_gram5_checked : box14881_7_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram5_run (by decide +kernel)

private theorem box14881_7_gram6_run : box14881_7_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_7_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_7_gram4_right

private def box14881_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram4_right 0 0 3 11 (-107637593385328) false).map Grid.toRows)
private def box14881_7_gram6_left : Option (Grid 12) := box14881_7_gram6_leftRows.map Grid.ofRows
private theorem box14881_7_gram6_left_eq : splitChild? row14881Orientation.signs box14881_7_gram4_right 0 0 3 11 (-107637593385328) false = box14881_7_gram6_left := by decide +kernel

private def box14881_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_7_gram4_right 0 0 3 11 (-107637593385328) true).map Grid.toRows)
private def box14881_7_gram6_right : Option (Grid 12) := box14881_7_gram6_rightRows.map Grid.ofRows
private theorem box14881_7_gram6_right_eq : splitChild? row14881Orientation.signs box14881_7_gram4_right 0 0 3 11 (-107637593385328) true = box14881_7_gram6_right := by decide +kernel

private def box14881_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram6_left.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b092b042b032b0b2509230321050b850b2b052408184b021b0b2506397b09795b39783708381738073507350b270b975b853b896b787b392b390b3b093b983b073))).map Grid.toRows)
private def box14881_7_gram7_run0 : Option (Grid 12) := box14881_7_gram7_run0Rows.map Grid.ofRows
private theorem box14881_7_gram7_run0_eq : (box14881_7_gram6_left.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b092b042b032b0b2509230321050b850b2b052408184b021b0b2506397b09795b39783708381738073507350b270b975b853b896b787b392b390b3b093b983b073)) = box14881_7_gram7_run0 := by decide +kernel

private def box14881_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram7_run0.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b0))).map Grid.toRows)
private def box14881_7_gram7_run32 : Option (Grid 12) := box14881_7_gram7_run32Rows.map Grid.ofRows
private theorem box14881_7_gram7_run32_eq : (box14881_7_gram7_run0.bind (run row14881Orientation.signs 32 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b0)) = box14881_7_gram7_run32 := by decide +kernel

private def box14881_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram7_run32.bind (run row14881Orientation.signs 2 0x42a994a6))).map Grid.toRows)
private def box14881_7_gram7_run64 : Option (Grid 12) := box14881_7_gram7_run64Rows.map Grid.ofRows
private theorem box14881_7_gram7_run64_eq : (box14881_7_gram7_run32.bind (run row14881Orientation.signs 2 0x42a994a6)) = box14881_7_gram7_run64 := by decide +kernel

private theorem box14881_7_gram7_run : box14881_7_gram6_left.bind (run row14881Orientation.signs 66 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b092b042b032b0b2509230321050b850b2b052408184b021b0b2506397b09795b39783708381738073507350b270b975b853b896b787b392b390b3b093b983b073) = box14881_7_gram7_run64 :=
  run_from_eq row14881Orientation.signs 32 34 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b092b042b032b0b2509230321050b850b2b052408184b021b0b2506397b09795b39783708381738073507350b270b975b853b896b787b392b390b3b093b983b073 box14881_7_gram7_run0_eq (run_from_eq row14881Orientation.signs 32 2 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b0 box14881_7_gram7_run32_eq (box14881_7_gram7_run64_eq))

def box14881_7_gram7 : Tree 12 := .close 66 0x42a994a6a296967596a492b3645354b243b263726532b2814281a24194b084b092b032b09480b28042807230213072b932b882b5a194a184b2536592b052408194b084b092b042b032b0b2509230321050b850b2b052408184b021b0b2506397b09795b39783708381738073507350b270b975b853b896b787b392b390b3b093b983b073
private theorem box14881_7_gram7_checked : box14881_7_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_7_gram7_run (by decide +kernel)

private def box14881_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram6_right.bind (run row14881Orientation.signs 32 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b882b5b25332b092b3b2534081321084b021b094802150819351939173507350b2b052b081408196b76397b09795b375b397838073507353b8928587b395b3b983))).map Grid.toRows)
private def box14881_7_gram8_run0 : Option (Grid 12) := box14881_7_gram8_run0Rows.map Grid.ofRows
private theorem box14881_7_gram8_run0_eq : (box14881_7_gram6_right.bind (run row14881Orientation.signs 32 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b882b5b25332b092b3b2534081321084b021b094802150819351939173507350b2b052b081408196b76397b09795b375b397838073507353b8928587b395b3b983)) = box14881_7_gram8_run0 := by decide +kernel

private def box14881_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram8_run0.bind (run row14881Orientation.signs 32 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b8))).map Grid.toRows)
private def box14881_7_gram8_run32 : Option (Grid 12) := box14881_7_gram8_run32Rows.map Grid.ofRows
private theorem box14881_7_gram8_run32_eq : (box14881_7_gram8_run0.bind (run row14881Orientation.signs 32 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b8)) = box14881_7_gram8_run32 := by decide +kernel

private def box14881_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram8_run32.bind (run row14881Orientation.signs 3 0x9576967596a4))).map Grid.toRows)
private def box14881_7_gram8_run64 : Option (Grid 12) := box14881_7_gram8_run64Rows.map Grid.ofRows
private theorem box14881_7_gram8_run64_eq : (box14881_7_gram8_run32.bind (run row14881Orientation.signs 3 0x9576967596a4)) = box14881_7_gram8_run64 := by decide +kernel

private theorem box14881_7_gram8_run : box14881_7_gram6_right.bind (run row14881Orientation.signs 67 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b882b5b25332b092b3b2534081321084b021b094802150819351939173507350b2b052b081408196b76397b09795b375b397838073507353b8928587b395b3b983) = box14881_7_gram8_run64 :=
  run_from_eq row14881Orientation.signs 32 35 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b882b5b25332b092b3b2534081321084b021b094802150819351939173507350b2b052b081408196b76397b09795b375b397838073507353b8928587b395b3b983 box14881_7_gram8_run0_eq (run_from_eq row14881Orientation.signs 32 3 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b8 box14881_7_gram8_run32_eq (box14881_7_gram8_run64_eq))

def box14881_7_gram8 : Tree 12 := .close 67 0x9576967596a4645354b26532b2814281432194b084b042b032b094802130321064a932b821b896b782b5b2856375b6926592b082965282b1408194b084b043b092b0213032b882b5b25332b092b3b2534081321084b021b094802150819351939173507350b2b052b081408196b76397b09795b375b397838073507353b8928587b395b3b983
private theorem box14881_7_gram8_checked : box14881_7_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram8_run (by decide +kernel)

def box14881_7_gram6 : Tree 12 := .split 0 0x0 3 11 (-107637593385328) box14881_7_gram7 box14881_7_gram8
private theorem box14881_7_gram6_checked : box14881_7_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram6_run box14881_7_gram6_left_eq box14881_7_gram6_right_eq box14881_7_gram7_checked box14881_7_gram8_checked

def box14881_7_gram4 : Tree 12 := .split 0 0x0 1 11 (73190003370005) box14881_7_gram5 box14881_7_gram6
private theorem box14881_7_gram4_checked : box14881_7_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram4_run box14881_7_gram4_left_eq box14881_7_gram4_right_eq box14881_7_gram5_checked box14881_7_gram6_checked

private def box14881_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_7_gram3_right.bind (run row14881Orientation.signs 10 0x30b1b031b081b097b1937093978387b1b397b193))).map Grid.toRows)
private def box14881_7_gram9_run0 : Option (Grid 12) := box14881_7_gram9_run0Rows.map Grid.ofRows
private theorem box14881_7_gram9_run0_eq : (box14881_7_gram3_right.bind (run row14881Orientation.signs 10 0x30b1b031b081b097b1937093978387b1b397b193)) = box14881_7_gram9_run0 := by decide +kernel

private theorem box14881_7_gram9_run : box14881_7_gram3_right.bind (run row14881Orientation.signs 10 0x30b1b031b081b097b1937093978387b1b397b193) = box14881_7_gram9_run0 :=
  box14881_7_gram9_run0_eq

def box14881_7_gram9 : Tree 12 := .close 10 0x30b1b031b081b097b1937093978387b1b397b193
private theorem box14881_7_gram9_checked : box14881_7_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_7_gram9_run (by decide +kernel)

def box14881_7_gram3 : Tree 12 := .split 0 0x0 3 11 (-88920527513106) box14881_7_gram4 box14881_7_gram9
private theorem box14881_7_gram3_checked : box14881_7_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_7_gram3_run box14881_7_gram3_left_eq box14881_7_gram3_right_eq box14881_7_gram4_checked box14881_7_gram9_checked

def box14881_7_gram1 : Tree 12 := .split 0 0x0 3 11 (-126354659257550) box14881_7_gram2 box14881_7_gram3
theorem box14881_7_gram1_checked : box14881_7_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_7_gram1_run box14881_7_gram1_left_eq box14881_7_gram1_right_eq box14881_7_gram2_checked box14881_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
