module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box06.Bounds

/-! # Gram checks for row 14881 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_6_gram1_run : box14881_6_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_6_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_6_gram0_left

private def box14881_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram0_left 0 0 3 11 (-124933345063102) false).map Grid.toRows)
private def box14881_6_gram1_left : Option (Grid 12) := box14881_6_gram1_leftRows.map Grid.ofRows
private theorem box14881_6_gram1_left_eq : splitChild? row14881Orientation.signs box14881_6_gram0_left 0 0 3 11 (-124933345063102) false = box14881_6_gram1_left := by decide +kernel

private def box14881_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram0_left 0 0 3 11 (-124933345063102) true).map Grid.toRows)
private def box14881_6_gram1_right : Option (Grid 12) := box14881_6_gram1_rightRows.map Grid.ofRows
private theorem box14881_6_gram1_right_eq : splitChild? row14881Orientation.signs box14881_6_gram0_left 0 0 3 11 (-124933345063102) true = box14881_6_gram1_right := by decide +kernel

private def box14881_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram1_left.bind (run row14881Orientation.signs 32 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b287b1408184b043b0b390b980b18070b9b09787b3b093b390b980b097b093b98070b9b093))).map Grid.toRows)
private def box14881_6_gram2_run0 : Option (Grid 12) := box14881_6_gram2_run0Rows.map Grid.ofRows
private theorem box14881_6_gram2_run0_eq : (box14881_6_gram1_left.bind (run row14881Orientation.signs 32 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b287b1408184b043b0b390b980b18070b9b09787b3b093b390b980b097b093b98070b9b093)) = box14881_6_gram2_run0 := by decide +kernel

private def box14881_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram2_run0.bind (run row14881Orientation.signs 32 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b9))).map Grid.toRows)
private def box14881_6_gram2_run32 : Option (Grid 12) := box14881_6_gram2_run32Rows.map Grid.ofRows
private theorem box14881_6_gram2_run32_eq : (box14881_6_gram2_run0.bind (run row14881Orientation.signs 32 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b9)) = box14881_6_gram2_run32 := by decide +kernel

private def box14881_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram2_run32.bind (run row14881Orientation.signs 18 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b387))).map Grid.toRows)
private def box14881_6_gram2_run64 : Option (Grid 12) := box14881_6_gram2_run64Rows.map Grid.ofRows
private theorem box14881_6_gram2_run64_eq : (box14881_6_gram2_run32.bind (run row14881Orientation.signs 18 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b387)) = box14881_6_gram2_run64 := by decide +kernel

private theorem box14881_6_gram2_run : box14881_6_gram1_left.bind (run row14881Orientation.signs 82 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b287b1408184b043b0b390b980b18070b9b09787b3b093b390b980b097b093b98070b9b093) = box14881_6_gram2_run64 :=
  run_from_eq row14881Orientation.signs 32 50 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b287b1408184b043b0b390b980b18070b9b09787b3b093b390b980b097b093b98070b9b093 box14881_6_gram2_run0_eq (run_from_eq row14881Orientation.signs 32 18 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b9 box14881_6_gram2_run32_eq (box14881_6_gram2_run64_eq))

def box14881_6_gram2 : Tree 12 := .close 82 0x20b882b5b285b093804343b2b281408184b082b0b980b28042302130432032b8b097b38782b5b2858193b093978391738073408184b082b042b0b980b250324070b950b8b09782b587b38193b09397839173807350b2408184b042b0b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b287b1408184b043b0b390b980b18070b9b09787b3b093b390b980b097b093b98070b9b093
private theorem box14881_6_gram2_checked : box14881_6_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_6_gram2_run (by decide +kernel)

private theorem box14881_6_gram3_run : box14881_6_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_6_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_6_gram1_right

private def box14881_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram1_right 0 0 3 11 (-87757123478013) false).map Grid.toRows)
private def box14881_6_gram3_left : Option (Grid 12) := box14881_6_gram3_leftRows.map Grid.ofRows
private theorem box14881_6_gram3_left_eq : splitChild? row14881Orientation.signs box14881_6_gram1_right 0 0 3 11 (-87757123478013) false = box14881_6_gram3_left := by decide +kernel

private def box14881_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram1_right 0 0 3 11 (-87757123478013) true).map Grid.toRows)
private def box14881_6_gram3_right : Option (Grid 12) := box14881_6_gram3_rightRows.map Grid.ofRows
private theorem box14881_6_gram3_right_eq : splitChild? row14881Orientation.signs box14881_6_gram1_right 0 0 3 11 (-87757123478013) true = box14881_6_gram3_right := by decide +kernel

private theorem box14881_6_gram4_run : box14881_6_gram3_left.bind (run row14881Orientation.signs 0 0x0) = box14881_6_gram3_left :=
  run_from_zero row14881Orientation.signs 0 box14881_6_gram3_left

private def box14881_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram3_left 0 0 1 11 (74992117926874) false).map Grid.toRows)
private def box14881_6_gram4_left : Option (Grid 12) := box14881_6_gram4_leftRows.map Grid.ofRows
private theorem box14881_6_gram4_left_eq : splitChild? row14881Orientation.signs box14881_6_gram3_left 0 0 1 11 (74992117926874) false = box14881_6_gram4_left := by decide +kernel

private def box14881_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram3_left 0 0 1 11 (74992117926874) true).map Grid.toRows)
private def box14881_6_gram4_right : Option (Grid 12) := box14881_6_gram4_rightRows.map Grid.ofRows
private theorem box14881_6_gram4_right_eq : splitChild? row14881Orientation.signs box14881_6_gram3_left 0 0 1 11 (74992117926874) true = box14881_6_gram4_right := by decide +kernel

private def box14881_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram4_left.bind (run row14881Orientation.signs 10 0x753075b853b850b8b387807350b287b1b081b041))).map Grid.toRows)
private def box14881_6_gram5_run0 : Option (Grid 12) := box14881_6_gram5_run0Rows.map Grid.ofRows
private theorem box14881_6_gram5_run0_eq : (box14881_6_gram4_left.bind (run row14881Orientation.signs 10 0x753075b853b850b8b387807350b287b1b081b041)) = box14881_6_gram5_run0 := by decide +kernel

private theorem box14881_6_gram5_run : box14881_6_gram4_left.bind (run row14881Orientation.signs 10 0x753075b853b850b8b387807350b287b1b081b041) = box14881_6_gram5_run0 :=
  box14881_6_gram5_run0_eq

def box14881_6_gram5 : Tree 12 := .close 10 0x753075b853b850b8b387807350b287b1b081b041
private theorem box14881_6_gram5_checked : box14881_6_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_6_gram5_run (by decide +kernel)

private theorem box14881_6_gram6_run : box14881_6_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_6_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_6_gram4_right

private def box14881_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram4_right 0 0 3 11 (-106345234270558) false).map Grid.toRows)
private def box14881_6_gram6_left : Option (Grid 12) := box14881_6_gram6_leftRows.map Grid.ofRows
private theorem box14881_6_gram6_left_eq : splitChild? row14881Orientation.signs box14881_6_gram4_right 0 0 3 11 (-106345234270558) false = box14881_6_gram6_left := by decide +kernel

private def box14881_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram4_right 0 0 3 11 (-106345234270558) true).map Grid.toRows)
private def box14881_6_gram6_right : Option (Grid 12) := box14881_6_gram6_rightRows.map Grid.ofRows
private theorem box14881_6_gram6_right_eq : splitChild? row14881Orientation.signs box14881_6_gram4_right 0 0 3 11 (-106345234270558) true = box14881_6_gram6_right := by decide +kernel

private def box14881_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram6_left.bind (run row14881Orientation.signs 21 0x312032b882b521b5b28582b0b250513051b850b8b05350b2b052b0838073507375b853b887b3b093b983))).map Grid.toRows)
private def box14881_6_gram7_run0 : Option (Grid 12) := box14881_6_gram7_run0Rows.map Grid.ofRows
private theorem box14881_6_gram7_run0_eq : (box14881_6_gram6_left.bind (run row14881Orientation.signs 21 0x312032b882b521b5b28582b0b250513051b850b8b05350b2b052b0838073507375b853b887b3b093b983)) = box14881_6_gram7_run0 := by decide +kernel

private theorem box14881_6_gram7_run : box14881_6_gram6_left.bind (run row14881Orientation.signs 21 0x312032b882b521b5b28582b0b250513051b850b8b05350b2b052b0838073507375b853b887b3b093b983) = box14881_6_gram7_run0 :=
  box14881_6_gram7_run0_eq

def box14881_6_gram7 : Tree 12 := .close 21 0x312032b882b521b5b28582b0b250513051b850b8b05350b2b052b0838073507375b853b887b3b093b983
private theorem box14881_6_gram7_checked : box14881_6_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_6_gram7_run (by decide +kernel)

private def box14881_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram6_right.bind (run row14881Orientation.signs 8 0xb052b081b09797838073507353b887b3))).map Grid.toRows)
private def box14881_6_gram8_run0 : Option (Grid 12) := box14881_6_gram8_run0Rows.map Grid.ofRows
private theorem box14881_6_gram8_run0_eq : (box14881_6_gram6_right.bind (run row14881Orientation.signs 8 0xb052b081b09797838073507353b887b3)) = box14881_6_gram8_run0 := by decide +kernel

private theorem box14881_6_gram8_run : box14881_6_gram6_right.bind (run row14881Orientation.signs 8 0xb052b081b09797838073507353b887b3) = box14881_6_gram8_run0 :=
  box14881_6_gram8_run0_eq

private def box14881_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram8_run0 0 0 1 11 (90520490967528) false).map Grid.toRows)
private def box14881_6_gram8_left : Option (Grid 12) := box14881_6_gram8_leftRows.map Grid.ofRows
private theorem box14881_6_gram8_left_eq : splitChild? row14881Orientation.signs box14881_6_gram8_run0 0 0 1 11 (90520490967528) false = box14881_6_gram8_left := by decide +kernel

private def box14881_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_6_gram8_run0 0 0 1 11 (90520490967528) true).map Grid.toRows)
private def box14881_6_gram8_right : Option (Grid 12) := box14881_6_gram8_rightRows.map Grid.ofRows
private theorem box14881_6_gram8_right_eq : splitChild? row14881Orientation.signs box14881_6_gram8_run0 0 0 1 11 (90520490967528) true = box14881_6_gram8_right := by decide +kernel

private def box14881_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_6_gram9_run0 : Option (Grid 12) := box14881_6_gram9_run0Rows.map Grid.ofRows
private theorem box14881_6_gram9_run0_eq : (box14881_6_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_6_gram9_run0 := by decide +kernel

private theorem box14881_6_gram9_run : box14881_6_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_6_gram9_run0 :=
  box14881_6_gram9_run0_eq

def box14881_6_gram9 : Tree 12 := .close 2 0xb081b031
private theorem box14881_6_gram9_checked : box14881_6_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_6_gram9_run (by decide +kernel)

private def box14881_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram8_right.bind (run row14881Orientation.signs 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0))).map Grid.toRows)
private def box14881_6_gram10_run0 : Option (Grid 12) := box14881_6_gram10_run0Rows.map Grid.ofRows
private theorem box14881_6_gram10_run0_eq : (box14881_6_gram8_right.bind (run row14881Orientation.signs 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0)) = box14881_6_gram10_run0 := by decide +kernel

private theorem box14881_6_gram10_run : box14881_6_gram8_right.bind (run row14881Orientation.signs 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0) = box14881_6_gram10_run0 :=
  box14881_6_gram10_run0_eq

def box14881_6_gram10 : Tree 12 := .close 14 0x312032b821b882b5b28582b1213032b882b5b25332b0b253321021b0
private theorem box14881_6_gram10_checked : box14881_6_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box14881_6_gram10_run (by decide +kernel)

def box14881_6_gram8 : Tree 12 := .split 8 0xb052b081b09797838073507353b887b3 1 11 (90520490967528) box14881_6_gram9 box14881_6_gram10
private theorem box14881_6_gram8_checked : box14881_6_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_6_gram8_run box14881_6_gram8_left_eq box14881_6_gram8_right_eq box14881_6_gram9_checked box14881_6_gram10_checked

def box14881_6_gram6 : Tree 12 := .split 0 0x0 3 11 (-106345234270558) box14881_6_gram7 box14881_6_gram8
private theorem box14881_6_gram6_checked : box14881_6_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_6_gram6_run box14881_6_gram6_left_eq box14881_6_gram6_right_eq box14881_6_gram7_checked box14881_6_gram8_checked

def box14881_6_gram4 : Tree 12 := .split 0 0x0 1 11 (74992117926874) box14881_6_gram5 box14881_6_gram6
private theorem box14881_6_gram4_checked : box14881_6_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_6_gram4_run box14881_6_gram4_left_eq box14881_6_gram4_right_eq box14881_6_gram5_checked box14881_6_gram6_checked

private def box14881_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_6_gram3_right.bind (run row14881Orientation.signs 19 0xb031b397b09790b3b193b98397839173b081b397b09787b3b1937093978387b1b39787b3b193))).map Grid.toRows)
private def box14881_6_gram11_run0 : Option (Grid 12) := box14881_6_gram11_run0Rows.map Grid.ofRows
private theorem box14881_6_gram11_run0_eq : (box14881_6_gram3_right.bind (run row14881Orientation.signs 19 0xb031b397b09790b3b193b98397839173b081b397b09787b3b1937093978387b1b39787b3b193)) = box14881_6_gram11_run0 := by decide +kernel

private theorem box14881_6_gram11_run : box14881_6_gram3_right.bind (run row14881Orientation.signs 19 0xb031b397b09790b3b193b98397839173b081b397b09787b3b1937093978387b1b39787b3b193) = box14881_6_gram11_run0 :=
  box14881_6_gram11_run0_eq

def box14881_6_gram11 : Tree 12 := .close 19 0xb031b397b09790b3b193b98397839173b081b397b09787b3b1937093978387b1b39787b3b193
private theorem box14881_6_gram11_checked : box14881_6_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_6_gram11_run (by decide +kernel)

def box14881_6_gram3 : Tree 12 := .split 0 0x0 3 11 (-87757123478013) box14881_6_gram4 box14881_6_gram11
private theorem box14881_6_gram3_checked : box14881_6_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_6_gram3_run box14881_6_gram3_left_eq box14881_6_gram3_right_eq box14881_6_gram4_checked box14881_6_gram11_checked

def box14881_6_gram1 : Tree 12 := .split 0 0x0 3 11 (-124933345063102) box14881_6_gram2 box14881_6_gram3
theorem box14881_6_gram1_checked : box14881_6_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_6_gram1_run box14881_6_gram1_left_eq box14881_6_gram1_right_eq box14881_6_gram2_checked box14881_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
