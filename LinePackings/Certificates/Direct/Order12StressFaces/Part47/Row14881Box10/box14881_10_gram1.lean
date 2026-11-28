module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.Bounds

/-! # Gram checks for row 14881 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_10_gram1_run : box14881_10_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram0_left

private def box14881_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram0_left 0 0 3 11 (-130854226645834) false).map Grid.toRows)
private def box14881_10_gram1_left : Option (Grid 12) := box14881_10_gram1_leftRows.map Grid.ofRows
private theorem box14881_10_gram1_left_eq : splitChild? row14881Orientation.signs box14881_10_gram0_left 0 0 3 11 (-130854226645834) false = box14881_10_gram1_left := by decide +kernel

private def box14881_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram0_left 0 0 3 11 (-130854226645834) true).map Grid.toRows)
private def box14881_10_gram1_right : Option (Grid 12) := box14881_10_gram1_rightRows.map Grid.ofRows
private theorem box14881_10_gram1_right_eq : splitChild? row14881Orientation.signs box14881_10_gram0_left 0 0 3 11 (-130854226645834) true = box14881_10_gram1_right := by decide +kernel

private def box14881_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram1_left.bind (run row14881Orientation.signs 32 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b09787b3b09397838073b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093))).map Grid.toRows)
private def box14881_10_gram2_run0 : Option (Grid 12) := box14881_10_gram2_run0Rows.map Grid.ofRows
private theorem box14881_10_gram2_run0_eq : (box14881_10_gram1_left.bind (run row14881Orientation.signs 32 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b09787b3b09397838073b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093)) = box14881_10_gram2_run0 := by decide +kernel

private def box14881_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram2_run0.bind (run row14881Orientation.signs 32 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b097))).map Grid.toRows)
private def box14881_10_gram2_run32 : Option (Grid 12) := box14881_10_gram2_run32Rows.map Grid.ofRows
private theorem box14881_10_gram2_run32_eq : (box14881_10_gram2_run0.bind (run row14881Orientation.signs 32 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b097)) = box14881_10_gram2_run32 := by decide +kernel

private def box14881_10_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram2_run32.bind (run row14881Orientation.signs 15 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5))).map Grid.toRows)
private def box14881_10_gram2_run64 : Option (Grid 12) := box14881_10_gram2_run64Rows.map Grid.ofRows
private theorem box14881_10_gram2_run64_eq : (box14881_10_gram2_run32.bind (run row14881Orientation.signs 15 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5)) = box14881_10_gram2_run64 := by decide +kernel

private theorem box14881_10_gram2_run : box14881_10_gram1_left.bind (run row14881Orientation.signs 79 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b09787b3b09397838073b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093) = box14881_10_gram2_run64 :=
  run_from_eq row14881Orientation.signs 32 47 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b09787b3b09397838073b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093 box14881_10_gram2_run0_eq (run_from_eq row14881Orientation.signs 32 15 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b097 box14881_10_gram2_run32_eq (box14881_10_gram2_run64_eq))

def box14881_10_gram2 : Tree 12 := .close 79 0x321032b821b882b5b285b13282b032b0b2802130321032b8b097b38782b5b28587b39783807382b021b0b980b180b25050b8b097b38782b587b3b0939783807350b2b980b25070b950b8b097b38787b3b0939783807350b2b390b980b09787b3b09397838073b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093
private theorem box14881_10_gram2_checked : box14881_10_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram2_run (by decide +kernel)

private theorem box14881_10_gram3_run : box14881_10_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram1_right

private def box14881_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram1_right 0 0 3 11 (-92532473489562) false).map Grid.toRows)
private def box14881_10_gram3_left : Option (Grid 12) := box14881_10_gram3_leftRows.map Grid.ofRows
private theorem box14881_10_gram3_left_eq : splitChild? row14881Orientation.signs box14881_10_gram1_right 0 0 3 11 (-92532473489562) false = box14881_10_gram3_left := by decide +kernel

private def box14881_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram1_right 0 0 3 11 (-92532473489562) true).map Grid.toRows)
private def box14881_10_gram3_right : Option (Grid 12) := box14881_10_gram3_rightRows.map Grid.ofRows
private theorem box14881_10_gram3_right_eq : splitChild? row14881Orientation.signs box14881_10_gram1_right 0 0 3 11 (-92532473489562) true = box14881_10_gram3_right := by decide +kernel

private theorem box14881_10_gram4_run : box14881_10_gram3_left.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram3_left :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram3_left

private def box14881_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram3_left 0 0 1 11 (68814098510247) false).map Grid.toRows)
private def box14881_10_gram4_left : Option (Grid 12) := box14881_10_gram4_leftRows.map Grid.ofRows
private theorem box14881_10_gram4_left_eq : splitChild? row14881Orientation.signs box14881_10_gram3_left 0 0 1 11 (68814098510247) false = box14881_10_gram4_left := by decide +kernel

private def box14881_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram3_left 0 0 1 11 (68814098510247) true).map Grid.toRows)
private def box14881_10_gram4_right : Option (Grid 12) := box14881_10_gram4_rightRows.map Grid.ofRows
private theorem box14881_10_gram4_right_eq : splitChild? row14881Orientation.signs box14881_10_gram3_left 0 0 1 11 (68814098510247) true = box14881_10_gram4_right := by decide +kernel

private def box14881_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram4_left.bind (run row14881Orientation.signs 9 0xb031b180b097b987b387978387b1b081b041))).map Grid.toRows)
private def box14881_10_gram5_run0 : Option (Grid 12) := box14881_10_gram5_run0Rows.map Grid.ofRows
private theorem box14881_10_gram5_run0_eq : (box14881_10_gram4_left.bind (run row14881Orientation.signs 9 0xb031b180b097b987b387978387b1b081b041)) = box14881_10_gram5_run0 := by decide +kernel

private theorem box14881_10_gram5_run : box14881_10_gram4_left.bind (run row14881Orientation.signs 9 0xb031b180b097b987b387978387b1b081b041) = box14881_10_gram5_run0 :=
  box14881_10_gram5_run0_eq

def box14881_10_gram5 : Tree 12 := .close 9 0xb031b180b097b987b387978387b1b081b041
private theorem box14881_10_gram5_checked : box14881_10_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram5_run (by decide +kernel)

private theorem box14881_10_gram6_run : box14881_10_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram4_right

private def box14881_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram4_right 0 0 3 11 (-111693350067698) false).map Grid.toRows)
private def box14881_10_gram6_left : Option (Grid 12) := box14881_10_gram6_leftRows.map Grid.ofRows
private theorem box14881_10_gram6_left_eq : splitChild? row14881Orientation.signs box14881_10_gram4_right 0 0 3 11 (-111693350067698) false = box14881_10_gram6_left := by decide +kernel

private def box14881_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram4_right 0 0 3 11 (-111693350067698) true).map Grid.toRows)
private def box14881_10_gram6_right : Option (Grid 12) := box14881_10_gram6_rightRows.map Grid.ofRows
private theorem box14881_10_gram6_right_eq : splitChild? row14881Orientation.signs box14881_10_gram4_right 0 0 3 11 (-111693350067698) true = box14881_10_gram6_right := by decide +kernel

private def box14881_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram6_left.bind (run row14881Orientation.signs 32 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b25342b032b0b250321050b2b052408184b021b0b250213032106397b09795b39783708381738073507350b221b070b975b853b896b797b387b392b3b093b983b073))).map Grid.toRows)
private def box14881_10_gram7_run0 : Option (Grid 12) := box14881_10_gram7_run0Rows.map Grid.ofRows
private theorem box14881_10_gram7_run0_eq : (box14881_10_gram6_left.bind (run row14881Orientation.signs 32 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b25342b032b0b250321050b2b052408184b021b0b250213032106397b09795b39783708381738073507350b221b070b975b853b896b797b387b392b3b093b983b073)) = box14881_10_gram7_run0 := by decide +kernel

private def box14881_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram7_run0.bind (run row14881Orientation.signs 32 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b253))).map Grid.toRows)
private def box14881_10_gram7_run32 : Option (Grid 12) := box14881_10_gram7_run32Rows.map Grid.ofRows
private theorem box14881_10_gram7_run32_eq : (box14881_10_gram7_run0.bind (run row14881Orientation.signs 32 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b253)) = box14881_10_gram7_run32 := by decide +kernel

private def box14881_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram7_run32.bind (run row14881Orientation.signs 7 0x90766095967596a4645354b243b2))).map Grid.toRows)
private def box14881_10_gram7_run64 : Option (Grid 12) := box14881_10_gram7_run64Rows.map Grid.ofRows
private theorem box14881_10_gram7_run64_eq : (box14881_10_gram7_run32.bind (run row14881Orientation.signs 7 0x90766095967596a4645354b243b2)) = box14881_10_gram7_run64 := by decide +kernel

private theorem box14881_10_gram7_run : box14881_10_gram6_left.bind (run row14881Orientation.signs 71 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b25342b032b0b250321050b2b052408184b021b0b250213032106397b09795b39783708381738073507350b221b070b975b853b896b797b387b392b3b093b983b073) = box14881_10_gram7_run64 :=
  run_from_eq row14881Orientation.signs 32 39 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b25342b032b0b250321050b2b052408184b021b0b250213032106397b09795b39783708381738073507350b221b070b975b853b896b797b387b392b3b093b983b073 box14881_10_gram7_run0_eq (run_from_eq row14881Orientation.signs 32 7 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b253 box14881_10_gram7_run32_eq (box14881_10_gram7_run64_eq))

def box14881_10_gram7 : Tree 12 := .close 71 0x90766095967596a4645354b243b250b26372607295326532703294807230423072b932b850b882b5b285637592b390b343b26592b0829652408184b092b082b032b0b2809280428032b882b5b25342b032b0b250321050b2b052408184b021b0b250213032106397b09795b39783708381738073507350b221b070b975b853b896b797b387b392b3b093b983b073
private theorem box14881_10_gram7_checked : box14881_10_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram7_run (by decide +kernel)

private def box14881_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram6_right.bind (run row14881Orientation.signs 11 0xb08196b7b09770939783807353b8928587b395b3b983))).map Grid.toRows)
private def box14881_10_gram8_run0 : Option (Grid 12) := box14881_10_gram8_run0Rows.map Grid.ofRows
private theorem box14881_10_gram8_run0_eq : (box14881_10_gram6_right.bind (run row14881Orientation.signs 11 0xb08196b7b09770939783807353b8928587b395b3b983)) = box14881_10_gram8_run0 := by decide +kernel

private theorem box14881_10_gram8_run : box14881_10_gram6_right.bind (run row14881Orientation.signs 11 0xb08196b7b09770939783807353b8928587b395b3b983) = box14881_10_gram8_run0 :=
  box14881_10_gram8_run0_eq

private def box14881_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram8_run0 0 0 1 11 (85458961552176) false).map Grid.toRows)
private def box14881_10_gram8_left : Option (Grid 12) := box14881_10_gram8_leftRows.map Grid.ofRows
private theorem box14881_10_gram8_left_eq : splitChild? row14881Orientation.signs box14881_10_gram8_run0 0 0 1 11 (85458961552176) false = box14881_10_gram8_left := by decide +kernel

private def box14881_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram8_run0 0 0 1 11 (85458961552176) true).map Grid.toRows)
private def box14881_10_gram8_right : Option (Grid 12) := box14881_10_gram8_rightRows.map Grid.ofRows
private theorem box14881_10_gram8_right_eq : splitChild? row14881Orientation.signs box14881_10_gram8_run0 0 0 1 11 (85458961552176) true = box14881_10_gram8_right := by decide +kernel

private def box14881_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_10_gram9_run0 : Option (Grid 12) := box14881_10_gram9_run0Rows.map Grid.ofRows
private theorem box14881_10_gram9_run0_eq : (box14881_10_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_10_gram9_run0 := by decide +kernel

private theorem box14881_10_gram9_run : box14881_10_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_10_gram9_run0 :=
  box14881_10_gram9_run0_eq

def box14881_10_gram9 : Tree 12 := .close 2 0xb081b031
private theorem box14881_10_gram9_checked : box14881_10_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram9_run (by decide +kernel)

private def box14881_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram8_right.bind (run row14881Orientation.signs 32 0x643242b14381432184b042b032b0213064a932b821b896b782b5b2856375b65343b281b2b082653282b1408194b032b0213032b882b5b2856375653282b132b0213032b863b782b5b253b69292b032b032b882b5b253659292b032b092b3b253321021b0))).map Grid.toRows)
private def box14881_10_gram10_run0 : Option (Grid 12) := box14881_10_gram10_run0Rows.map Grid.ofRows
private theorem box14881_10_gram10_run0_eq : (box14881_10_gram8_right.bind (run row14881Orientation.signs 32 0x643242b14381432184b042b032b0213064a932b821b896b782b5b2856375b65343b281b2b082653282b1408194b032b0213032b882b5b2856375653282b132b0213032b863b782b5b253b69292b032b032b882b5b253659292b032b092b3b253321021b0)) = box14881_10_gram10_run0 := by decide +kernel

private def box14881_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram10_run0.bind (run row14881Orientation.signs 18 0x643242b14381432184b042b032b0213064a932b821b896b782b5b2856375b65343b281b2))).map Grid.toRows)
private def box14881_10_gram10_run32 : Option (Grid 12) := box14881_10_gram10_run32Rows.map Grid.ofRows
private theorem box14881_10_gram10_run32_eq : (box14881_10_gram10_run0.bind (run row14881Orientation.signs 18 0x643242b14381432184b042b032b0213064a932b821b896b782b5b2856375b65343b281b2)) = box14881_10_gram10_run32 := by decide +kernel

private theorem box14881_10_gram10_run : box14881_10_gram8_right.bind (run row14881Orientation.signs 50 0x643242b14381432184b042b032b0213064a932b821b896b782b5b2856375b65343b281b2b082653282b1408194b032b0213032b882b5b2856375653282b132b0213032b863b782b5b253b69292b032b032b882b5b253659292b032b092b3b253321021b0) = box14881_10_gram10_run32 :=
  run_from_eq row14881Orientation.signs 32 18 0x643242b14381432184b042b032b0213064a932b821b896b782b5b2856375b65343b281b2b082653282b1408194b032b0213032b882b5b2856375653282b132b0213032b863b782b5b253b69292b032b032b882b5b253659292b032b092b3b253321021b0 box14881_10_gram10_run0_eq (box14881_10_gram10_run32_eq)

def box14881_10_gram10 : Tree 12 := .close 50 0x643242b14381432184b042b032b0213064a932b821b896b782b5b2856375b65343b281b2b082653282b1408194b032b0213032b882b5b2856375653282b132b0213032b863b782b5b253b69292b032b032b882b5b253659292b032b092b3b253321021b0
private theorem box14881_10_gram10_checked : box14881_10_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram10_run (by decide +kernel)

def box14881_10_gram8 : Tree 12 := .split 11 0xb08196b7b09770939783807353b8928587b395b3b983 1 11 (85458961552176) box14881_10_gram9 box14881_10_gram10
private theorem box14881_10_gram8_checked : box14881_10_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram8_run box14881_10_gram8_left_eq box14881_10_gram8_right_eq box14881_10_gram9_checked box14881_10_gram10_checked

def box14881_10_gram6 : Tree 12 := .split 0 0x0 3 11 (-111693350067698) box14881_10_gram7 box14881_10_gram8
private theorem box14881_10_gram6_checked : box14881_10_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram6_run box14881_10_gram6_left_eq box14881_10_gram6_right_eq box14881_10_gram7_checked box14881_10_gram8_checked

def box14881_10_gram4 : Tree 12 := .split 0 0x0 1 11 (68814098510247) box14881_10_gram5 box14881_10_gram6
private theorem box14881_10_gram4_checked : box14881_10_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram4_run box14881_10_gram4_left_eq box14881_10_gram4_right_eq box14881_10_gram5_checked box14881_10_gram6_checked

private def box14881_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram3_right.bind (run row14881Orientation.signs 6 0xb193b983b397978387b1b193))).map Grid.toRows)
private def box14881_10_gram11_run0 : Option (Grid 12) := box14881_10_gram11_run0Rows.map Grid.ofRows
private theorem box14881_10_gram11_run0_eq : (box14881_10_gram3_right.bind (run row14881Orientation.signs 6 0xb193b983b397978387b1b193)) = box14881_10_gram11_run0 := by decide +kernel

private theorem box14881_10_gram11_run : box14881_10_gram3_right.bind (run row14881Orientation.signs 6 0xb193b983b397978387b1b193) = box14881_10_gram11_run0 :=
  box14881_10_gram11_run0_eq

private def box14881_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram11_run0 0 0 3 11 (-77302867680593) false).map Grid.toRows)
private def box14881_10_gram11_left : Option (Grid 12) := box14881_10_gram11_leftRows.map Grid.ofRows
private theorem box14881_10_gram11_left_eq : splitChild? row14881Orientation.signs box14881_10_gram11_run0 0 0 3 11 (-77302867680593) false = box14881_10_gram11_left := by decide +kernel

private def box14881_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram11_run0 0 0 3 11 (-77302867680593) true).map Grid.toRows)
private def box14881_10_gram11_right : Option (Grid 12) := box14881_10_gram11_rightRows.map Grid.ofRows
private theorem box14881_10_gram11_right_eq : splitChild? row14881Orientation.signs box14881_10_gram11_run0 0 0 3 11 (-77302867680593) true = box14881_10_gram11_right := by decide +kernel

private def box14881_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram11_left.bind (run row14881Orientation.signs 5 0xb87387b187b381b371b3))).map Grid.toRows)
private def box14881_10_gram12_run0 : Option (Grid 12) := box14881_10_gram12_run0Rows.map Grid.ofRows
private theorem box14881_10_gram12_run0_eq : (box14881_10_gram11_left.bind (run row14881Orientation.signs 5 0xb87387b187b381b371b3)) = box14881_10_gram12_run0 := by decide +kernel

private theorem box14881_10_gram12_run : box14881_10_gram11_left.bind (run row14881Orientation.signs 5 0xb87387b187b381b371b3) = box14881_10_gram12_run0 :=
  box14881_10_gram12_run0_eq

def box14881_10_gram12 : Tree 12 := .close 5 0xb87387b187b381b371b3
private theorem box14881_10_gram12_checked : box14881_10_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram12_run (by decide +kernel)

private def box14881_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram11_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031))).map Grid.toRows)
private def box14881_10_gram13_run0 : Option (Grid 12) := box14881_10_gram13_run0Rows.map Grid.ofRows
private theorem box14881_10_gram13_run0_eq : (box14881_10_gram11_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031)) = box14881_10_gram13_run0 := by decide +kernel

private theorem box14881_10_gram13_run : box14881_10_gram11_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031) = box14881_10_gram13_run0 :=
  box14881_10_gram13_run0_eq

def box14881_10_gram13 : Tree 12 := .close 4 0x807380b170b1b031
private theorem box14881_10_gram13_checked : box14881_10_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram13_run (by decide +kernel)

def box14881_10_gram11 : Tree 12 := .split 6 0xb193b983b397978387b1b193 3 11 (-77302867680593) box14881_10_gram12 box14881_10_gram13
private theorem box14881_10_gram11_checked : box14881_10_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram11_run box14881_10_gram11_left_eq box14881_10_gram11_right_eq box14881_10_gram12_checked box14881_10_gram13_checked

def box14881_10_gram3 : Tree 12 := .split 0 0x0 3 11 (-92532473489562) box14881_10_gram4 box14881_10_gram11
private theorem box14881_10_gram3_checked : box14881_10_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram3_run box14881_10_gram3_left_eq box14881_10_gram3_right_eq box14881_10_gram4_checked box14881_10_gram11_checked

def box14881_10_gram1 : Tree 12 := .split 0 0x0 3 11 (-130854226645834) box14881_10_gram2 box14881_10_gram3
theorem box14881_10_gram1_checked : box14881_10_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram1_run box14881_10_gram1_left_eq box14881_10_gram1_right_eq box14881_10_gram2_checked box14881_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
