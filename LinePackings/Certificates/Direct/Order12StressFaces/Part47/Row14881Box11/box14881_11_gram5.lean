module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

/-! # Gram checks for row 14881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_11_gram5_run : box14881_11_gram4_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram4_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram4_left

private def box14881_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram4_left 0 0 3 11 (-93396402134247) false).map Grid.toRows)
private def box14881_11_gram5_left : Option (Grid 12) := box14881_11_gram5_leftRows.map Grid.ofRows
private theorem box14881_11_gram5_left_eq : splitChild? row14881Orientation.signs box14881_11_gram4_left 0 0 3 11 (-93396402134247) false = box14881_11_gram5_left := by decide +kernel

private def box14881_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram4_left 0 0 3 11 (-93396402134247) true).map Grid.toRows)
private def box14881_11_gram5_right : Option (Grid 12) := box14881_11_gram5_rightRows.map Grid.ofRows
private theorem box14881_11_gram5_right_eq : splitChild? row14881Orientation.signs box14881_11_gram4_left 0 0 3 11 (-93396402134247) true = box14881_11_gram5_right := by decide +kernel

private theorem box14881_11_gram6_run : box14881_11_gram5_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram5_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram5_left

private def box14881_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram5_left 0 0 1 11 (67435321040999) false).map Grid.toRows)
private def box14881_11_gram6_left : Option (Grid 12) := box14881_11_gram6_leftRows.map Grid.ofRows
private theorem box14881_11_gram6_left_eq : splitChild? row14881Orientation.signs box14881_11_gram5_left 0 0 1 11 (67435321040999) false = box14881_11_gram6_left := by decide +kernel

private def box14881_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram5_left 0 0 1 11 (67435321040999) true).map Grid.toRows)
private def box14881_11_gram6_right : Option (Grid 12) := box14881_11_gram6_rightRows.map Grid.ofRows
private theorem box14881_11_gram6_right_eq : splitChild? row14881Orientation.signs box14881_11_gram5_left 0 0 1 11 (67435321040999) true = box14881_11_gram6_right := by decide +kernel

private def box14881_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram6_left.bind (run row14881Orientation.signs 9 0xb031b130b097b987b387978387b1b081b041))).map Grid.toRows)
private def box14881_11_gram7_run0 : Option (Grid 12) := box14881_11_gram7_run0Rows.map Grid.ofRows
private theorem box14881_11_gram7_run0_eq : (box14881_11_gram6_left.bind (run row14881Orientation.signs 9 0xb031b130b097b987b387978387b1b081b041)) = box14881_11_gram7_run0 := by decide +kernel

private theorem box14881_11_gram7_run : box14881_11_gram6_left.bind (run row14881Orientation.signs 9 0xb031b130b097b987b387978387b1b081b041) = box14881_11_gram7_run0 :=
  box14881_11_gram7_run0_eq

def box14881_11_gram7 : Tree 12 := .close 9 0xb031b130b097b987b387978387b1b081b041
private theorem box14881_11_gram7_checked : box14881_11_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram7_run (by decide +kernel)

private theorem box14881_11_gram8_run : box14881_11_gram6_right.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram6_right :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram6_right

private def box14881_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram6_right 0 0 3 11 (-112533854115491) false).map Grid.toRows)
private def box14881_11_gram8_left : Option (Grid 12) := box14881_11_gram8_leftRows.map Grid.ofRows
private theorem box14881_11_gram8_left_eq : splitChild? row14881Orientation.signs box14881_11_gram6_right 0 0 3 11 (-112533854115491) false = box14881_11_gram8_left := by decide +kernel

private def box14881_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram6_right 0 0 3 11 (-112533854115491) true).map Grid.toRows)
private def box14881_11_gram8_right : Option (Grid 12) := box14881_11_gram8_rightRows.map Grid.ofRows
private theorem box14881_11_gram8_right_eq : splitChild? row14881Orientation.signs box14881_11_gram6_right 0 0 3 11 (-112533854115491) true = box14881_11_gram8_right := by decide +kernel

private def box14881_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram8_left.bind (run row14881Orientation.signs 32 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b032b032b882b5b253408184b0b25092303210b052408184b021b0215051b86397b09795b39783817351738073507350b270b975b853b896b797b387b3b093b983))).map Grid.toRows)
private def box14881_11_gram9_run0 : Option (Grid 12) := box14881_11_gram9_run0Rows.map Grid.ofRows
private theorem box14881_11_gram9_run0_eq : (box14881_11_gram8_left.bind (run row14881Orientation.signs 32 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b032b032b882b5b253408184b0b25092303210b052408184b021b0215051b86397b09795b39783817351738073507350b270b975b853b896b797b387b3b093b983)) = box14881_11_gram9_run0 := by decide +kernel

private def box14881_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram9_run0.bind (run row14881Orientation.signs 32 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b0))).map Grid.toRows)
private def box14881_11_gram9_run32 : Option (Grid 12) := box14881_11_gram9_run32Rows.map Grid.ofRows
private theorem box14881_11_gram9_run32_eq : (box14881_11_gram9_run0.bind (run row14881Orientation.signs 32 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b0)) = box14881_11_gram9_run32 := by decide +kernel

private def box14881_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram9_run32.bind (run row14881Orientation.signs 10 0x436263424281432184b032b04230213032b964a9))).map Grid.toRows)
private def box14881_11_gram9_run64 : Option (Grid 12) := box14881_11_gram9_run64Rows.map Grid.ofRows
private theorem box14881_11_gram9_run64_eq : (box14881_11_gram9_run32.bind (run row14881Orientation.signs 10 0x436263424281432184b032b04230213032b964a9)) = box14881_11_gram9_run64 := by decide +kernel

private theorem box14881_11_gram9_run : box14881_11_gram8_left.bind (run row14881Orientation.signs 74 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b032b032b882b5b253408184b0b25092303210b052408184b021b0215051b86397b09795b39783817351738073507350b270b975b853b896b797b387b3b093b983) = box14881_11_gram9_run64 :=
  run_from_eq row14881Orientation.signs 32 42 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b032b032b882b5b253408184b0b25092303210b052408184b021b0215051b86397b09795b39783817351738073507350b270b975b853b896b797b387b3b093b983 box14881_11_gram9_run0_eq (run_from_eq row14881Orientation.signs 32 10 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b0 box14881_11_gram9_run32_eq (box14881_11_gram9_run64_eq))

def box14881_11_gram9 : Tree 12 := .close 74 0x436263424281432184b032b04230213032b964a932b821b896b782b5b2859675637592b343b281b2b692b082653282b1b281408194b084b092b042b032b09480213032b882b5b28592b36592408184b092b082b032b032b882b5b253408184b0b25092303210b052408184b021b0215051b86397b09795b39783817351738073507350b270b975b853b896b797b387b3b093b983
private theorem box14881_11_gram9_checked : box14881_11_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram9_run (by decide +kernel)

private def box14881_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram8_right.bind (run row14881Orientation.signs 17 0xb0814081948081939173408196b7b09775b370939783807353b8928587b395b3b983))).map Grid.toRows)
private def box14881_11_gram10_run0 : Option (Grid 12) := box14881_11_gram10_run0Rows.map Grid.ofRows
private theorem box14881_11_gram10_run0_eq : (box14881_11_gram8_right.bind (run row14881Orientation.signs 17 0xb0814081948081939173408196b7b09775b370939783807353b8928587b395b3b983)) = box14881_11_gram10_run0 := by decide +kernel

private theorem box14881_11_gram10_run : box14881_11_gram8_right.bind (run row14881Orientation.signs 17 0xb0814081948081939173408196b7b09775b370939783807353b8928587b395b3b983) = box14881_11_gram10_run0 :=
  box14881_11_gram10_run0_eq

private def box14881_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram10_run0 0 0 1 11 (84368445979552) false).map Grid.toRows)
private def box14881_11_gram10_left : Option (Grid 12) := box14881_11_gram10_leftRows.map Grid.ofRows
private theorem box14881_11_gram10_left_eq : splitChild? row14881Orientation.signs box14881_11_gram10_run0 0 0 1 11 (84368445979552) false = box14881_11_gram10_left := by decide +kernel

private def box14881_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram10_run0 0 0 1 11 (84368445979552) true).map Grid.toRows)
private def box14881_11_gram10_right : Option (Grid 12) := box14881_11_gram10_rightRows.map Grid.ofRows
private theorem box14881_11_gram10_right_eq : splitChild? row14881Orientation.signs box14881_11_gram10_run0 0 0 1 11 (84368445979552) true = box14881_11_gram10_right := by decide +kernel

private def box14881_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram10_left.bind (run row14881Orientation.signs 5 0xb031b097978387b1b081))).map Grid.toRows)
private def box14881_11_gram11_run0 : Option (Grid 12) := box14881_11_gram11_run0Rows.map Grid.ofRows
private theorem box14881_11_gram11_run0_eq : (box14881_11_gram10_left.bind (run row14881Orientation.signs 5 0xb031b097978387b1b081)) = box14881_11_gram11_run0 := by decide +kernel

private theorem box14881_11_gram11_run : box14881_11_gram10_left.bind (run row14881Orientation.signs 5 0xb031b097978387b1b081) = box14881_11_gram11_run0 :=
  box14881_11_gram11_run0_eq

def box14881_11_gram11 : Tree 12 := .close 5 0xb031b097978387b1b081
private theorem box14881_11_gram11_checked : box14881_11_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram11_run (by decide +kernel)

private def box14881_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram10_right.bind (run row14881Orientation.signs 32 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b082653282b142b142b032b0213032b863b782b5b253b6926592b08282b192b032b0213032b896b782b592b3b253b69292b032b032b882b5b25332b092b3b253321021b0))).map Grid.toRows)
private def box14881_11_gram12_run0 : Option (Grid 12) := box14881_11_gram12_run0Rows.map Grid.ofRows
private theorem box14881_11_gram12_run0_eq : (box14881_11_gram10_right.bind (run row14881Orientation.signs 32 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b082653282b142b142b032b0213032b863b782b5b253b6926592b08282b192b032b0213032b896b782b592b3b253b69292b032b032b882b5b25332b092b3b253321021b0)) = box14881_11_gram12_run0 := by decide +kernel

private def box14881_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram12_run0.bind (run row14881Orientation.signs 32 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b0826532))).map Grid.toRows)
private def box14881_11_gram12_run32 : Option (Grid 12) := box14881_11_gram12_run32Rows.map Grid.ofRows
private theorem box14881_11_gram12_run32_eq : (box14881_11_gram12_run0.bind (run row14881Orientation.signs 32 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b0826532)) = box14881_11_gram12_run32 := by decide +kernel

private def box14881_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram12_run32.bind (run row14881Orientation.signs 1 0x4263))).map Grid.toRows)
private def box14881_11_gram12_run64 : Option (Grid 12) := box14881_11_gram12_run64Rows.map Grid.ofRows
private theorem box14881_11_gram12_run64_eq : (box14881_11_gram12_run32.bind (run row14881Orientation.signs 1 0x4263)) = box14881_11_gram12_run64 := by decide +kernel

private theorem box14881_11_gram12_run : box14881_11_gram10_right.bind (run row14881Orientation.signs 65 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b082653282b142b142b032b0213032b863b782b5b253b6926592b08282b192b032b0213032b896b782b592b3b253b69292b032b032b882b5b25332b092b3b253321021b0) = box14881_11_gram12_run64 :=
  run_from_eq row14881Orientation.signs 32 33 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b082653282b142b142b032b0213032b863b782b5b253b6926592b08282b192b032b0213032b896b782b592b3b253b69292b032b032b882b5b25332b092b3b253321021b0 box14881_11_gram12_run0_eq (run_from_eq row14881Orientation.signs 32 1 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b0826532 box14881_11_gram12_run32_eq (box14881_11_gram12_run64_eq))

def box14881_11_gram12 : Tree 12 := .close 65 0x426343b243626342643242b142b032b021b0213064a932b896b782b5b2856375b653b082653282b1b08194b032b021b0213032b882b56375b25343b281b2b082653282b142b142b032b0213032b863b782b5b253b6926592b08282b192b032b0213032b896b782b592b3b253b69292b032b032b882b5b25332b092b3b253321021b0
private theorem box14881_11_gram12_checked : box14881_11_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram12_run (by decide +kernel)

def box14881_11_gram10 : Tree 12 := .split 17 0xb0814081948081939173408196b7b09775b370939783807353b8928587b395b3b983 1 11 (84368445979552) box14881_11_gram11 box14881_11_gram12
private theorem box14881_11_gram10_checked : box14881_11_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram10_run box14881_11_gram10_left_eq box14881_11_gram10_right_eq box14881_11_gram11_checked box14881_11_gram12_checked

def box14881_11_gram8 : Tree 12 := .split 0 0x0 3 11 (-112533854115491) box14881_11_gram9 box14881_11_gram10
private theorem box14881_11_gram8_checked : box14881_11_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram8_run box14881_11_gram8_left_eq box14881_11_gram8_right_eq box14881_11_gram9_checked box14881_11_gram10_checked

def box14881_11_gram6 : Tree 12 := .split 0 0x0 1 11 (67435321040999) box14881_11_gram7 box14881_11_gram8
private theorem box14881_11_gram6_checked : box14881_11_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram6_run box14881_11_gram6_left_eq box14881_11_gram6_right_eq box14881_11_gram7_checked box14881_11_gram8_checked

private def box14881_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram5_right.bind (run row14881Orientation.signs 10 0xb397b1939783807387b1b397b09787b3b193b973))).map Grid.toRows)
private def box14881_11_gram13_run0 : Option (Grid 12) := box14881_11_gram13_run0Rows.map Grid.ofRows
private theorem box14881_11_gram13_run0_eq : (box14881_11_gram5_right.bind (run row14881Orientation.signs 10 0xb397b1939783807387b1b397b09787b3b193b973)) = box14881_11_gram13_run0 := by decide +kernel

private theorem box14881_11_gram13_run : box14881_11_gram5_right.bind (run row14881Orientation.signs 10 0xb397b1939783807387b1b397b09787b3b193b973) = box14881_11_gram13_run0 :=
  box14881_11_gram13_run0_eq

private def box14881_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram13_run0 0 0 3 11 (-77261168013453) false).map Grid.toRows)
private def box14881_11_gram13_left : Option (Grid 12) := box14881_11_gram13_leftRows.map Grid.ofRows
private theorem box14881_11_gram13_left_eq : splitChild? row14881Orientation.signs box14881_11_gram13_run0 0 0 3 11 (-77261168013453) false = box14881_11_gram13_left := by decide +kernel

private def box14881_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram13_run0 0 0 3 11 (-77261168013453) true).map Grid.toRows)
private def box14881_11_gram13_right : Option (Grid 12) := box14881_11_gram13_rightRows.map Grid.ofRows
private theorem box14881_11_gram13_right_eq : splitChild? row14881Orientation.signs box14881_11_gram13_run0 0 0 3 11 (-77261168013453) true = box14881_11_gram13_right := by decide +kernel

private def box14881_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram13_left.bind (run row14881Orientation.signs 7 0x30b1b031b097b193b081b093b983))).map Grid.toRows)
private def box14881_11_gram14_run0 : Option (Grid 12) := box14881_11_gram14_run0Rows.map Grid.ofRows
private theorem box14881_11_gram14_run0_eq : (box14881_11_gram13_left.bind (run row14881Orientation.signs 7 0x30b1b031b097b193b081b093b983)) = box14881_11_gram14_run0 := by decide +kernel

private theorem box14881_11_gram14_run : box14881_11_gram13_left.bind (run row14881Orientation.signs 7 0x30b1b031b097b193b081b093b983) = box14881_11_gram14_run0 :=
  box14881_11_gram14_run0_eq

def box14881_11_gram14 : Tree 12 := .close 7 0x30b1b031b097b193b081b093b983
private theorem box14881_11_gram14_checked : box14881_11_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram14_run (by decide +kernel)

private def box14881_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram13_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031))).map Grid.toRows)
private def box14881_11_gram15_run0 : Option (Grid 12) := box14881_11_gram15_run0Rows.map Grid.ofRows
private theorem box14881_11_gram15_run0_eq : (box14881_11_gram13_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031)) = box14881_11_gram15_run0 := by decide +kernel

private theorem box14881_11_gram15_run : box14881_11_gram13_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031) = box14881_11_gram15_run0 :=
  box14881_11_gram15_run0_eq

def box14881_11_gram15 : Tree 12 := .close 4 0x807380b170b1b031
private theorem box14881_11_gram15_checked : box14881_11_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram15_run (by decide +kernel)

def box14881_11_gram13 : Tree 12 := .split 10 0xb397b1939783807387b1b397b09787b3b193b973 3 11 (-77261168013453) box14881_11_gram14 box14881_11_gram15
private theorem box14881_11_gram13_checked : box14881_11_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram13_run box14881_11_gram13_left_eq box14881_11_gram13_right_eq box14881_11_gram14_checked box14881_11_gram15_checked

def box14881_11_gram5 : Tree 12 := .split 0 0x0 3 11 (-93396402134247) box14881_11_gram6 box14881_11_gram13
theorem box14881_11_gram5_checked : box14881_11_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram5_run box14881_11_gram5_left_eq box14881_11_gram5_right_eq box14881_11_gram6_checked box14881_11_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
