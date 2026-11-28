module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09.Bounds

/-! # Gram checks for row 14881 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_9_gram1_run : box14881_9_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram0_left

private def box14881_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram0_left 0 0 3 11 (-129312423310326) false).map Grid.toRows)
private def box14881_9_gram1_left : Option (Grid 12) := box14881_9_gram1_leftRows.map Grid.ofRows
private theorem box14881_9_gram1_left_eq : splitChild? row14881Orientation.signs box14881_9_gram0_left 0 0 3 11 (-129312423310326) false = box14881_9_gram1_left := by decide +kernel

private def box14881_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram0_left 0 0 3 11 (-129312423310326) true).map Grid.toRows)
private def box14881_9_gram1_right : Option (Grid 12) := box14881_9_gram1_rightRows.map Grid.ofRows
private theorem box14881_9_gram1_right_eq : splitChild? row14881Orientation.signs box14881_9_gram0_left 0 0 3 11 (-129312423310326) true = box14881_9_gram1_right := by decide +kernel

private def box14881_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram1_left.bind (run row14881Orientation.signs 32 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b2b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093))).map Grid.toRows)
private def box14881_9_gram2_run0 : Option (Grid 12) := box14881_9_gram2_run0Rows.map Grid.ofRows
private theorem box14881_9_gram2_run0_eq : (box14881_9_gram1_left.bind (run row14881Orientation.signs 32 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b2b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093)) = box14881_9_gram2_run0 := by decide +kernel

private def box14881_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram2_run0.bind (run row14881Orientation.signs 32 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3))).map Grid.toRows)
private def box14881_9_gram2_run32 : Option (Grid 12) := box14881_9_gram2_run32Rows.map Grid.ofRows
private theorem box14881_9_gram2_run32_eq : (box14881_9_gram2_run0.bind (run row14881Orientation.signs 32 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3)) = box14881_9_gram2_run32 := by decide +kernel

private def box14881_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram2_run32.bind (run row14881Orientation.signs 8 0xb28182312130321032b8b38782b5b285))).map Grid.toRows)
private def box14881_9_gram2_run64 : Option (Grid 12) := box14881_9_gram2_run64Rows.map Grid.ofRows
private theorem box14881_9_gram2_run64_eq : (box14881_9_gram2_run32.bind (run row14881Orientation.signs 8 0xb28182312130321032b8b38782b5b285)) = box14881_9_gram2_run64 := by decide +kernel

private theorem box14881_9_gram2_run : box14881_9_gram1_left.bind (run row14881Orientation.signs 72 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b2b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093) = box14881_9_gram2_run64 :=
  run_from_eq row14881Orientation.signs 32 40 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b2b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093 box14881_9_gram2_run0_eq (run_from_eq row14881Orientation.signs 32 8 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3 box14881_9_gram2_run32_eq (box14881_9_gram2_run64_eq))

def box14881_9_gram2 : Tree 12 := .close 72 0xb28182312130321032b8b38782b5b28587b382b021b02130321032b8b097b38782b5b285b093807382b021b0b980b180b25050b8b09782b587b3b0939783807350b2b390b980b25070b950b8b09787b3b09397838073b390b980b09787b3b0939783807350b2b390b98070b9b09787b3b09397838073b390b980b09787b3b093b390b98070b9b097b093b98070b9b093
private theorem box14881_9_gram2_checked : box14881_9_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram2_run (by decide +kernel)

private theorem box14881_9_gram3_run : box14881_9_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram1_right

private def box14881_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram1_right 0 0 3 11 (-91306855811952) false).map Grid.toRows)
private def box14881_9_gram3_left : Option (Grid 12) := box14881_9_gram3_leftRows.map Grid.ofRows
private theorem box14881_9_gram3_left_eq : splitChild? row14881Orientation.signs box14881_9_gram1_right 0 0 3 11 (-91306855811952) false = box14881_9_gram3_left := by decide +kernel

private def box14881_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram1_right 0 0 3 11 (-91306855811952) true).map Grid.toRows)
private def box14881_9_gram3_right : Option (Grid 12) := box14881_9_gram3_rightRows.map Grid.ofRows
private theorem box14881_9_gram3_right_eq : splitChild? row14881Orientation.signs box14881_9_gram1_right 0 0 3 11 (-91306855811952) true = box14881_9_gram3_right := by decide +kernel

private theorem box14881_9_gram4_run : box14881_9_gram3_left.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram3_left :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram3_left

private def box14881_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram3_left 0 0 1 11 (69920482008921) false).map Grid.toRows)
private def box14881_9_gram4_left : Option (Grid 12) := box14881_9_gram4_leftRows.map Grid.ofRows
private theorem box14881_9_gram4_left_eq : splitChild? row14881Orientation.signs box14881_9_gram3_left 0 0 1 11 (69920482008921) false = box14881_9_gram4_left := by decide +kernel

private def box14881_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram3_left 0 0 1 11 (69920482008921) true).map Grid.toRows)
private def box14881_9_gram4_right : Option (Grid 12) := box14881_9_gram4_rightRows.map Grid.ofRows
private theorem box14881_9_gram4_right_eq : splitChild? row14881Orientation.signs box14881_9_gram3_left 0 0 1 11 (69920482008921) true = box14881_9_gram4_right := by decide +kernel

private def box14881_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram4_left.bind (run row14881Orientation.signs 11 0x735075b853b850b87098b38750b287b180b1b081b041))).map Grid.toRows)
private def box14881_9_gram5_run0 : Option (Grid 12) := box14881_9_gram5_run0Rows.map Grid.ofRows
private theorem box14881_9_gram5_run0_eq : (box14881_9_gram4_left.bind (run row14881Orientation.signs 11 0x735075b853b850b87098b38750b287b180b1b081b041)) = box14881_9_gram5_run0 := by decide +kernel

private theorem box14881_9_gram5_run : box14881_9_gram4_left.bind (run row14881Orientation.signs 11 0x735075b853b850b87098b38750b287b180b1b081b041) = box14881_9_gram5_run0 :=
  box14881_9_gram5_run0_eq

def box14881_9_gram5 : Tree 12 := .close 11 0x735075b853b850b87098b38750b287b180b1b081b041
private theorem box14881_9_gram5_checked : box14881_9_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram5_run (by decide +kernel)

private theorem box14881_9_gram6_run : box14881_9_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_9_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_9_gram4_right

private def box14881_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram4_right 0 0 3 11 (-110309639561139) false).map Grid.toRows)
private def box14881_9_gram6_left : Option (Grid 12) := box14881_9_gram6_leftRows.map Grid.ofRows
private theorem box14881_9_gram6_left_eq : splitChild? row14881Orientation.signs box14881_9_gram4_right 0 0 3 11 (-110309639561139) false = box14881_9_gram6_left := by decide +kernel

private def box14881_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram4_right 0 0 3 11 (-110309639561139) true).map Grid.toRows)
private def box14881_9_gram6_right : Option (Grid 12) := box14881_9_gram6_rightRows.map Grid.ofRows
private theorem box14881_9_gram6_right_eq : splitChild? row14881Orientation.signs box14881_9_gram4_right 0 0 3 11 (-110309639561139) true = box14881_9_gram6_right := by decide +kernel

private def box14881_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram6_left.bind (run row14881Orientation.signs 25 0x312032b821b882b5b28582b0b28082b5b25332b0b250321050b2b052213032108073507321b075b853b887b3b093b983b073))).map Grid.toRows)
private def box14881_9_gram7_run0 : Option (Grid 12) := box14881_9_gram7_run0Rows.map Grid.ofRows
private theorem box14881_9_gram7_run0_eq : (box14881_9_gram6_left.bind (run row14881Orientation.signs 25 0x312032b821b882b5b28582b0b28082b5b25332b0b250321050b2b052213032108073507321b075b853b887b3b093b983b073)) = box14881_9_gram7_run0 := by decide +kernel

private theorem box14881_9_gram7_run : box14881_9_gram6_left.bind (run row14881Orientation.signs 25 0x312032b821b882b5b28582b0b28082b5b25332b0b250321050b2b052213032108073507321b075b853b887b3b093b983b073) = box14881_9_gram7_run0 :=
  box14881_9_gram7_run0_eq

def box14881_9_gram7 : Tree 12 := .close 25 0x312032b821b882b5b28582b0b28082b5b25332b0b250321050b2b052213032108073507321b075b853b887b3b093b983b073
private theorem box14881_9_gram7_checked : box14881_9_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram7_run (by decide +kernel)

private def box14881_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram6_right.bind (run row14881Orientation.signs 16 0x21b021303210b0814081213096b7b09775b39783807353b8928587b395b3b983))).map Grid.toRows)
private def box14881_9_gram8_run0 : Option (Grid 12) := box14881_9_gram8_run0Rows.map Grid.ofRows
private theorem box14881_9_gram8_run0_eq : (box14881_9_gram6_right.bind (run row14881Orientation.signs 16 0x21b021303210b0814081213096b7b09775b39783807353b8928587b395b3b983)) = box14881_9_gram8_run0 := by decide +kernel

private theorem box14881_9_gram8_run : box14881_9_gram6_right.bind (run row14881Orientation.signs 16 0x21b021303210b0814081213096b7b09775b39783807353b8928587b395b3b983) = box14881_9_gram8_run0 :=
  box14881_9_gram8_run0_eq

private def box14881_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram8_run0 0 0 1 11 (86053563803222) false).map Grid.toRows)
private def box14881_9_gram8_left : Option (Grid 12) := box14881_9_gram8_leftRows.map Grid.ofRows
private theorem box14881_9_gram8_left_eq : splitChild? row14881Orientation.signs box14881_9_gram8_run0 0 0 1 11 (86053563803222) false = box14881_9_gram8_left := by decide +kernel

private def box14881_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_9_gram8_run0 0 0 1 11 (86053563803222) true).map Grid.toRows)
private def box14881_9_gram8_right : Option (Grid 12) := box14881_9_gram8_rightRows.map Grid.ofRows
private theorem box14881_9_gram8_right_eq : splitChild? row14881Orientation.signs box14881_9_gram8_run0 0 0 1 11 (86053563803222) true = box14881_9_gram8_right := by decide +kernel

private def box14881_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_9_gram9_run0 : Option (Grid 12) := box14881_9_gram9_run0Rows.map Grid.ofRows
private theorem box14881_9_gram9_run0_eq : (box14881_9_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_9_gram9_run0 := by decide +kernel

private theorem box14881_9_gram9_run : box14881_9_gram8_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_9_gram9_run0 :=
  box14881_9_gram9_run0_eq

def box14881_9_gram9 : Tree 12 := .close 2 0xb081b031
private theorem box14881_9_gram9_checked : box14881_9_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box14881_9_gram9_run (by decide +kernel)

private def box14881_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram8_right.bind (run row14881Orientation.signs 32 0x43626342643242b1b28143212130321064a932b821b896b782b5b2856375b632653282b142b194b042b032b0213032b821b863b782b5b285b692b08282b192b032b0213032b882b5b2536592408184b092b032b0948092b3b253408184b03210408184b043b021b021303210))).map Grid.toRows)
private def box14881_9_gram10_run0 : Option (Grid 12) := box14881_9_gram10_run0Rows.map Grid.ofRows
private theorem box14881_9_gram10_run0_eq : (box14881_9_gram8_right.bind (run row14881Orientation.signs 32 0x43626342643242b1b28143212130321064a932b821b896b782b5b2856375b632653282b142b194b042b032b0213032b821b863b782b5b285b692b08282b192b032b0213032b882b5b2536592408184b092b032b0948092b3b253408184b03210408184b043b021b021303210)) = box14881_9_gram10_run0 := by decide +kernel

private def box14881_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram10_run0.bind (run row14881Orientation.signs 22 0x43626342643242b1b28143212130321064a932b821b896b782b5b2856375b632653282b142b194b042b032b0))).map Grid.toRows)
private def box14881_9_gram10_run32 : Option (Grid 12) := box14881_9_gram10_run32Rows.map Grid.ofRows
private theorem box14881_9_gram10_run32_eq : (box14881_9_gram10_run0.bind (run row14881Orientation.signs 22 0x43626342643242b1b28143212130321064a932b821b896b782b5b2856375b632653282b142b194b042b032b0)) = box14881_9_gram10_run32 := by decide +kernel

private theorem box14881_9_gram10_run : box14881_9_gram8_right.bind (run row14881Orientation.signs 54 0x43626342643242b1b28143212130321064a932b821b896b782b5b2856375b632653282b142b194b042b032b0213032b821b863b782b5b285b692b08282b192b032b0213032b882b5b2536592408184b092b032b0948092b3b253408184b03210408184b043b021b021303210) = box14881_9_gram10_run32 :=
  run_from_eq row14881Orientation.signs 32 22 0x43626342643242b1b28143212130321064a932b821b896b782b5b2856375b632653282b142b194b042b032b0213032b821b863b782b5b285b692b08282b192b032b0213032b882b5b2536592408184b092b032b0948092b3b253408184b03210408184b043b021b021303210 box14881_9_gram10_run0_eq (box14881_9_gram10_run32_eq)

def box14881_9_gram10 : Tree 12 := .close 54 0x43626342643242b1b28143212130321064a932b821b896b782b5b2856375b632653282b142b194b042b032b0213032b821b863b782b5b285b692b08282b192b032b0213032b882b5b2536592408184b092b032b0948092b3b253408184b03210408184b043b021b021303210
private theorem box14881_9_gram10_checked : box14881_9_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram10_run (by decide +kernel)

def box14881_9_gram8 : Tree 12 := .split 16 0x21b021303210b0814081213096b7b09775b39783807353b8928587b395b3b983 1 11 (86053563803222) box14881_9_gram9 box14881_9_gram10
private theorem box14881_9_gram8_checked : box14881_9_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram8_run box14881_9_gram8_left_eq box14881_9_gram8_right_eq box14881_9_gram9_checked box14881_9_gram10_checked

def box14881_9_gram6 : Tree 12 := .split 0 0x0 3 11 (-110309639561139) box14881_9_gram7 box14881_9_gram8
private theorem box14881_9_gram6_checked : box14881_9_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram6_run box14881_9_gram6_left_eq box14881_9_gram6_right_eq box14881_9_gram7_checked box14881_9_gram8_checked

def box14881_9_gram4 : Tree 12 := .split 0 0x0 1 11 (69920482008921) box14881_9_gram5 box14881_9_gram6
private theorem box14881_9_gram4_checked : box14881_9_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram4_run box14881_9_gram4_left_eq box14881_9_gram4_right_eq box14881_9_gram5_checked box14881_9_gram6_checked

private def box14881_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_9_gram3_right.bind (run row14881Orientation.signs 12 0x30b1b031b081b097b1937093b9839783807387b1b397b193))).map Grid.toRows)
private def box14881_9_gram11_run0 : Option (Grid 12) := box14881_9_gram11_run0Rows.map Grid.ofRows
private theorem box14881_9_gram11_run0_eq : (box14881_9_gram3_right.bind (run row14881Orientation.signs 12 0x30b1b031b081b097b1937093b9839783807387b1b397b193)) = box14881_9_gram11_run0 := by decide +kernel

private theorem box14881_9_gram11_run : box14881_9_gram3_right.bind (run row14881Orientation.signs 12 0x30b1b031b081b097b1937093b9839783807387b1b397b193) = box14881_9_gram11_run0 :=
  box14881_9_gram11_run0_eq

def box14881_9_gram11 : Tree 12 := .close 12 0x30b1b031b081b097b1937093b9839783807387b1b397b193
private theorem box14881_9_gram11_checked : box14881_9_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_9_gram11_run (by decide +kernel)

def box14881_9_gram3 : Tree 12 := .split 0 0x0 3 11 (-91306855811952) box14881_9_gram4 box14881_9_gram11
private theorem box14881_9_gram3_checked : box14881_9_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_9_gram3_run box14881_9_gram3_left_eq box14881_9_gram3_right_eq box14881_9_gram4_checked box14881_9_gram11_checked

def box14881_9_gram1 : Tree 12 := .split 0 0x0 3 11 (-129312423310326) box14881_9_gram2 box14881_9_gram3
theorem box14881_9_gram1_checked : box14881_9_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_9_gram1_run box14881_9_gram1_left_eq box14881_9_gram1_right_eq box14881_9_gram2_checked box14881_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
