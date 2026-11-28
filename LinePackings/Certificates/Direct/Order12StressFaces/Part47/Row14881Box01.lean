module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14881_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box14881_1_start : Option (Grid 12) := box14881_1_startRows.map Grid.ofRows
private theorem box14881_1_start_eq : (some (angleStart row14881Pattern row14881Cuts (204157319045446, 204526754952379))) = box14881_1_start := by decide +kernel

private def box14881_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b285b340213043103210b09782b5b0814081))).map Grid.toRows)
private def box14881_1_gram0_run0 : Option (Grid 12) := box14881_1_gram0_run0Rows.map Grid.ofRows
private theorem box14881_1_gram0_run0_eq : (box14881_1_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b285b340213043103210b09782b5b0814081)) = box14881_1_gram0_run0 := by decide +kernel

private theorem box14881_1_gram0_run : box14881_1_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b285b340213043103210b09782b5b0814081) = box14881_1_gram0_run0 :=
  box14881_1_gram0_run0_eq

private def box14881_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram0_run0 0 0 1 11 (113621813993439) false).map Grid.toRows)
private def box14881_1_gram0_left : Option (Grid 12) := box14881_1_gram0_leftRows.map Grid.ofRows
private theorem box14881_1_gram0_left_eq : splitChild? row14881Orientation.signs box14881_1_gram0_run0 0 0 1 11 (113621813993439) false = box14881_1_gram0_left := by decide +kernel

private def box14881_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram0_run0 0 0 1 11 (113621813993439) true).map Grid.toRows)
private def box14881_1_gram0_right : Option (Grid 12) := box14881_1_gram0_rightRows.map Grid.ofRows
private theorem box14881_1_gram0_right_eq : splitChild? row14881Orientation.signs box14881_1_gram0_run0 0 0 1 11 (113621813993439) true = box14881_1_gram0_right := by decide +kernel

private theorem box14881_1_gram1_run : box14881_1_gram0_left.bind (run row14881Orientation.signs 0 0x0) = box14881_1_gram0_left :=
  run_from_zero row14881Orientation.signs 0 box14881_1_gram0_left

private def box14881_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram0_left 0 0 3 11 (-118317132495609) false).map Grid.toRows)
private def box14881_1_gram1_left : Option (Grid 12) := box14881_1_gram1_leftRows.map Grid.ofRows
private theorem box14881_1_gram1_left_eq : splitChild? row14881Orientation.signs box14881_1_gram0_left 0 0 3 11 (-118317132495609) false = box14881_1_gram1_left := by decide +kernel

private def box14881_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram0_left 0 0 3 11 (-118317132495609) true).map Grid.toRows)
private def box14881_1_gram1_right : Option (Grid 12) := box14881_1_gram1_rightRows.map Grid.ofRows
private theorem box14881_1_gram1_right_eq : splitChild? row14881Orientation.signs box14881_1_gram0_left 0 0 3 11 (-118317132495609) true = box14881_1_gram1_right := by decide +kernel

private def box14881_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram1_left.bind (run row14881Orientation.signs 32 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240324053b850b8b09787b3b0939783807350b2408184b043b042b0b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b98087b3b093))).map Grid.toRows)
private def box14881_1_gram2_run0 : Option (Grid 12) := box14881_1_gram2_run0Rows.map Grid.ofRows
private theorem box14881_1_gram2_run0_eq : (box14881_1_gram1_left.bind (run row14881Orientation.signs 32 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240324053b850b8b09787b3b0939783807350b2408184b043b042b0b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b98087b3b093)) = box14881_1_gram2_run0 := by decide +kernel

private def box14881_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram2_run0.bind (run row14881Orientation.signs 32 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240))).map Grid.toRows)
private def box14881_1_gram2_run32 : Option (Grid 12) := box14881_1_gram2_run32Rows.map Grid.ofRows
private theorem box14881_1_gram2_run32_eq : (box14881_1_gram2_run0.bind (run row14881Orientation.signs 32 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240)) = box14881_1_gram2_run32 := by decide +kernel

private def box14881_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram2_run32.bind (run row14881Orientation.signs 28 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480))).map Grid.toRows)
private def box14881_1_gram2_run64 : Option (Grid 12) := box14881_1_gram2_run64Rows.map Grid.ofRows
private theorem box14881_1_gram2_run64_eq : (box14881_1_gram2_run32.bind (run row14881Orientation.signs 28 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480)) = box14881_1_gram2_run64 := by decide +kernel

private theorem box14881_1_gram2_run : box14881_1_gram1_left.bind (run row14881Orientation.signs 92 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240324053b850b8b09787b3b0939783807350b2408184b043b042b0b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b98087b3b093) = box14881_1_gram2_run64 :=
  run_from_eq row14881Orientation.signs 32 60 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240324053b850b8b09787b3b0939783807350b2408184b043b042b0b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b98087b3b093 box14881_1_gram2_run0_eq (run_from_eq row14881Orientation.signs 32 28 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240 box14881_1_gram2_run32_eq (box14881_1_gram2_run64_eq))

def box14881_1_gram2 : Tree 12 := .close 92 0x2176617561a4a194a19391837183645354b243b281b26592637296526152a3429532b1325132b281a281923192b082b042b051b021b09480b280b18032407230423021304320a8b970b975b853b832b8b097b38782b5b2859285a19487b395b3b09397838073408194b084b082b042b0b390b980b2508240324053b850b8b09787b3b0939783807350b2408184b043b042b0b390b980b09787b3b09397838073b390b98070b9b09787b3b09397838073b390b98087b3b093
private theorem box14881_1_gram2_checked : box14881_1_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram2_run (by decide +kernel)

private theorem box14881_1_gram3_run : box14881_1_gram1_right.bind (run row14881Orientation.signs 0 0x0) = box14881_1_gram1_right :=
  run_from_zero row14881Orientation.signs 0 box14881_1_gram1_right

private def box14881_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram1_right 0 0 3 11 (-82194704185305) false).map Grid.toRows)
private def box14881_1_gram3_left : Option (Grid 12) := box14881_1_gram3_leftRows.map Grid.ofRows
private theorem box14881_1_gram3_left_eq : splitChild? row14881Orientation.signs box14881_1_gram1_right 0 0 3 11 (-82194704185305) false = box14881_1_gram3_left := by decide +kernel

private def box14881_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram1_right 0 0 3 11 (-82194704185305) true).map Grid.toRows)
private def box14881_1_gram3_right : Option (Grid 12) := box14881_1_gram3_rightRows.map Grid.ofRows
private theorem box14881_1_gram3_right_eq : splitChild? row14881Orientation.signs box14881_1_gram1_right 0 0 3 11 (-82194704185305) true = box14881_1_gram3_right := by decide +kernel

private def box14881_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram3_left.bind (run row14881Orientation.signs 8 0xb0528073507353b8b19787b3b093b983))).map Grid.toRows)
private def box14881_1_gram4_run0 : Option (Grid 12) := box14881_1_gram4_run0Rows.map Grid.ofRows
private theorem box14881_1_gram4_run0_eq : (box14881_1_gram3_left.bind (run row14881Orientation.signs 8 0xb0528073507353b8b19787b3b093b983)) = box14881_1_gram4_run0 := by decide +kernel

private theorem box14881_1_gram4_run : box14881_1_gram3_left.bind (run row14881Orientation.signs 8 0xb0528073507353b8b19787b3b093b983) = box14881_1_gram4_run0 :=
  box14881_1_gram4_run0_eq

private def box14881_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram4_run0 0 0 1 11 (84011176658638) false).map Grid.toRows)
private def box14881_1_gram4_left : Option (Grid 12) := box14881_1_gram4_leftRows.map Grid.ofRows
private theorem box14881_1_gram4_left_eq : splitChild? row14881Orientation.signs box14881_1_gram4_run0 0 0 1 11 (84011176658638) false = box14881_1_gram4_left := by decide +kernel

private def box14881_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram4_run0 0 0 1 11 (84011176658638) true).map Grid.toRows)
private def box14881_1_gram4_right : Option (Grid 12) := box14881_1_gram4_rightRows.map Grid.ofRows
private theorem box14881_1_gram4_right_eq : splitChild? row14881Orientation.signs box14881_1_gram4_run0 0 0 1 11 (84011176658638) true = box14881_1_gram4_right := by decide +kernel

private def box14881_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram4_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_1_gram5_run0 : Option (Grid 12) := box14881_1_gram5_run0Rows.map Grid.ofRows
private theorem box14881_1_gram5_run0_eq : (box14881_1_gram4_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_1_gram5_run0 := by decide +kernel

private theorem box14881_1_gram5_run : box14881_1_gram4_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_1_gram5_run0 :=
  box14881_1_gram5_run0_eq

def box14881_1_gram5 : Tree 12 := .close 2 0xb081b031
private theorem box14881_1_gram5_checked : box14881_1_gram5.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram5_run (by decide +kernel)

private def box14881_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram4_right.bind (run row14881Orientation.signs 5 0x408184b0408184b0b081))).map Grid.toRows)
private def box14881_1_gram6_run0 : Option (Grid 12) := box14881_1_gram6_run0Rows.map Grid.ofRows
private theorem box14881_1_gram6_run0_eq : (box14881_1_gram4_right.bind (run row14881Orientation.signs 5 0x408184b0408184b0b081)) = box14881_1_gram6_run0 := by decide +kernel

private theorem box14881_1_gram6_run : box14881_1_gram4_right.bind (run row14881Orientation.signs 5 0x408184b0408184b0b081) = box14881_1_gram6_run0 :=
  box14881_1_gram6_run0_eq

private def box14881_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram6_run0 0 0 3 11 (-100255918340457) false).map Grid.toRows)
private def box14881_1_gram6_left : Option (Grid 12) := box14881_1_gram6_leftRows.map Grid.ofRows
private theorem box14881_1_gram6_left_eq : splitChild? row14881Orientation.signs box14881_1_gram6_run0 0 0 3 11 (-100255918340457) false = box14881_1_gram6_left := by decide +kernel

private def box14881_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram6_run0 0 0 3 11 (-100255918340457) true).map Grid.toRows)
private def box14881_1_gram6_right : Option (Grid 12) := box14881_1_gram6_rightRows.map Grid.ofRows
private theorem box14881_1_gram6_right_eq : splitChild? row14881Orientation.signs box14881_1_gram6_run0 0 0 3 11 (-100255918340457) true = box14881_1_gram6_right := by decide +kernel

private def box14881_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram6_left.bind (run row14881Orientation.signs 20 0xb05350b2b052b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b3b093b983))).map Grid.toRows)
private def box14881_1_gram7_run0 : Option (Grid 12) := box14881_1_gram7_run0Rows.map Grid.ofRows
private theorem box14881_1_gram7_run0_eq : (box14881_1_gram6_left.bind (run row14881Orientation.signs 20 0xb05350b2b052b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b3b093b983)) = box14881_1_gram7_run0 := by decide +kernel

private theorem box14881_1_gram7_run : box14881_1_gram6_left.bind (run row14881Orientation.signs 20 0xb05350b2b052b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b3b093b983) = box14881_1_gram7_run0 :=
  box14881_1_gram7_run0_eq

def box14881_1_gram7 : Tree 12 := .close 20 0xb05350b2b052b25050b8b05350b2b052b250b0979783b0838073507350b275b853b887b3b093b983
private theorem box14881_1_gram7_checked : box14881_1_gram7.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram7_run (by decide +kernel)

private def box14881_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram6_right.bind (run row14881Orientation.signs 32 0x8640862064a996b786b782b596a4608482b3b25386524081867194b084b082b032b0b69094806480612096a461a4a194a184b253b0526052b081408194b084b094806480b25081939173507350b2b0526052b081408184b0b09775b397838073507375b853b886b787b370b3b983))).map Grid.toRows)
private def box14881_1_gram8_run0 : Option (Grid 12) := box14881_1_gram8_run0Rows.map Grid.ofRows
private theorem box14881_1_gram8_run0_eq : (box14881_1_gram6_right.bind (run row14881Orientation.signs 32 0x8640862064a996b786b782b596a4608482b3b25386524081867194b084b082b032b0b69094806480612096a461a4a194a184b253b0526052b081408194b084b094806480b25081939173507350b2b0526052b081408184b0b09775b397838073507375b853b886b787b370b3b983)) = box14881_1_gram8_run0 := by decide +kernel

private def box14881_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram8_run0.bind (run row14881Orientation.signs 23 0x8640862064a996b786b782b596a4608482b3b25386524081867194b084b082b032b0b69094806480612096a461a4))).map Grid.toRows)
private def box14881_1_gram8_run32 : Option (Grid 12) := box14881_1_gram8_run32Rows.map Grid.ofRows
private theorem box14881_1_gram8_run32_eq : (box14881_1_gram8_run0.bind (run row14881Orientation.signs 23 0x8640862064a996b786b782b596a4608482b3b25386524081867194b084b082b032b0b69094806480612096a461a4)) = box14881_1_gram8_run32 := by decide +kernel

private theorem box14881_1_gram8_run : box14881_1_gram6_right.bind (run row14881Orientation.signs 55 0x8640862064a996b786b782b596a4608482b3b25386524081867194b084b082b032b0b69094806480612096a461a4a194a184b253b0526052b081408194b084b094806480b25081939173507350b2b0526052b081408184b0b09775b397838073507375b853b886b787b370b3b983) = box14881_1_gram8_run32 :=
  run_from_eq row14881Orientation.signs 32 23 0x8640862064a996b786b782b596a4608482b3b25386524081867194b084b082b032b0b69094806480612096a461a4a194a184b253b0526052b081408194b084b094806480b25081939173507350b2b0526052b081408184b0b09775b397838073507375b853b886b787b370b3b983 box14881_1_gram8_run0_eq (box14881_1_gram8_run32_eq)

def box14881_1_gram8 : Tree 12 := .close 55 0x8640862064a996b786b782b596a4608482b3b25386524081867194b084b082b032b0b69094806480612096a461a4a194a184b253b0526052b081408194b084b094806480b25081939173507350b2b0526052b081408184b0b09775b397838073507375b853b886b787b370b3b983
private theorem box14881_1_gram8_checked : box14881_1_gram8.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box14881_1_gram8_run (by decide +kernel)

def box14881_1_gram6 : Tree 12 := .split 5 0x408184b0408184b0b081 3 11 (-100255918340457) box14881_1_gram7 box14881_1_gram8
private theorem box14881_1_gram6_checked : box14881_1_gram6.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram6_run box14881_1_gram6_left_eq box14881_1_gram6_right_eq box14881_1_gram7_checked box14881_1_gram8_checked

def box14881_1_gram4 : Tree 12 := .split 8 0xb0528073507353b8b19787b3b093b983 1 11 (84011176658638) box14881_1_gram5 box14881_1_gram6
private theorem box14881_1_gram4_checked : box14881_1_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box14881_1_gram4_run box14881_1_gram4_left_eq box14881_1_gram4_right_eq box14881_1_gram5_checked box14881_1_gram6_checked

private def box14881_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973))).map Grid.toRows)
private def box14881_1_gram9_run0 : Option (Grid 12) := box14881_1_gram9_run0Rows.map Grid.ofRows
private theorem box14881_1_gram9_run0_eq : (box14881_1_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973)) = box14881_1_gram9_run0 := by decide +kernel

private theorem box14881_1_gram9_run : box14881_1_gram3_right.bind (run row14881Orientation.signs 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973) = box14881_1_gram9_run0 :=
  box14881_1_gram9_run0_eq

def box14881_1_gram9 : Tree 12 := .close 13 0xb031b097b193b983b081b397b0979783807387b187b3b193b973
private theorem box14881_1_gram9_checked : box14881_1_gram9.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box14881_1_gram9_run (by decide +kernel)

def box14881_1_gram3 : Tree 12 := .split 0 0x0 3 11 (-82194704185305) box14881_1_gram4 box14881_1_gram9
private theorem box14881_1_gram3_checked : box14881_1_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram3_run box14881_1_gram3_left_eq box14881_1_gram3_right_eq box14881_1_gram4_checked box14881_1_gram9_checked

def box14881_1_gram1 : Tree 12 := .split 0 0x0 3 11 (-118317132495609) box14881_1_gram2 box14881_1_gram3
private theorem box14881_1_gram1_checked : box14881_1_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_1_gram1_run box14881_1_gram1_left_eq box14881_1_gram1_right_eq box14881_1_gram2_checked box14881_1_gram3_checked

private theorem box14881_1_gram10_run : box14881_1_gram0_right.bind (run row14881Orientation.signs 0 0x0) = box14881_1_gram0_right :=
  run_from_zero row14881Orientation.signs 0 box14881_1_gram0_right

private def box14881_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram0_right 0 0 3 11 (-99790306868059) false).map Grid.toRows)
private def box14881_1_gram10_left : Option (Grid 12) := box14881_1_gram10_leftRows.map Grid.ofRows
private theorem box14881_1_gram10_left_eq : splitChild? row14881Orientation.signs box14881_1_gram0_right 0 0 3 11 (-99790306868059) false = box14881_1_gram10_left := by decide +kernel

private def box14881_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram0_right 0 0 3 11 (-99790306868059) true).map Grid.toRows)
private def box14881_1_gram10_right : Option (Grid 12) := box14881_1_gram10_rightRows.map Grid.ofRows
private theorem box14881_1_gram10_right_eq : splitChild? row14881Orientation.signs box14881_1_gram0_right 0 0 3 11 (-99790306868059) true = box14881_1_gram10_right := by decide +kernel

private def box14881_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram10_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_1_gram11_run0 : Option (Grid 12) := box14881_1_gram11_run0Rows.map Grid.ofRows
private theorem box14881_1_gram11_run0_eq : (box14881_1_gram10_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_1_gram11_run0 := by decide +kernel

private theorem box14881_1_gram11_run : box14881_1_gram10_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_1_gram11_run0 :=
  box14881_1_gram11_run0_eq

def box14881_1_gram11 : Tree 12 := .close 1 0xb031
private theorem box14881_1_gram11_checked : box14881_1_gram11.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram11_run (by decide +kernel)

private def box14881_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram10_right.bind (run row14881Orientation.signs 1 0xb397))).map Grid.toRows)
private def box14881_1_gram12_run0 : Option (Grid 12) := box14881_1_gram12_run0Rows.map Grid.ofRows
private theorem box14881_1_gram12_run0_eq : (box14881_1_gram10_right.bind (run row14881Orientation.signs 1 0xb397)) = box14881_1_gram12_run0 := by decide +kernel

private theorem box14881_1_gram12_run : box14881_1_gram10_right.bind (run row14881Orientation.signs 1 0xb397) = box14881_1_gram12_run0 :=
  box14881_1_gram12_run0_eq

private def box14881_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram12_run0 0 0 1 11 (148109397526592) false).map Grid.toRows)
private def box14881_1_gram12_left : Option (Grid 12) := box14881_1_gram12_leftRows.map Grid.ofRows
private theorem box14881_1_gram12_left_eq : splitChild? row14881Orientation.signs box14881_1_gram12_run0 0 0 1 11 (148109397526592) false = box14881_1_gram12_left := by decide +kernel

private def box14881_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram12_run0 0 0 1 11 (148109397526592) true).map Grid.toRows)
private def box14881_1_gram12_right : Option (Grid 12) := box14881_1_gram12_rightRows.map Grid.ofRows
private theorem box14881_1_gram12_right_eq : splitChild? row14881Orientation.signs box14881_1_gram12_run0 0 0 1 11 (148109397526592) true = box14881_1_gram12_right := by decide +kernel

private theorem box14881_1_gram13_run : box14881_1_gram12_left.bind (run row14881Orientation.signs 0 0x0) = box14881_1_gram12_left :=
  run_from_zero row14881Orientation.signs 0 box14881_1_gram12_left

private def box14881_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram12_left 0 0 3 11 (-73221327343346) false).map Grid.toRows)
private def box14881_1_gram13_left : Option (Grid 12) := box14881_1_gram13_leftRows.map Grid.ofRows
private theorem box14881_1_gram13_left_eq : splitChild? row14881Orientation.signs box14881_1_gram12_left 0 0 3 11 (-73221327343346) false = box14881_1_gram13_left := by decide +kernel

private def box14881_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram12_left 0 0 3 11 (-73221327343346) true).map Grid.toRows)
private def box14881_1_gram13_right : Option (Grid 12) := box14881_1_gram13_rightRows.map Grid.ofRows
private theorem box14881_1_gram13_right_eq : splitChild? row14881Orientation.signs box14881_1_gram12_left 0 0 3 11 (-73221327343346) true = box14881_1_gram13_right := by decide +kernel

private def box14881_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram13_left.bind (run row14881Orientation.signs 7 0xb052507353b8928595b3b093b983))).map Grid.toRows)
private def box14881_1_gram14_run0 : Option (Grid 12) := box14881_1_gram14_run0Rows.map Grid.ofRows
private theorem box14881_1_gram14_run0_eq : (box14881_1_gram13_left.bind (run row14881Orientation.signs 7 0xb052507353b8928595b3b093b983)) = box14881_1_gram14_run0 := by decide +kernel

private theorem box14881_1_gram14_run : box14881_1_gram13_left.bind (run row14881Orientation.signs 7 0xb052507353b8928595b3b093b983) = box14881_1_gram14_run0 :=
  box14881_1_gram14_run0_eq

private def box14881_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram14_run0 0 0 1 11 (130865605760015) false).map Grid.toRows)
private def box14881_1_gram14_left : Option (Grid 12) := box14881_1_gram14_leftRows.map Grid.ofRows
private theorem box14881_1_gram14_left_eq : splitChild? row14881Orientation.signs box14881_1_gram14_run0 0 0 1 11 (130865605760015) false = box14881_1_gram14_left := by decide +kernel

private def box14881_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram14_run0 0 0 1 11 (130865605760015) true).map Grid.toRows)
private def box14881_1_gram14_right : Option (Grid 12) := box14881_1_gram14_rightRows.map Grid.ofRows
private theorem box14881_1_gram14_right_eq : splitChild? row14881Orientation.signs box14881_1_gram14_run0 0 0 1 11 (130865605760015) true = box14881_1_gram14_right := by decide +kernel

private def box14881_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram14_left.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_1_gram15_run0 : Option (Grid 12) := box14881_1_gram15_run0Rows.map Grid.ofRows
private theorem box14881_1_gram15_run0_eq : (box14881_1_gram14_left.bind (run row14881Orientation.signs 1 0xb081)) = box14881_1_gram15_run0 := by decide +kernel

private theorem box14881_1_gram15_run : box14881_1_gram14_left.bind (run row14881Orientation.signs 1 0xb081) = box14881_1_gram15_run0 :=
  box14881_1_gram15_run0_eq

private def box14881_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram15_run0 0 0 3 11 (-86505817105703) false).map Grid.toRows)
private def box14881_1_gram15_left : Option (Grid 12) := box14881_1_gram15_leftRows.map Grid.ofRows
private theorem box14881_1_gram15_left_eq : splitChild? row14881Orientation.signs box14881_1_gram15_run0 0 0 3 11 (-86505817105703) false = box14881_1_gram15_left := by decide +kernel

private def box14881_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram15_run0 0 0 3 11 (-86505817105703) true).map Grid.toRows)
private def box14881_1_gram15_right : Option (Grid 12) := box14881_1_gram15_rightRows.map Grid.ofRows
private theorem box14881_1_gram15_right_eq : splitChild? row14881Orientation.signs box14881_1_gram15_run0 0 0 3 11 (-86505817105703) true = box14881_1_gram15_right := by decide +kernel

private def box14881_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram15_left.bind (run row14881Orientation.signs 32 0x86424281867184b086406130213086a964a932b882b596756375608482b381939173b2536153659296528652b0526052408194b084b092b082b042b032b0948096b7b09795b375b392b351b370939783b08380735073b25353b886b787b375b3b093b983))).map Grid.toRows)
private def box14881_1_gram16_run0 : Option (Grid 12) := box14881_1_gram16_run0Rows.map Grid.ofRows
private theorem box14881_1_gram16_run0_eq : (box14881_1_gram15_left.bind (run row14881Orientation.signs 32 0x86424281867184b086406130213086a964a932b882b596756375608482b381939173b2536153659296528652b0526052408194b084b092b082b042b032b0948096b7b09795b375b392b351b370939783b08380735073b25353b886b787b375b3b093b983)) = box14881_1_gram16_run0 := by decide +kernel

private def box14881_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram16_run0.bind (run row14881Orientation.signs 18 0x86424281867184b086406130213086a964a932b882b596756375608482b381939173b253))).map Grid.toRows)
private def box14881_1_gram16_run32 : Option (Grid 12) := box14881_1_gram16_run32Rows.map Grid.ofRows
private theorem box14881_1_gram16_run32_eq : (box14881_1_gram16_run0.bind (run row14881Orientation.signs 18 0x86424281867184b086406130213086a964a932b882b596756375608482b381939173b253)) = box14881_1_gram16_run32 := by decide +kernel

private theorem box14881_1_gram16_run : box14881_1_gram15_left.bind (run row14881Orientation.signs 50 0x86424281867184b086406130213086a964a932b882b596756375608482b381939173b2536153659296528652b0526052408194b084b092b082b042b032b0948096b7b09795b375b392b351b370939783b08380735073b25353b886b787b375b3b093b983) = box14881_1_gram16_run32 :=
  run_from_eq row14881Orientation.signs 32 18 0x86424281867184b086406130213086a964a932b882b596756375608482b381939173b2536153659296528652b0526052408194b084b092b082b042b032b0948096b7b09795b375b392b351b370939783b08380735073b25353b886b787b375b3b093b983 box14881_1_gram16_run0_eq (box14881_1_gram16_run32_eq)

def box14881_1_gram16 : Tree 12 := .close 50 0x86424281867184b086406130213086a964a932b882b596756375608482b381939173b2536153659296528652b0526052408194b084b092b082b042b032b0948096b7b09795b375b392b351b370939783b08380735073b25353b886b787b375b3b093b983
private theorem box14881_1_gram16_checked : box14881_1_gram16.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram16_run (by decide +kernel)

private def box14881_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram15_right.bind (run row14881Orientation.signs 32 0x64a996b796a4b6329480648032b886b782b56375b253b692659296526052408192b032b096b7639795b375b3978380735073b25394b032b053b887b392b3b983b253))).map Grid.toRows)
private def box14881_1_gram17_run0 : Option (Grid 12) := box14881_1_gram17_run0Rows.map Grid.ofRows
private theorem box14881_1_gram17_run0_eq : (box14881_1_gram15_right.bind (run row14881Orientation.signs 32 0x64a996b796a4b6329480648032b886b782b56375b253b692659296526052408192b032b096b7639795b375b3978380735073b25394b032b053b887b392b3b983b253)) = box14881_1_gram17_run0 := by decide +kernel

private def box14881_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram17_run0.bind (run row14881Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box14881_1_gram17_run32 : Option (Grid 12) := box14881_1_gram17_run32Rows.map Grid.ofRows
private theorem box14881_1_gram17_run32_eq : (box14881_1_gram17_run0.bind (run row14881Orientation.signs 1 0x64a9)) = box14881_1_gram17_run32 := by decide +kernel

private theorem box14881_1_gram17_run : box14881_1_gram15_right.bind (run row14881Orientation.signs 33 0x64a996b796a4b6329480648032b886b782b56375b253b692659296526052408192b032b096b7639795b375b3978380735073b25394b032b053b887b392b3b983b253) = box14881_1_gram17_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x64a996b796a4b6329480648032b886b782b56375b253b692659296526052408192b032b096b7639795b375b3978380735073b25394b032b053b887b392b3b983b253 box14881_1_gram17_run0_eq (box14881_1_gram17_run32_eq)

def box14881_1_gram17 : Tree 12 := .close 33 0x64a996b796a4b6329480648032b886b782b56375b253b692659296526052408192b032b096b7639795b375b3978380735073b25394b032b053b887b392b3b983b253
private theorem box14881_1_gram17_checked : box14881_1_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box14881_1_gram17_run (by decide +kernel)

def box14881_1_gram15 : Tree 12 := .split 1 0xb081 3 11 (-86505817105703) box14881_1_gram16 box14881_1_gram17
private theorem box14881_1_gram15_checked : box14881_1_gram15.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box14881_1_gram15_run box14881_1_gram15_left_eq box14881_1_gram15_right_eq box14881_1_gram16_checked box14881_1_gram17_checked

private def box14881_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031))).map Grid.toRows)
private def box14881_1_gram18_run0 : Option (Grid 12) := box14881_1_gram18_run0Rows.map Grid.ofRows
private theorem box14881_1_gram18_run0_eq : (box14881_1_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031)) = box14881_1_gram18_run0 := by decide +kernel

private theorem box14881_1_gram18_run : box14881_1_gram14_right.bind (run row14881Orientation.signs 2 0xb041b031) = box14881_1_gram18_run0 :=
  box14881_1_gram18_run0_eq

private def box14881_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram18_run0 0 0 3 11 (-86505817105703) false).map Grid.toRows)
private def box14881_1_gram18_left : Option (Grid 12) := box14881_1_gram18_leftRows.map Grid.ofRows
private theorem box14881_1_gram18_left_eq : splitChild? row14881Orientation.signs box14881_1_gram18_run0 0 0 3 11 (-86505817105703) false = box14881_1_gram18_left := by decide +kernel

private def box14881_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram18_run0 0 0 3 11 (-86505817105703) true).map Grid.toRows)
private def box14881_1_gram18_right : Option (Grid 12) := box14881_1_gram18_rightRows.map Grid.ofRows
private theorem box14881_1_gram18_right_eq : splitChild? row14881Orientation.signs box14881_1_gram18_run0 0 0 3 11 (-86505817105703) true = box14881_1_gram18_right := by decide +kernel

private def box14881_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram18_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_1_gram19_run0 : Option (Grid 12) := box14881_1_gram19_run0Rows.map Grid.ofRows
private theorem box14881_1_gram19_run0_eq : (box14881_1_gram18_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_1_gram19_run0 := by decide +kernel

private theorem box14881_1_gram19_run : box14881_1_gram18_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_1_gram19_run0 :=
  box14881_1_gram19_run0_eq

def box14881_1_gram19 : Tree 12 := .close 1 0xb031
private theorem box14881_1_gram19_checked : box14881_1_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram19_run (by decide +kernel)

private def box14881_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram18_right.bind (run row14881Orientation.signs 25 0x976596a46453653232b064a9967563756592965292b096b795b375b354b39783b25394b032b053b887b392b3b983b25343b1))).map Grid.toRows)
private def box14881_1_gram20_run0 : Option (Grid 12) := box14881_1_gram20_run0Rows.map Grid.ofRows
private theorem box14881_1_gram20_run0_eq : (box14881_1_gram18_right.bind (run row14881Orientation.signs 25 0x976596a46453653232b064a9967563756592965292b096b795b375b354b39783b25394b032b053b887b392b3b983b25343b1)) = box14881_1_gram20_run0 := by decide +kernel

private theorem box14881_1_gram20_run : box14881_1_gram18_right.bind (run row14881Orientation.signs 25 0x976596a46453653232b064a9967563756592965292b096b795b375b354b39783b25394b032b053b887b392b3b983b25343b1) = box14881_1_gram20_run0 :=
  box14881_1_gram20_run0_eq

def box14881_1_gram20 : Tree 12 := .close 25 0x976596a46453653232b064a9967563756592965292b096b795b375b354b39783b25394b032b053b887b392b3b983b25343b1
private theorem box14881_1_gram20_checked : box14881_1_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box14881_1_gram20_run (by decide +kernel)

def box14881_1_gram18 : Tree 12 := .split 2 0xb041b031 3 11 (-86505817105703) box14881_1_gram19 box14881_1_gram20
private theorem box14881_1_gram18_checked : box14881_1_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram18_run box14881_1_gram18_left_eq box14881_1_gram18_right_eq box14881_1_gram19_checked box14881_1_gram20_checked

def box14881_1_gram14 : Tree 12 := .split 7 0xb052507353b8928595b3b093b983 1 11 (130865605760015) box14881_1_gram15 box14881_1_gram18
private theorem box14881_1_gram14_checked : box14881_1_gram14.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box14881_1_gram14_run box14881_1_gram14_left_eq box14881_1_gram14_right_eq box14881_1_gram15_checked box14881_1_gram18_checked

private def box14881_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram13_right.bind (run row14881Orientation.signs 19 0x3210605242b0218053b8b397b09782b5978351835073b25353b8b397928597b387b395b3b973))).map Grid.toRows)
private def box14881_1_gram21_run0 : Option (Grid 12) := box14881_1_gram21_run0Rows.map Grid.ofRows
private theorem box14881_1_gram21_run0_eq : (box14881_1_gram13_right.bind (run row14881Orientation.signs 19 0x3210605242b0218053b8b397b09782b5978351835073b25353b8b397928597b387b395b3b973)) = box14881_1_gram21_run0 := by decide +kernel

private theorem box14881_1_gram21_run : box14881_1_gram13_right.bind (run row14881Orientation.signs 19 0x3210605242b0218053b8b397b09782b5978351835073b25353b8b397928597b387b395b3b973) = box14881_1_gram21_run0 :=
  box14881_1_gram21_run0_eq

private def box14881_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram21_run0 0 0 1 11 (130865605760015) false).map Grid.toRows)
private def box14881_1_gram21_left : Option (Grid 12) := box14881_1_gram21_leftRows.map Grid.ofRows
private theorem box14881_1_gram21_left_eq : splitChild? row14881Orientation.signs box14881_1_gram21_run0 0 0 1 11 (130865605760015) false = box14881_1_gram21_left := by decide +kernel

private def box14881_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram21_run0 0 0 1 11 (130865605760015) true).map Grid.toRows)
private def box14881_1_gram21_right : Option (Grid 12) := box14881_1_gram21_rightRows.map Grid.ofRows
private theorem box14881_1_gram21_right_eq : splitChild? row14881Orientation.signs box14881_1_gram21_run0 0 0 1 11 (130865605760015) true = box14881_1_gram21_right := by decide +kernel

private def box14881_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram21_left.bind (run row14881Orientation.signs 2 0x32b0b253))).map Grid.toRows)
private def box14881_1_gram22_run0 : Option (Grid 12) := box14881_1_gram22_run0Rows.map Grid.ofRows
private theorem box14881_1_gram22_run0_eq : (box14881_1_gram21_left.bind (run row14881Orientation.signs 2 0x32b0b253)) = box14881_1_gram22_run0 := by decide +kernel

private theorem box14881_1_gram22_run : box14881_1_gram21_left.bind (run row14881Orientation.signs 2 0x32b0b253) = box14881_1_gram22_run0 :=
  box14881_1_gram22_run0_eq

private def box14881_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram22_run0 0 0 3 11 (-62317782417476) false).map Grid.toRows)
private def box14881_1_gram22_left : Option (Grid 12) := box14881_1_gram22_leftRows.map Grid.ofRows
private theorem box14881_1_gram22_left_eq : splitChild? row14881Orientation.signs box14881_1_gram22_run0 0 0 3 11 (-62317782417476) false = box14881_1_gram22_left := by decide +kernel

private def box14881_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram22_run0 0 0 3 11 (-62317782417476) true).map Grid.toRows)
private def box14881_1_gram22_right : Option (Grid 12) := box14881_1_gram22_rightRows.map Grid.ofRows
private theorem box14881_1_gram22_right_eq : splitChild? row14881Orientation.signs box14881_1_gram22_run0 0 0 3 11 (-62317782417476) true = box14881_1_gram22_right := by decide +kernel

private def box14881_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram22_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536532648086b763756592b671618086b763b796a4b67192b06480618086b76084b253b67194b032b0618086b76084b6926152b052605292b06480218086b7b697b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253))).map Grid.toRows)
private def box14881_1_gram23_run0 : Option (Grid 12) := box14881_1_gram23_run0Rows.map Grid.ofRows
private theorem box14881_1_gram23_run0_eq : (box14881_1_gram22_left.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536532648086b763756592b671618086b763b796a4b67192b06480618086b76084b253b67194b032b0618086b76084b6926152b052605292b06480218086b7b697b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253)) = box14881_1_gram23_run0 := by decide +kernel

private def box14881_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram23_run0.bind (run row14881Orientation.signs 25 0x64a996b794a6967596a4b6536532648086b763756592b671618086b763b796a4b67192b06480618086b76084b253b67194b0))).map Grid.toRows)
private def box14881_1_gram23_run32 : Option (Grid 12) := box14881_1_gram23_run32Rows.map Grid.ofRows
private theorem box14881_1_gram23_run32_eq : (box14881_1_gram23_run0.bind (run row14881Orientation.signs 25 0x64a996b794a6967596a4b6536532648086b763756592b671618086b763b796a4b67192b06480618086b76084b253b67194b0)) = box14881_1_gram23_run32 := by decide +kernel

private theorem box14881_1_gram23_run : box14881_1_gram22_left.bind (run row14881Orientation.signs 57 0x64a996b794a6967596a4b6536532648086b763756592b671618086b763b796a4b67192b06480618086b76084b253b67194b032b0618086b76084b6926152b052605292b06480218086b7b697b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253) = box14881_1_gram23_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x64a996b794a6967596a4b6536532648086b763756592b671618086b763b796a4b67192b06480618086b76084b253b67194b032b0618086b76084b6926152b052605292b06480218086b7b697b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253 box14881_1_gram23_run0_eq (box14881_1_gram23_run32_eq)

def box14881_1_gram23 : Tree 12 := .close 57 0x64a996b794a6967596a4b6536532648086b763756592b671618086b763b796a4b67192b06480618086b76084b253b67194b032b0618086b76084b6926152b052605292b06480218086b7b697b09782b595b375b3519397835073b253659292b032b053b896b787b395b392b3b093b983b253
private theorem box14881_1_gram23_checked : box14881_1_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram23_run (by decide +kernel)

private def box14881_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973))).map Grid.toRows)
private def box14881_1_gram24_run0 : Option (Grid 12) := box14881_1_gram24_run0Rows.map Grid.ofRows
private theorem box14881_1_gram24_run0_eq : (box14881_1_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973)) = box14881_1_gram24_run0 := by decide +kernel

private theorem box14881_1_gram24_run : box14881_1_gram22_right.bind (run row14881Orientation.signs 5 0xb931b38787b391b3b973) = box14881_1_gram24_run0 :=
  box14881_1_gram24_run0_eq

def box14881_1_gram24 : Tree 12 := .close 5 0xb931b38787b391b3b973
private theorem box14881_1_gram24_checked : box14881_1_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box14881_1_gram24_run (by decide +kernel)

def box14881_1_gram22 : Tree 12 := .split 2 0x32b0b253 3 11 (-62317782417476) box14881_1_gram23 box14881_1_gram24
private theorem box14881_1_gram22_checked : box14881_1_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box14881_1_gram22_run box14881_1_gram22_left_eq box14881_1_gram22_right_eq box14881_1_gram23_checked box14881_1_gram24_checked

private def box14881_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram21_right.bind (run row14881Orientation.signs 7 0xb25332b0b253a04132b0a1b4b041))).map Grid.toRows)
private def box14881_1_gram25_run0 : Option (Grid 12) := box14881_1_gram25_run0Rows.map Grid.ofRows
private theorem box14881_1_gram25_run0_eq : (box14881_1_gram21_right.bind (run row14881Orientation.signs 7 0xb25332b0b253a04132b0a1b4b041)) = box14881_1_gram25_run0 := by decide +kernel

private theorem box14881_1_gram25_run : box14881_1_gram21_right.bind (run row14881Orientation.signs 7 0xb25332b0b253a04132b0a1b4b041) = box14881_1_gram25_run0 :=
  box14881_1_gram25_run0_eq

private def box14881_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram25_run0 0 0 3 11 (-62317782417476) false).map Grid.toRows)
private def box14881_1_gram25_left : Option (Grid 12) := box14881_1_gram25_leftRows.map Grid.ofRows
private theorem box14881_1_gram25_left_eq : splitChild? row14881Orientation.signs box14881_1_gram25_run0 0 0 3 11 (-62317782417476) false = box14881_1_gram25_left := by decide +kernel

private def box14881_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram25_run0 0 0 3 11 (-62317782417476) true).map Grid.toRows)
private def box14881_1_gram25_right : Option (Grid 12) := box14881_1_gram25_rightRows.map Grid.ofRows
private theorem box14881_1_gram25_right_eq : splitChild? row14881Orientation.signs box14881_1_gram25_run0 0 0 3 11 (-62317782417476) true = box14881_1_gram25_right := by decide +kernel

private def box14881_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram25_left.bind (run row14881Orientation.signs 32 0x864242b1864064a996b786b794a642a6967596a482b36532a281b67132b064806180218086b763b782b56084b253b67132b06480618086b7b253b6926152605292b032b0218051b35073b253659294b092b032b0a8b953b896b782b587b395b375b392b3b093b983b253))).map Grid.toRows)
private def box14881_1_gram26_run0 : Option (Grid 12) := box14881_1_gram26_run0Rows.map Grid.ofRows
private theorem box14881_1_gram26_run0_eq : (box14881_1_gram25_left.bind (run row14881Orientation.signs 32 0x864242b1864064a996b786b794a642a6967596a482b36532a281b67132b064806180218086b763b782b56084b253b67132b06480618086b7b253b6926152605292b032b0218051b35073b253659294b092b032b0a8b953b896b782b587b395b375b392b3b093b983b253)) = box14881_1_gram26_run0 := by decide +kernel

private def box14881_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram26_run0.bind (run row14881Orientation.signs 21 0x864242b1864064a996b786b794a642a6967596a482b36532a281b67132b064806180218086b763b782b5))).map Grid.toRows)
private def box14881_1_gram26_run32 : Option (Grid 12) := box14881_1_gram26_run32Rows.map Grid.ofRows
private theorem box14881_1_gram26_run32_eq : (box14881_1_gram26_run0.bind (run row14881Orientation.signs 21 0x864242b1864064a996b786b794a642a6967596a482b36532a281b67132b064806180218086b763b782b5)) = box14881_1_gram26_run32 := by decide +kernel

private theorem box14881_1_gram26_run : box14881_1_gram25_left.bind (run row14881Orientation.signs 53 0x864242b1864064a996b786b794a642a6967596a482b36532a281b67132b064806180218086b763b782b56084b253b67132b06480618086b7b253b6926152605292b032b0218051b35073b253659294b092b032b0a8b953b896b782b587b395b375b392b3b093b983b253) = box14881_1_gram26_run32 :=
  run_from_eq row14881Orientation.signs 32 21 0x864242b1864064a996b786b794a642a6967596a482b36532a281b67132b064806180218086b763b782b56084b253b67132b06480618086b7b253b6926152605292b032b0218051b35073b253659294b092b032b0a8b953b896b782b587b395b375b392b3b093b983b253 box14881_1_gram26_run0_eq (box14881_1_gram26_run32_eq)

def box14881_1_gram26 : Tree 12 := .close 53 0x864242b1864064a996b786b794a642a6967596a482b36532a281b67132b064806180218086b763b782b56084b253b67132b06480618086b7b253b6926152605292b032b0218051b35073b253659294b092b032b0a8b953b896b782b587b395b375b392b3b093b983b253
private theorem box14881_1_gram26_checked : box14881_1_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram26_run (by decide +kernel)

private def box14881_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram25_right.bind (run row14881Orientation.signs 32 0xb0a4ba93a0626052a342b04242b1a281432132b0218042a6a27682b5a795608495b395735073b2537253a592a28192b032b064802180a8b995b875b853b8a59886b753b7b697b097b38782b597b387b395b392b3b973b25332b0))).map Grid.toRows)
private def box14881_1_gram27_run0 : Option (Grid 12) := box14881_1_gram27_run0Rows.map Grid.ofRows
private theorem box14881_1_gram27_run0_eq : (box14881_1_gram25_right.bind (run row14881Orientation.signs 32 0xb0a4ba93a0626052a342b04242b1a281432132b0218042a6a27682b5a795608495b395735073b2537253a592a28192b032b064802180a8b995b875b853b8a59886b753b7b697b097b38782b597b387b395b392b3b973b25332b0)) = box14881_1_gram27_run0 := by decide +kernel

private def box14881_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram27_run0.bind (run row14881Orientation.signs 13 0xb0a4ba93a0626052a342b04242b1a281432132b0218042a6a276))).map Grid.toRows)
private def box14881_1_gram27_run32 : Option (Grid 12) := box14881_1_gram27_run32Rows.map Grid.ofRows
private theorem box14881_1_gram27_run32_eq : (box14881_1_gram27_run0.bind (run row14881Orientation.signs 13 0xb0a4ba93a0626052a342b04242b1a281432132b0218042a6a276)) = box14881_1_gram27_run32 := by decide +kernel

private theorem box14881_1_gram27_run : box14881_1_gram25_right.bind (run row14881Orientation.signs 45 0xb0a4ba93a0626052a342b04242b1a281432132b0218042a6a27682b5a795608495b395735073b2537253a592a28192b032b064802180a8b995b875b853b8a59886b753b7b697b097b38782b597b387b395b392b3b973b25332b0) = box14881_1_gram27_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0xb0a4ba93a0626052a342b04242b1a281432132b0218042a6a27682b5a795608495b395735073b2537253a592a28192b032b064802180a8b995b875b853b8a59886b753b7b697b097b38782b597b387b395b392b3b973b25332b0 box14881_1_gram27_run0_eq (box14881_1_gram27_run32_eq)

def box14881_1_gram27 : Tree 12 := .close 45 0xb0a4ba93a0626052a342b04242b1a281432132b0218042a6a27682b5a795608495b395735073b2537253a592a28192b032b064802180a8b995b875b853b8a59886b753b7b697b097b38782b597b387b395b392b3b973b25332b0
private theorem box14881_1_gram27_checked : box14881_1_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box14881_1_gram27_run (by decide +kernel)

def box14881_1_gram25 : Tree 12 := .split 7 0xb25332b0b253a04132b0a1b4b041 3 11 (-62317782417476) box14881_1_gram26 box14881_1_gram27
private theorem box14881_1_gram25_checked : box14881_1_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram25_run box14881_1_gram25_left_eq box14881_1_gram25_right_eq box14881_1_gram26_checked box14881_1_gram27_checked

def box14881_1_gram21 : Tree 12 := .split 19 0x3210605242b0218053b8b397b09782b5978351835073b25353b8b397928597b387b395b3b973 1 11 (130865605760015) box14881_1_gram22 box14881_1_gram25
private theorem box14881_1_gram21_checked : box14881_1_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram21_run box14881_1_gram21_left_eq box14881_1_gram21_right_eq box14881_1_gram22_checked box14881_1_gram25_checked

def box14881_1_gram13 : Tree 12 := .split 0 0x0 3 11 (-73221327343346) box14881_1_gram14 box14881_1_gram21
private theorem box14881_1_gram13_checked : box14881_1_gram13.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box14881_1_gram13_run box14881_1_gram13_left_eq box14881_1_gram13_right_eq box14881_1_gram14_checked box14881_1_gram21_checked

private def box14881_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram12_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_1_gram28_run0 : Option (Grid 12) := box14881_1_gram28_run0Rows.map Grid.ofRows
private theorem box14881_1_gram28_run0_eq : (box14881_1_gram12_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_1_gram28_run0 := by decide +kernel

private theorem box14881_1_gram28_run : box14881_1_gram12_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_1_gram28_run0 :=
  box14881_1_gram28_run0_eq

private def box14881_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram28_run0 0 0 3 11 (-74868630239013) false).map Grid.toRows)
private def box14881_1_gram28_left : Option (Grid 12) := box14881_1_gram28_leftRows.map Grid.ofRows
private theorem box14881_1_gram28_left_eq : splitChild? row14881Orientation.signs box14881_1_gram28_run0 0 0 3 11 (-74868630239013) false = box14881_1_gram28_left := by decide +kernel

private def box14881_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram28_run0 0 0 3 11 (-74868630239013) true).map Grid.toRows)
private def box14881_1_gram28_right : Option (Grid 12) := box14881_1_gram28_rightRows.map Grid.ofRows
private theorem box14881_1_gram28_right_eq : splitChild? row14881Orientation.signs box14881_1_gram28_run0 0 0 3 11 (-74868630239013) true = box14881_1_gram28_right := by decide +kernel

private def box14881_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram28_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_1_gram29_run0 : Option (Grid 12) := box14881_1_gram29_run0Rows.map Grid.ofRows
private theorem box14881_1_gram29_run0_eq : (box14881_1_gram28_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_1_gram29_run0 := by decide +kernel

private theorem box14881_1_gram29_run : box14881_1_gram28_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_1_gram29_run0 :=
  box14881_1_gram29_run0_eq

def box14881_1_gram29 : Tree 12 := .close 1 0xb031
private theorem box14881_1_gram29_checked : box14881_1_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram29_run (by decide +kernel)

private def box14881_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram28_right.bind (run row14881Orientation.signs 18 0x61206052218082b55073b25332b0b25370b953b8b397b097978387b3b983b397978387b3))).map Grid.toRows)
private def box14881_1_gram30_run0 : Option (Grid 12) := box14881_1_gram30_run0Rows.map Grid.ofRows
private theorem box14881_1_gram30_run0_eq : (box14881_1_gram28_right.bind (run row14881Orientation.signs 18 0x61206052218082b55073b25332b0b25370b953b8b397b097978387b3b983b397978387b3)) = box14881_1_gram30_run0 := by decide +kernel

private theorem box14881_1_gram30_run : box14881_1_gram28_right.bind (run row14881Orientation.signs 18 0x61206052218082b55073b25332b0b25370b953b8b397b097978387b3b983b397978387b3) = box14881_1_gram30_run0 :=
  box14881_1_gram30_run0_eq

private def box14881_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram30_run0 0 0 3 11 (-62907295900141) false).map Grid.toRows)
private def box14881_1_gram30_left : Option (Grid 12) := box14881_1_gram30_leftRows.map Grid.ofRows
private theorem box14881_1_gram30_left_eq : splitChild? row14881Orientation.signs box14881_1_gram30_run0 0 0 3 11 (-62907295900141) false = box14881_1_gram30_left := by decide +kernel

private def box14881_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_1_gram30_run0 0 0 3 11 (-62907295900141) true).map Grid.toRows)
private def box14881_1_gram30_right : Option (Grid 12) := box14881_1_gram30_rightRows.map Grid.ofRows
private theorem box14881_1_gram30_right_eq : splitChild? row14881Orientation.signs box14881_1_gram30_run0 0 0 3 11 (-62907295900141) true = box14881_1_gram30_right := by decide +kernel

private def box14881_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram30_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_1_gram31_run0 : Option (Grid 12) := box14881_1_gram31_run0Rows.map Grid.ofRows
private theorem box14881_1_gram31_run0_eq : (box14881_1_gram30_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_1_gram31_run0 := by decide +kernel

private theorem box14881_1_gram31_run : box14881_1_gram30_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_1_gram31_run0 :=
  box14881_1_gram31_run0_eq

def box14881_1_gram31 : Tree 12 := .close 1 0xb031
private theorem box14881_1_gram31_checked : box14881_1_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box14881_1_gram31_run (by decide +kernel)

private def box14881_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram30_right.bind (run row14881Orientation.signs 32 0x864242b1864142b064806180218064a961a996b786b742a696a4608491b381b3b19380736052a281b67194b0648061802180a8b9509886b7b697b397b09782b5a1b497b387b395b381b371b370b3b193b973b25332b0))).map Grid.toRows)
private def box14881_1_gram32_run0 : Option (Grid 12) := box14881_1_gram32_run0Rows.map Grid.ofRows
private theorem box14881_1_gram32_run0_eq : (box14881_1_gram30_right.bind (run row14881Orientation.signs 32 0x864242b1864142b064806180218064a961a996b786b742a696a4608491b381b3b19380736052a281b67194b0648061802180a8b9509886b7b697b397b09782b5a1b497b387b395b381b371b370b3b193b973b25332b0)) = box14881_1_gram32_run0 := by decide +kernel

private def box14881_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_1_gram32_run0.bind (run row14881Orientation.signs 11 0x864242b1864142b064806180218064a961a996b786b7))).map Grid.toRows)
private def box14881_1_gram32_run32 : Option (Grid 12) := box14881_1_gram32_run32Rows.map Grid.ofRows
private theorem box14881_1_gram32_run32_eq : (box14881_1_gram32_run0.bind (run row14881Orientation.signs 11 0x864242b1864142b064806180218064a961a996b786b7)) = box14881_1_gram32_run32 := by decide +kernel

private theorem box14881_1_gram32_run : box14881_1_gram30_right.bind (run row14881Orientation.signs 43 0x864242b1864142b064806180218064a961a996b786b742a696a4608491b381b3b19380736052a281b67194b0648061802180a8b9509886b7b697b397b09782b5a1b497b387b395b381b371b370b3b193b973b25332b0) = box14881_1_gram32_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x864242b1864142b064806180218064a961a996b786b742a696a4608491b381b3b19380736052a281b67194b0648061802180a8b9509886b7b697b397b09782b5a1b497b387b395b381b371b370b3b193b973b25332b0 box14881_1_gram32_run0_eq (box14881_1_gram32_run32_eq)

def box14881_1_gram32 : Tree 12 := .close 43 0x864242b1864142b064806180218064a961a996b786b742a696a4608491b381b3b19380736052a281b67194b0648061802180a8b9509886b7b697b397b09782b5a1b497b387b395b381b371b370b3b193b973b25332b0
private theorem box14881_1_gram32_checked : box14881_1_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box14881_1_gram32_run (by decide +kernel)

def box14881_1_gram30 : Tree 12 := .split 18 0x61206052218082b55073b25332b0b25370b953b8b397b097978387b3b983b397978387b3 3 11 (-62907295900141) box14881_1_gram31 box14881_1_gram32
private theorem box14881_1_gram30_checked : box14881_1_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram30_run box14881_1_gram30_left_eq box14881_1_gram30_right_eq box14881_1_gram31_checked box14881_1_gram32_checked

def box14881_1_gram28 : Tree 12 := .split 1 0xb041 3 11 (-74868630239013) box14881_1_gram29 box14881_1_gram30
private theorem box14881_1_gram28_checked : box14881_1_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram28_run box14881_1_gram28_left_eq box14881_1_gram28_right_eq box14881_1_gram29_checked box14881_1_gram30_checked

def box14881_1_gram12 : Tree 12 := .split 1 0xb397 1 11 (148109397526592) box14881_1_gram13 box14881_1_gram28
private theorem box14881_1_gram12_checked : box14881_1_gram12.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram12_run box14881_1_gram12_left_eq box14881_1_gram12_right_eq box14881_1_gram13_checked box14881_1_gram28_checked

def box14881_1_gram10 : Tree 12 := .split 0 0x0 3 11 (-99790306868059) box14881_1_gram11 box14881_1_gram12
private theorem box14881_1_gram10_checked : box14881_1_gram10.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_1_gram10_run box14881_1_gram10_left_eq box14881_1_gram10_right_eq box14881_1_gram11_checked box14881_1_gram12_checked

def box14881_1_gram0 : Tree 12 := .split 16 0xb285321082b5b2852130321082b5b285b340213043103210b09782b5b0814081 1 11 (113621813993439) box14881_1_gram1 box14881_1_gram10
private theorem box14881_1_gram0_checked : box14881_1_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_1_start = true :=
  Tree.checkToFrom_split_eq box14881_1_gram0_run box14881_1_gram0_left_eq box14881_1_gram0_right_eq box14881_1_gram1_checked box14881_1_gram10_checked

def box14881_1 : CoherenceTree 12 := .box box14881_1_gram0

theorem box14881_1_checked : box14881_1.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box14881_1_gram0)
    box14881_1_start_eq box14881_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
