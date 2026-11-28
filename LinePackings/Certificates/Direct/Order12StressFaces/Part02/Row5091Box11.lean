module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box5091_11_start : Option (Grid 12) := box5091_11_startRows.map Grid.ofRows
private theorem box5091_11_start_eq : (some (angleStart row5091Pattern row5091Cuts (207851678114774, 208221114021707))) = box5091_11_start := by decide +kernel

private def box5091_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_start.bind (run row5091Orientation.signs 4 0x4031438174835163))).map Grid.toRows)
private def box5091_11_gram0_run0 : Option (Grid 12) := box5091_11_gram0_run0Rows.map Grid.ofRows
private theorem box5091_11_gram0_run0_eq : (box5091_11_start.bind (run row5091Orientation.signs 4 0x4031438174835163)) = box5091_11_gram0_run0 := by decide +kernel

private theorem box5091_11_gram0_run : box5091_11_start.bind (run row5091Orientation.signs 4 0x4031438174835163) = box5091_11_gram0_run0 :=
  box5091_11_gram0_run0_eq

private def box5091_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram0_run0 0 0 6 7 (115230445293323) false).map Grid.toRows)
private def box5091_11_gram0_left : Option (Grid 12) := box5091_11_gram0_leftRows.map Grid.ofRows
private theorem box5091_11_gram0_left_eq : splitChild? row5091Orientation.signs box5091_11_gram0_run0 0 0 6 7 (115230445293323) false = box5091_11_gram0_left := by decide +kernel

private def box5091_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram0_run0 0 0 6 7 (115230445293323) true).map Grid.toRows)
private def box5091_11_gram0_right : Option (Grid 12) := box5091_11_gram0_rightRows.map Grid.ofRows
private theorem box5091_11_gram0_right_eq : splitChild? row5091Orientation.signs box5091_11_gram0_run0 0 0 6 7 (115230445293323) true = box5091_11_gram0_right := by decide +kernel

private def box5091_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram0_left.bind (run row5091Orientation.signs 8 0x6032321021303261213032102130326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_11_gram1_run0 : Option (Grid 12) := box5091_11_gram1_run0Rows.map Grid.ofRows
private theorem box5091_11_gram1_run0_eq : (box5091_11_gram0_left.bind (run row5091Orientation.signs 8 0x6032321021303261213032102130326121303210326121303210326121303210)) = box5091_11_gram1_run0 := by decide +kernel

private def box5091_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram1_run0.bind (run row5091Orientation.signs 8 0x60323210213032612130321021303261))).map Grid.toRows)
private def box5091_11_gram1_run8 : Option (Grid 12) := box5091_11_gram1_run8Rows.map Grid.ofRows
private theorem box5091_11_gram1_run8_eq : (box5091_11_gram1_run0.bind (run row5091Orientation.signs 8 0x60323210213032612130321021303261)) = box5091_11_gram1_run8 := by decide +kernel

private theorem box5091_11_gram1_run : box5091_11_gram0_left.bind (run row5091Orientation.signs 16 0x6032321021303261213032102130326121303210326121303210326121303210) = box5091_11_gram1_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0x6032321021303261213032102130326121303210326121303210326121303210 box5091_11_gram1_run0_eq (box5091_11_gram1_run8_eq)

private def box5091_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram1_run8 0 0 5 6 (104621508048946) false).map Grid.toRows)
private def box5091_11_gram1_left : Option (Grid 12) := box5091_11_gram1_leftRows.map Grid.ofRows
private theorem box5091_11_gram1_left_eq : splitChild? row5091Orientation.signs box5091_11_gram1_run8 0 0 5 6 (104621508048946) false = box5091_11_gram1_left := by decide +kernel

private def box5091_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram1_run8 0 0 5 6 (104621508048946) true).map Grid.toRows)
private def box5091_11_gram1_right : Option (Grid 12) := box5091_11_gram1_rightRows.map Grid.ofRows
private theorem box5091_11_gram1_right_eq : splitChild? row5091Orientation.signs box5091_11_gram1_run8 0 0 5 6 (104621508048946) true = box5091_11_gram1_right := by decide +kernel

private theorem box5091_11_gram2_run : box5091_11_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_11_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_11_gram1_left

private def box5091_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram1_left 0 0 6 7 (72427267108042) false).map Grid.toRows)
private def box5091_11_gram2_left : Option (Grid 12) := box5091_11_gram2_leftRows.map Grid.ofRows
private theorem box5091_11_gram2_left_eq : splitChild? row5091Orientation.signs box5091_11_gram1_left 0 0 6 7 (72427267108042) false = box5091_11_gram2_left := by decide +kernel

private def box5091_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram1_left 0 0 6 7 (72427267108042) true).map Grid.toRows)
private def box5091_11_gram2_right : Option (Grid 12) := box5091_11_gram2_rightRows.map Grid.ofRows
private theorem box5091_11_gram2_right_eq : splitChild? row5091Orientation.signs box5091_11_gram1_left 0 0 6 7 (72427267108042) true = box5091_11_gram2_right := by decide +kernel

private def box5091_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram2_left.bind (run row5091Orientation.signs 8 0x70627632703260323270723032b7b37670636072))).map Grid.toRows)
private def box5091_11_gram3_run0 : Option (Grid 12) := box5091_11_gram3_run0Rows.map Grid.ofRows
private theorem box5091_11_gram3_run0_eq : (box5091_11_gram2_left.bind (run row5091Orientation.signs 8 0x70627632703260323270723032b7b37670636072)) = box5091_11_gram3_run0 := by decide +kernel

private def box5091_11_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram3_run0.bind (run row5091Orientation.signs 2 0x70627632))).map Grid.toRows)
private def box5091_11_gram3_run8 : Option (Grid 12) := box5091_11_gram3_run8Rows.map Grid.ofRows
private theorem box5091_11_gram3_run8_eq : (box5091_11_gram3_run0.bind (run row5091Orientation.signs 2 0x70627632)) = box5091_11_gram3_run8 := by decide +kernel

private theorem box5091_11_gram3_run : box5091_11_gram2_left.bind (run row5091Orientation.signs 10 0x70627632703260323270723032b7b37670636072) = box5091_11_gram3_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0x70627632703260323270723032b7b37670636072 box5091_11_gram3_run0_eq (box5091_11_gram3_run8_eq)

def box5091_11_gram3 : Tree 12 := .close 10 0x70627632703260323270723032b7b37670636072
private theorem box5091_11_gram3_checked : box5091_11_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_11_gram3_run (by decide +kernel)

private def box5091_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram2_right.bind (run row5091Orientation.signs 8 0x3210603242102130321021303210213032b7a387b3768762))).map Grid.toRows)
private def box5091_11_gram4_run0 : Option (Grid 12) := box5091_11_gram4_run0Rows.map Grid.ofRows
private theorem box5091_11_gram4_run0_eq : (box5091_11_gram2_right.bind (run row5091Orientation.signs 8 0x3210603242102130321021303210213032b7a387b3768762)) = box5091_11_gram4_run0 := by decide +kernel

private def box5091_11_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram4_run0.bind (run row5091Orientation.signs 4 0x3210603242102130))).map Grid.toRows)
private def box5091_11_gram4_run8 : Option (Grid 12) := box5091_11_gram4_run8Rows.map Grid.ofRows
private theorem box5091_11_gram4_run8_eq : (box5091_11_gram4_run0.bind (run row5091Orientation.signs 4 0x3210603242102130)) = box5091_11_gram4_run8 := by decide +kernel

private theorem box5091_11_gram4_run : box5091_11_gram2_right.bind (run row5091Orientation.signs 12 0x3210603242102130321021303210213032b7a387b3768762) = box5091_11_gram4_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x3210603242102130321021303210213032b7a387b3768762 box5091_11_gram4_run0_eq (box5091_11_gram4_run8_eq)

private def box5091_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram4_run8 0 0 5 6 (65058739227022) false).map Grid.toRows)
private def box5091_11_gram4_left : Option (Grid 12) := box5091_11_gram4_leftRows.map Grid.ofRows
private theorem box5091_11_gram4_left_eq : splitChild? row5091Orientation.signs box5091_11_gram4_run8 0 0 5 6 (65058739227022) false = box5091_11_gram4_left := by decide +kernel

private def box5091_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram4_run8 0 0 5 6 (65058739227022) true).map Grid.toRows)
private def box5091_11_gram4_right : Option (Grid 12) := box5091_11_gram4_rightRows.map Grid.ofRows
private theorem box5091_11_gram4_right_eq : splitChild? row5091Orientation.signs box5091_11_gram4_run8 0 0 5 6 (65058739227022) true = box5091_11_gram4_right := by decide +kernel

private theorem box5091_11_gram5_run : box5091_11_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_11_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_11_gram4_left

private def box5091_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram4_left 0 0 6 7 (93828856200682) false).map Grid.toRows)
private def box5091_11_gram5_left : Option (Grid 12) := box5091_11_gram5_leftRows.map Grid.ofRows
private theorem box5091_11_gram5_left_eq : splitChild? row5091Orientation.signs box5091_11_gram4_left 0 0 6 7 (93828856200682) false = box5091_11_gram5_left := by decide +kernel

private def box5091_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram4_left 0 0 6 7 (93828856200682) true).map Grid.toRows)
private def box5091_11_gram5_right : Option (Grid 12) := box5091_11_gram5_rightRows.map Grid.ofRows
private theorem box5091_11_gram5_right_eq : splitChild? row5091Orientation.signs box5091_11_gram4_left 0 0 6 7 (93828856200682) true = box5091_11_gram5_right := by decide +kernel

private def box5091_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram5_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376))).map Grid.toRows)
private def box5091_11_gram6_run0 : Option (Grid 12) := box5091_11_gram6_run0Rows.map Grid.ofRows
private theorem box5091_11_gram6_run0_eq : (box5091_11_gram5_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376)) = box5091_11_gram6_run0 := by decide +kernel

private theorem box5091_11_gram6_run : box5091_11_gram5_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376) = box5091_11_gram6_run0 :=
  box5091_11_gram6_run0_eq

def box5091_11_gram6 : Tree 12 := .close 5 0x31203276726332b7b376
private theorem box5091_11_gram6_checked : box5091_11_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_11_gram6_run (by decide +kernel)

private def box5091_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram5_right.bind (run row5091Orientation.signs 8 0x50636032321021303210213032b7b376))).map Grid.toRows)
private def box5091_11_gram7_run0 : Option (Grid 12) := box5091_11_gram7_run0Rows.map Grid.ofRows
private theorem box5091_11_gram7_run0_eq : (box5091_11_gram5_right.bind (run row5091Orientation.signs 8 0x50636032321021303210213032b7b376)) = box5091_11_gram7_run0 := by decide +kernel

private theorem box5091_11_gram7_run : box5091_11_gram5_right.bind (run row5091Orientation.signs 8 0x50636032321021303210213032b7b376) = box5091_11_gram7_run0 :=
  box5091_11_gram7_run0_eq

private def box5091_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram7_run0 0 0 5 6 (45277354816060) false).map Grid.toRows)
private def box5091_11_gram7_left : Option (Grid 12) := box5091_11_gram7_leftRows.map Grid.ofRows
private theorem box5091_11_gram7_left_eq : splitChild? row5091Orientation.signs box5091_11_gram7_run0 0 0 5 6 (45277354816060) false = box5091_11_gram7_left := by decide +kernel

private def box5091_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram7_run0 0 0 5 6 (45277354816060) true).map Grid.toRows)
private def box5091_11_gram7_right : Option (Grid 12) := box5091_11_gram7_rightRows.map Grid.ofRows
private theorem box5091_11_gram7_right_eq : splitChild? row5091Orientation.signs box5091_11_gram7_run0 0 0 5 6 (45277354816060) true = box5091_11_gram7_right := by decide +kernel

private def box5091_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram7_left.bind (run row5091Orientation.signs 1 0x5120))).map Grid.toRows)
private def box5091_11_gram8_run0 : Option (Grid 12) := box5091_11_gram8_run0Rows.map Grid.ofRows
private theorem box5091_11_gram8_run0_eq : (box5091_11_gram7_left.bind (run row5091Orientation.signs 1 0x5120)) = box5091_11_gram8_run0 := by decide +kernel

private theorem box5091_11_gram8_run : box5091_11_gram7_left.bind (run row5091Orientation.signs 1 0x5120) = box5091_11_gram8_run0 :=
  box5091_11_gram8_run0_eq

private def box5091_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram8_run0 0 0 6 7 (104529650747002) false).map Grid.toRows)
private def box5091_11_gram8_left : Option (Grid 12) := box5091_11_gram8_leftRows.map Grid.ofRows
private theorem box5091_11_gram8_left_eq : splitChild? row5091Orientation.signs box5091_11_gram8_run0 0 0 6 7 (104529650747002) false = box5091_11_gram8_left := by decide +kernel

private def box5091_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram8_run0 0 0 6 7 (104529650747002) true).map Grid.toRows)
private def box5091_11_gram8_right : Option (Grid 12) := box5091_11_gram8_rightRows.map Grid.ofRows
private theorem box5091_11_gram8_right_eq : splitChild? row5091Orientation.signs box5091_11_gram8_run0 0 0 6 7 (104529650747002) true = box5091_11_gram8_right := by decide +kernel

private def box5091_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram8_left.bind (run row5091Orientation.signs 3 0x312032767263))).map Grid.toRows)
private def box5091_11_gram9_run0 : Option (Grid 12) := box5091_11_gram9_run0Rows.map Grid.ofRows
private theorem box5091_11_gram9_run0_eq : (box5091_11_gram8_left.bind (run row5091Orientation.signs 3 0x312032767263)) = box5091_11_gram9_run0 := by decide +kernel

private theorem box5091_11_gram9_run : box5091_11_gram8_left.bind (run row5091Orientation.signs 3 0x312032767263) = box5091_11_gram9_run0 :=
  box5091_11_gram9_run0_eq

def box5091_11_gram9 : Tree 12 := .close 3 0x312032767263
private theorem box5091_11_gram9_checked : box5091_11_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box5091_11_gram9_run (by decide +kernel)

private def box5091_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram8_right.bind (run row5091Orientation.signs 8 0x6152613251322130321053b73276b563213053b732b7b576b376b276b5637263))).map Grid.toRows)
private def box5091_11_gram10_run0 : Option (Grid 12) := box5091_11_gram10_run0Rows.map Grid.ofRows
private theorem box5091_11_gram10_run0_eq : (box5091_11_gram8_right.bind (run row5091Orientation.signs 8 0x6152613251322130321053b73276b563213053b732b7b576b376b276b5637263)) = box5091_11_gram10_run0 := by decide +kernel

private def box5091_11_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram10_run0.bind (run row5091Orientation.signs 8 0x6152613251322130321053b73276b563))).map Grid.toRows)
private def box5091_11_gram10_run8 : Option (Grid 12) := box5091_11_gram10_run8Rows.map Grid.ofRows
private theorem box5091_11_gram10_run8_eq : (box5091_11_gram10_run0.bind (run row5091Orientation.signs 8 0x6152613251322130321053b73276b563)) = box5091_11_gram10_run8 := by decide +kernel

private theorem box5091_11_gram10_run : box5091_11_gram8_right.bind (run row5091Orientation.signs 16 0x6152613251322130321053b73276b563213053b732b7b576b376b276b5637263) = box5091_11_gram10_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0x6152613251322130321053b73276b563213053b732b7b576b376b276b5637263 box5091_11_gram10_run0_eq (box5091_11_gram10_run8_eq)

def box5091_11_gram10 : Tree 12 := .close 16 0x6152613251322130321053b73276b563213053b732b7b576b376b276b5637263
private theorem box5091_11_gram10_checked : box5091_11_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram10_run (by decide +kernel)

def box5091_11_gram8 : Tree 12 := .split 1 0x5120 6 7 (104529650747002) box5091_11_gram9 box5091_11_gram10
private theorem box5091_11_gram8_checked : box5091_11_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram8_run box5091_11_gram8_left_eq box5091_11_gram8_right_eq box5091_11_gram9_checked box5091_11_gram10_checked

private def box5091_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram7_right.bind (run row5091Orientation.signs 7 0x7065657370637653605353625062))).map Grid.toRows)
private def box5091_11_gram11_run0 : Option (Grid 12) := box5091_11_gram11_run0Rows.map Grid.ofRows
private theorem box5091_11_gram11_run0_eq : (box5091_11_gram7_right.bind (run row5091Orientation.signs 7 0x7065657370637653605353625062)) = box5091_11_gram11_run0 := by decide +kernel

private theorem box5091_11_gram11_run : box5091_11_gram7_right.bind (run row5091Orientation.signs 7 0x7065657370637653605353625062) = box5091_11_gram11_run0 :=
  box5091_11_gram11_run0_eq

def box5091_11_gram11 : Tree 12 := .close 7 0x7065657370637653605353625062
private theorem box5091_11_gram11_checked : box5091_11_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram11_run (by decide +kernel)

def box5091_11_gram7 : Tree 12 := .split 8 0x50636032321021303210213032b7b376 5 6 (45277354816060) box5091_11_gram8 box5091_11_gram11
private theorem box5091_11_gram7_checked : box5091_11_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box5091_11_gram7_run box5091_11_gram7_left_eq box5091_11_gram7_right_eq box5091_11_gram8_checked box5091_11_gram11_checked

def box5091_11_gram5 : Tree 12 := .split 0 0x0 6 7 (93828856200682) box5091_11_gram6 box5091_11_gram7
private theorem box5091_11_gram5_checked : box5091_11_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram5_run box5091_11_gram5_left_eq box5091_11_gram5_right_eq box5091_11_gram6_checked box5091_11_gram7_checked

private def box5091_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram4_right.bind (run row5091Orientation.signs 8 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032baa375a265605342515341a67551625062))).map Grid.toRows)
private def box5091_11_gram12_run0 : Option (Grid 12) := box5091_11_gram12_run0Rows.map Grid.ofRows
private theorem box5091_11_gram12_run0_eq : (box5091_11_gram4_right.bind (run row5091Orientation.signs 8 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032baa375a265605342515341a67551625062)) = box5091_11_gram12_run0 := by decide +kernel

private def box5091_11_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram12_run0.bind (run row5091Orientation.signs 8 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032ba))).map Grid.toRows)
private def box5091_11_gram12_run8 : Option (Grid 12) := box5091_11_gram12_run8Rows.map Grid.ofRows
private theorem box5091_11_gram12_run8_eq : (box5091_11_gram12_run0.bind (run row5091Orientation.signs 8 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032ba)) = box5091_11_gram12_run8 := by decide +kernel

private def box5091_11_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram12_run8.bind (run row5091Orientation.signs 7 0xb0a5a075b5a3a073b563b0636053))).map Grid.toRows)
private def box5091_11_gram12_run16 : Option (Grid 12) := box5091_11_gram12_run16Rows.map Grid.ofRows
private theorem box5091_11_gram12_run16_eq : (box5091_11_gram12_run8.bind (run row5091Orientation.signs 7 0xb0a5a075b5a3a073b563b0636053)) = box5091_11_gram12_run16 := by decide +kernel

private theorem box5091_11_gram12_run : box5091_11_gram4_right.bind (run row5091Orientation.signs 23 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032baa375a265605342515341a67551625062) = box5091_11_gram12_run16 :=
  run_from_eq row5091Orientation.signs 8 15 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032baa375a265605342515341a67551625062 box5091_11_gram12_run0_eq (run_from_eq row5091Orientation.signs 8 7 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032ba box5091_11_gram12_run8_eq (box5091_11_gram12_run16_eq))

def box5091_11_gram12 : Tree 12 := .close 23 0xb0a5a075b5a3a073b563b06360535062a0526032534143215130213032baa375a265605342515341a67551625062
private theorem box5091_11_gram12_checked : box5091_11_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram12_run (by decide +kernel)

def box5091_11_gram4 : Tree 12 := .split 12 0x3210603242102130321021303210213032b7a387b3768762 5 6 (65058739227022) box5091_11_gram5 box5091_11_gram12
private theorem box5091_11_gram4_checked : box5091_11_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_11_gram4_run box5091_11_gram4_left_eq box5091_11_gram4_right_eq box5091_11_gram5_checked box5091_11_gram12_checked

def box5091_11_gram2 : Tree 12 := .split 0 0x0 6 7 (72427267108042) box5091_11_gram3 box5091_11_gram4
private theorem box5091_11_gram2_checked : box5091_11_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram2_run box5091_11_gram2_left_eq box5091_11_gram2_right_eq box5091_11_gram3_checked box5091_11_gram4_checked

private def box5091_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram1_right.bind (run row5091Orientation.signs 8 0x50414031435051305410516250626052))).map Grid.toRows)
private def box5091_11_gram13_run0 : Option (Grid 12) := box5091_11_gram13_run0Rows.map Grid.ofRows
private theorem box5091_11_gram13_run0_eq : (box5091_11_gram1_right.bind (run row5091Orientation.signs 8 0x50414031435051305410516250626052)) = box5091_11_gram13_run0 := by decide +kernel

private theorem box5091_11_gram13_run : box5091_11_gram1_right.bind (run row5091Orientation.signs 8 0x50414031435051305410516250626052) = box5091_11_gram13_run0 :=
  box5091_11_gram13_run0_eq

def box5091_11_gram13 : Tree 12 := .close 8 0x50414031435051305410516250626052
private theorem box5091_11_gram13_checked : box5091_11_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram13_run (by decide +kernel)

def box5091_11_gram1 : Tree 12 := .split 16 0x6032321021303261213032102130326121303210326121303210326121303210 5 6 (104621508048946) box5091_11_gram2 box5091_11_gram13
private theorem box5091_11_gram1_checked : box5091_11_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram1_run box5091_11_gram1_left_eq box5091_11_gram1_right_eq box5091_11_gram2_checked box5091_11_gram13_checked

private def box5091_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram0_right.bind (run row5091Orientation.signs 8 0x603232102130321032612130321032612130321032612130321085a7827676a56572876232612130))).map Grid.toRows)
private def box5091_11_gram14_run0 : Option (Grid 12) := box5091_11_gram14_run0Rows.map Grid.ofRows
private theorem box5091_11_gram14_run0_eq : (box5091_11_gram0_right.bind (run row5091Orientation.signs 8 0x603232102130321032612130321032612130321032612130321085a7827676a56572876232612130)) = box5091_11_gram14_run0 := by decide +kernel

private def box5091_11_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram14_run0.bind (run row5091Orientation.signs 8 0x603232102130321032612130321032612130321032612130))).map Grid.toRows)
private def box5091_11_gram14_run8 : Option (Grid 12) := box5091_11_gram14_run8Rows.map Grid.ofRows
private theorem box5091_11_gram14_run8_eq : (box5091_11_gram14_run0.bind (run row5091Orientation.signs 8 0x603232102130321032612130321032612130321032612130)) = box5091_11_gram14_run8 := by decide +kernel

private def box5091_11_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram14_run8.bind (run row5091Orientation.signs 4 0x6032321021303210))).map Grid.toRows)
private def box5091_11_gram14_run16 : Option (Grid 12) := box5091_11_gram14_run16Rows.map Grid.ofRows
private theorem box5091_11_gram14_run16_eq : (box5091_11_gram14_run8.bind (run row5091Orientation.signs 4 0x6032321021303210)) = box5091_11_gram14_run16 := by decide +kernel

private theorem box5091_11_gram14_run : box5091_11_gram0_right.bind (run row5091Orientation.signs 20 0x603232102130321032612130321032612130321032612130321085a7827676a56572876232612130) = box5091_11_gram14_run16 :=
  run_from_eq row5091Orientation.signs 8 12 0x603232102130321032612130321032612130321032612130321085a7827676a56572876232612130 box5091_11_gram14_run0_eq (run_from_eq row5091Orientation.signs 8 4 0x603232102130321032612130321032612130321032612130 box5091_11_gram14_run8_eq (box5091_11_gram14_run16_eq))

private def box5091_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram14_run16 0 0 5 6 (78895768684111) false).map Grid.toRows)
private def box5091_11_gram14_left : Option (Grid 12) := box5091_11_gram14_leftRows.map Grid.ofRows
private theorem box5091_11_gram14_left_eq : splitChild? row5091Orientation.signs box5091_11_gram14_run16 0 0 5 6 (78895768684111) false = box5091_11_gram14_left := by decide +kernel

private def box5091_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram14_run16 0 0 5 6 (78895768684111) true).map Grid.toRows)
private def box5091_11_gram14_right : Option (Grid 12) := box5091_11_gram14_rightRows.map Grid.ofRows
private theorem box5091_11_gram14_right_eq : splitChild? row5091Orientation.signs box5091_11_gram14_run16 0 0 5 6 (78895768684111) true = box5091_11_gram14_right := by decide +kernel

private def box5091_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram14_left.bind (run row5091Orientation.signs 4 0xa183706376a5a675))).map Grid.toRows)
private def box5091_11_gram15_run0 : Option (Grid 12) := box5091_11_gram15_run0Rows.map Grid.ofRows
private theorem box5091_11_gram15_run0_eq : (box5091_11_gram14_left.bind (run row5091Orientation.signs 4 0xa183706376a5a675)) = box5091_11_gram15_run0 := by decide +kernel

private theorem box5091_11_gram15_run : box5091_11_gram14_left.bind (run row5091Orientation.signs 4 0xa183706376a5a675) = box5091_11_gram15_run0 :=
  box5091_11_gram15_run0_eq

private def box5091_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram15_run0 0 0 5 6 (52195869544604) false).map Grid.toRows)
private def box5091_11_gram15_left : Option (Grid 12) := box5091_11_gram15_leftRows.map Grid.ofRows
private theorem box5091_11_gram15_left_eq : splitChild? row5091Orientation.signs box5091_11_gram15_run0 0 0 5 6 (52195869544604) false = box5091_11_gram15_left := by decide +kernel

private def box5091_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram15_run0 0 0 5 6 (52195869544604) true).map Grid.toRows)
private def box5091_11_gram15_right : Option (Grid 12) := box5091_11_gram15_rightRows.map Grid.ofRows
private theorem box5091_11_gram15_right_eq : splitChild? row5091Orientation.signs box5091_11_gram15_run0 0 0 5 6 (52195869544604) true = box5091_11_gram15_right := by decide +kernel

private def box5091_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram15_left.bind (run row5091Orientation.signs 5 0x421096b776a5a6759765))).map Grid.toRows)
private def box5091_11_gram16_run0 : Option (Grid 12) := box5091_11_gram16_run0Rows.map Grid.ofRows
private theorem box5091_11_gram16_run0_eq : (box5091_11_gram15_left.bind (run row5091Orientation.signs 5 0x421096b776a5a6759765)) = box5091_11_gram16_run0 := by decide +kernel

private theorem box5091_11_gram16_run : box5091_11_gram15_left.bind (run row5091Orientation.signs 5 0x421096b776a5a6759765) = box5091_11_gram16_run0 :=
  box5091_11_gram16_run0_eq

private def box5091_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram16_run0 0 0 6 7 (137135728496545) false).map Grid.toRows)
private def box5091_11_gram16_left : Option (Grid 12) := box5091_11_gram16_leftRows.map Grid.ofRows
private theorem box5091_11_gram16_left_eq : splitChild? row5091Orientation.signs box5091_11_gram16_run0 0 0 6 7 (137135728496545) false = box5091_11_gram16_left := by decide +kernel

private def box5091_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram16_run0 0 0 6 7 (137135728496545) true).map Grid.toRows)
private def box5091_11_gram16_right : Option (Grid 12) := box5091_11_gram16_rightRows.map Grid.ofRows
private theorem box5091_11_gram16_right_eq : splitChild? row5091Orientation.signs box5091_11_gram16_run0 0 0 6 7 (137135728496545) true = box5091_11_gram16_right := by decide +kernel

private def box5091_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram16_left.bind (run row5091Orientation.signs 2 0xa387b376))).map Grid.toRows)
private def box5091_11_gram17_run0 : Option (Grid 12) := box5091_11_gram17_run0Rows.map Grid.ofRows
private theorem box5091_11_gram17_run0_eq : (box5091_11_gram16_left.bind (run row5091Orientation.signs 2 0xa387b376)) = box5091_11_gram17_run0 := by decide +kernel

private theorem box5091_11_gram17_run : box5091_11_gram16_left.bind (run row5091Orientation.signs 2 0xa387b376) = box5091_11_gram17_run0 :=
  box5091_11_gram17_run0_eq

private def box5091_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram17_run0 0 0 5 6 (38845919974851) false).map Grid.toRows)
private def box5091_11_gram17_left : Option (Grid 12) := box5091_11_gram17_leftRows.map Grid.ofRows
private theorem box5091_11_gram17_left_eq : splitChild? row5091Orientation.signs box5091_11_gram17_run0 0 0 5 6 (38845919974851) false = box5091_11_gram17_left := by decide +kernel

private def box5091_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram17_run0 0 0 5 6 (38845919974851) true).map Grid.toRows)
private def box5091_11_gram17_right : Option (Grid 12) := box5091_11_gram17_rightRows.map Grid.ofRows
private theorem box5091_11_gram17_right_eq : splitChild? row5091Orientation.signs box5091_11_gram17_run0 0 0 5 6 (38845919974851) true = box5091_11_gram17_right := by decide +kernel

private def box5091_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram17_left.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563905296ba53b7b576a6759365b5635063))).map Grid.toRows)
private def box5091_11_gram18_run0 : Option (Grid 12) := box5091_11_gram18_run0Rows.map Grid.ofRows
private theorem box5091_11_gram18_run0_eq : (box5091_11_gram17_left.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563905296ba53b7b576a6759365b5635063)) = box5091_11_gram18_run0 := by decide +kernel

private def box5091_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram18_run0.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563))).map Grid.toRows)
private def box5091_11_gram18_run8 : Option (Grid 12) := box5091_11_gram18_run8Rows.map Grid.ofRows
private theorem box5091_11_gram18_run8_eq : (box5091_11_gram18_run0.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563)) = box5091_11_gram18_run8 := by decide +kernel

private def box5091_11_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram18_run8.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032))).map Grid.toRows)
private def box5091_11_gram18_run16 : Option (Grid 12) := box5091_11_gram18_run16Rows.map Grid.ofRows
private theorem box5091_11_gram18_run16_eq : (box5091_11_gram18_run8.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032)) = box5091_11_gram18_run16 := by decide +kernel

private def box5091_11_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram18_run16.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120))).map Grid.toRows)
private def box5091_11_gram18_run24 : Option (Grid 12) := box5091_11_gram18_run24Rows.map Grid.ofRows
private theorem box5091_11_gram18_run24_eq : (box5091_11_gram18_run16.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a253815381626052513260322130321021305120)) = box5091_11_gram18_run24 := by decide +kernel

private def box5091_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram18_run24.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a2538153))).map Grid.toRows)
private def box5091_11_gram18_run32 : Option (Grid 12) := box5091_11_gram18_run32Rows.map Grid.ofRows
private theorem box5091_11_gram18_run32_eq : (box5091_11_gram18_run24.bind (run row5091Orientation.signs 8 0xb832603243813210827672a55063a2538153)) = box5091_11_gram18_run32 := by decide +kernel

private def box5091_11_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram18_run32.bind (run row5091Orientation.signs 1 0xb832))).map Grid.toRows)
private def box5091_11_gram18_run40 : Option (Grid 12) := box5091_11_gram18_run40Rows.map Grid.ofRows
private theorem box5091_11_gram18_run40_eq : (box5091_11_gram18_run32.bind (run row5091Orientation.signs 1 0xb832)) = box5091_11_gram18_run40 := by decide +kernel

private theorem box5091_11_gram18_run : box5091_11_gram17_left.bind (run row5091Orientation.signs 41 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563905296ba53b7b576a6759365b5635063) = box5091_11_gram18_run40 :=
  run_from_eq row5091Orientation.signs 8 33 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563905296ba53b7b576a6759365b5635063 box5091_11_gram18_run0_eq (run_from_eq row5091Orientation.signs 8 25 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563 box5091_11_gram18_run8_eq (run_from_eq row5091Orientation.signs 8 17 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032 box5091_11_gram18_run16_eq (run_from_eq row5091Orientation.signs 8 9 0xb832603243813210827672a55063a253815381626052513260322130321021305120 box5091_11_gram18_run24_eq (run_from_eq row5091Orientation.signs 8 1 0xb832603243813210827672a55063a2538153 box5091_11_gram18_run32_eq (box5091_11_gram18_run40_eq)))))

private def box5091_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram18_run40 0 0 6 7 (126183086894934) false).map Grid.toRows)
private def box5091_11_gram18_left : Option (Grid 12) := box5091_11_gram18_leftRows.map Grid.ofRows
private theorem box5091_11_gram18_left_eq : splitChild? row5091Orientation.signs box5091_11_gram18_run40 0 0 6 7 (126183086894934) false = box5091_11_gram18_left := by decide +kernel

private def box5091_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_11_gram18_run40 0 0 6 7 (126183086894934) true).map Grid.toRows)
private def box5091_11_gram18_right : Option (Grid 12) := box5091_11_gram18_rightRows.map Grid.ofRows
private theorem box5091_11_gram18_right_eq : splitChild? row5091Orientation.signs box5091_11_gram18_run40 0 0 6 7 (126183086894934) true = box5091_11_gram18_right := by decide +kernel

private def box5091_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram18_left.bind (run row5091Orientation.signs 8 0x76535362321053b7213032b7b286b876b576b376))).map Grid.toRows)
private def box5091_11_gram19_run0 : Option (Grid 12) := box5091_11_gram19_run0Rows.map Grid.ofRows
private theorem box5091_11_gram19_run0_eq : (box5091_11_gram18_left.bind (run row5091Orientation.signs 8 0x76535362321053b7213032b7b286b876b576b376)) = box5091_11_gram19_run0 := by decide +kernel

private def box5091_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram19_run0.bind (run row5091Orientation.signs 2 0x76535362))).map Grid.toRows)
private def box5091_11_gram19_run8 : Option (Grid 12) := box5091_11_gram19_run8Rows.map Grid.ofRows
private theorem box5091_11_gram19_run8_eq : (box5091_11_gram19_run0.bind (run row5091Orientation.signs 2 0x76535362)) = box5091_11_gram19_run8 := by decide +kernel

private theorem box5091_11_gram19_run : box5091_11_gram18_left.bind (run row5091Orientation.signs 10 0x76535362321053b7213032b7b286b876b576b376) = box5091_11_gram19_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0x76535362321053b7213032b7b286b876b576b376 box5091_11_gram19_run0_eq (box5091_11_gram19_run8_eq)

def box5091_11_gram19 : Tree 12 := .close 10 0x76535362321053b7213032b7b286b876b576b376
private theorem box5091_11_gram19_checked : box5091_11_gram19.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box5091_11_gram19_run (by decide +kernel)

private def box5091_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram18_right.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b3768276a975a67597657465506360524031))).map Grid.toRows)
private def box5091_11_gram20_run0 : Option (Grid 12) := box5091_11_gram20_run0Rows.map Grid.ofRows
private theorem box5091_11_gram20_run0_eq : (box5091_11_gram18_right.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b3768276a975a67597657465506360524031)) = box5091_11_gram20_run0 := by decide +kernel

private def box5091_11_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run0.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b376))).map Grid.toRows)
private def box5091_11_gram20_run8 : Option (Grid 12) := box5091_11_gram20_run8Rows.map Grid.ofRows
private theorem box5091_11_gram20_run8_eq : (box5091_11_gram20_run0.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b376)) = box5091_11_gram20_run8 := by decide +kernel

private def box5091_11_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run8.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a387))).map Grid.toRows)
private def box5091_11_gram20_run16 : Option (Grid 12) := box5091_11_gram20_run16Rows.map Grid.ofRows
private theorem box5091_11_gram20_run16_eq : (box5091_11_gram20_run8.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a387)) = box5091_11_gram20_run16 := by decide +kernel

private def box5091_11_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run16.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052))).map Grid.toRows)
private def box5091_11_gram20_run24 : Option (Grid 12) := box5091_11_gram20_run24Rows.map Grid.ofRows
private theorem box5091_11_gram20_run24_eq : (box5091_11_gram20_run16.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052)) = box5091_11_gram20_run24 := by decide +kernel

private def box5091_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run24.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a965))).map Grid.toRows)
private def box5091_11_gram20_run32 : Option (Grid 12) := box5091_11_gram20_run32Rows.map Grid.ofRows
private theorem box5091_11_gram20_run32_eq : (box5091_11_gram20_run24.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a965)) = box5091_11_gram20_run32 := by decide +kernel

private def box5091_11_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run32.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7))).map Grid.toRows)
private def box5091_11_gram20_run40 : Option (Grid 12) := box5091_11_gram20_run40Rows.map Grid.ofRows
private theorem box5091_11_gram20_run40_eq : (box5091_11_gram20_run32.bind (run row5091Orientation.signs 8 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7)) = box5091_11_gram20_run40 := by decide +kernel

private def box5091_11_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run40.bind (run row5091Orientation.signs 8 0x1094918490849054805454935483908350834083857398539843804383728172807253625062873285327132))).map Grid.toRows)
private def box5091_11_gram20_run48 : Option (Grid 12) := box5091_11_gram20_run48Rows.map Grid.ofRows
private theorem box5091_11_gram20_run48_eq : (box5091_11_gram20_run40.bind (run row5091Orientation.signs 8 0x1094918490849054805454935483908350834083857398539843804383728172807253625062873285327132)) = box5091_11_gram20_run48 := by decide +kernel

private def box5091_11_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run48.bind (run row5091Orientation.signs 8 0x10949184908490548054549354839083508340838573985398438043))).map Grid.toRows)
private def box5091_11_gram20_run56 : Option (Grid 12) := box5091_11_gram20_run56Rows.map Grid.ofRows
private theorem box5091_11_gram20_run56_eq : (box5091_11_gram20_run48.bind (run row5091Orientation.signs 8 0x10949184908490548054549354839083508340838573985398438043)) = box5091_11_gram20_run56 := by decide +kernel

private def box5091_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram20_run56.bind (run row5091Orientation.signs 6 0x109491849084905480545493))).map Grid.toRows)
private def box5091_11_gram20_run64 : Option (Grid 12) := box5091_11_gram20_run64Rows.map Grid.ofRows
private theorem box5091_11_gram20_run64_eq : (box5091_11_gram20_run56.bind (run row5091Orientation.signs 6 0x109491849084905480545493)) = box5091_11_gram20_run64 := by decide +kernel

private theorem box5091_11_gram20_run : box5091_11_gram18_right.bind (run row5091Orientation.signs 70 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b3768276a975a67597657465506360524031) = box5091_11_gram20_run64 :=
  run_from_eq row5091Orientation.signs 8 62 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b3768276a975a67597657465506360524031 box5091_11_gram20_run0_eq (run_from_eq row5091Orientation.signs 8 54 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b376 box5091_11_gram20_run8_eq (run_from_eq row5091Orientation.signs 8 46 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a387 box5091_11_gram20_run16_eq (run_from_eq row5091Orientation.signs 8 38 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052 box5091_11_gram20_run24_eq (run_from_eq row5091Orientation.signs 8 30 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a965 box5091_11_gram20_run32_eq (run_from_eq row5091Orientation.signs 8 22 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7 box5091_11_gram20_run40_eq (run_from_eq row5091Orientation.signs 8 14 0x1094918490849054805454935483908350834083857398539843804383728172807253625062873285327132 box5091_11_gram20_run48_eq (run_from_eq row5091Orientation.signs 8 6 0x10949184908490548054549354839083508340838573985398438043 box5091_11_gram20_run56_eq (box5091_11_gram20_run64_eq))))))))

def box5091_11_gram20 : Tree 12 := .close 70 0x109491849084905480545493548390835083408385739853984380438372817280725362506287328532713260324031432142702130321093ba32b7a3874287b2868276807672a5ba75a9658765a365a2657483b5637063a2536052b83285326032213096ba93b753b7a38787b683b632b6b286b876b5768576b3768276a975a67597657465506360524031
private theorem box5091_11_gram20_checked : box5091_11_gram20.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram20_run (by decide +kernel)

def box5091_11_gram18 : Tree 12 := .split 41 0xb832603243813210827672a55063a253815381626052513260322130321021305120321085a7a38787b682765063b8326032213032103265213053b7a2653265b563905296ba53b7b576a6759365b5635063 6 7 (126183086894934) box5091_11_gram19 box5091_11_gram20
private theorem box5091_11_gram18_checked : box5091_11_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram18_run box5091_11_gram18_left_eq box5091_11_gram18_right_eq box5091_11_gram19_checked box5091_11_gram20_checked

private def box5091_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram17_right.bind (run row5091Orientation.signs 8 0xa375a365536253b7b57632a5a675a265b5a35362))).map Grid.toRows)
private def box5091_11_gram21_run0 : Option (Grid 12) := box5091_11_gram21_run0Rows.map Grid.ofRows
private theorem box5091_11_gram21_run0_eq : (box5091_11_gram17_right.bind (run row5091Orientation.signs 8 0xa375a365536253b7b57632a5a675a265b5a35362)) = box5091_11_gram21_run0 := by decide +kernel

private def box5091_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram21_run0.bind (run row5091Orientation.signs 2 0xa375a365))).map Grid.toRows)
private def box5091_11_gram21_run8 : Option (Grid 12) := box5091_11_gram21_run8Rows.map Grid.ofRows
private theorem box5091_11_gram21_run8_eq : (box5091_11_gram21_run0.bind (run row5091Orientation.signs 2 0xa375a365)) = box5091_11_gram21_run8 := by decide +kernel

private theorem box5091_11_gram21_run : box5091_11_gram17_right.bind (run row5091Orientation.signs 10 0xa375a365536253b7b57632a5a675a265b5a35362) = box5091_11_gram21_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0xa375a365536253b7b57632a5a675a265b5a35362 box5091_11_gram21_run0_eq (box5091_11_gram21_run8_eq)

def box5091_11_gram21 : Tree 12 := .close 10 0xa375a365536253b7b57632a5a675a265b5a35362
private theorem box5091_11_gram21_checked : box5091_11_gram21.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram21_run (by decide +kernel)

def box5091_11_gram17 : Tree 12 := .split 2 0xa387b376 5 6 (38845919974851) box5091_11_gram18 box5091_11_gram21
private theorem box5091_11_gram17_checked : box5091_11_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram17_run box5091_11_gram17_left_eq box5091_11_gram17_right_eq box5091_11_gram18_checked box5091_11_gram21_checked

private def box5091_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram16_right.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6b8768576b3768276a675746570638762))).map Grid.toRows)
private def box5091_11_gram22_run0 : Option (Grid 12) := box5091_11_gram22_run0Rows.map Grid.ofRows
private theorem box5091_11_gram22_run0_eq : (box5091_11_gram16_right.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6b8768576b3768276a675746570638762)) = box5091_11_gram22_run0 := by decide +kernel

private def box5091_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram22_run0.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6))).map Grid.toRows)
private def box5091_11_gram22_run8 : Option (Grid 12) := box5091_11_gram22_run8Rows.map Grid.ofRows
private theorem box5091_11_gram22_run8_eq : (box5091_11_gram22_run0.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6)) = box5091_11_gram22_run8 := by decide +kernel

private def box5091_11_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram22_run8.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265))).map Grid.toRows)
private def box5091_11_gram22_run16 : Option (Grid 12) := box5091_11_gram22_run16Rows.map Grid.ofRows
private theorem box5091_11_gram22_run16_eq : (box5091_11_gram22_run8.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265)) = box5091_11_gram22_run16 := by decide +kernel

private def box5091_11_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram22_run16.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387))).map Grid.toRows)
private def box5091_11_gram22_run24 : Option (Grid 12) := box5091_11_gram22_run24Rows.map Grid.ofRows
private theorem box5091_11_gram22_run24_eq : (box5091_11_gram22_run16.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387)) = box5091_11_gram22_run24 := by decide +kernel

private def box5091_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram22_run24.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a253835285326032))).map Grid.toRows)
private def box5091_11_gram22_run32 : Option (Grid 12) := box5091_11_gram22_run32Rows.map Grid.ofRows
private theorem box5091_11_gram22_run32_eq : (box5091_11_gram22_run24.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a253835285326032)) = box5091_11_gram22_run32 := by decide +kernel

private def box5091_11_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram22_run32.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a5))).map Grid.toRows)
private def box5091_11_gram22_run40 : Option (Grid 12) := box5091_11_gram22_run40Rows.map Grid.ofRows
private theorem box5091_11_gram22_run40_eq : (box5091_11_gram22_run32.bind (run row5091Orientation.signs 8 0x108381438043837280728732432142702130321042873287827687a572a5)) = box5091_11_gram22_run40 := by decide +kernel

private def box5091_11_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram22_run40.bind (run row5091Orientation.signs 7 0x1083814380438372807287324321))).map Grid.toRows)
private def box5091_11_gram22_run48 : Option (Grid 12) := box5091_11_gram22_run48Rows.map Grid.ofRows
private theorem box5091_11_gram22_run48_eq : (box5091_11_gram22_run40.bind (run row5091Orientation.signs 7 0x1083814380438372807287324321)) = box5091_11_gram22_run48 := by decide +kernel

private theorem box5091_11_gram22_run : box5091_11_gram16_right.bind (run row5091Orientation.signs 55 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6b8768576b3768276a675746570638762) = box5091_11_gram22_run48 :=
  run_from_eq row5091Orientation.signs 8 47 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6b8768576b3768276a675746570638762 box5091_11_gram22_run0_eq (run_from_eq row5091Orientation.signs 8 39 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6 box5091_11_gram22_run8_eq (run_from_eq row5091Orientation.signs 8 31 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265 box5091_11_gram22_run16_eq (run_from_eq row5091Orientation.signs 8 23 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387 box5091_11_gram22_run24_eq (run_from_eq row5091Orientation.signs 8 15 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a253835285326032 box5091_11_gram22_run32_eq (run_from_eq row5091Orientation.signs 8 7 0x108381438043837280728732432142702130321042873287827687a572a5 box5091_11_gram22_run40_eq (box5091_11_gram22_run48_eq))))))

def box5091_11_gram22 : Tree 12 := .close 55 0x108381438043837280728732432142702130321042873287827687a572a57465836574837063a2538352853260324031432142702130321053a76487a387428732b6b28687a572a57465a365a265a2b3b8322130a3b785a76487a38732b6b8768576b3768276a675746570638762
private theorem box5091_11_gram22_checked : box5091_11_gram22.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram22_run (by decide +kernel)

def box5091_11_gram16 : Tree 12 := .split 5 0x421096b776a5a6759765 6 7 (137135728496545) box5091_11_gram17 box5091_11_gram22
private theorem box5091_11_gram16_checked : box5091_11_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram16_run box5091_11_gram16_left_eq box5091_11_gram16_right_eq box5091_11_gram17_checked box5091_11_gram22_checked

private def box5091_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram15_right.bind (run row5091Orientation.signs 8 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2a162a062a387b37676a5a675a2655062))).map Grid.toRows)
private def box5091_11_gram23_run0 : Option (Grid 12) := box5091_11_gram23_run0Rows.map Grid.ofRows
private theorem box5091_11_gram23_run0_eq : (box5091_11_gram15_right.bind (run row5091Orientation.signs 8 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2a162a062a387b37676a5a675a2655062)) = box5091_11_gram23_run0 := by decide +kernel

private def box5091_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram23_run0.bind (run row5091Orientation.signs 8 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2))).map Grid.toRows)
private def box5091_11_gram23_run8 : Option (Grid 12) := box5091_11_gram23_run8Rows.map Grid.ofRows
private theorem box5091_11_gram23_run8_eq : (box5091_11_gram23_run0.bind (run row5091Orientation.signs 8 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2)) = box5091_11_gram23_run8 := by decide +kernel

private def box5091_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram23_run8.bind (run row5091Orientation.signs 6 0xa0757063506260526032a031))).map Grid.toRows)
private def box5091_11_gram23_run16 : Option (Grid 12) := box5091_11_gram23_run16Rows.map Grid.ofRows
private theorem box5091_11_gram23_run16_eq : (box5091_11_gram23_run8.bind (run row5091Orientation.signs 6 0xa0757063506260526032a031)) = box5091_11_gram23_run16 := by decide +kernel

private theorem box5091_11_gram23_run : box5091_11_gram15_right.bind (run row5091Orientation.signs 22 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2a162a062a387b37676a5a675a2655062) = box5091_11_gram23_run16 :=
  run_from_eq row5091Orientation.signs 8 14 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2a162a062a387b37676a5a675a2655062 box5091_11_gram23_run0_eq (run_from_eq row5091Orientation.signs 8 6 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2 box5091_11_gram23_run8_eq (box5091_11_gram23_run16_eq))

def box5091_11_gram23 : Tree 12 := .close 22 0xa0757063506260526032a031a370a13032ba50a7a075a265a073a3b2a162a062a387b37676a5a675a2655062
private theorem box5091_11_gram23_checked : box5091_11_gram23.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram23_run (by decide +kernel)

def box5091_11_gram15 : Tree 12 := .split 4 0xa183706376a5a675 5 6 (52195869544604) box5091_11_gram16 box5091_11_gram23
private theorem box5091_11_gram15_checked : box5091_11_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box5091_11_gram15_run box5091_11_gram15_left_eq box5091_11_gram15_right_eq box5091_11_gram16_checked box5091_11_gram23_checked

private def box5091_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_11_gram14_right.bind (run row5091Orientation.signs 4 0x85a7857687a58562))).map Grid.toRows)
private def box5091_11_gram24_run0 : Option (Grid 12) := box5091_11_gram24_run0Rows.map Grid.ofRows
private theorem box5091_11_gram24_run0_eq : (box5091_11_gram14_right.bind (run row5091Orientation.signs 4 0x85a7857687a58562)) = box5091_11_gram24_run0 := by decide +kernel

private theorem box5091_11_gram24_run : box5091_11_gram14_right.bind (run row5091Orientation.signs 4 0x85a7857687a58562) = box5091_11_gram24_run0 :=
  box5091_11_gram24_run0_eq

def box5091_11_gram24 : Tree 12 := .close 4 0x85a7857687a58562
private theorem box5091_11_gram24_checked : box5091_11_gram24.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box5091_11_gram24_run (by decide +kernel)

def box5091_11_gram14 : Tree 12 := .split 20 0x603232102130321032612130321032612130321032612130321085a7827676a56572876232612130 5 6 (78895768684111) box5091_11_gram15 box5091_11_gram24
private theorem box5091_11_gram14_checked : box5091_11_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_11_gram14_run box5091_11_gram14_left_eq box5091_11_gram14_right_eq box5091_11_gram15_checked box5091_11_gram24_checked

def box5091_11_gram0 : Tree 12 := .split 4 0x4031438174835163 6 7 (115230445293323) box5091_11_gram1 box5091_11_gram14
private theorem box5091_11_gram0_checked : box5091_11_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_11_start = true :=
  Tree.checkToFrom_split_eq box5091_11_gram0_run box5091_11_gram0_left_eq box5091_11_gram0_right_eq box5091_11_gram1_checked box5091_11_gram14_checked

def box5091_11 : CoherenceTree 12 := .box box5091_11_gram0

theorem box5091_11_checked : box5091_11.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5091_11_gram0)
    box5091_11_start_eq box5091_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
