module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11133_10_start : Option (Grid 12) := box11133_10_startRows.map Grid.ofRows
private theorem box11133_10_start_eq : (some (angleStart row11133Pattern row11133Cuts (207482242207841, 207851678114774))) = box11133_10_start := by decide +kernel

private def box11133_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_start.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a584a995a77261))).map Grid.toRows)
private def box11133_10_gram0_run0 : Option (Grid 12) := box11133_10_gram0_run0Rows.map Grid.ofRows
private theorem box11133_10_gram0_run0_eq : (box11133_10_start.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a584a995a77261)) = box11133_10_gram0_run0 := by decide +kernel

private theorem box11133_10_gram0_run : box11133_10_start.bind (run row11133Orientation.signs 10 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a584a995a77261) = box11133_10_gram0_run0 :=
  box11133_10_gram0_run0_eq

private def box11133_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram0_run0 0 0 3 6 (113293481361525) false).map Grid.toRows)
private def box11133_10_gram0_left : Option (Grid 12) := box11133_10_gram0_leftRows.map Grid.ofRows
private theorem box11133_10_gram0_left_eq : splitChild? row11133Orientation.signs box11133_10_gram0_run0 0 0 3 6 (113293481361525) false = box11133_10_gram0_left := by decide +kernel

private def box11133_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram0_run0 0 0 3 6 (113293481361525) true).map Grid.toRows)
private def box11133_10_gram0_right : Option (Grid 12) := box11133_10_gram0_rightRows.map Grid.ofRows
private theorem box11133_10_gram0_right_eq : splitChild? row11133Orientation.signs box11133_10_gram0_run0 0 0 3 6 (113293481361525) true = box11133_10_gram0_right := by decide +kernel

private theorem box11133_10_gram1_run : box11133_10_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram0_left

private def box11133_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram0_left 0 0 3 4 (103659857800506) false).map Grid.toRows)
private def box11133_10_gram1_left : Option (Grid 12) := box11133_10_gram1_leftRows.map Grid.ofRows
private theorem box11133_10_gram1_left_eq : splitChild? row11133Orientation.signs box11133_10_gram0_left 0 0 3 4 (103659857800506) false = box11133_10_gram1_left := by decide +kernel

private def box11133_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram0_left 0 0 3 4 (103659857800506) true).map Grid.toRows)
private def box11133_10_gram1_right : Option (Grid 12) := box11133_10_gram1_rightRows.map Grid.ofRows
private theorem box11133_10_gram1_right_eq : splitChild? row11133Orientation.signs box11133_10_gram0_left 0 0 3 4 (103659857800506) true = box11133_10_gram1_right := by decide +kernel

private theorem box11133_10_gram2_run : box11133_10_gram1_left.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram1_left :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram1_left

private def box11133_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram1_left 0 0 3 6 (68849600112887) false).map Grid.toRows)
private def box11133_10_gram2_left : Option (Grid 12) := box11133_10_gram2_leftRows.map Grid.ofRows
private theorem box11133_10_gram2_left_eq : splitChild? row11133Orientation.signs box11133_10_gram1_left 0 0 3 6 (68849600112887) false = box11133_10_gram2_left := by decide +kernel

private def box11133_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram1_left 0 0 3 6 (68849600112887) true).map Grid.toRows)
private def box11133_10_gram2_right : Option (Grid 12) := box11133_10_gram2_rightRows.map Grid.ofRows
private theorem box11133_10_gram2_right_eq : splitChild? row11133Orientation.signs box11133_10_gram1_left 0 0 3 6 (68849600112887) true = box11133_10_gram2_right := by decide +kernel

private theorem box11133_10_gram3_run : box11133_10_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram2_left

private def box11133_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram2_left 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11133_10_gram3_left : Option (Grid 12) := box11133_10_gram3_leftRows.map Grid.ofRows
private theorem box11133_10_gram3_left_eq : splitChild? row11133Orientation.signs box11133_10_gram2_left 0 0 3 4 (64032788332378) false = box11133_10_gram3_left := by decide +kernel

private def box11133_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram2_left 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11133_10_gram3_right : Option (Grid 12) := box11133_10_gram3_rightRows.map Grid.ofRows
private theorem box11133_10_gram3_right_eq : splitChild? row11133Orientation.signs box11133_10_gram2_left 0 0 3 4 (64032788332378) true = box11133_10_gram3_right := by decide +kernel

private theorem box11133_10_gram4_run : box11133_10_gram3_left.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram3_left :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram3_left

private def box11133_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram3_left 0 0 3 6 (46627659488568) false).map Grid.toRows)
private def box11133_10_gram4_left : Option (Grid 12) := box11133_10_gram4_leftRows.map Grid.ofRows
private theorem box11133_10_gram4_left_eq : splitChild? row11133Orientation.signs box11133_10_gram3_left 0 0 3 6 (46627659488568) false = box11133_10_gram4_left := by decide +kernel

private def box11133_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram3_left 0 0 3 6 (46627659488568) true).map Grid.toRows)
private def box11133_10_gram4_right : Option (Grid 12) := box11133_10_gram4_rightRows.map Grid.ofRows
private theorem box11133_10_gram4_right_eq : splitChild? row11133Orientation.signs box11133_10_gram3_left 0 0 3 6 (46627659488568) true = box11133_10_gram4_right := by decide +kernel

private def box11133_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram4_left.bind (run row11133Orientation.signs 19 0xa2b5b2a5a2b5b2a5b243a2b54263b24332604263603232606032326060323260b39893646031))).map Grid.toRows)
private def box11133_10_gram5_run0 : Option (Grid 12) := box11133_10_gram5_run0Rows.map Grid.ofRows
private theorem box11133_10_gram5_run0_eq : (box11133_10_gram4_left.bind (run row11133Orientation.signs 19 0xa2b5b2a5a2b5b2a5b243a2b54263b24332604263603232606032326060323260b39893646031)) = box11133_10_gram5_run0 := by decide +kernel

private theorem box11133_10_gram5_run : box11133_10_gram4_left.bind (run row11133Orientation.signs 19 0xa2b5b2a5a2b5b2a5b243a2b54263b24332604263603232606032326060323260b39893646031) = box11133_10_gram5_run0 :=
  box11133_10_gram5_run0_eq

private def box11133_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram5_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11133_10_gram5_left : Option (Grid 12) := box11133_10_gram5_leftRows.map Grid.ofRows
private theorem box11133_10_gram5_left_eq : splitChild? row11133Orientation.signs box11133_10_gram5_run0 0 0 3 4 (44219253598314) false = box11133_10_gram5_left := by decide +kernel

private def box11133_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram5_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11133_10_gram5_right : Option (Grid 12) := box11133_10_gram5_rightRows.map Grid.ofRows
private theorem box11133_10_gram5_right_eq : splitChild? row11133Orientation.signs box11133_10_gram5_run0 0 0 3 4 (44219253598314) true = box11133_10_gram5_right := by decide +kernel

private def box11133_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram5_left.bind (run row11133Orientation.signs 19 0xb38484b38493b483b34293413260b398b2a59364916484934263914361436043934163414031))).map Grid.toRows)
private def box11133_10_gram6_run0 : Option (Grid 12) := box11133_10_gram6_run0Rows.map Grid.ofRows
private theorem box11133_10_gram6_run0_eq : (box11133_10_gram5_left.bind (run row11133Orientation.signs 19 0xb38484b38493b483b34293413260b398b2a59364916484934263914361436043934163414031)) = box11133_10_gram6_run0 := by decide +kernel

private theorem box11133_10_gram6_run : box11133_10_gram5_left.bind (run row11133Orientation.signs 19 0xb38484b38493b483b34293413260b398b2a59364916484934263914361436043934163414031) = box11133_10_gram6_run0 :=
  box11133_10_gram6_run0_eq

def box11133_10_gram6 : Tree 12 := .close 19 0xb38484b38493b483b34293413260b398b2a59364916484934263914361436043934163414031
private theorem box11133_10_gram6_checked : box11133_10_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram6_run (by decide +kernel)

private def box11133_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram5_right.bind (run row11133Orientation.signs 16 0xb094b983b483b0439043b34284903240b398b2a5936484934263904390414031))).map Grid.toRows)
private def box11133_10_gram7_run0 : Option (Grid 12) := box11133_10_gram7_run0Rows.map Grid.ofRows
private theorem box11133_10_gram7_run0_eq : (box11133_10_gram5_right.bind (run row11133Orientation.signs 16 0xb094b983b483b0439043b34284903240b398b2a5936484934263904390414031)) = box11133_10_gram7_run0 := by decide +kernel

private theorem box11133_10_gram7_run : box11133_10_gram5_right.bind (run row11133Orientation.signs 16 0xb094b983b483b0439043b34284903240b398b2a5936484934263904390414031) = box11133_10_gram7_run0 :=
  box11133_10_gram7_run0_eq

def box11133_10_gram7 : Tree 12 := .close 16 0xb094b983b483b0439043b34284903240b398b2a5936484934263904390414031
private theorem box11133_10_gram7_checked : box11133_10_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram7_run (by decide +kernel)

def box11133_10_gram5 : Tree 12 := .split 19 0xa2b5b2a5a2b5b2a5b243a2b54263b24332604263603232606032326060323260b39893646031 3 4 (44219253598314) box11133_10_gram6 box11133_10_gram7
private theorem box11133_10_gram5_checked : box11133_10_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram5_run box11133_10_gram5_left_eq box11133_10_gram5_right_eq box11133_10_gram6_checked box11133_10_gram7_checked

private def box11133_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram4_right.bind (run row11133Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11133_10_gram8_run0 : Option (Grid 12) := box11133_10_gram8_run0Rows.map Grid.ofRows
private theorem box11133_10_gram8_run0_eq : (box11133_10_gram4_right.bind (run row11133Orientation.signs 1 0x6031)) = box11133_10_gram8_run0 := by decide +kernel

private theorem box11133_10_gram8_run : box11133_10_gram4_right.bind (run row11133Orientation.signs 1 0x6031) = box11133_10_gram8_run0 :=
  box11133_10_gram8_run0_eq

private def box11133_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram8_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11133_10_gram8_left : Option (Grid 12) := box11133_10_gram8_leftRows.map Grid.ofRows
private theorem box11133_10_gram8_left_eq : splitChild? row11133Orientation.signs box11133_10_gram8_run0 0 0 3 4 (44219253598314) false = box11133_10_gram8_left := by decide +kernel

private def box11133_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram8_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11133_10_gram8_right : Option (Grid 12) := box11133_10_gram8_rightRows.map Grid.ofRows
private theorem box11133_10_gram8_right_eq : splitChild? row11133Orientation.signs box11133_10_gram8_run0 0 0 3 4 (44219253598314) true = box11133_10_gram8_right := by decide +kernel

private def box11133_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram8_left.bind (run row11133Orientation.signs 17 0xb43232612130b2a532b4b384b398a2b58493b943b243b3423260b398936460434031))).map Grid.toRows)
private def box11133_10_gram9_run0 : Option (Grid 12) := box11133_10_gram9_run0Rows.map Grid.ofRows
private theorem box11133_10_gram9_run0_eq : (box11133_10_gram8_left.bind (run row11133Orientation.signs 17 0xb43232612130b2a532b4b384b398a2b58493b943b243b3423260b398936460434031)) = box11133_10_gram9_run0 := by decide +kernel

private theorem box11133_10_gram9_run : box11133_10_gram8_left.bind (run row11133Orientation.signs 17 0xb43232612130b2a532b4b384b398a2b58493b943b243b3423260b398936460434031) = box11133_10_gram9_run0 :=
  box11133_10_gram9_run0_eq

def box11133_10_gram9 : Tree 12 := .close 17 0xb43232612130b2a532b4b384b398a2b58493b943b243b3423260b398936460434031
private theorem box11133_10_gram9_checked : box11133_10_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram9_run (by decide +kernel)

private def box11133_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram8_right.bind (run row11133Orientation.signs 19 0xba43a3b2b342a342b432324043b993b8b398a2b5b9834263b943b243b3423240b39893644031))).map Grid.toRows)
private def box11133_10_gram10_run0 : Option (Grid 12) := box11133_10_gram10_run0Rows.map Grid.ofRows
private theorem box11133_10_gram10_run0_eq : (box11133_10_gram8_right.bind (run row11133Orientation.signs 19 0xba43a3b2b342a342b432324043b993b8b398a2b5b9834263b943b243b3423240b39893644031)) = box11133_10_gram10_run0 := by decide +kernel

private theorem box11133_10_gram10_run : box11133_10_gram8_right.bind (run row11133Orientation.signs 19 0xba43a3b2b342a342b432324043b993b8b398a2b5b9834263b943b243b3423240b39893644031) = box11133_10_gram10_run0 :=
  box11133_10_gram10_run0_eq

def box11133_10_gram10 : Tree 12 := .close 19 0xba43a3b2b342a342b432324043b993b8b398a2b5b9834263b943b243b3423240b39893644031
private theorem box11133_10_gram10_checked : box11133_10_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram10_run (by decide +kernel)

def box11133_10_gram8 : Tree 12 := .split 1 0x6031 3 4 (44219253598314) box11133_10_gram9 box11133_10_gram10
private theorem box11133_10_gram8_checked : box11133_10_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram8_run box11133_10_gram8_left_eq box11133_10_gram8_right_eq box11133_10_gram9_checked box11133_10_gram10_checked

def box11133_10_gram4 : Tree 12 := .split 0 0x0 3 6 (46627659488568) box11133_10_gram5 box11133_10_gram8
private theorem box11133_10_gram4_checked : box11133_10_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram4_run box11133_10_gram4_left_eq box11133_10_gram4_right_eq box11133_10_gram5_checked box11133_10_gram8_checked

private def box11133_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031))).map Grid.toRows)
private def box11133_10_gram11_run0 : Option (Grid 12) := box11133_10_gram11_run0Rows.map Grid.ofRows
private theorem box11133_10_gram11_run0_eq : (box11133_10_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031)) = box11133_10_gram11_run0 := by decide +kernel

private theorem box11133_10_gram11_run : box11133_10_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031) = box11133_10_gram11_run0 :=
  box11133_10_gram11_run0_eq

private def box11133_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram11_run0 0 0 3 6 (46627659488568) false).map Grid.toRows)
private def box11133_10_gram11_left : Option (Grid 12) := box11133_10_gram11_leftRows.map Grid.ofRows
private theorem box11133_10_gram11_left_eq : splitChild? row11133Orientation.signs box11133_10_gram11_run0 0 0 3 6 (46627659488568) false = box11133_10_gram11_left := by decide +kernel

private def box11133_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram11_run0 0 0 3 6 (46627659488568) true).map Grid.toRows)
private def box11133_10_gram11_right : Option (Grid 12) := box11133_10_gram11_rightRows.map Grid.ofRows
private theorem box11133_10_gram11_right_eq : splitChild? row11133Orientation.signs box11133_10_gram11_run0 0 0 3 6 (46627659488568) true = box11133_10_gram11_right := by decide +kernel

private def box11133_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram11_left.bind (run row11133Orientation.signs 5 0xb398b2a59364a2737263))).map Grid.toRows)
private def box11133_10_gram12_run0 : Option (Grid 12) := box11133_10_gram12_run0Rows.map Grid.ofRows
private theorem box11133_10_gram12_run0_eq : (box11133_10_gram11_left.bind (run row11133Orientation.signs 5 0xb398b2a59364a2737263)) = box11133_10_gram12_run0 := by decide +kernel

private theorem box11133_10_gram12_run : box11133_10_gram11_left.bind (run row11133Orientation.signs 5 0xb398b2a59364a2737263) = box11133_10_gram12_run0 :=
  box11133_10_gram12_run0_eq

private def box11133_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram12_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11133_10_gram12_left : Option (Grid 12) := box11133_10_gram12_leftRows.map Grid.ofRows
private theorem box11133_10_gram12_left_eq : splitChild? row11133Orientation.signs box11133_10_gram12_run0 0 0 3 4 (83846323066442) false = box11133_10_gram12_left := by decide +kernel

private def box11133_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram12_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11133_10_gram12_right : Option (Grid 12) := box11133_10_gram12_rightRows.map Grid.ofRows
private theorem box11133_10_gram12_right_eq : splitChild? row11133Orientation.signs box11133_10_gram12_run0 0 0 3 4 (83846323066442) true = box11133_10_gram12_right := by decide +kernel

private def box11133_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram12_left.bind (run row11133Orientation.signs 8 0x9384849384b09364b043b342b0424031))).map Grid.toRows)
private def box11133_10_gram13_run0 : Option (Grid 12) := box11133_10_gram13_run0Rows.map Grid.ofRows
private theorem box11133_10_gram13_run0_eq : (box11133_10_gram12_left.bind (run row11133Orientation.signs 8 0x9384849384b09364b043b342b0424031)) = box11133_10_gram13_run0 := by decide +kernel

private theorem box11133_10_gram13_run : box11133_10_gram12_left.bind (run row11133Orientation.signs 8 0x9384849384b09364b043b342b0424031) = box11133_10_gram13_run0 :=
  box11133_10_gram13_run0_eq

def box11133_10_gram13 : Tree 12 := .close 8 0x9384849384b09364b043b342b0424031
private theorem box11133_10_gram13_checked : box11133_10_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram13_run (by decide +kernel)

private def box11133_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram12_right.bind (run row11133Orientation.signs 15 0x938484b08490b0439043b342b042b398b2a59364a273a342904140313240))).map Grid.toRows)
private def box11133_10_gram14_run0 : Option (Grid 12) := box11133_10_gram14_run0Rows.map Grid.ofRows
private theorem box11133_10_gram14_run0_eq : (box11133_10_gram12_right.bind (run row11133Orientation.signs 15 0x938484b08490b0439043b342b042b398b2a59364a273a342904140313240)) = box11133_10_gram14_run0 := by decide +kernel

private theorem box11133_10_gram14_run : box11133_10_gram12_right.bind (run row11133Orientation.signs 15 0x938484b08490b0439043b342b042b398b2a59364a273a342904140313240) = box11133_10_gram14_run0 :=
  box11133_10_gram14_run0_eq

def box11133_10_gram14 : Tree 12 := .close 15 0x938484b08490b0439043b342b042b398b2a59364a273a342904140313240
private theorem box11133_10_gram14_checked : box11133_10_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram14_run (by decide +kernel)

def box11133_10_gram12 : Tree 12 := .split 5 0xb398b2a59364a2737263 3 4 (83846323066442) box11133_10_gram13 box11133_10_gram14
private theorem box11133_10_gram12_checked : box11133_10_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram12_run box11133_10_gram12_left_eq box11133_10_gram12_right_eq box11133_10_gram13_checked box11133_10_gram14_checked

private theorem box11133_10_gram15_run : box11133_10_gram11_right.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram11_right :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram11_right

private def box11133_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram11_right 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11133_10_gram15_left : Option (Grid 12) := box11133_10_gram15_leftRows.map Grid.ofRows
private theorem box11133_10_gram15_left_eq : splitChild? row11133Orientation.signs box11133_10_gram11_right 0 0 3 4 (83846323066442) false = box11133_10_gram15_left := by decide +kernel

private def box11133_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram11_right 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11133_10_gram15_right : Option (Grid 12) := box11133_10_gram15_rightRows.map Grid.ofRows
private theorem box11133_10_gram15_right_eq : splitChild? row11133Orientation.signs box11133_10_gram11_right 0 0 3 4 (83846323066442) true = box11133_10_gram15_right := by decide +kernel

private def box11133_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram15_left.bind (run row11133Orientation.signs 11 0x439884b0b043b342b042b39893644263b24340313240))).map Grid.toRows)
private def box11133_10_gram16_run0 : Option (Grid 12) := box11133_10_gram16_run0Rows.map Grid.ofRows
private theorem box11133_10_gram16_run0_eq : (box11133_10_gram15_left.bind (run row11133Orientation.signs 11 0x439884b0b043b342b042b39893644263b24340313240)) = box11133_10_gram16_run0 := by decide +kernel

private theorem box11133_10_gram16_run : box11133_10_gram15_left.bind (run row11133Orientation.signs 11 0x439884b0b043b342b042b39893644263b24340313240) = box11133_10_gram16_run0 :=
  box11133_10_gram16_run0_eq

def box11133_10_gram16 : Tree 12 := .close 11 0x439884b0b043b342b042b39893644263b24340313240
private theorem box11133_10_gram16_checked : box11133_10_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram16_run (by decide +kernel)

private def box11133_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram15_right.bind (run row11133Orientation.signs 30 0xb084b0438043b0428490b398b9a7a9649062b742a6327432603232407430b2a593649264a263726342637063a643924360439362a342603240313240))).map Grid.toRows)
private def box11133_10_gram17_run0 : Option (Grid 12) := box11133_10_gram17_run0Rows.map Grid.ofRows
private theorem box11133_10_gram17_run0_eq : (box11133_10_gram15_right.bind (run row11133Orientation.signs 30 0xb084b0438043b0428490b398b9a7a9649062b742a6327432603232407430b2a593649264a263726342637063a643924360439362a342603240313240)) = box11133_10_gram17_run0 := by decide +kernel

private theorem box11133_10_gram17_run : box11133_10_gram15_right.bind (run row11133Orientation.signs 30 0xb084b0438043b0428490b398b9a7a9649062b742a6327432603232407430b2a593649264a263726342637063a643924360439362a342603240313240) = box11133_10_gram17_run0 :=
  box11133_10_gram17_run0_eq

def box11133_10_gram17 : Tree 12 := .close 30 0xb084b0438043b0428490b398b9a7a9649062b742a6327432603232407430b2a593649264a263726342637063a643924360439362a342603240313240
private theorem box11133_10_gram17_checked : box11133_10_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram17_run (by decide +kernel)

def box11133_10_gram15 : Tree 12 := .split 0 0x0 3 4 (83846323066442) box11133_10_gram16 box11133_10_gram17
private theorem box11133_10_gram15_checked : box11133_10_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram15_run box11133_10_gram15_left_eq box11133_10_gram15_right_eq box11133_10_gram16_checked box11133_10_gram17_checked

def box11133_10_gram11 : Tree 12 := .split 5 0xb043b3423240a3424031 3 6 (46627659488568) box11133_10_gram12 box11133_10_gram15
private theorem box11133_10_gram11_checked : box11133_10_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram11_run box11133_10_gram11_left_eq box11133_10_gram11_right_eq box11133_10_gram12_checked box11133_10_gram15_checked

def box11133_10_gram3 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11133_10_gram4 box11133_10_gram11
private theorem box11133_10_gram3_checked : box11133_10_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram3_run box11133_10_gram3_left_eq box11133_10_gram3_right_eq box11133_10_gram4_checked box11133_10_gram11_checked

private theorem box11133_10_gram18_run : box11133_10_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram2_right

private def box11133_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram2_right 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11133_10_gram18_left : Option (Grid 12) := box11133_10_gram18_leftRows.map Grid.ofRows
private theorem box11133_10_gram18_left_eq : splitChild? row11133Orientation.signs box11133_10_gram2_right 0 0 3 4 (64032788332378) false = box11133_10_gram18_left := by decide +kernel

private def box11133_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram2_right 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11133_10_gram18_right : Option (Grid 12) := box11133_10_gram18_rightRows.map Grid.ofRows
private theorem box11133_10_gram18_right_eq : splitChild? row11133Orientation.signs box11133_10_gram2_right 0 0 3 4 (64032788332378) true = box11133_10_gram18_right := by decide +kernel

private def box11133_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram18_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11133_10_gram19_run0 : Option (Grid 12) := box11133_10_gram19_run0Rows.map Grid.ofRows
private theorem box11133_10_gram19_run0_eq : (box11133_10_gram18_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_10_gram19_run0 := by decide +kernel

private theorem box11133_10_gram19_run : box11133_10_gram18_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_10_gram19_run0 :=
  box11133_10_gram19_run0_eq

private def box11133_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram19_run0 0 0 3 6 (91071540737206) false).map Grid.toRows)
private def box11133_10_gram19_left : Option (Grid 12) := box11133_10_gram19_leftRows.map Grid.ofRows
private theorem box11133_10_gram19_left_eq : splitChild? row11133Orientation.signs box11133_10_gram19_run0 0 0 3 6 (91071540737206) false = box11133_10_gram19_left := by decide +kernel

private def box11133_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram19_run0 0 0 3 6 (91071540737206) true).map Grid.toRows)
private def box11133_10_gram19_right : Option (Grid 12) := box11133_10_gram19_rightRows.map Grid.ofRows
private theorem box11133_10_gram19_right_eq : splitChild? row11133Orientation.signs box11133_10_gram19_run0 0 0 3 6 (91071540737206) true = box11133_10_gram19_right := by decide +kernel

private theorem box11133_10_gram20_run : box11133_10_gram19_left.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram19_left :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram19_left

private def box11133_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram19_left 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11133_10_gram20_left : Option (Grid 12) := box11133_10_gram20_leftRows.map Grid.ofRows
private theorem box11133_10_gram20_left_eq : splitChild? row11133Orientation.signs box11133_10_gram19_left 0 0 3 4 (44219253598314) false = box11133_10_gram20_left := by decide +kernel

private def box11133_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram19_left 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11133_10_gram20_right : Option (Grid 12) := box11133_10_gram20_rightRows.map Grid.ofRows
private theorem box11133_10_gram20_right_eq : splitChild? row11133Orientation.signs box11133_10_gram19_left 0 0 3 4 (44219253598314) true = box11133_10_gram20_right := by decide +kernel

private def box11133_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram20_left.bind (run row11133Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11133_10_gram21_run0 : Option (Grid 12) := box11133_10_gram21_run0Rows.map Grid.ofRows
private theorem box11133_10_gram21_run0_eq : (box11133_10_gram20_left.bind (run row11133Orientation.signs 1 0x4031)) = box11133_10_gram21_run0 := by decide +kernel

private theorem box11133_10_gram21_run : box11133_10_gram20_left.bind (run row11133Orientation.signs 1 0x4031) = box11133_10_gram21_run0 :=
  box11133_10_gram21_run0_eq

private def box11133_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram21_run0 0 0 3 6 (79960570425046) false).map Grid.toRows)
private def box11133_10_gram21_left : Option (Grid 12) := box11133_10_gram21_leftRows.map Grid.ofRows
private theorem box11133_10_gram21_left_eq : splitChild? row11133Orientation.signs box11133_10_gram21_run0 0 0 3 6 (79960570425046) false = box11133_10_gram21_left := by decide +kernel

private def box11133_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram21_run0 0 0 3 6 (79960570425046) true).map Grid.toRows)
private def box11133_10_gram21_right : Option (Grid 12) := box11133_10_gram21_rightRows.map Grid.ofRows
private theorem box11133_10_gram21_right_eq : splitChild? row11133Orientation.signs box11133_10_gram21_run0 0 0 3 6 (79960570425046) true = box11133_10_gram21_right := by decide +kernel

private def box11133_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram21_left.bind (run row11133Orientation.signs 14 0x632032b4b384b3988493b943b34260313260b3989364614360436031))).map Grid.toRows)
private def box11133_10_gram22_run0 : Option (Grid 12) := box11133_10_gram22_run0Rows.map Grid.ofRows
private theorem box11133_10_gram22_run0_eq : (box11133_10_gram21_left.bind (run row11133Orientation.signs 14 0x632032b4b384b3988493b943b34260313260b3989364614360436031)) = box11133_10_gram22_run0 := by decide +kernel

private theorem box11133_10_gram22_run : box11133_10_gram21_left.bind (run row11133Orientation.signs 14 0x632032b4b384b3988493b943b34260313260b3989364614360436031) = box11133_10_gram22_run0 :=
  box11133_10_gram22_run0_eq

def box11133_10_gram22 : Tree 12 := .close 14 0x632032b4b384b3988493b943b34260313260b3989364614360436031
private theorem box11133_10_gram22_checked : box11133_10_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram22_run (by decide +kernel)

private def box11133_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram21_right.bind (run row11133Orientation.signs 2 0x84939364))).map Grid.toRows)
private def box11133_10_gram23_run0 : Option (Grid 12) := box11133_10_gram23_run0Rows.map Grid.ofRows
private theorem box11133_10_gram23_run0_eq : (box11133_10_gram21_right.bind (run row11133Orientation.signs 2 0x84939364)) = box11133_10_gram23_run0 := by decide +kernel

private theorem box11133_10_gram23_run : box11133_10_gram21_right.bind (run row11133Orientation.signs 2 0x84939364) = box11133_10_gram23_run0 :=
  box11133_10_gram23_run0_eq

private def box11133_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram23_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11133_10_gram23_left : Option (Grid 12) := box11133_10_gram23_leftRows.map Grid.ofRows
private theorem box11133_10_gram23_left_eq : splitChild? row11133Orientation.signs box11133_10_gram23_run0 0 0 3 4 (34312486231282) false = box11133_10_gram23_left := by decide +kernel

private def box11133_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram23_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11133_10_gram23_right : Option (Grid 12) := box11133_10_gram23_rightRows.map Grid.ofRows
private theorem box11133_10_gram23_right_eq : splitChild? row11133Orientation.signs box11133_10_gram23_run0 0 0 3 4 (34312486231282) true = box11133_10_gram23_right := by decide +kernel

private def box11133_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram23_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364))).map Grid.toRows)
private def box11133_10_gram24_run0 : Option (Grid 12) := box11133_10_gram24_run0Rows.map Grid.ofRows
private theorem box11133_10_gram24_run0_eq : (box11133_10_gram23_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364)) = box11133_10_gram24_run0 := by decide +kernel

private theorem box11133_10_gram24_run : box11133_10_gram23_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364) = box11133_10_gram24_run0 :=
  box11133_10_gram24_run0_eq

def box11133_10_gram24 : Tree 12 := .close 5 0x312032b4b38484939364
private theorem box11133_10_gram24_checked : box11133_10_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram24_run (by decide +kernel)

private def box11133_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram23_right.bind (run row11133Orientation.signs 12 0xb483b34284903240b398b94390438043b342904140313240))).map Grid.toRows)
private def box11133_10_gram25_run0 : Option (Grid 12) := box11133_10_gram25_run0Rows.map Grid.ofRows
private theorem box11133_10_gram25_run0_eq : (box11133_10_gram23_right.bind (run row11133Orientation.signs 12 0xb483b34284903240b398b94390438043b342904140313240)) = box11133_10_gram25_run0 := by decide +kernel

private theorem box11133_10_gram25_run : box11133_10_gram23_right.bind (run row11133Orientation.signs 12 0xb483b34284903240b398b94390438043b342904140313240) = box11133_10_gram25_run0 :=
  box11133_10_gram25_run0_eq

def box11133_10_gram25 : Tree 12 := .close 12 0xb483b34284903240b398b94390438043b342904140313240
private theorem box11133_10_gram25_checked : box11133_10_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram25_run (by decide +kernel)

def box11133_10_gram23 : Tree 12 := .split 2 0x84939364 3 4 (34312486231282) box11133_10_gram24 box11133_10_gram25
private theorem box11133_10_gram23_checked : box11133_10_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram23_run box11133_10_gram23_left_eq box11133_10_gram23_right_eq box11133_10_gram24_checked box11133_10_gram25_checked

def box11133_10_gram21 : Tree 12 := .split 1 0x4031 3 6 (79960570425046) box11133_10_gram22 box11133_10_gram23
private theorem box11133_10_gram21_checked : box11133_10_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram21_run box11133_10_gram21_left_eq box11133_10_gram21_right_eq box11133_10_gram22_checked box11133_10_gram23_checked

private def box11133_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram20_right.bind (run row11133Orientation.signs 15 0xb398b9a7b742b342b2a572634263a2b5b243324074309364706360434031))).map Grid.toRows)
private def box11133_10_gram26_run0 : Option (Grid 12) := box11133_10_gram26_run0Rows.map Grid.ofRows
private theorem box11133_10_gram26_run0_eq : (box11133_10_gram20_right.bind (run row11133Orientation.signs 15 0xb398b9a7b742b342b2a572634263a2b5b243324074309364706360434031)) = box11133_10_gram26_run0 := by decide +kernel

private theorem box11133_10_gram26_run : box11133_10_gram20_right.bind (run row11133Orientation.signs 15 0xb398b9a7b742b342b2a572634263a2b5b243324074309364706360434031) = box11133_10_gram26_run0 :=
  box11133_10_gram26_run0_eq

def box11133_10_gram26 : Tree 12 := .close 15 0xb398b9a7b742b342b2a572634263a2b5b243324074309364706360434031
private theorem box11133_10_gram26_checked : box11133_10_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram26_run (by decide +kernel)

def box11133_10_gram20 : Tree 12 := .split 0 0x0 3 4 (44219253598314) box11133_10_gram21 box11133_10_gram26
private theorem box11133_10_gram20_checked : box11133_10_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram20_run box11133_10_gram20_left_eq box11133_10_gram20_right_eq box11133_10_gram21_checked box11133_10_gram26_checked

private theorem box11133_10_gram27_run : box11133_10_gram19_right.bind (run row11133Orientation.signs 0 0x0) = box11133_10_gram19_right :=
  run_from_zero row11133Orientation.signs 0 box11133_10_gram19_right

private def box11133_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram19_right 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11133_10_gram27_left : Option (Grid 12) := box11133_10_gram27_leftRows.map Grid.ofRows
private theorem box11133_10_gram27_left_eq : splitChild? row11133Orientation.signs box11133_10_gram19_right 0 0 3 4 (44219253598314) false = box11133_10_gram27_left := by decide +kernel

private def box11133_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram19_right 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11133_10_gram27_right : Option (Grid 12) := box11133_10_gram27_rightRows.map Grid.ofRows
private theorem box11133_10_gram27_right_eq : splitChild? row11133Orientation.signs box11133_10_gram19_right 0 0 3 4 (44219253598314) true = box11133_10_gram27_right := by decide +kernel

private def box11133_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram27_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_10_gram28_run0 : Option (Grid 12) := box11133_10_gram28_run0Rows.map Grid.ofRows
private theorem box11133_10_gram28_run0_eq : (box11133_10_gram27_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_10_gram28_run0 := by decide +kernel

private theorem box11133_10_gram28_run : box11133_10_gram27_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_10_gram28_run0 :=
  box11133_10_gram28_run0_eq

private def box11133_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram28_run0 0 0 3 6 (102182511049365) false).map Grid.toRows)
private def box11133_10_gram28_left : Option (Grid 12) := box11133_10_gram28_leftRows.map Grid.ofRows
private theorem box11133_10_gram28_left_eq : splitChild? row11133Orientation.signs box11133_10_gram28_run0 0 0 3 6 (102182511049365) false = box11133_10_gram28_left := by decide +kernel

private def box11133_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram28_run0 0 0 3 6 (102182511049365) true).map Grid.toRows)
private def box11133_10_gram28_right : Option (Grid 12) := box11133_10_gram28_rightRows.map Grid.ofRows
private theorem box11133_10_gram28_right_eq : splitChild? row11133Orientation.signs box11133_10_gram28_run0 0 0 3 6 (102182511049365) true = box11133_10_gram28_right := by decide +kernel

private def box11133_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram28_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_10_gram29_run0 : Option (Grid 12) := box11133_10_gram29_run0Rows.map Grid.ofRows
private theorem box11133_10_gram29_run0_eq : (box11133_10_gram28_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_10_gram29_run0 := by decide +kernel

private theorem box11133_10_gram29_run : box11133_10_gram28_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_10_gram29_run0 :=
  box11133_10_gram29_run0_eq

private def box11133_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram29_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11133_10_gram29_left : Option (Grid 12) := box11133_10_gram29_leftRows.map Grid.ofRows
private theorem box11133_10_gram29_left_eq : splitChild? row11133Orientation.signs box11133_10_gram29_run0 0 0 3 4 (34312486231282) false = box11133_10_gram29_left := by decide +kernel

private def box11133_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram29_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11133_10_gram29_right : Option (Grid 12) := box11133_10_gram29_rightRows.map Grid.ofRows
private theorem box11133_10_gram29_right_eq : splitChild? row11133Orientation.signs box11133_10_gram29_run0 0 0 3 4 (34312486231282) true = box11133_10_gram29_right := by decide +kernel

private def box11133_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram29_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364))).map Grid.toRows)
private def box11133_10_gram30_run0 : Option (Grid 12) := box11133_10_gram30_run0Rows.map Grid.ofRows
private theorem box11133_10_gram30_run0_eq : (box11133_10_gram29_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364)) = box11133_10_gram30_run0 := by decide +kernel

private theorem box11133_10_gram30_run : box11133_10_gram29_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364) = box11133_10_gram30_run0 :=
  box11133_10_gram30_run0_eq

def box11133_10_gram30 : Tree 12 := .close 5 0x312032b4b38484939364
private theorem box11133_10_gram30_checked : box11133_10_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram30_run (by decide +kernel)

private def box11133_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram29_right.bind (run row11133Orientation.signs 9 0xb3848493b3423240b3989364b943b3424031))).map Grid.toRows)
private def box11133_10_gram31_run0 : Option (Grid 12) := box11133_10_gram31_run0Rows.map Grid.ofRows
private theorem box11133_10_gram31_run0_eq : (box11133_10_gram29_right.bind (run row11133Orientation.signs 9 0xb3848493b3423240b3989364b943b3424031)) = box11133_10_gram31_run0 := by decide +kernel

private theorem box11133_10_gram31_run : box11133_10_gram29_right.bind (run row11133Orientation.signs 9 0xb3848493b3423240b3989364b943b3424031) = box11133_10_gram31_run0 :=
  box11133_10_gram31_run0_eq

def box11133_10_gram31 : Tree 12 := .close 9 0xb3848493b3423240b3989364b943b3424031
private theorem box11133_10_gram31_checked : box11133_10_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram31_run (by decide +kernel)

def box11133_10_gram29 : Tree 12 := .split 1 0x9364 3 4 (34312486231282) box11133_10_gram30 box11133_10_gram31
private theorem box11133_10_gram29_checked : box11133_10_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram29_run box11133_10_gram29_left_eq box11133_10_gram29_right_eq box11133_10_gram30_checked box11133_10_gram31_checked

private def box11133_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram28_right.bind (run row11133Orientation.signs 2 0x93647263))).map Grid.toRows)
private def box11133_10_gram32_run0 : Option (Grid 12) := box11133_10_gram32_run0Rows.map Grid.ofRows
private theorem box11133_10_gram32_run0_eq : (box11133_10_gram28_right.bind (run row11133Orientation.signs 2 0x93647263)) = box11133_10_gram32_run0 := by decide +kernel

private theorem box11133_10_gram32_run : box11133_10_gram28_right.bind (run row11133Orientation.signs 2 0x93647263) = box11133_10_gram32_run0 :=
  box11133_10_gram32_run0_eq

private def box11133_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram32_run0 0 0 3 4 (34312486231282) false).map Grid.toRows)
private def box11133_10_gram32_left : Option (Grid 12) := box11133_10_gram32_leftRows.map Grid.ofRows
private theorem box11133_10_gram32_left_eq : splitChild? row11133Orientation.signs box11133_10_gram32_run0 0 0 3 4 (34312486231282) false = box11133_10_gram32_left := by decide +kernel

private def box11133_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram32_run0 0 0 3 4 (34312486231282) true).map Grid.toRows)
private def box11133_10_gram32_right : Option (Grid 12) := box11133_10_gram32_rightRows.map Grid.ofRows
private theorem box11133_10_gram32_right_eq : splitChild? row11133Orientation.signs box11133_10_gram32_run0 0 0 3 4 (34312486231282) true = box11133_10_gram32_right := by decide +kernel

private def box11133_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram32_left.bind (run row11133Orientation.signs 12 0xb2a5b243a2b5b3848493b2433240b3989364b943b3424031))).map Grid.toRows)
private def box11133_10_gram33_run0 : Option (Grid 12) := box11133_10_gram33_run0Rows.map Grid.ofRows
private theorem box11133_10_gram33_run0_eq : (box11133_10_gram32_left.bind (run row11133Orientation.signs 12 0xb2a5b243a2b5b3848493b2433240b3989364b943b3424031)) = box11133_10_gram33_run0 := by decide +kernel

private theorem box11133_10_gram33_run : box11133_10_gram32_left.bind (run row11133Orientation.signs 12 0xb2a5b243a2b5b3848493b2433240b3989364b943b3424031) = box11133_10_gram33_run0 :=
  box11133_10_gram33_run0_eq

def box11133_10_gram33 : Tree 12 := .close 12 0xb2a5b243a2b5b3848493b2433240b3989364b943b3424031
private theorem box11133_10_gram33_checked : box11133_10_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram33_run (by decide +kernel)

private def box11133_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram32_right.bind (run row11133Orientation.signs 28 0x40b5b08454a384935463b043804353625062b3426532324053a7a397a376a67497649364326484937463654360435362b042743240313240))).map Grid.toRows)
private def box11133_10_gram34_run0 : Option (Grid 12) := box11133_10_gram34_run0Rows.map Grid.ofRows
private theorem box11133_10_gram34_run0_eq : (box11133_10_gram32_right.bind (run row11133Orientation.signs 28 0x40b5b08454a384935463b043804353625062b3426532324053a7a397a376a67497649364326484937463654360435362b042743240313240)) = box11133_10_gram34_run0 := by decide +kernel

private theorem box11133_10_gram34_run : box11133_10_gram32_right.bind (run row11133Orientation.signs 28 0x40b5b08454a384935463b043804353625062b3426532324053a7a397a376a67497649364326484937463654360435362b042743240313240) = box11133_10_gram34_run0 :=
  box11133_10_gram34_run0_eq

def box11133_10_gram34 : Tree 12 := .close 28 0x40b5b08454a384935463b043804353625062b3426532324053a7a397a376a67497649364326484937463654360435362b042743240313240
private theorem box11133_10_gram34_checked : box11133_10_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram34_run (by decide +kernel)

def box11133_10_gram32 : Tree 12 := .split 2 0x93647263 3 4 (34312486231282) box11133_10_gram33 box11133_10_gram34
private theorem box11133_10_gram32_checked : box11133_10_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram32_run box11133_10_gram32_left_eq box11133_10_gram32_right_eq box11133_10_gram33_checked box11133_10_gram34_checked

def box11133_10_gram28 : Tree 12 := .split 2 0x32404031 3 6 (102182511049365) box11133_10_gram29 box11133_10_gram32
private theorem box11133_10_gram28_checked : box11133_10_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram28_run box11133_10_gram28_left_eq box11133_10_gram28_right_eq box11133_10_gram29_checked box11133_10_gram32_checked

private def box11133_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram27_right.bind (run row11133Orientation.signs 31 0xb098b9a7a964a673a643b0438043b7a2b742a342b0428490a2b5b2a5b043a3729062b342a342604274326032a2b5926472634263b2439243324093644031))).map Grid.toRows)
private def box11133_10_gram35_run0 : Option (Grid 12) := box11133_10_gram35_run0Rows.map Grid.ofRows
private theorem box11133_10_gram35_run0_eq : (box11133_10_gram27_right.bind (run row11133Orientation.signs 31 0xb098b9a7a964a673a643b0438043b7a2b742a342b0428490a2b5b2a5b043a3729062b342a342604274326032a2b5926472634263b2439243324093644031)) = box11133_10_gram35_run0 := by decide +kernel

private theorem box11133_10_gram35_run : box11133_10_gram27_right.bind (run row11133Orientation.signs 31 0xb098b9a7a964a673a643b0438043b7a2b742a342b0428490a2b5b2a5b043a3729062b342a342604274326032a2b5926472634263b2439243324093644031) = box11133_10_gram35_run0 :=
  box11133_10_gram35_run0_eq

def box11133_10_gram35 : Tree 12 := .close 31 0xb098b9a7a964a673a643b0438043b7a2b742a342b0428490a2b5b2a5b043a3729062b342a342604274326032a2b5926472634263b2439243324093644031
private theorem box11133_10_gram35_checked : box11133_10_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram35_run (by decide +kernel)

def box11133_10_gram27 : Tree 12 := .split 0 0x0 3 4 (44219253598314) box11133_10_gram28 box11133_10_gram35
private theorem box11133_10_gram27_checked : box11133_10_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram27_run box11133_10_gram27_left_eq box11133_10_gram27_right_eq box11133_10_gram28_checked box11133_10_gram35_checked

def box11133_10_gram19 : Tree 12 := .split 1 0x3210 3 6 (91071540737206) box11133_10_gram20 box11133_10_gram27
private theorem box11133_10_gram19_checked : box11133_10_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram19_run box11133_10_gram19_left_eq box11133_10_gram19_right_eq box11133_10_gram20_checked box11133_10_gram27_checked

private def box11133_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram18_right.bind (run row11133Orientation.signs 6 0x9243b043b342324093644031))).map Grid.toRows)
private def box11133_10_gram36_run0 : Option (Grid 12) := box11133_10_gram36_run0Rows.map Grid.ofRows
private theorem box11133_10_gram36_run0_eq : (box11133_10_gram18_right.bind (run row11133Orientation.signs 6 0x9243b043b342324093644031)) = box11133_10_gram36_run0 := by decide +kernel

private theorem box11133_10_gram36_run : box11133_10_gram18_right.bind (run row11133Orientation.signs 6 0x9243b043b342324093644031) = box11133_10_gram36_run0 :=
  box11133_10_gram36_run0_eq

private def box11133_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram36_run0 0 0 3 6 (91071540737206) false).map Grid.toRows)
private def box11133_10_gram36_left : Option (Grid 12) := box11133_10_gram36_leftRows.map Grid.ofRows
private theorem box11133_10_gram36_left_eq : splitChild? row11133Orientation.signs box11133_10_gram36_run0 0 0 3 6 (91071540737206) false = box11133_10_gram36_left := by decide +kernel

private def box11133_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram36_run0 0 0 3 6 (91071540737206) true).map Grid.toRows)
private def box11133_10_gram36_right : Option (Grid 12) := box11133_10_gram36_rightRows.map Grid.ofRows
private theorem box11133_10_gram36_right_eq : splitChild? row11133Orientation.signs box11133_10_gram36_run0 0 0 3 6 (91071540737206) true = box11133_10_gram36_right := by decide +kernel

private def box11133_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram36_left.bind (run row11133Orientation.signs 9 0x904393629062603232409264726342636031))).map Grid.toRows)
private def box11133_10_gram37_run0 : Option (Grid 12) := box11133_10_gram37_run0Rows.map Grid.ofRows
private theorem box11133_10_gram37_run0_eq : (box11133_10_gram36_left.bind (run row11133Orientation.signs 9 0x904393629062603232409264726342636031)) = box11133_10_gram37_run0 := by decide +kernel

private theorem box11133_10_gram37_run : box11133_10_gram36_left.bind (run row11133Orientation.signs 9 0x904393629062603232409264726342636031) = box11133_10_gram37_run0 :=
  box11133_10_gram37_run0_eq

private def box11133_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram37_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11133_10_gram37_left : Option (Grid 12) := box11133_10_gram37_leftRows.map Grid.ofRows
private theorem box11133_10_gram37_left_eq : splitChild? row11133Orientation.signs box11133_10_gram37_run0 0 0 3 4 (83846323066442) false = box11133_10_gram37_left := by decide +kernel

private def box11133_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram37_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11133_10_gram37_right : Option (Grid 12) := box11133_10_gram37_rightRows.map Grid.ofRows
private theorem box11133_10_gram37_right_eq : splitChild? row11133Orientation.signs box11133_10_gram37_run0 0 0 3 4 (83846323066442) true = box11133_10_gram37_right := by decide +kernel

private def box11133_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram37_left.bind (run row11133Orientation.signs 29 0x40b8b098b9a7b983b04380439062b742b342b042604284907430b398b9a7b2a59364926442637063a24380439062b74274326032403184903240))).map Grid.toRows)
private def box11133_10_gram38_run0 : Option (Grid 12) := box11133_10_gram38_run0Rows.map Grid.ofRows
private theorem box11133_10_gram38_run0_eq : (box11133_10_gram37_left.bind (run row11133Orientation.signs 29 0x40b8b098b9a7b983b04380439062b742b342b042604284907430b398b9a7b2a59364926442637063a24380439062b74274326032403184903240)) = box11133_10_gram38_run0 := by decide +kernel

private theorem box11133_10_gram38_run : box11133_10_gram37_left.bind (run row11133Orientation.signs 29 0x40b8b098b9a7b983b04380439062b742b342b042604284907430b398b9a7b2a59364926442637063a24380439062b74274326032403184903240) = box11133_10_gram38_run0 :=
  box11133_10_gram38_run0_eq

def box11133_10_gram38 : Tree 12 := .close 29 0x40b8b098b9a7b983b04380439062b742b342b042604284907430b398b9a7b2a59364926442637063a24380439062b74274326032403184903240
private theorem box11133_10_gram38_checked : box11133_10_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram38_run (by decide +kernel)

private def box11133_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram37_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_10_gram39_run0 : Option (Grid 12) := box11133_10_gram39_run0Rows.map Grid.ofRows
private theorem box11133_10_gram39_run0_eq : (box11133_10_gram37_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_10_gram39_run0 := by decide +kernel

private theorem box11133_10_gram39_run : box11133_10_gram37_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_10_gram39_run0 :=
  box11133_10_gram39_run0_eq

def box11133_10_gram39 : Tree 12 := .close 3 0x432032644031
private theorem box11133_10_gram39_checked : box11133_10_gram39.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram39_run (by decide +kernel)

def box11133_10_gram37 : Tree 12 := .split 9 0x904393629062603232409264726342636031 3 4 (83846323066442) box11133_10_gram38 box11133_10_gram39
private theorem box11133_10_gram37_checked : box11133_10_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram37_run box11133_10_gram37_left_eq box11133_10_gram37_right_eq box11133_10_gram38_checked box11133_10_gram39_checked

private def box11133_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram36_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_10_gram40_run0 : Option (Grid 12) := box11133_10_gram40_run0Rows.map Grid.ofRows
private theorem box11133_10_gram40_run0_eq : (box11133_10_gram36_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_10_gram40_run0 := by decide +kernel

private theorem box11133_10_gram40_run : box11133_10_gram36_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_10_gram40_run0 :=
  box11133_10_gram40_run0_eq

def box11133_10_gram40 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_10_gram40_checked : box11133_10_gram40.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram40_run (by decide +kernel)

def box11133_10_gram36 : Tree 12 := .split 6 0x9243b043b342324093644031 3 6 (91071540737206) box11133_10_gram37 box11133_10_gram40
private theorem box11133_10_gram36_checked : box11133_10_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram36_run box11133_10_gram36_left_eq box11133_10_gram36_right_eq box11133_10_gram37_checked box11133_10_gram40_checked

def box11133_10_gram18 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11133_10_gram19 box11133_10_gram36
private theorem box11133_10_gram18_checked : box11133_10_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram18_run box11133_10_gram18_left_eq box11133_10_gram18_right_eq box11133_10_gram19_checked box11133_10_gram36_checked

def box11133_10_gram2 : Tree 12 := .split 0 0x0 3 6 (68849600112887) box11133_10_gram3 box11133_10_gram18
private theorem box11133_10_gram2_checked : box11133_10_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram2_run box11133_10_gram2_left_eq box11133_10_gram2_right_eq box11133_10_gram3_checked box11133_10_gram18_checked

private def box11133_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_10_gram41_run0 : Option (Grid 12) := box11133_10_gram41_run0Rows.map Grid.ofRows
private theorem box11133_10_gram41_run0_eq : (box11133_10_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_10_gram41_run0 := by decide +kernel

private theorem box11133_10_gram41_run : box11133_10_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_10_gram41_run0 :=
  box11133_10_gram41_run0_eq

def box11133_10_gram41 : Tree 12 := .close 1 0x3041
private theorem box11133_10_gram41_checked : box11133_10_gram41.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram41_run (by decide +kernel)

def box11133_10_gram1 : Tree 12 := .split 0 0x0 3 4 (103659857800506) box11133_10_gram2 box11133_10_gram41
private theorem box11133_10_gram1_checked : box11133_10_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram1_run box11133_10_gram1_left_eq box11133_10_gram1_right_eq box11133_10_gram2_checked box11133_10_gram41_checked

private def box11133_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram0_right.bind (run row11133Orientation.signs 3 0x8496a6438631))).map Grid.toRows)
private def box11133_10_gram42_run0 : Option (Grid 12) := box11133_10_gram42_run0Rows.map Grid.ofRows
private theorem box11133_10_gram42_run0_eq : (box11133_10_gram0_right.bind (run row11133Orientation.signs 3 0x8496a6438631)) = box11133_10_gram42_run0 := by decide +kernel

private theorem box11133_10_gram42_run : box11133_10_gram0_right.bind (run row11133Orientation.signs 3 0x8496a6438631) = box11133_10_gram42_run0 :=
  box11133_10_gram42_run0_eq

private def box11133_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram42_run0 0 0 3 4 (75928306209008) false).map Grid.toRows)
private def box11133_10_gram42_left : Option (Grid 12) := box11133_10_gram42_leftRows.map Grid.ofRows
private theorem box11133_10_gram42_left_eq : splitChild? row11133Orientation.signs box11133_10_gram42_run0 0 0 3 4 (75928306209008) false = box11133_10_gram42_left := by decide +kernel

private def box11133_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram42_run0 0 0 3 4 (75928306209008) true).map Grid.toRows)
private def box11133_10_gram42_right : Option (Grid 12) := box11133_10_gram42_rightRows.map Grid.ofRows
private theorem box11133_10_gram42_right_eq : splitChild? row11133Orientation.signs box11133_10_gram42_run0 0 0 3 4 (75928306209008) true = box11133_10_gram42_right := by decide +kernel

private def box11133_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram42_left.bind (run row11133Orientation.signs 4 0x2130321021303264))).map Grid.toRows)
private def box11133_10_gram43_run0 : Option (Grid 12) := box11133_10_gram43_run0Rows.map Grid.ofRows
private theorem box11133_10_gram43_run0_eq : (box11133_10_gram42_left.bind (run row11133Orientation.signs 4 0x2130321021303264)) = box11133_10_gram43_run0 := by decide +kernel

private theorem box11133_10_gram43_run : box11133_10_gram42_left.bind (run row11133Orientation.signs 4 0x2130321021303264) = box11133_10_gram43_run0 :=
  box11133_10_gram43_run0_eq

private def box11133_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram43_run0 0 0 3 6 (140790197758522) false).map Grid.toRows)
private def box11133_10_gram43_left : Option (Grid 12) := box11133_10_gram43_leftRows.map Grid.ofRows
private theorem box11133_10_gram43_left_eq : splitChild? row11133Orientation.signs box11133_10_gram43_run0 0 0 3 6 (140790197758522) false = box11133_10_gram43_left := by decide +kernel

private def box11133_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram43_run0 0 0 3 6 (140790197758522) true).map Grid.toRows)
private def box11133_10_gram43_right : Option (Grid 12) := box11133_10_gram43_rightRows.map Grid.ofRows
private theorem box11133_10_gram43_right_eq : splitChild? row11133Orientation.signs box11133_10_gram43_run0 0 0 3 6 (140790197758522) true = box11133_10_gram43_right := by decide +kernel

private def box11133_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram43_left.bind (run row11133Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11133_10_gram44_run0 : Option (Grid 12) := box11133_10_gram44_run0Rows.map Grid.ofRows
private theorem box11133_10_gram44_run0_eq : (box11133_10_gram43_left.bind (run row11133Orientation.signs 1 0xa376)) = box11133_10_gram44_run0 := by decide +kernel

private theorem box11133_10_gram44_run : box11133_10_gram43_left.bind (run row11133Orientation.signs 1 0xa376) = box11133_10_gram44_run0 :=
  box11133_10_gram44_run0_eq

private def box11133_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram44_run0 0 0 3 4 (50167012536629) false).map Grid.toRows)
private def box11133_10_gram44_left : Option (Grid 12) := box11133_10_gram44_leftRows.map Grid.ofRows
private theorem box11133_10_gram44_left_eq : splitChild? row11133Orientation.signs box11133_10_gram44_run0 0 0 3 4 (50167012536629) false = box11133_10_gram44_left := by decide +kernel

private def box11133_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram44_run0 0 0 3 4 (50167012536629) true).map Grid.toRows)
private def box11133_10_gram44_right : Option (Grid 12) := box11133_10_gram44_rightRows.map Grid.ofRows
private theorem box11133_10_gram44_right_eq : splitChild? row11133Orientation.signs box11133_10_gram44_run0 0 0 3 4 (50167012536629) true = box11133_10_gram44_right := by decide +kernel

private def box11133_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram44_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11133_10_gram45_run0 : Option (Grid 12) := box11133_10_gram45_run0Rows.map Grid.ofRows
private theorem box11133_10_gram45_run0_eq : (box11133_10_gram44_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_10_gram45_run0 := by decide +kernel

private theorem box11133_10_gram45_run : box11133_10_gram44_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_10_gram45_run0 :=
  box11133_10_gram45_run0_eq

private def box11133_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram45_run0 0 0 3 6 (127041839560023) false).map Grid.toRows)
private def box11133_10_gram45_left : Option (Grid 12) := box11133_10_gram45_leftRows.map Grid.ofRows
private theorem box11133_10_gram45_left_eq : splitChild? row11133Orientation.signs box11133_10_gram45_run0 0 0 3 6 (127041839560023) false = box11133_10_gram45_left := by decide +kernel

private def box11133_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram45_run0 0 0 3 6 (127041839560023) true).map Grid.toRows)
private def box11133_10_gram45_right : Option (Grid 12) := box11133_10_gram45_rightRows.map Grid.ofRows
private theorem box11133_10_gram45_right_eq : splitChild? row11133Orientation.signs box11133_10_gram45_run0 0 0 3 6 (127041839560023) true = box11133_10_gram45_right := by decide +kernel

private def box11133_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram45_left.bind (run row11133Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11133_10_gram46_run0 : Option (Grid 12) := box11133_10_gram46_run0Rows.map Grid.ofRows
private theorem box11133_10_gram46_run0_eq : (box11133_10_gram45_left.bind (run row11133Orientation.signs 1 0x7263)) = box11133_10_gram46_run0 := by decide +kernel

private theorem box11133_10_gram46_run : box11133_10_gram45_left.bind (run row11133Orientation.signs 1 0x7263) = box11133_10_gram46_run0 :=
  box11133_10_gram46_run0_eq

private def box11133_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram46_run0 0 0 3 4 (37286365700439) false).map Grid.toRows)
private def box11133_10_gram46_left : Option (Grid 12) := box11133_10_gram46_leftRows.map Grid.ofRows
private theorem box11133_10_gram46_left_eq : splitChild? row11133Orientation.signs box11133_10_gram46_run0 0 0 3 4 (37286365700439) false = box11133_10_gram46_left := by decide +kernel

private def box11133_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram46_run0 0 0 3 4 (37286365700439) true).map Grid.toRows)
private def box11133_10_gram46_right : Option (Grid 12) := box11133_10_gram46_rightRows.map Grid.ofRows
private theorem box11133_10_gram46_right_eq : splitChild? row11133Orientation.signs box11133_10_gram46_run0 0 0 3 4 (37286365700439) true = box11133_10_gram46_right := by decide +kernel

private def box11133_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram46_left.bind (run row11133Orientation.signs 7 0x9243956232409364326474324031))).map Grid.toRows)
private def box11133_10_gram47_run0 : Option (Grid 12) := box11133_10_gram47_run0Rows.map Grid.ofRows
private theorem box11133_10_gram47_run0_eq : (box11133_10_gram46_left.bind (run row11133Orientation.signs 7 0x9243956232409364326474324031)) = box11133_10_gram47_run0 := by decide +kernel

private theorem box11133_10_gram47_run : box11133_10_gram46_left.bind (run row11133Orientation.signs 7 0x9243956232409364326474324031) = box11133_10_gram47_run0 :=
  box11133_10_gram47_run0_eq

private def box11133_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram47_run0 0 0 3 6 (120167660460774) false).map Grid.toRows)
private def box11133_10_gram47_left : Option (Grid 12) := box11133_10_gram47_leftRows.map Grid.ofRows
private theorem box11133_10_gram47_left_eq : splitChild? row11133Orientation.signs box11133_10_gram47_run0 0 0 3 6 (120167660460774) false = box11133_10_gram47_left := by decide +kernel

private def box11133_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_10_gram47_run0 0 0 3 6 (120167660460774) true).map Grid.toRows)
private def box11133_10_gram47_right : Option (Grid 12) := box11133_10_gram47_rightRows.map Grid.ofRows
private theorem box11133_10_gram47_right_eq : splitChild? row11133Orientation.signs box11133_10_gram47_run0 0 0 3 6 (120167660460774) true = box11133_10_gram47_right := by decide +kernel

private def box11133_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram47_left.bind (run row11133Orientation.signs 30 0x312032a63276a2b5b2a572a4a674b24374a2b398a397a2b572634263b943b243b3423210b398b9a7a964b7422170a674976493647463726370636043))).map Grid.toRows)
private def box11133_10_gram48_run0 : Option (Grid 12) := box11133_10_gram48_run0Rows.map Grid.ofRows
private theorem box11133_10_gram48_run0_eq : (box11133_10_gram47_left.bind (run row11133Orientation.signs 30 0x312032a63276a2b5b2a572a4a674b24374a2b398a397a2b572634263b943b243b3423210b398b9a7a964b7422170a674976493647463726370636043)) = box11133_10_gram48_run0 := by decide +kernel

private theorem box11133_10_gram48_run : box11133_10_gram47_left.bind (run row11133Orientation.signs 30 0x312032a63276a2b5b2a572a4a674b24374a2b398a397a2b572634263b943b243b3423210b398b9a7a964b7422170a674976493647463726370636043) = box11133_10_gram48_run0 :=
  box11133_10_gram48_run0_eq

def box11133_10_gram48 : Tree 12 := .close 30 0x312032a63276a2b5b2a572a4a674b24374a2b398a397a2b572634263b943b243b3423210b398b9a7a964b7422170a674976493647463726370636043
private theorem box11133_10_gram48_checked : box11133_10_gram48.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box11133_10_gram48_run (by decide +kernel)

private def box11133_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram47_right.bind (run row11133Orientation.signs 30 0x74a2a2b5b2a57263a253b243a2435320321053bab398b9a7a3975097a964a263a64390439062b7422130a39797649364326474637263426370636043))).map Grid.toRows)
private def box11133_10_gram49_run0 : Option (Grid 12) := box11133_10_gram49_run0Rows.map Grid.ofRows
private theorem box11133_10_gram49_run0_eq : (box11133_10_gram47_right.bind (run row11133Orientation.signs 30 0x74a2a2b5b2a57263a253b243a2435320321053bab398b9a7a3975097a964a263a64390439062b7422130a39797649364326474637263426370636043)) = box11133_10_gram49_run0 := by decide +kernel

private theorem box11133_10_gram49_run : box11133_10_gram47_right.bind (run row11133Orientation.signs 30 0x74a2a2b5b2a57263a253b243a2435320321053bab398b9a7a3975097a964a263a64390439062b7422130a39797649364326474637263426370636043) = box11133_10_gram49_run0 :=
  box11133_10_gram49_run0_eq

def box11133_10_gram49 : Tree 12 := .close 30 0x74a2a2b5b2a57263a253b243a2435320321053bab398b9a7a3975097a964a263a64390439062b7422130a39797649364326474637263426370636043
private theorem box11133_10_gram49_checked : box11133_10_gram49.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram49_run (by decide +kernel)

def box11133_10_gram47 : Tree 12 := .split 7 0x9243956232409364326474324031 3 6 (120167660460774) box11133_10_gram48 box11133_10_gram49
private theorem box11133_10_gram47_checked : box11133_10_gram47.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram47_run box11133_10_gram47_left_eq box11133_10_gram47_right_eq box11133_10_gram48_checked box11133_10_gram49_checked

private def box11133_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram46_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_10_gram50_run0 : Option (Grid 12) := box11133_10_gram50_run0Rows.map Grid.ofRows
private theorem box11133_10_gram50_run0_eq : (box11133_10_gram46_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_10_gram50_run0 := by decide +kernel

private theorem box11133_10_gram50_run : box11133_10_gram46_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_10_gram50_run0 :=
  box11133_10_gram50_run0_eq

def box11133_10_gram50 : Tree 12 := .close 3 0x432032644031
private theorem box11133_10_gram50_checked : box11133_10_gram50.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram50_run (by decide +kernel)

def box11133_10_gram46 : Tree 12 := .split 1 0x7263 3 4 (37286365700439) box11133_10_gram47 box11133_10_gram50
private theorem box11133_10_gram46_checked : box11133_10_gram46.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram46_run box11133_10_gram46_left_eq box11133_10_gram46_right_eq box11133_10_gram47_checked box11133_10_gram50_checked

private def box11133_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram45_right.bind (run row11133Orientation.signs 29 0x6053537250626052653275205320537660735072705265325361502172637063517253625142321072634263603221303210213065a73264a643))).map Grid.toRows)
private def box11133_10_gram51_run0 : Option (Grid 12) := box11133_10_gram51_run0Rows.map Grid.ofRows
private theorem box11133_10_gram51_run0_eq : (box11133_10_gram45_right.bind (run row11133Orientation.signs 29 0x6053537250626052653275205320537660735072705265325361502172637063517253625142321072634263603221303210213065a73264a643)) = box11133_10_gram51_run0 := by decide +kernel

private theorem box11133_10_gram51_run : box11133_10_gram45_right.bind (run row11133Orientation.signs 29 0x6053537250626052653275205320537660735072705265325361502172637063517253625142321072634263603221303210213065a73264a643) = box11133_10_gram51_run0 :=
  box11133_10_gram51_run0_eq

def box11133_10_gram51 : Tree 12 := .close 29 0x6053537250626052653275205320537660735072705265325361502172637063517253625142321072634263603221303210213065a73264a643
private theorem box11133_10_gram51_checked : box11133_10_gram51.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram51_run (by decide +kernel)

def box11133_10_gram45 : Tree 12 := .split 1 0x3210 3 6 (127041839560023) box11133_10_gram46 box11133_10_gram51
private theorem box11133_10_gram45_checked : box11133_10_gram45.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram45_run box11133_10_gram45_left_eq box11133_10_gram45_right_eq box11133_10_gram46_checked box11133_10_gram51_checked

private def box11133_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram44_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_10_gram52_run0 : Option (Grid 12) := box11133_10_gram52_run0Rows.map Grid.ofRows
private theorem box11133_10_gram52_run0_eq : (box11133_10_gram44_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_10_gram52_run0 := by decide +kernel

private theorem box11133_10_gram52_run : box11133_10_gram44_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_10_gram52_run0 :=
  box11133_10_gram52_run0_eq

def box11133_10_gram52 : Tree 12 := .close 3 0x432032644031
private theorem box11133_10_gram52_checked : box11133_10_gram52.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram52_run (by decide +kernel)

def box11133_10_gram44 : Tree 12 := .split 1 0xa376 3 4 (50167012536629) box11133_10_gram45 box11133_10_gram52
private theorem box11133_10_gram44_checked : box11133_10_gram44.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram44_run box11133_10_gram44_left_eq box11133_10_gram44_right_eq box11133_10_gram45_checked box11133_10_gram52_checked

private def box11133_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram43_right.bind (run row11133Orientation.signs 29 0x637565325320321053a7a39750979364706390436582906250629241824186318231603140314321213032106394936432646083846391638163))).map Grid.toRows)
private def box11133_10_gram53_run0 : Option (Grid 12) := box11133_10_gram53_run0Rows.map Grid.ofRows
private theorem box11133_10_gram53_run0_eq : (box11133_10_gram43_right.bind (run row11133Orientation.signs 29 0x637565325320321053a7a39750979364706390436582906250629241824186318231603140314321213032106394936432646083846391638163)) = box11133_10_gram53_run0 := by decide +kernel

private theorem box11133_10_gram53_run : box11133_10_gram43_right.bind (run row11133Orientation.signs 29 0x637565325320321053a7a39750979364706390436582906250629241824186318231603140314321213032106394936432646083846391638163) = box11133_10_gram53_run0 :=
  box11133_10_gram53_run0_eq

def box11133_10_gram53 : Tree 12 := .close 29 0x637565325320321053a7a39750979364706390436582906250629241824186318231603140314321213032106394936432646083846391638163
private theorem box11133_10_gram53_checked : box11133_10_gram53.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram53_run (by decide +kernel)

def box11133_10_gram43 : Tree 12 := .split 4 0x2130321021303264 3 6 (140790197758522) box11133_10_gram44 box11133_10_gram53
private theorem box11133_10_gram43_checked : box11133_10_gram43.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box11133_10_gram43_run box11133_10_gram43_left_eq box11133_10_gram43_right_eq box11133_10_gram44_checked box11133_10_gram53_checked

private def box11133_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_10_gram42_right.bind (run row11133Orientation.signs 4 0x6498849686948463))).map Grid.toRows)
private def box11133_10_gram54_run0 : Option (Grid 12) := box11133_10_gram54_run0Rows.map Grid.ofRows
private theorem box11133_10_gram54_run0_eq : (box11133_10_gram42_right.bind (run row11133Orientation.signs 4 0x6498849686948463)) = box11133_10_gram54_run0 := by decide +kernel

private theorem box11133_10_gram54_run : box11133_10_gram42_right.bind (run row11133Orientation.signs 4 0x6498849686948463) = box11133_10_gram54_run0 :=
  box11133_10_gram54_run0_eq

def box11133_10_gram54 : Tree 12 := .close 4 0x6498849686948463
private theorem box11133_10_gram54_checked : box11133_10_gram54.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box11133_10_gram54_run (by decide +kernel)

def box11133_10_gram42 : Tree 12 := .split 3 0x8496a6438631 3 4 (75928306209008) box11133_10_gram43 box11133_10_gram54
private theorem box11133_10_gram42_checked : box11133_10_gram42.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_10_gram42_run box11133_10_gram42_left_eq box11133_10_gram42_right_eq box11133_10_gram43_checked box11133_10_gram54_checked

def box11133_10_gram0 : Tree 12 := .split 10 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a584a995a77261 3 6 (113293481361525) box11133_10_gram1 box11133_10_gram42
private theorem box11133_10_gram0_checked : box11133_10_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_10_start = true :=
  Tree.checkToFrom_split_eq box11133_10_gram0_run box11133_10_gram0_left_eq box11133_10_gram0_right_eq box11133_10_gram1_checked box11133_10_gram42_checked

def box11133_10 : CoherenceTree 12 := .box box11133_10_gram0

theorem box11133_10_checked : box11133_10.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11133_10_gram0)
    box11133_10_start_eq box11133_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
