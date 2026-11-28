module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11105_13_start : Option (Grid 12) := box11105_13_startRows.map Grid.ofRows
private theorem box11105_13_start_eq : (some (angleStart row11105Pattern row11105Cuts (208590549928640, 208959985835573))) = box11105_13_start := by decide +kernel

private def box11105_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_start.bind (run row11105Orientation.signs 8 0xa3b7b3a7214097baa3b797a472a4a674))).map Grid.toRows)
private def box11105_13_gram0_run0 : Option (Grid 12) := box11105_13_gram0_run0Rows.map Grid.ofRows
private theorem box11105_13_gram0_run0_eq : (box11105_13_start.bind (run row11105Orientation.signs 8 0xa3b7b3a7214097baa3b797a472a4a674)) = box11105_13_gram0_run0 := by decide +kernel

private theorem box11105_13_gram0_run : box11105_13_start.bind (run row11105Orientation.signs 8 0xa3b7b3a7214097baa3b797a472a4a674) = box11105_13_gram0_run0 :=
  box11105_13_gram0_run0_eq

private def box11105_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram0_run0 0 0 4 5 (116262433372965) false).map Grid.toRows)
private def box11105_13_gram0_left : Option (Grid 12) := box11105_13_gram0_leftRows.map Grid.ofRows
private theorem box11105_13_gram0_left_eq : splitChild? row11105Orientation.signs box11105_13_gram0_run0 0 0 4 5 (116262433372965) false = box11105_13_gram0_left := by decide +kernel

private def box11105_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram0_run0 0 0 4 5 (116262433372965) true).map Grid.toRows)
private def box11105_13_gram0_right : Option (Grid 12) := box11105_13_gram0_rightRows.map Grid.ofRows
private theorem box11105_13_gram0_right_eq : splitChild? row11105Orientation.signs box11105_13_gram0_run0 0 0 4 5 (116262433372965) true = box11105_13_gram0_right := by decide +kernel

private def box11105_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_13_gram1_run0 : Option (Grid 12) := box11105_13_gram1_run0Rows.map Grid.ofRows
private theorem box11105_13_gram1_run0_eq : (box11105_13_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_13_gram1_run0 := by decide +kernel

private theorem box11105_13_gram1_run : box11105_13_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_13_gram1_run0 :=
  box11105_13_gram1_run0_eq

private def box11105_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram1_run0 0 0 6 10 (-119356729648638) false).map Grid.toRows)
private def box11105_13_gram1_left : Option (Grid 12) := box11105_13_gram1_leftRows.map Grid.ofRows
private theorem box11105_13_gram1_left_eq : splitChild? row11105Orientation.signs box11105_13_gram1_run0 0 0 6 10 (-119356729648638) false = box11105_13_gram1_left := by decide +kernel

private def box11105_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram1_run0 0 0 6 10 (-119356729648638) true).map Grid.toRows)
private def box11105_13_gram1_right : Option (Grid 12) := box11105_13_gram1_rightRows.map Grid.ofRows
private theorem box11105_13_gram1_right_eq : splitChild? row11105Orientation.signs box11105_13_gram1_run0 0 0 6 10 (-119356729648638) true = box11105_13_gram1_right := by decide +kernel

private def box11105_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_13_gram2_run0 : Option (Grid 12) := box11105_13_gram2_run0Rows.map Grid.ofRows
private theorem box11105_13_gram2_run0_eq : (box11105_13_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_13_gram2_run0 := by decide +kernel

private theorem box11105_13_gram2_run : box11105_13_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_13_gram2_run0 :=
  box11105_13_gram2_run0_eq

def box11105_13_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_13_gram2_checked : box11105_13_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram2_run (by decide +kernel)

private theorem box11105_13_gram3_run : box11105_13_gram1_right.bind (run row11105Orientation.signs 0 0x0) = box11105_13_gram1_right :=
  run_from_zero row11105Orientation.signs 0 box11105_13_gram1_right

private def box11105_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram1_right 0 0 4 5 (73973097757516) false).map Grid.toRows)
private def box11105_13_gram3_left : Option (Grid 12) := box11105_13_gram3_leftRows.map Grid.ofRows
private theorem box11105_13_gram3_left_eq : splitChild? row11105Orientation.signs box11105_13_gram1_right 0 0 4 5 (73973097757516) false = box11105_13_gram3_left := by decide +kernel

private def box11105_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram1_right 0 0 4 5 (73973097757516) true).map Grid.toRows)
private def box11105_13_gram3_right : Option (Grid 12) := box11105_13_gram3_rightRows.map Grid.ofRows
private theorem box11105_13_gram3_right_eq : splitChild? row11105Orientation.signs box11105_13_gram1_right 0 0 4 5 (73973097757516) true = box11105_13_gram3_right := by decide +kernel

private theorem box11105_13_gram4_run : box11105_13_gram3_left.bind (run row11105Orientation.signs 0 0x0) = box11105_13_gram3_left :=
  run_from_zero row11105Orientation.signs 0 box11105_13_gram3_left

private def box11105_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram3_left 0 0 6 10 (-87837834180093) false).map Grid.toRows)
private def box11105_13_gram4_left : Option (Grid 12) := box11105_13_gram4_leftRows.map Grid.ofRows
private theorem box11105_13_gram4_left_eq : splitChild? row11105Orientation.signs box11105_13_gram3_left 0 0 6 10 (-87837834180093) false = box11105_13_gram4_left := by decide +kernel

private def box11105_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram3_left 0 0 6 10 (-87837834180093) true).map Grid.toRows)
private def box11105_13_gram4_right : Option (Grid 12) := box11105_13_gram4_rightRows.map Grid.ofRows
private theorem box11105_13_gram4_right_eq : splitChild? row11105Orientation.signs box11105_13_gram3_left 0 0 6 10 (-87837834180093) true = box11105_13_gram4_right := by decide +kernel

private def box11105_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram4_left.bind (run row11105Orientation.signs 2 0x72b676ba))).map Grid.toRows)
private def box11105_13_gram5_run0 : Option (Grid 12) := box11105_13_gram5_run0Rows.map Grid.ofRows
private theorem box11105_13_gram5_run0_eq : (box11105_13_gram4_left.bind (run row11105Orientation.signs 2 0x72b676ba)) = box11105_13_gram5_run0 := by decide +kernel

private theorem box11105_13_gram5_run : box11105_13_gram4_left.bind (run row11105Orientation.signs 2 0x72b676ba) = box11105_13_gram5_run0 :=
  box11105_13_gram5_run0_eq

private def box11105_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram5_run0 0 0 4 5 (52828429949792) false).map Grid.toRows)
private def box11105_13_gram5_left : Option (Grid 12) := box11105_13_gram5_leftRows.map Grid.ofRows
private theorem box11105_13_gram5_left_eq : splitChild? row11105Orientation.signs box11105_13_gram5_run0 0 0 4 5 (52828429949792) false = box11105_13_gram5_left := by decide +kernel

private def box11105_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram5_run0 0 0 4 5 (52828429949792) true).map Grid.toRows)
private def box11105_13_gram5_right : Option (Grid 12) := box11105_13_gram5_rightRows.map Grid.ofRows
private theorem box11105_13_gram5_right_eq : splitChild? row11105Orientation.signs box11105_13_gram5_run0 0 0 4 5 (52828429949792) true = box11105_13_gram5_right := by decide +kernel

private def box11105_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram5_left.bind (run row11105Orientation.signs 2 0xb4a575a4))).map Grid.toRows)
private def box11105_13_gram6_run0 : Option (Grid 12) := box11105_13_gram6_run0Rows.map Grid.ofRows
private theorem box11105_13_gram6_run0_eq : (box11105_13_gram5_left.bind (run row11105Orientation.signs 2 0xb4a575a4)) = box11105_13_gram6_run0 := by decide +kernel

private theorem box11105_13_gram6_run : box11105_13_gram5_left.bind (run row11105Orientation.signs 2 0xb4a575a4) = box11105_13_gram6_run0 :=
  box11105_13_gram6_run0_eq

private def box11105_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram6_run0 0 0 6 10 (-103597281914366) false).map Grid.toRows)
private def box11105_13_gram6_left : Option (Grid 12) := box11105_13_gram6_leftRows.map Grid.ofRows
private theorem box11105_13_gram6_left_eq : splitChild? row11105Orientation.signs box11105_13_gram6_run0 0 0 6 10 (-103597281914366) false = box11105_13_gram6_left := by decide +kernel

private def box11105_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram6_run0 0 0 6 10 (-103597281914366) true).map Grid.toRows)
private def box11105_13_gram6_right : Option (Grid 12) := box11105_13_gram6_rightRows.map Grid.ofRows
private theorem box11105_13_gram6_right_eq : splitChild? row11105Orientation.signs box11105_13_gram6_run0 0 0 6 10 (-103597281914366) true = box11105_13_gram6_right := by decide +kernel

private def box11105_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram6_left.bind (run row11105Orientation.signs 19 0x978595a4a9649764875395ba5398a6b7b5a753a775a4937497ba76ba74bab9a6b4a695a4a964))).map Grid.toRows)
private def box11105_13_gram7_run0 : Option (Grid 12) := box11105_13_gram7_run0Rows.map Grid.ofRows
private theorem box11105_13_gram7_run0_eq : (box11105_13_gram6_left.bind (run row11105Orientation.signs 19 0x978595a4a9649764875395ba5398a6b7b5a753a775a4937497ba76ba74bab9a6b4a695a4a964)) = box11105_13_gram7_run0 := by decide +kernel

private theorem box11105_13_gram7_run : box11105_13_gram6_left.bind (run row11105Orientation.signs 19 0x978595a4a9649764875395ba5398a6b7b5a753a775a4937497ba76ba74bab9a6b4a695a4a964) = box11105_13_gram7_run0 :=
  box11105_13_gram7_run0_eq

def box11105_13_gram7 : Tree 12 := .close 19 0x978595a4a9649764875395ba5398a6b7b5a753a775a4937497ba76ba74bab9a6b4a695a4a964
private theorem box11105_13_gram7_checked : box11105_13_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram7_run (by decide +kernel)

private def box11105_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram6_right.bind (run row11105Orientation.signs 24 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321097ba76ba74bab4a64276217695a4a9647254))).map Grid.toRows)
private def box11105_13_gram8_run0 : Option (Grid 12) := box11105_13_gram8_run0Rows.map Grid.ofRows
private theorem box11105_13_gram8_run0_eq : (box11105_13_gram6_right.bind (run row11105Orientation.signs 24 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321097ba76ba74bab4a64276217695a4a9647254)) = box11105_13_gram8_run0 := by decide +kernel

private theorem box11105_13_gram8_run : box11105_13_gram6_right.bind (run row11105Orientation.signs 24 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321097ba76ba74bab4a64276217695a4a9647254) = box11105_13_gram8_run0 :=
  box11105_13_gram8_run0_eq

def box11105_13_gram8 : Tree 12 := .close 24 0x9783875393ba5398b3a793a6a3766372726121303210217672542130321097ba76ba74bab4a64276217695a4a9647254
private theorem box11105_13_gram8_checked : box11105_13_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram8_run (by decide +kernel)

def box11105_13_gram6 : Tree 12 := .split 2 0xb4a575a4 6 10 (-103597281914366) box11105_13_gram7 box11105_13_gram8
private theorem box11105_13_gram6_checked : box11105_13_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box11105_13_gram6_run box11105_13_gram6_left_eq box11105_13_gram6_right_eq box11105_13_gram7_checked box11105_13_gram8_checked

private def box11105_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254))).map Grid.toRows)
private def box11105_13_gram9_run0 : Option (Grid 12) := box11105_13_gram9_run0Rows.map Grid.ofRows
private theorem box11105_13_gram9_run0_eq : (box11105_13_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254)) = box11105_13_gram9_run0 := by decide +kernel

private theorem box11105_13_gram9_run : box11105_13_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254) = box11105_13_gram9_run0 :=
  box11105_13_gram9_run0_eq

private def box11105_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram9_run0 0 0 6 10 (-103597281914366) false).map Grid.toRows)
private def box11105_13_gram9_left : Option (Grid 12) := box11105_13_gram9_leftRows.map Grid.ofRows
private theorem box11105_13_gram9_left_eq : splitChild? row11105Orientation.signs box11105_13_gram9_run0 0 0 6 10 (-103597281914366) false = box11105_13_gram9_left := by decide +kernel

private def box11105_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram9_run0 0 0 6 10 (-103597281914366) true).map Grid.toRows)
private def box11105_13_gram9_right : Option (Grid 12) := box11105_13_gram9_rightRows.map Grid.ofRows
private theorem box11105_13_gram9_right_eq : splitChild? row11105Orientation.signs box11105_13_gram9_run0 0 0 6 10 (-103597281914366) true = box11105_13_gram9_right := by decide +kernel

private def box11105_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram9_left.bind (run row11105Orientation.signs 29 0x9783874272612130321097ba93ba84a9b3a7b9a6a37642762176a9647254637272612130321076baa6b7427621766174725476ba74bab4a672a6))).map Grid.toRows)
private def box11105_13_gram10_run0 : Option (Grid 12) := box11105_13_gram10_run0Rows.map Grid.ofRows
private theorem box11105_13_gram10_run0_eq : (box11105_13_gram9_left.bind (run row11105Orientation.signs 29 0x9783874272612130321097ba93ba84a9b3a7b9a6a37642762176a9647254637272612130321076baa6b7427621766174725476ba74bab4a672a6)) = box11105_13_gram10_run0 := by decide +kernel

private theorem box11105_13_gram10_run : box11105_13_gram9_left.bind (run row11105Orientation.signs 29 0x9783874272612130321097ba93ba84a9b3a7b9a6a37642762176a9647254637272612130321076baa6b7427621766174725476ba74bab4a672a6) = box11105_13_gram10_run0 :=
  box11105_13_gram10_run0_eq

def box11105_13_gram10 : Tree 12 := .close 29 0x9783874272612130321097ba93ba84a9b3a7b9a6a37642762176a9647254637272612130321076baa6b7427621766174725476ba74bab4a672a6
private theorem box11105_13_gram10_checked : box11105_13_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram10_run (by decide +kernel)

private def box11105_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram9_right.bind (run row11105Orientation.signs 21 0x213032104276217672544276725442767254a04172a6427675a4725497ba76ba74bab4a672a6a176a964))).map Grid.toRows)
private def box11105_13_gram11_run0 : Option (Grid 12) := box11105_13_gram11_run0Rows.map Grid.ofRows
private theorem box11105_13_gram11_run0_eq : (box11105_13_gram9_right.bind (run row11105Orientation.signs 21 0x213032104276217672544276725442767254a04172a6427675a4725497ba76ba74bab4a672a6a176a964)) = box11105_13_gram11_run0 := by decide +kernel

private theorem box11105_13_gram11_run : box11105_13_gram9_right.bind (run row11105Orientation.signs 21 0x213032104276217672544276725442767254a04172a6427675a4725497ba76ba74bab4a672a6a176a964) = box11105_13_gram11_run0 :=
  box11105_13_gram11_run0_eq

private def box11105_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram11_run0 0 0 4 5 (63400763853654) false).map Grid.toRows)
private def box11105_13_gram11_left : Option (Grid 12) := box11105_13_gram11_leftRows.map Grid.ofRows
private theorem box11105_13_gram11_left_eq : splitChild? row11105Orientation.signs box11105_13_gram11_run0 0 0 4 5 (63400763853654) false = box11105_13_gram11_left := by decide +kernel

private def box11105_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram11_run0 0 0 4 5 (63400763853654) true).map Grid.toRows)
private def box11105_13_gram11_right : Option (Grid 12) := box11105_13_gram11_rightRows.map Grid.ofRows
private theorem box11105_13_gram11_right_eq : splitChild? row11105Orientation.signs box11105_13_gram11_run0 0 0 4 5 (63400763853654) true = box11105_13_gram11_right := by decide +kernel

private def box11105_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram11_left.bind (run row11105Orientation.signs 16 0x9783875393ba5398b3a793a2a37272612130321092a6217695a475a4a2547254))).map Grid.toRows)
private def box11105_13_gram12_run0 : Option (Grid 12) := box11105_13_gram12_run0Rows.map Grid.ofRows
private theorem box11105_13_gram12_run0_eq : (box11105_13_gram11_left.bind (run row11105Orientation.signs 16 0x9783875393ba5398b3a793a2a37272612130321092a6217695a475a4a2547254)) = box11105_13_gram12_run0 := by decide +kernel

private theorem box11105_13_gram12_run : box11105_13_gram11_left.bind (run row11105Orientation.signs 16 0x9783875393ba5398b3a793a2a37272612130321092a6217695a475a4a2547254) = box11105_13_gram12_run0 :=
  box11105_13_gram12_run0_eq

def box11105_13_gram12 : Tree 12 := .close 16 0x9783875393ba5398b3a793a2a37272612130321092a6217695a475a4a2547254
private theorem box11105_13_gram12_checked : box11105_13_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram12_run (by decide +kernel)

private def box11105_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram11_right.bind (run row11105Orientation.signs 32 0x74217230713021303210709880974276217687a56174a8939783907371638753704393a2a37263726172754253429042704270327261403143212130321063a992a672a6a376427621766394a25493a290a2a3726372437290525042a03243212130321042b6b2a692a672a6217695a4b254a254725443a221303210))).map Grid.toRows)
private def box11105_13_gram13_run0 : Option (Grid 12) := box11105_13_gram13_run0Rows.map Grid.ofRows
private theorem box11105_13_gram13_run0_eq : (box11105_13_gram11_right.bind (run row11105Orientation.signs 32 0x74217230713021303210709880974276217687a56174a8939783907371638753704393a2a37263726172754253429042704270327261403143212130321063a992a672a6a376427621766394a25493a290a2a3726372437290525042a03243212130321042b6b2a692a672a6217695a4b254a254725443a221303210)) = box11105_13_gram13_run0 := by decide +kernel

private def box11105_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram13_run0.bind (run row11105Orientation.signs 30 0x74217230713021303210709880974276217687a56174a8939783907371638753704393a2a37263726172754253429042704270327261403143212130))).map Grid.toRows)
private def box11105_13_gram13_run32 : Option (Grid 12) := box11105_13_gram13_run32Rows.map Grid.ofRows
private theorem box11105_13_gram13_run32_eq : (box11105_13_gram13_run0.bind (run row11105Orientation.signs 30 0x74217230713021303210709880974276217687a56174a8939783907371638753704393a2a37263726172754253429042704270327261403143212130)) = box11105_13_gram13_run32 := by decide +kernel

private theorem box11105_13_gram13_run : box11105_13_gram11_right.bind (run row11105Orientation.signs 62 0x74217230713021303210709880974276217687a56174a8939783907371638753704393a2a37263726172754253429042704270327261403143212130321063a992a672a6a376427621766394a25493a290a2a3726372437290525042a03243212130321042b6b2a692a672a6217695a4b254a254725443a221303210) = box11105_13_gram13_run32 :=
  run_from_eq row11105Orientation.signs 32 30 0x74217230713021303210709880974276217687a56174a8939783907371638753704393a2a37263726172754253429042704270327261403143212130321063a992a672a6a376427621766394a25493a290a2a3726372437290525042a03243212130321042b6b2a692a672a6217695a4b254a254725443a221303210 box11105_13_gram13_run0_eq (box11105_13_gram13_run32_eq)

def box11105_13_gram13 : Tree 12 := .close 62 0x74217230713021303210709880974276217687a56174a8939783907371638753704393a2a37263726172754253429042704270327261403143212130321063a992a672a6a376427621766394a25493a290a2a3726372437290525042a03243212130321042b6b2a692a672a6217695a4b254a254725443a221303210
private theorem box11105_13_gram13_checked : box11105_13_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram13_run (by decide +kernel)

def box11105_13_gram11 : Tree 12 := .split 21 0x213032104276217672544276725442767254a04172a6427675a4725497ba76ba74bab4a672a6a176a964 4 5 (63400763853654) box11105_13_gram12 box11105_13_gram13
private theorem box11105_13_gram11_checked : box11105_13_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram11_run box11105_13_gram11_left_eq box11105_13_gram11_right_eq box11105_13_gram12_checked box11105_13_gram13_checked

def box11105_13_gram9 : Tree 12 := .split 3 0x72a575a4a254 6 10 (-103597281914366) box11105_13_gram10 box11105_13_gram11
private theorem box11105_13_gram9_checked : box11105_13_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram9_run box11105_13_gram9_left_eq box11105_13_gram9_right_eq box11105_13_gram10_checked box11105_13_gram11_checked

def box11105_13_gram5 : Tree 12 := .split 2 0x72b676ba 4 5 (52828429949792) box11105_13_gram6 box11105_13_gram9
private theorem box11105_13_gram5_checked : box11105_13_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_13_gram5_run box11105_13_gram5_left_eq box11105_13_gram5_right_eq box11105_13_gram6_checked box11105_13_gram9_checked

private def box11105_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram4_right.bind (run row11105Orientation.signs 8 0x76ba74ba72b6b4a6a674b25474bab4a6))).map Grid.toRows)
private def box11105_13_gram14_run0 : Option (Grid 12) := box11105_13_gram14_run0Rows.map Grid.ofRows
private theorem box11105_13_gram14_run0_eq : (box11105_13_gram4_right.bind (run row11105Orientation.signs 8 0x76ba74ba72b6b4a6a674b25474bab4a6)) = box11105_13_gram14_run0 := by decide +kernel

private theorem box11105_13_gram14_run : box11105_13_gram4_right.bind (run row11105Orientation.signs 8 0x76ba74ba72b6b4a6a674b25474bab4a6) = box11105_13_gram14_run0 :=
  box11105_13_gram14_run0_eq

private def box11105_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram14_run0 0 0 4 5 (52828429949792) false).map Grid.toRows)
private def box11105_13_gram14_left : Option (Grid 12) := box11105_13_gram14_leftRows.map Grid.ofRows
private theorem box11105_13_gram14_left_eq : splitChild? row11105Orientation.signs box11105_13_gram14_run0 0 0 4 5 (52828429949792) false = box11105_13_gram14_left := by decide +kernel

private def box11105_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram14_run0 0 0 4 5 (52828429949792) true).map Grid.toRows)
private def box11105_13_gram14_right : Option (Grid 12) := box11105_13_gram14_rightRows.map Grid.ofRows
private theorem box11105_13_gram14_right_eq : splitChild? row11105Orientation.signs box11105_13_gram14_run0 0 0 4 5 (52828429949792) true = box11105_13_gram14_right := by decide +kernel

private def box11105_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram14_left.bind (run row11105Orientation.signs 16 0x21303210427621767254213032104276217672542130321042762176725475a4))).map Grid.toRows)
private def box11105_13_gram15_run0 : Option (Grid 12) := box11105_13_gram15_run0Rows.map Grid.ofRows
private theorem box11105_13_gram15_run0_eq : (box11105_13_gram14_left.bind (run row11105Orientation.signs 16 0x21303210427621767254213032104276217672542130321042762176725475a4)) = box11105_13_gram15_run0 := by decide +kernel

private theorem box11105_13_gram15_run : box11105_13_gram14_left.bind (run row11105Orientation.signs 16 0x21303210427621767254213032104276217672542130321042762176725475a4) = box11105_13_gram15_run0 :=
  box11105_13_gram15_run0_eq

private def box11105_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram15_run0 0 0 6 10 (-74963291332414) false).map Grid.toRows)
private def box11105_13_gram15_left : Option (Grid 12) := box11105_13_gram15_leftRows.map Grid.ofRows
private theorem box11105_13_gram15_left_eq : splitChild? row11105Orientation.signs box11105_13_gram15_run0 0 0 6 10 (-74963291332414) false = box11105_13_gram15_left := by decide +kernel

private def box11105_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram15_run0 0 0 6 10 (-74963291332414) true).map Grid.toRows)
private def box11105_13_gram15_right : Option (Grid 12) := box11105_13_gram15_rightRows.map Grid.ofRows
private theorem box11105_13_gram15_right_eq : splitChild? row11105Orientation.signs box11105_13_gram15_run0 0 0 6 10 (-74963291332414) true = box11105_13_gram15_right := by decide +kernel

private def box11105_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram15_left.bind (run row11105Orientation.signs 16 0x9783875393ba5398b3a793a6a3766372726121303210217697ba76ba95a4a964))).map Grid.toRows)
private def box11105_13_gram16_run0 : Option (Grid 12) := box11105_13_gram16_run0Rows.map Grid.ofRows
private theorem box11105_13_gram16_run0_eq : (box11105_13_gram15_left.bind (run row11105Orientation.signs 16 0x9783875393ba5398b3a793a6a3766372726121303210217697ba76ba95a4a964)) = box11105_13_gram16_run0 := by decide +kernel

private theorem box11105_13_gram16_run : box11105_13_gram15_left.bind (run row11105Orientation.signs 16 0x9783875393ba5398b3a793a6a3766372726121303210217697ba76ba95a4a964) = box11105_13_gram16_run0 :=
  box11105_13_gram16_run0_eq

def box11105_13_gram16 : Tree 12 := .close 16 0x9783875393ba5398b3a793a6a3766372726121303210217697ba76ba95a4a964
private theorem box11105_13_gram16_checked : box11105_13_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram16_run (by decide +kernel)

private def box11105_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram15_right.bind (run row11105Orientation.signs 27 0x5432432121303210539893a6a3764276217695a4a6747254637272612130321095ba74baa9b6b9a6b4a64276217676a4725421303210))).map Grid.toRows)
private def box11105_13_gram17_run0 : Option (Grid 12) := box11105_13_gram17_run0Rows.map Grid.ofRows
private theorem box11105_13_gram17_run0_eq : (box11105_13_gram15_right.bind (run row11105Orientation.signs 27 0x5432432121303210539893a6a3764276217695a4a6747254637272612130321095ba74baa9b6b9a6b4a64276217676a4725421303210)) = box11105_13_gram17_run0 := by decide +kernel

private theorem box11105_13_gram17_run : box11105_13_gram15_right.bind (run row11105Orientation.signs 27 0x5432432121303210539893a6a3764276217695a4a6747254637272612130321095ba74baa9b6b9a6b4a64276217676a4725421303210) = box11105_13_gram17_run0 :=
  box11105_13_gram17_run0_eq

def box11105_13_gram17 : Tree 12 := .close 27 0x5432432121303210539893a6a3764276217695a4a6747254637272612130321095ba74baa9b6b9a6b4a64276217676a4725421303210
private theorem box11105_13_gram17_checked : box11105_13_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram17_run (by decide +kernel)

def box11105_13_gram15 : Tree 12 := .split 16 0x21303210427621767254213032104276217672542130321042762176725475a4 6 10 (-74963291332414) box11105_13_gram16 box11105_13_gram17
private theorem box11105_13_gram15_checked : box11105_13_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11105_13_gram15_run box11105_13_gram15_left_eq box11105_13_gram15_right_eq box11105_13_gram16_checked box11105_13_gram17_checked

private def box11105_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram14_right.bind (run row11105Orientation.signs 3 0x725475a4a254))).map Grid.toRows)
private def box11105_13_gram18_run0 : Option (Grid 12) := box11105_13_gram18_run0Rows.map Grid.ofRows
private theorem box11105_13_gram18_run0_eq : (box11105_13_gram14_right.bind (run row11105Orientation.signs 3 0x725475a4a254)) = box11105_13_gram18_run0 := by decide +kernel

private theorem box11105_13_gram18_run : box11105_13_gram14_right.bind (run row11105Orientation.signs 3 0x725475a4a254) = box11105_13_gram18_run0 :=
  box11105_13_gram18_run0_eq

private def box11105_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram18_run0 0 0 6 10 (-74963291332414) false).map Grid.toRows)
private def box11105_13_gram18_left : Option (Grid 12) := box11105_13_gram18_leftRows.map Grid.ofRows
private theorem box11105_13_gram18_left_eq : splitChild? row11105Orientation.signs box11105_13_gram18_run0 0 0 6 10 (-74963291332414) false = box11105_13_gram18_left := by decide +kernel

private def box11105_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram18_run0 0 0 6 10 (-74963291332414) true).map Grid.toRows)
private def box11105_13_gram18_right : Option (Grid 12) := box11105_13_gram18_rightRows.map Grid.ofRows
private theorem box11105_13_gram18_right_eq : splitChild? row11105Orientation.signs box11105_13_gram18_run0 0 0 6 10 (-74963291332414) true = box11105_13_gram18_right := by decide +kernel

private def box11105_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram18_left.bind (run row11105Orientation.signs 26 0x97838753754272612130321093ba5398b3a74276a372937272612130321092a621762130321097a672a6217697ba76ba95a4a964))).map Grid.toRows)
private def box11105_13_gram19_run0 : Option (Grid 12) := box11105_13_gram19_run0Rows.map Grid.ofRows
private theorem box11105_13_gram19_run0_eq : (box11105_13_gram18_left.bind (run row11105Orientation.signs 26 0x97838753754272612130321093ba5398b3a74276a372937272612130321092a621762130321097a672a6217697ba76ba95a4a964)) = box11105_13_gram19_run0 := by decide +kernel

private theorem box11105_13_gram19_run : box11105_13_gram18_left.bind (run row11105Orientation.signs 26 0x97838753754272612130321093ba5398b3a74276a372937272612130321092a621762130321097a672a6217697ba76ba95a4a964) = box11105_13_gram19_run0 :=
  box11105_13_gram19_run0_eq

def box11105_13_gram19 : Tree 12 := .close 26 0x97838753754272612130321093ba5398b3a74276a372937272612130321092a621762130321097a672a6217697ba76ba95a4a964
private theorem box11105_13_gram19_checked : box11105_13_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram19_run (by decide +kernel)

private def box11105_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram18_right.bind (run row11105Orientation.signs 17 0x973272612130321093bab3a721769764a3212130321092a672a6217676a4a964a164))).map Grid.toRows)
private def box11105_13_gram20_run0 : Option (Grid 12) := box11105_13_gram20_run0Rows.map Grid.ofRows
private theorem box11105_13_gram20_run0_eq : (box11105_13_gram18_right.bind (run row11105Orientation.signs 17 0x973272612130321093bab3a721769764a3212130321092a672a6217676a4a964a164)) = box11105_13_gram20_run0 := by decide +kernel

private theorem box11105_13_gram20_run : box11105_13_gram18_right.bind (run row11105Orientation.signs 17 0x973272612130321093bab3a721769764a3212130321092a672a6217676a4a964a164) = box11105_13_gram20_run0 :=
  box11105_13_gram20_run0_eq

def box11105_13_gram20 : Tree 12 := .close 17 0x973272612130321093bab3a721769764a3212130321092a672a6217676a4a964a164
private theorem box11105_13_gram20_checked : box11105_13_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram20_run (by decide +kernel)

def box11105_13_gram18 : Tree 12 := .split 3 0x725475a4a254 6 10 (-74963291332414) box11105_13_gram19 box11105_13_gram20
private theorem box11105_13_gram18_checked : box11105_13_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram18_run box11105_13_gram18_left_eq box11105_13_gram18_right_eq box11105_13_gram19_checked box11105_13_gram20_checked

def box11105_13_gram14 : Tree 12 := .split 8 0x76ba74ba72b6b4a6a674b25474bab4a6 4 5 (52828429949792) box11105_13_gram15 box11105_13_gram18
private theorem box11105_13_gram14_checked : box11105_13_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram14_run box11105_13_gram14_left_eq box11105_13_gram14_right_eq box11105_13_gram15_checked box11105_13_gram18_checked

def box11105_13_gram4 : Tree 12 := .split 0 0x0 6 10 (-87837834180093) box11105_13_gram5 box11105_13_gram14
private theorem box11105_13_gram4_checked : box11105_13_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_13_gram4_run box11105_13_gram4_left_eq box11105_13_gram4_right_eq box11105_13_gram5_checked box11105_13_gram14_checked

private def box11105_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram3_right.bind (run row11105Orientation.signs 1 0x8254))).map Grid.toRows)
private def box11105_13_gram21_run0 : Option (Grid 12) := box11105_13_gram21_run0Rows.map Grid.ofRows
private theorem box11105_13_gram21_run0_eq : (box11105_13_gram3_right.bind (run row11105Orientation.signs 1 0x8254)) = box11105_13_gram21_run0 := by decide +kernel

private theorem box11105_13_gram21_run : box11105_13_gram3_right.bind (run row11105Orientation.signs 1 0x8254) = box11105_13_gram21_run0 :=
  box11105_13_gram21_run0_eq

private def box11105_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram21_run0 0 0 6 10 (-87837834180093) false).map Grid.toRows)
private def box11105_13_gram21_left : Option (Grid 12) := box11105_13_gram21_leftRows.map Grid.ofRows
private theorem box11105_13_gram21_left_eq : splitChild? row11105Orientation.signs box11105_13_gram21_run0 0 0 6 10 (-87837834180093) false = box11105_13_gram21_left := by decide +kernel

private def box11105_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram21_run0 0 0 6 10 (-87837834180093) true).map Grid.toRows)
private def box11105_13_gram21_right : Option (Grid 12) := box11105_13_gram21_rightRows.map Grid.ofRows
private theorem box11105_13_gram21_right_eq : splitChild? row11105Orientation.signs box11105_13_gram21_run0 0 0 6 10 (-87837834180093) true = box11105_13_gram21_right := by decide +kernel

private def box11105_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram21_left.bind (run row11105Orientation.signs 1 0xa964))).map Grid.toRows)
private def box11105_13_gram22_run0 : Option (Grid 12) := box11105_13_gram22_run0Rows.map Grid.ofRows
private theorem box11105_13_gram22_run0_eq : (box11105_13_gram21_left.bind (run row11105Orientation.signs 1 0xa964)) = box11105_13_gram22_run0 := by decide +kernel

private theorem box11105_13_gram22_run : box11105_13_gram21_left.bind (run row11105Orientation.signs 1 0xa964) = box11105_13_gram22_run0 :=
  box11105_13_gram22_run0_eq

private def box11105_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram22_run0 0 0 4 5 (95117765565240) false).map Grid.toRows)
private def box11105_13_gram22_left : Option (Grid 12) := box11105_13_gram22_leftRows.map Grid.ofRows
private theorem box11105_13_gram22_left_eq : splitChild? row11105Orientation.signs box11105_13_gram22_run0 0 0 4 5 (95117765565240) false = box11105_13_gram22_left := by decide +kernel

private def box11105_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram22_run0 0 0 4 5 (95117765565240) true).map Grid.toRows)
private def box11105_13_gram22_right : Option (Grid 12) := box11105_13_gram22_rightRows.map Grid.ofRows
private theorem box11105_13_gram22_right_eq : splitChild? row11105Orientation.signs box11105_13_gram22_run0 0 0 4 5 (95117765565240) true = box11105_13_gram22_right := by decide +kernel

private def box11105_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram22_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_13_gram23_run0 : Option (Grid 12) := box11105_13_gram23_run0Rows.map Grid.ofRows
private theorem box11105_13_gram23_run0_eq : (box11105_13_gram22_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_13_gram23_run0 := by decide +kernel

private theorem box11105_13_gram23_run : box11105_13_gram22_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_13_gram23_run0 :=
  box11105_13_gram23_run0_eq

private def box11105_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram23_run0 0 0 6 10 (-103597281914366) false).map Grid.toRows)
private def box11105_13_gram23_left : Option (Grid 12) := box11105_13_gram23_leftRows.map Grid.ofRows
private theorem box11105_13_gram23_left_eq : splitChild? row11105Orientation.signs box11105_13_gram23_run0 0 0 6 10 (-103597281914366) false = box11105_13_gram23_left := by decide +kernel

private def box11105_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram23_run0 0 0 6 10 (-103597281914366) true).map Grid.toRows)
private def box11105_13_gram23_right : Option (Grid 12) := box11105_13_gram23_rightRows.map Grid.ofRows
private theorem box11105_13_gram23_right_eq : splitChild? row11105Orientation.signs box11105_13_gram23_run0 0 0 6 10 (-103597281914366) true = box11105_13_gram23_right := by decide +kernel

private def box11105_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram23_left.bind (run row11105Orientation.signs 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2))).map Grid.toRows)
private def box11105_13_gram24_run0 : Option (Grid 12) := box11105_13_gram24_run0Rows.map Grid.ofRows
private theorem box11105_13_gram24_run0_eq : (box11105_13_gram23_left.bind (run row11105Orientation.signs 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2)) = box11105_13_gram24_run0 := by decide +kernel

private theorem box11105_13_gram24_run : box11105_13_gram23_left.bind (run row11105Orientation.signs 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2) = box11105_13_gram24_run0 :=
  box11105_13_gram24_run0_eq

def box11105_13_gram24 : Tree 12 := .close 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2
private theorem box11105_13_gram24_checked : box11105_13_gram24.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram24_run (by decide +kernel)

private def box11105_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram23_right.bind (run row11105Orientation.signs 32 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a2542130321072a642762176a254725442767254213032104276217672542130321042762176725442767254a04172a6a17672a575a4907497ba76ba74ba84a9b9a6b4a6a964))).map Grid.toRows)
private def box11105_13_gram25_run0 : Option (Grid 12) := box11105_13_gram25_run0Rows.map Grid.ofRows
private theorem box11105_13_gram25_run0_eq : (box11105_13_gram23_right.bind (run row11105Orientation.signs 32 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a2542130321072a642762176a254725442767254213032104276217672542130321042762176725442767254a04172a6a17672a575a4907497ba76ba74ba84a9b9a6b4a6a964)) = box11105_13_gram25_run0 := by decide +kernel

private def box11105_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram25_run0.bind (run row11105Orientation.signs 32 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a25421303210))).map Grid.toRows)
private def box11105_13_gram25_run32 : Option (Grid 12) := box11105_13_gram25_run32Rows.map Grid.ofRows
private theorem box11105_13_gram25_run32_eq : (box11105_13_gram25_run0.bind (run row11105Orientation.signs 32 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a25421303210)) = box11105_13_gram25_run32 := by decide +kernel

private def box11105_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram25_run32.bind (run row11105Orientation.signs 11 0x97838742726184902130321093baa3b7b3a772a64276))).map Grid.toRows)
private def box11105_13_gram25_run64 : Option (Grid 12) := box11105_13_gram25_run64Rows.map Grid.ofRows
private theorem box11105_13_gram25_run64_eq : (box11105_13_gram25_run32.bind (run row11105Orientation.signs 11 0x97838742726184902130321093baa3b7b3a772a64276)) = box11105_13_gram25_run64 := by decide +kernel

private theorem box11105_13_gram25_run : box11105_13_gram23_right.bind (run row11105Orientation.signs 75 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a2542130321072a642762176a254725442767254213032104276217672542130321042762176725442767254a04172a6a17672a575a4907497ba76ba74ba84a9b9a6b4a6a964) = box11105_13_gram25_run64 :=
  run_from_eq row11105Orientation.signs 32 43 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a2542130321072a642762176a254725442767254213032104276217672542130321042762176725442767254a04172a6a17672a575a4907497ba76ba74ba84a9b9a6b4a6a964 box11105_13_gram25_run0_eq (run_from_eq row11105Orientation.signs 32 11 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a25421303210 box11105_13_gram25_run32_eq (box11105_13_gram25_run64_eq))

def box11105_13_gram25 : Tree 12 := .close 75 0x97838742726184902130321093baa3b7b3a772a642762176a254907390a2a3727042a03272619041403143212130321093bab3a9b3a792a672a642762176a254a372437272612130321072a642762176a2542130321072a642762176a254725442767254213032104276217672542130321042762176725442767254a04172a6a17672a575a4907497ba76ba74ba84a9b9a6b4a6a964
private theorem box11105_13_gram25_checked : box11105_13_gram25.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram25_run (by decide +kernel)

def box11105_13_gram23 : Tree 12 := .split 1 0xa254 6 10 (-103597281914366) box11105_13_gram24 box11105_13_gram25
private theorem box11105_13_gram23_checked : box11105_13_gram23.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box11105_13_gram23_run box11105_13_gram23_left_eq box11105_13_gram23_right_eq box11105_13_gram24_checked box11105_13_gram25_checked

private def box11105_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram22_right.bind (run row11105Orientation.signs 6 0x93b586948452534242a595a4))).map Grid.toRows)
private def box11105_13_gram26_run0 : Option (Grid 12) := box11105_13_gram26_run0Rows.map Grid.ofRows
private theorem box11105_13_gram26_run0_eq : (box11105_13_gram22_right.bind (run row11105Orientation.signs 6 0x93b586948452534242a595a4)) = box11105_13_gram26_run0 := by decide +kernel

private theorem box11105_13_gram26_run : box11105_13_gram22_right.bind (run row11105Orientation.signs 6 0x93b586948452534242a595a4) = box11105_13_gram26_run0 :=
  box11105_13_gram26_run0_eq

private def box11105_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram26_run0 0 0 6 10 (-103597281914366) false).map Grid.toRows)
private def box11105_13_gram26_left : Option (Grid 12) := box11105_13_gram26_leftRows.map Grid.ofRows
private theorem box11105_13_gram26_left_eq : splitChild? row11105Orientation.signs box11105_13_gram26_run0 0 0 6 10 (-103597281914366) false = box11105_13_gram26_left := by decide +kernel

private def box11105_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram26_run0 0 0 6 10 (-103597281914366) true).map Grid.toRows)
private def box11105_13_gram26_right : Option (Grid 12) := box11105_13_gram26_rightRows.map Grid.ofRows
private theorem box11105_13_gram26_right_eq : splitChild? row11105Orientation.signs box11105_13_gram26_run0 0 0 6 10 (-103597281914366) true = box11105_13_gram26_right := by decide +kernel

private def box11105_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram26_left.bind (run row11105Orientation.signs 29 0xa67376ba63ba63a9a6b7a3b7b3a7a3979764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964))).map Grid.toRows)
private def box11105_13_gram27_run0 : Option (Grid 12) := box11105_13_gram27_run0Rows.map Grid.ofRows
private theorem box11105_13_gram27_run0_eq : (box11105_13_gram26_left.bind (run row11105Orientation.signs 29 0xa67376ba63ba63a9a6b7a3b7b3a7a3979764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964)) = box11105_13_gram27_run0 := by decide +kernel

private theorem box11105_13_gram27_run : box11105_13_gram26_left.bind (run row11105Orientation.signs 29 0xa67376ba63ba63a9a6b7a3b7b3a7a3979764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964) = box11105_13_gram27_run0 :=
  box11105_13_gram27_run0_eq

def box11105_13_gram27 : Tree 12 := .close 29 0xa67376ba63ba63a9a6b7a3b7b3a7a3979764978376ba93bab3a9a6b7a3b763b7b3a7b3958764865476ba74baa3b7b9a6b4a6b39595a465a4a964
private theorem box11105_13_gram27_checked : box11105_13_gram27.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram27_run (by decide +kernel)

private def box11105_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram26_right.bind (run row11105Orientation.signs 32 0x947676949783876181b59375b1a451a48694b8549783876175a984a9a896a17693b581b5b5a475a4b1a4b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164))).map Grid.toRows)
private def box11105_13_gram28_run0 : Option (Grid 12) := box11105_13_gram28_run0Rows.map Grid.ofRows
private theorem box11105_13_gram28_run0_eq : (box11105_13_gram26_right.bind (run row11105Orientation.signs 32 0x947676949783876181b59375b1a451a48694b8549783876175a984a9a896a17693b581b5b5a475a4b1a4b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164)) = box11105_13_gram28_run0 := by decide +kernel

private def box11105_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram28_run0.bind (run row11105Orientation.signs 2 0x94767694))).map Grid.toRows)
private def box11105_13_gram28_run32 : Option (Grid 12) := box11105_13_gram28_run32Rows.map Grid.ofRows
private theorem box11105_13_gram28_run32_eq : (box11105_13_gram28_run0.bind (run row11105Orientation.signs 2 0x94767694)) = box11105_13_gram28_run32 := by decide +kernel

private theorem box11105_13_gram28_run : box11105_13_gram26_right.bind (run row11105Orientation.signs 34 0x947676949783876181b59375b1a451a48694b8549783876175a984a9a896a17693b581b5b5a475a4b1a4b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164) = box11105_13_gram28_run32 :=
  run_from_eq row11105Orientation.signs 32 2 0x947676949783876181b59375b1a451a48694b8549783876175a984a9a896a17693b581b5b5a475a4b1a4b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164 box11105_13_gram28_run0_eq (box11105_13_gram28_run32_eq)

def box11105_13_gram28 : Tree 12 := .close 34 0x947676949783876181b59375b1a451a48694b8549783876175a984a9a896a17693b581b5b5a475a4b1a4b854865497ba76ba74bab8a9b9a6b4a695a465a451a4a964a164
private theorem box11105_13_gram28_checked : box11105_13_gram28.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram28_run (by decide +kernel)

def box11105_13_gram26 : Tree 12 := .split 6 0x93b586948452534242a595a4 6 10 (-103597281914366) box11105_13_gram27 box11105_13_gram28
private theorem box11105_13_gram26_checked : box11105_13_gram26.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram26_run box11105_13_gram26_left_eq box11105_13_gram26_right_eq box11105_13_gram27_checked box11105_13_gram28_checked

def box11105_13_gram22 : Tree 12 := .split 1 0xa964 4 5 (95117765565240) box11105_13_gram23 box11105_13_gram26
private theorem box11105_13_gram22_checked : box11105_13_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box11105_13_gram22_run box11105_13_gram22_left_eq box11105_13_gram22_right_eq box11105_13_gram23_checked box11105_13_gram26_checked

private def box11105_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram21_right.bind (run row11105Orientation.signs 18 0x75a997baa964976476ba74bab4a691a665a4b1a4a674a174a04174bab8a9b4a6a964a164))).map Grid.toRows)
private def box11105_13_gram29_run0 : Option (Grid 12) := box11105_13_gram29_run0Rows.map Grid.ofRows
private theorem box11105_13_gram29_run0_eq : (box11105_13_gram21_right.bind (run row11105Orientation.signs 18 0x75a997baa964976476ba74bab4a691a665a4b1a4a674a174a04174bab8a9b4a6a964a164)) = box11105_13_gram29_run0 := by decide +kernel

private theorem box11105_13_gram29_run : box11105_13_gram21_right.bind (run row11105Orientation.signs 18 0x75a997baa964976476ba74bab4a691a665a4b1a4a674a174a04174bab8a9b4a6a964a164) = box11105_13_gram29_run0 :=
  box11105_13_gram29_run0_eq

private def box11105_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram29_run0 0 0 4 5 (95117765565240) false).map Grid.toRows)
private def box11105_13_gram29_left : Option (Grid 12) := box11105_13_gram29_leftRows.map Grid.ofRows
private theorem box11105_13_gram29_left_eq : splitChild? row11105Orientation.signs box11105_13_gram29_run0 0 0 4 5 (95117765565240) false = box11105_13_gram29_left := by decide +kernel

private def box11105_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_13_gram29_run0 0 0 4 5 (95117765565240) true).map Grid.toRows)
private def box11105_13_gram29_right : Option (Grid 12) := box11105_13_gram29_rightRows.map Grid.ofRows
private theorem box11105_13_gram29_right_eq : splitChild? row11105Orientation.signs box11105_13_gram29_run0 0 0 4 5 (95117765565240) true = box11105_13_gram29_right := by decide +kernel

private def box11105_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram29_left.bind (run row11105Orientation.signs 32 0x98739372874297327261724184902130321092a672a62176a25490429041403143212130321072a992a672a64296a254927390a2437284529052954293425042a032432121303210427621762130321072a62194725443a22130321092a621a672a575a4a254))).map Grid.toRows)
private def box11105_13_gram30_run0 : Option (Grid 12) := box11105_13_gram30_run0Rows.map Grid.ofRows
private theorem box11105_13_gram30_run0_eq : (box11105_13_gram29_left.bind (run row11105Orientation.signs 32 0x98739372874297327261724184902130321092a672a62176a25490429041403143212130321072a992a672a64296a254927390a2437284529052954293425042a032432121303210427621762130321072a62194725443a22130321092a621a672a575a4a254)) = box11105_13_gram30_run0 := by decide +kernel

private def box11105_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram30_run0.bind (run row11105Orientation.signs 19 0x98739372874297327261724184902130321092a672a62176a254904290414031432121303210))).map Grid.toRows)
private def box11105_13_gram30_run32 : Option (Grid 12) := box11105_13_gram30_run32Rows.map Grid.ofRows
private theorem box11105_13_gram30_run32_eq : (box11105_13_gram30_run0.bind (run row11105Orientation.signs 19 0x98739372874297327261724184902130321092a672a62176a254904290414031432121303210)) = box11105_13_gram30_run32 := by decide +kernel

private theorem box11105_13_gram30_run : box11105_13_gram29_left.bind (run row11105Orientation.signs 51 0x98739372874297327261724184902130321092a672a62176a25490429041403143212130321072a992a672a64296a254927390a2437284529052954293425042a032432121303210427621762130321072a62194725443a22130321092a621a672a575a4a254) = box11105_13_gram30_run32 :=
  run_from_eq row11105Orientation.signs 32 19 0x98739372874297327261724184902130321092a672a62176a25490429041403143212130321072a992a672a64296a254927390a2437284529052954293425042a032432121303210427621762130321072a62194725443a22130321092a621a672a575a4a254 box11105_13_gram30_run0_eq (box11105_13_gram30_run32_eq)

def box11105_13_gram30 : Tree 12 := .close 51 0x98739372874297327261724184902130321092a672a62176a25490429041403143212130321072a992a672a64296a254927390a2437284529052954293425042a032432121303210427621762130321072a62194725443a22130321092a621a672a575a4a254
private theorem box11105_13_gram30_checked : box11105_13_gram30.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11105_13_gram30_run (by decide +kernel)

private def box11105_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram29_right.bind (run row11105Orientation.signs 32 0x9783876193bab3a9a3b7b9a781b5b395b3758694957497839573b853845286718761534193b581b542a5b375b5a495a475a451a48694b8548654845243525342))).map Grid.toRows)
private def box11105_13_gram31_run0 : Option (Grid 12) := box11105_13_gram31_run0Rows.map Grid.ofRows
private theorem box11105_13_gram31_run0_eq : (box11105_13_gram29_right.bind (run row11105Orientation.signs 32 0x9783876193bab3a9a3b7b9a781b5b395b3758694957497839573b853845286718761534193b581b542a5b375b5a495a475a451a48694b8548654845243525342)) = box11105_13_gram31_run0 := by decide +kernel

private theorem box11105_13_gram31_run : box11105_13_gram29_right.bind (run row11105Orientation.signs 32 0x9783876193bab3a9a3b7b9a781b5b395b3758694957497839573b853845286718761534193b581b542a5b375b5a495a475a451a48694b8548654845243525342) = box11105_13_gram31_run0 :=
  box11105_13_gram31_run0_eq

def box11105_13_gram31 : Tree 12 := .close 32 0x9783876193bab3a9a3b7b9a781b5b395b3758694957497839573b853845286718761534193b581b542a5b375b5a495a475a451a48694b8548654845243525342
private theorem box11105_13_gram31_checked : box11105_13_gram31.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram31_run (by decide +kernel)

def box11105_13_gram29 : Tree 12 := .split 18 0x75a997baa964976476ba74bab4a691a665a4b1a4a674a174a04174bab8a9b4a6a964a164 4 5 (95117765565240) box11105_13_gram30 box11105_13_gram31
private theorem box11105_13_gram29_checked : box11105_13_gram29.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram29_run box11105_13_gram29_left_eq box11105_13_gram29_right_eq box11105_13_gram30_checked box11105_13_gram31_checked

def box11105_13_gram21 : Tree 12 := .split 1 0x8254 6 10 (-87837834180093) box11105_13_gram22 box11105_13_gram29
private theorem box11105_13_gram21_checked : box11105_13_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram21_run box11105_13_gram21_left_eq box11105_13_gram21_right_eq box11105_13_gram22_checked box11105_13_gram29_checked

def box11105_13_gram3 : Tree 12 := .split 0 0x0 4 5 (73973097757516) box11105_13_gram4 box11105_13_gram21
private theorem box11105_13_gram3_checked : box11105_13_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_13_gram3_run box11105_13_gram3_left_eq box11105_13_gram3_right_eq box11105_13_gram4_checked box11105_13_gram21_checked

def box11105_13_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-119356729648638) box11105_13_gram2 box11105_13_gram3
private theorem box11105_13_gram1_checked : box11105_13_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_13_gram1_run box11105_13_gram1_left_eq box11105_13_gram1_right_eq box11105_13_gram2_checked box11105_13_gram3_checked

private def box11105_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram0_right.bind (run row11105Orientation.signs 32 0xba9797838753534293ba75a9a3b7b3a743a5534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7549693b5b39595649264216465425342549642a565749254))).map Grid.toRows)
private def box11105_13_gram32_run0 : Option (Grid 12) := box11105_13_gram32_run0Rows.map Grid.ofRows
private theorem box11105_13_gram32_run0_eq : (box11105_13_gram0_right.bind (run row11105Orientation.signs 32 0xba9797838753534293ba75a9a3b7b3a743a5534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7549693b5b39595649264216465425342549642a565749254)) = box11105_13_gram32_run0 := by decide +kernel

private def box11105_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_13_gram32_run0.bind (run row11105Orientation.signs 10 0xba9797838753534293ba75a9a3b7b3a743a55342))).map Grid.toRows)
private def box11105_13_gram32_run32 : Option (Grid 12) := box11105_13_gram32_run32Rows.map Grid.ofRows
private theorem box11105_13_gram32_run32_eq : (box11105_13_gram32_run0.bind (run row11105Orientation.signs 10 0xba9797838753534293ba75a9a3b7b3a743a55342)) = box11105_13_gram32_run32 := by decide +kernel

private theorem box11105_13_gram32_run : box11105_13_gram0_right.bind (run row11105Orientation.signs 42 0xba9797838753534293ba75a9a3b7b3a743a5534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7549693b5b39595649264216465425342549642a565749254) = box11105_13_gram32_run32 :=
  run_from_eq row11105Orientation.signs 32 10 0xba9797838753534293ba75a9a3b7b3a743a5534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7549693b5b39595649264216465425342549642a565749254 box11105_13_gram32_run0_eq (box11105_13_gram32_run32_eq)

def box11105_13_gram32 : Tree 12 := .close 42 0xba9797838753534293ba75a9a3b7b3a743a5534254323210a3b7b3a743a5b39553422130321093baa3b7b3a743a5b395a3b7b3a793b5b3959542a3b7549693b5b39595649264216465425342549642a565749254
private theorem box11105_13_gram32_checked : box11105_13_gram32.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_13_gram32_run (by decide +kernel)

def box11105_13_gram0 : Tree 12 := .split 8 0xa3b7b3a7214097baa3b797a472a4a674 4 5 (116262433372965) box11105_13_gram1 box11105_13_gram32
private theorem box11105_13_gram0_checked : box11105_13_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_13_start = true :=
  Tree.checkToFrom_split_eq box11105_13_gram0_run box11105_13_gram0_left_eq box11105_13_gram0_right_eq box11105_13_gram1_checked box11105_13_gram32_checked

def box11105_13 : CoherenceTree 12 := .box box11105_13_gram0

theorem box11105_13_checked : box11105_13.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11105_13_gram0)
    box11105_13_start_eq box11105_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
