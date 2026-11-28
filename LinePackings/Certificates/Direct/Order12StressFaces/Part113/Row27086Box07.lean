module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27086_7_start : Option (Grid 12) := box27086_7_startRows.map Grid.ofRows
private theorem box27086_7_start_eq : (some (angleStart row27086Pattern row27086Cuts (206373934487043, 206743370393976))) = box27086_7_start := by decide +kernel

private def box27086_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_start.bind (run row27086Orientation.signs 11 0xa2533210215064baa0b4a043b0526052809190415021))).map Grid.toRows)
private def box27086_7_gram0_run0 : Option (Grid 12) := box27086_7_gram0_run0Rows.map Grid.ofRows
private theorem box27086_7_gram0_run0_eq : (box27086_7_start.bind (run row27086Orientation.signs 11 0xa2533210215064baa0b4a043b0526052809190415021)) = box27086_7_gram0_run0 := by decide +kernel

private theorem box27086_7_gram0_run : box27086_7_start.bind (run row27086Orientation.signs 11 0xa2533210215064baa0b4a043b0526052809190415021) = box27086_7_gram0_run0 :=
  box27086_7_gram0_run0_eq

private def box27086_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram0_run0 0 0 0 6 (115912176321894) false).map Grid.toRows)
private def box27086_7_gram0_left : Option (Grid 12) := box27086_7_gram0_leftRows.map Grid.ofRows
private theorem box27086_7_gram0_left_eq : splitChild? row27086Orientation.signs box27086_7_gram0_run0 0 0 0 6 (115912176321894) false = box27086_7_gram0_left := by decide +kernel

private def box27086_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram0_run0 0 0 0 6 (115912176321894) true).map Grid.toRows)
private def box27086_7_gram0_right : Option (Grid 12) := box27086_7_gram0_rightRows.map Grid.ofRows
private theorem box27086_7_gram0_right_eq : splitChild? row27086Orientation.signs box27086_7_gram0_run0 0 0 0 6 (115912176321894) true = box27086_7_gram0_right := by decide +kernel

private def box27086_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram0_left.bind (run row27086Orientation.signs 18 0x60a4a064a06264a06480843060a880a6a08680a3a06260a880a3a06260a880a680a3a062))).map Grid.toRows)
private def box27086_7_gram1_run0 : Option (Grid 12) := box27086_7_gram1_run0Rows.map Grid.ofRows
private theorem box27086_7_gram1_run0_eq : (box27086_7_gram0_left.bind (run row27086Orientation.signs 18 0x60a4a064a06264a06480843060a880a6a08680a3a06260a880a3a06260a880a680a3a062)) = box27086_7_gram1_run0 := by decide +kernel

private theorem box27086_7_gram1_run : box27086_7_gram0_left.bind (run row27086Orientation.signs 18 0x60a4a064a06264a06480843060a880a6a08680a3a06260a880a3a06260a880a680a3a062) = box27086_7_gram1_run0 :=
  box27086_7_gram1_run0_eq

def box27086_7_gram1 : Tree 12 := .close 18 0x60a4a064a06264a06480843060a880a6a08680a3a06260a880a3a06260a880a680a3a062
private theorem box27086_7_gram1_checked : box27086_7_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27086_7_gram1_run (by decide +kernel)

private def box27086_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062))).map Grid.toRows)
private def box27086_7_gram2_run0 : Option (Grid 12) := box27086_7_gram2_run0Rows.map Grid.ofRows
private theorem box27086_7_gram2_run0_eq : (box27086_7_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062)) = box27086_7_gram2_run0 := by decide +kernel

private theorem box27086_7_gram2_run : box27086_7_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062) = box27086_7_gram2_run0 :=
  box27086_7_gram2_run0_eq

private def box27086_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram2_run0 0 0 4 6 (-128729686645062) false).map Grid.toRows)
private def box27086_7_gram2_left : Option (Grid 12) := box27086_7_gram2_leftRows.map Grid.ofRows
private theorem box27086_7_gram2_left_eq : splitChild? row27086Orientation.signs box27086_7_gram2_run0 0 0 4 6 (-128729686645062) false = box27086_7_gram2_left := by decide +kernel

private def box27086_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram2_run0 0 0 4 6 (-128729686645062) true).map Grid.toRows)
private def box27086_7_gram2_right : Option (Grid 12) := box27086_7_gram2_rightRows.map Grid.ofRows
private theorem box27086_7_gram2_right_eq : splitChild? row27086Orientation.signs box27086_7_gram2_run0 0 0 4 6 (-128729686645062) true = box27086_7_gram2_right := by decide +kernel

private theorem box27086_7_gram3_run : box27086_7_gram2_left.bind (run row27086Orientation.signs 0 0x0) = box27086_7_gram2_left :=
  run_from_zero row27086Orientation.signs 0 box27086_7_gram2_left

private def box27086_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram2_left 0 0 0 6 (161327773357935) false).map Grid.toRows)
private def box27086_7_gram3_left : Option (Grid 12) := box27086_7_gram3_leftRows.map Grid.ofRows
private theorem box27086_7_gram3_left_eq : splitChild? row27086Orientation.signs box27086_7_gram2_left 0 0 0 6 (161327773357935) false = box27086_7_gram3_left := by decide +kernel

private def box27086_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram2_left 0 0 0 6 (161327773357935) true).map Grid.toRows)
private def box27086_7_gram3_right : Option (Grid 12) := box27086_7_gram3_rightRows.map Grid.ofRows
private theorem box27086_7_gram3_right_eq : splitChild? row27086Orientation.signs box27086_7_gram2_left 0 0 0 6 (161327773357935) true = box27086_7_gram3_right := by decide +kernel

private def box27086_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram3_left.bind (run row27086Orientation.signs 32 0x9283827373a2738282919261a3409340a24032402140823042308120321032a993a890a890b642a661b5a9b4a0b4b1a461a4b0a460a480a3a06282914231b4a064a093a042a0a2902190ba40a940a340a140a13090b6b0a460a4a062))).map Grid.toRows)
private def box27086_7_gram4_run0 : Option (Grid 12) := box27086_7_gram4_run0Rows.map Grid.ofRows
private theorem box27086_7_gram4_run0_eq : (box27086_7_gram3_left.bind (run row27086Orientation.signs 32 0x9283827373a2738282919261a3409340a24032402140823042308120321032a993a890a890b642a661b5a9b4a0b4b1a461a4b0a460a480a3a06282914231b4a064a093a042a0a2902190ba40a940a340a140a13090b6b0a460a4a062)) = box27086_7_gram4_run0 := by decide +kernel

private def box27086_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram4_run0.bind (run row27086Orientation.signs 14 0x9283827373a2738282919261a3409340a24032402140823042308120))).map Grid.toRows)
private def box27086_7_gram4_run32 : Option (Grid 12) := box27086_7_gram4_run32Rows.map Grid.ofRows
private theorem box27086_7_gram4_run32_eq : (box27086_7_gram4_run0.bind (run row27086Orientation.signs 14 0x9283827373a2738282919261a3409340a24032402140823042308120)) = box27086_7_gram4_run32 := by decide +kernel

private theorem box27086_7_gram4_run : box27086_7_gram3_left.bind (run row27086Orientation.signs 46 0x9283827373a2738282919261a3409340a24032402140823042308120321032a993a890a890b642a661b5a9b4a0b4b1a461a4b0a460a480a3a06282914231b4a064a093a042a0a2902190ba40a940a340a140a13090b6b0a460a4a062) = box27086_7_gram4_run32 :=
  run_from_eq row27086Orientation.signs 32 14 0x9283827373a2738282919261a3409340a24032402140823042308120321032a993a890a890b642a661b5a9b4a0b4b1a461a4b0a460a480a3a06282914231b4a064a093a042a0a2902190ba40a940a340a140a13090b6b0a460a4a062 box27086_7_gram4_run0_eq (box27086_7_gram4_run32_eq)

def box27086_7_gram4 : Tree 12 := .close 46 0x9283827373a2738282919261a3409340a24032402140823042308120321032a993a890a890b642a661b5a9b4a0b4b1a461a4b0a460a480a3a06282914231b4a064a093a042a0a2902190ba40a940a340a140a13090b6b0a460a4a062
private theorem box27086_7_gram4_checked : box27086_7_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27086_7_gram4_run (by decide +kernel)

private def box27086_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram3_right.bind (run row27086Orientation.signs 7 0xa2534231321042a6219090b66120))).map Grid.toRows)
private def box27086_7_gram5_run0 : Option (Grid 12) := box27086_7_gram5_run0Rows.map Grid.ofRows
private theorem box27086_7_gram5_run0_eq : (box27086_7_gram3_right.bind (run row27086Orientation.signs 7 0xa2534231321042a6219090b66120)) = box27086_7_gram5_run0 := by decide +kernel

private theorem box27086_7_gram5_run : box27086_7_gram3_right.bind (run row27086Orientation.signs 7 0xa2534231321042a6219090b66120) = box27086_7_gram5_run0 :=
  box27086_7_gram5_run0_eq

private def box27086_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram5_run0 0 0 4 6 (-167736528519519) false).map Grid.toRows)
private def box27086_7_gram5_left : Option (Grid 12) := box27086_7_gram5_leftRows.map Grid.ofRows
private theorem box27086_7_gram5_left_eq : splitChild? row27086Orientation.signs box27086_7_gram5_run0 0 0 4 6 (-167736528519519) false = box27086_7_gram5_left := by decide +kernel

private def box27086_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram5_run0 0 0 4 6 (-167736528519519) true).map Grid.toRows)
private def box27086_7_gram5_right : Option (Grid 12) := box27086_7_gram5_rightRows.map Grid.ofRows
private theorem box27086_7_gram5_right_eq : splitChild? row27086Orientation.signs box27086_7_gram5_run0 0 0 4 6 (-167736528519519) true = box27086_7_gram5_right := by decide +kernel

private def box27086_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram5_left.bind (run row27086Orientation.signs 1 0x1064))).map Grid.toRows)
private def box27086_7_gram6_run0 : Option (Grid 12) := box27086_7_gram6_run0Rows.map Grid.ofRows
private theorem box27086_7_gram6_run0_eq : (box27086_7_gram5_left.bind (run row27086Orientation.signs 1 0x1064)) = box27086_7_gram6_run0 := by decide +kernel

private theorem box27086_7_gram6_run : box27086_7_gram5_left.bind (run row27086Orientation.signs 1 0x1064) = box27086_7_gram6_run0 :=
  box27086_7_gram6_run0_eq

def box27086_7_gram6 : Tree 12 := .close 1 0x1064
private theorem box27086_7_gram6_checked : box27086_7_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27086_7_gram6_run (by decide +kernel)

private def box27086_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram5_right.bind (run row27086Orientation.signs 4 0x42313240214042a6))).map Grid.toRows)
private def box27086_7_gram7_run0 : Option (Grid 12) := box27086_7_gram7_run0Rows.map Grid.ofRows
private theorem box27086_7_gram7_run0_eq : (box27086_7_gram5_right.bind (run row27086Orientation.signs 4 0x42313240214042a6)) = box27086_7_gram7_run0 := by decide +kernel

private theorem box27086_7_gram7_run : box27086_7_gram5_right.bind (run row27086Orientation.signs 4 0x42313240214042a6) = box27086_7_gram7_run0 :=
  box27086_7_gram7_run0_eq

def box27086_7_gram7 : Tree 12 := .close 4 0x42313240214042a6
private theorem box27086_7_gram7_checked : box27086_7_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27086_7_gram7_run (by decide +kernel)

def box27086_7_gram5 : Tree 12 := .split 7 0xa2534231321042a6219090b66120 4 6 (-167736528519519) box27086_7_gram6 box27086_7_gram7
private theorem box27086_7_gram5_checked : box27086_7_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27086_7_gram5_run box27086_7_gram5_left_eq box27086_7_gram5_right_eq box27086_7_gram6_checked box27086_7_gram7_checked

def box27086_7_gram3 : Tree 12 := .split 0 0x0 0 6 (161327773357935) box27086_7_gram4 box27086_7_gram5
private theorem box27086_7_gram3_checked : box27086_7_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27086_7_gram3_run box27086_7_gram3_left_eq box27086_7_gram3_right_eq box27086_7_gram4_checked box27086_7_gram5_checked

private def box27086_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram2_right.bind (run row27086Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27086_7_gram8_run0 : Option (Grid 12) := box27086_7_gram8_run0Rows.map Grid.ofRows
private theorem box27086_7_gram8_run0_eq : (box27086_7_gram2_right.bind (run row27086Orientation.signs 1 0xa964)) = box27086_7_gram8_run0 := by decide +kernel

private theorem box27086_7_gram8_run : box27086_7_gram2_right.bind (run row27086Orientation.signs 1 0xa964) = box27086_7_gram8_run0 :=
  box27086_7_gram8_run0_eq

private def box27086_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram8_run0 0 0 0 6 (161327773357935) false).map Grid.toRows)
private def box27086_7_gram8_left : Option (Grid 12) := box27086_7_gram8_leftRows.map Grid.ofRows
private theorem box27086_7_gram8_left_eq : splitChild? row27086Orientation.signs box27086_7_gram8_run0 0 0 0 6 (161327773357935) false = box27086_7_gram8_left := by decide +kernel

private def box27086_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram8_run0 0 0 0 6 (161327773357935) true).map Grid.toRows)
private def box27086_7_gram8_right : Option (Grid 12) := box27086_7_gram8_rightRows.map Grid.ofRows
private theorem box27086_7_gram8_right_eq : splitChild? row27086Orientation.signs box27086_7_gram8_run0 0 0 0 6 (161327773357935) true = box27086_7_gram8_right := by decide +kernel

private def box27086_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram8_left.bind (run row27086Orientation.signs 5 0xa09660b4b0a490a4a062))).map Grid.toRows)
private def box27086_7_gram9_run0 : Option (Grid 12) := box27086_7_gram9_run0Rows.map Grid.ofRows
private theorem box27086_7_gram9_run0_eq : (box27086_7_gram8_left.bind (run row27086Orientation.signs 5 0xa09660b4b0a490a4a062)) = box27086_7_gram9_run0 := by decide +kernel

private theorem box27086_7_gram9_run : box27086_7_gram8_left.bind (run row27086Orientation.signs 5 0xa09660b4b0a490a4a062) = box27086_7_gram9_run0 :=
  box27086_7_gram9_run0_eq

def box27086_7_gram9 : Tree 12 := .close 5 0xa09660b4b0a490a4a062
private theorem box27086_7_gram9_checked : box27086_7_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27086_7_gram9_run (by decide +kernel)

private def box27086_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram8_right.bind (run row27086Orientation.signs 2 0x90b66120))).map Grid.toRows)
private def box27086_7_gram10_run0 : Option (Grid 12) := box27086_7_gram10_run0Rows.map Grid.ofRows
private theorem box27086_7_gram10_run0_eq : (box27086_7_gram8_right.bind (run row27086Orientation.signs 2 0x90b66120)) = box27086_7_gram10_run0 := by decide +kernel

private theorem box27086_7_gram10_run : box27086_7_gram8_right.bind (run row27086Orientation.signs 2 0x90b66120) = box27086_7_gram10_run0 :=
  box27086_7_gram10_run0_eq

private def box27086_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram10_run0 0 0 4 6 (-89722844770605) false).map Grid.toRows)
private def box27086_7_gram10_left : Option (Grid 12) := box27086_7_gram10_leftRows.map Grid.ofRows
private theorem box27086_7_gram10_left_eq : splitChild? row27086Orientation.signs box27086_7_gram10_run0 0 0 4 6 (-89722844770605) false = box27086_7_gram10_left := by decide +kernel

private def box27086_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram10_run0 0 0 4 6 (-89722844770605) true).map Grid.toRows)
private def box27086_7_gram10_right : Option (Grid 12) := box27086_7_gram10_rightRows.map Grid.ofRows
private theorem box27086_7_gram10_right_eq : splitChild? row27086Orientation.signs box27086_7_gram10_run0 0 0 4 6 (-89722844770605) true = box27086_7_gram10_right := by decide +kernel

private def box27086_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram10_left.bind (run row27086Orientation.signs 4 0x3240429797a842a6))).map Grid.toRows)
private def box27086_7_gram11_run0 : Option (Grid 12) := box27086_7_gram11_run0Rows.map Grid.ofRows
private theorem box27086_7_gram11_run0_eq : (box27086_7_gram10_left.bind (run row27086Orientation.signs 4 0x3240429797a842a6)) = box27086_7_gram11_run0 := by decide +kernel

private theorem box27086_7_gram11_run : box27086_7_gram10_left.bind (run row27086Orientation.signs 4 0x3240429797a842a6) = box27086_7_gram11_run0 :=
  box27086_7_gram11_run0_eq

private def box27086_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram11_run0 0 0 0 6 (184035571875955) false).map Grid.toRows)
private def box27086_7_gram11_left : Option (Grid 12) := box27086_7_gram11_leftRows.map Grid.ofRows
private theorem box27086_7_gram11_left_eq : splitChild? row27086Orientation.signs box27086_7_gram11_run0 0 0 0 6 (184035571875955) false = box27086_7_gram11_left := by decide +kernel

private def box27086_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_7_gram11_run0 0 0 0 6 (184035571875955) true).map Grid.toRows)
private def box27086_7_gram11_right : Option (Grid 12) := box27086_7_gram11_rightRows.map Grid.ofRows
private theorem box27086_7_gram11_right_eq : splitChild? row27086Orientation.signs box27086_7_gram11_run0 0 0 0 6 (184035571875955) true = box27086_7_gram11_right := by decide +kernel

private def box27086_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram11_left.bind (run row27086Orientation.signs 4 0x4321426021606140))).map Grid.toRows)
private def box27086_7_gram12_run0 : Option (Grid 12) := box27086_7_gram12_run0Rows.map Grid.ofRows
private theorem box27086_7_gram12_run0_eq : (box27086_7_gram11_left.bind (run row27086Orientation.signs 4 0x4321426021606140)) = box27086_7_gram12_run0 := by decide +kernel

private theorem box27086_7_gram12_run : box27086_7_gram11_left.bind (run row27086Orientation.signs 4 0x4321426021606140) = box27086_7_gram12_run0 :=
  box27086_7_gram12_run0_eq

def box27086_7_gram12 : Tree 12 := .close 4 0x4321426021606140
private theorem box27086_7_gram12_checked : box27086_7_gram12.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27086_7_gram12_run (by decide +kernel)

private def box27086_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram11_right.bind (run row27086Orientation.signs 7 0x3210214332414231216061406120))).map Grid.toRows)
private def box27086_7_gram13_run0 : Option (Grid 12) := box27086_7_gram13_run0Rows.map Grid.ofRows
private theorem box27086_7_gram13_run0_eq : (box27086_7_gram11_right.bind (run row27086Orientation.signs 7 0x3210214332414231216061406120)) = box27086_7_gram13_run0 := by decide +kernel

private theorem box27086_7_gram13_run : box27086_7_gram11_right.bind (run row27086Orientation.signs 7 0x3210214332414231216061406120) = box27086_7_gram13_run0 :=
  box27086_7_gram13_run0_eq

def box27086_7_gram13 : Tree 12 := .close 7 0x3210214332414231216061406120
private theorem box27086_7_gram13_checked : box27086_7_gram13.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27086_7_gram13_run (by decide +kernel)

def box27086_7_gram11 : Tree 12 := .split 4 0x3240429797a842a6 0 6 (184035571875955) box27086_7_gram12 box27086_7_gram13
private theorem box27086_7_gram11_checked : box27086_7_gram11.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27086_7_gram11_run box27086_7_gram11_left_eq box27086_7_gram11_right_eq box27086_7_gram12_checked box27086_7_gram13_checked

private def box27086_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_7_gram10_right.bind (run row27086Orientation.signs 6 0xa94090a6a09690a4a094a964))).map Grid.toRows)
private def box27086_7_gram14_run0 : Option (Grid 12) := box27086_7_gram14_run0Rows.map Grid.ofRows
private theorem box27086_7_gram14_run0_eq : (box27086_7_gram10_right.bind (run row27086Orientation.signs 6 0xa94090a6a09690a4a094a964)) = box27086_7_gram14_run0 := by decide +kernel

private theorem box27086_7_gram14_run : box27086_7_gram10_right.bind (run row27086Orientation.signs 6 0xa94090a6a09690a4a094a964) = box27086_7_gram14_run0 :=
  box27086_7_gram14_run0_eq

def box27086_7_gram14 : Tree 12 := .close 6 0xa94090a6a09690a4a094a964
private theorem box27086_7_gram14_checked : box27086_7_gram14.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27086_7_gram14_run (by decide +kernel)

def box27086_7_gram10 : Tree 12 := .split 2 0x90b66120 4 6 (-89722844770605) box27086_7_gram11 box27086_7_gram14
private theorem box27086_7_gram10_checked : box27086_7_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27086_7_gram10_run box27086_7_gram10_left_eq box27086_7_gram10_right_eq box27086_7_gram11_checked box27086_7_gram14_checked

def box27086_7_gram8 : Tree 12 := .split 1 0xa964 0 6 (161327773357935) box27086_7_gram9 box27086_7_gram10
private theorem box27086_7_gram8_checked : box27086_7_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27086_7_gram8_run box27086_7_gram8_left_eq box27086_7_gram8_right_eq box27086_7_gram9_checked box27086_7_gram10_checked

def box27086_7_gram2 : Tree 12 := .split 3 0xb0a4b062a062 4 6 (-128729686645062) box27086_7_gram3 box27086_7_gram8
private theorem box27086_7_gram2_checked : box27086_7_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_7_gram2_run box27086_7_gram2_left_eq box27086_7_gram2_right_eq box27086_7_gram3_checked box27086_7_gram8_checked

def box27086_7_gram0 : Tree 12 := .split 11 0xa2533210215064baa0b4a043b0526052809190415021 0 6 (115912176321894) box27086_7_gram1 box27086_7_gram2
private theorem box27086_7_gram0_checked : box27086_7_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_7_start = true :=
  Tree.checkToFrom_split_eq box27086_7_gram0_run box27086_7_gram0_left_eq box27086_7_gram0_right_eq box27086_7_gram1_checked box27086_7_gram2_checked

def box27086_7 : CoherenceTree 12 := .box box27086_7_gram0

theorem box27086_7_checked : box27086_7.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27086_7_gram0)
    box27086_7_start_eq box27086_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
