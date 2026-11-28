module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14.Bounds

/-! # Gram checks for row 30502 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram1_left.bind (run row30502Orientation.signs 2 0x85929276))).map Grid.toRows)
private def box30502_14_gram2_run0 : Option (Grid 12) := box30502_14_gram2_run0Rows.map Grid.ofRows
private theorem box30502_14_gram2_run0_eq : (box30502_14_gram1_left.bind (run row30502Orientation.signs 2 0x85929276)) = box30502_14_gram2_run0 := by decide +kernel

private theorem box30502_14_gram2_run : box30502_14_gram1_left.bind (run row30502Orientation.signs 2 0x85929276) = box30502_14_gram2_run0 :=
  box30502_14_gram2_run0_eq

private def box30502_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram2_run0 0 0 2 3 (71334599095632) false).map Grid.toRows)
private def box30502_14_gram2_left : Option (Grid 12) := box30502_14_gram2_leftRows.map Grid.ofRows
private theorem box30502_14_gram2_left_eq : splitChild? row30502Orientation.signs box30502_14_gram2_run0 0 0 2 3 (71334599095632) false = box30502_14_gram2_left := by decide +kernel

private def box30502_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram2_run0 0 0 2 3 (71334599095632) true).map Grid.toRows)
private def box30502_14_gram2_right : Option (Grid 12) := box30502_14_gram2_rightRows.map Grid.ofRows
private theorem box30502_14_gram2_right_eq : splitChild? row30502Orientation.signs box30502_14_gram2_run0 0 0 2 3 (71334599095632) true = box30502_14_gram2_right := by decide +kernel

private def box30502_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram2_left.bind (run row30502Orientation.signs 2 0x73207032))).map Grid.toRows)
private def box30502_14_gram3_run0 : Option (Grid 12) := box30502_14_gram3_run0Rows.map Grid.ofRows
private theorem box30502_14_gram3_run0_eq : (box30502_14_gram2_left.bind (run row30502Orientation.signs 2 0x73207032)) = box30502_14_gram3_run0 := by decide +kernel

private theorem box30502_14_gram3_run : box30502_14_gram2_left.bind (run row30502Orientation.signs 2 0x73207032) = box30502_14_gram3_run0 :=
  box30502_14_gram3_run0_eq

def box30502_14_gram3 : Tree 12 := .close 2 0x73207032
private theorem box30502_14_gram3_checked : box30502_14_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram3_run (by decide +kernel)

private def box30502_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram2_right.bind (run row30502Orientation.signs 4 0x7692539290757032))).map Grid.toRows)
private def box30502_14_gram4_run0 : Option (Grid 12) := box30502_14_gram4_run0Rows.map Grid.ofRows
private theorem box30502_14_gram4_run0_eq : (box30502_14_gram2_right.bind (run row30502Orientation.signs 4 0x7692539290757032)) = box30502_14_gram4_run0 := by decide +kernel

private theorem box30502_14_gram4_run : box30502_14_gram2_right.bind (run row30502Orientation.signs 4 0x7692539290757032) = box30502_14_gram4_run0 :=
  box30502_14_gram4_run0_eq

private def box30502_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram4_run0 0 0 0 5 (95138355226631) false).map Grid.toRows)
private def box30502_14_gram4_left : Option (Grid 12) := box30502_14_gram4_leftRows.map Grid.ofRows
private theorem box30502_14_gram4_left_eq : splitChild? row30502Orientation.signs box30502_14_gram4_run0 0 0 0 5 (95138355226631) false = box30502_14_gram4_left := by decide +kernel

private def box30502_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_14_gram4_run0 0 0 0 5 (95138355226631) true).map Grid.toRows)
private def box30502_14_gram4_right : Option (Grid 12) := box30502_14_gram4_rightRows.map Grid.ofRows
private theorem box30502_14_gram4_right_eq : splitChild? row30502Orientation.signs box30502_14_gram4_run0 0 0 0 5 (95138355226631) true = box30502_14_gram4_right := by decide +kernel

private def box30502_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram4_left.bind (run row30502Orientation.signs 9 0x508685939863637260525061765061505320))).map Grid.toRows)
private def box30502_14_gram5_run0 : Option (Grid 12) := box30502_14_gram5_run0Rows.map Grid.ofRows
private theorem box30502_14_gram5_run0_eq : (box30502_14_gram4_left.bind (run row30502Orientation.signs 9 0x508685939863637260525061765061505320)) = box30502_14_gram5_run0 := by decide +kernel

private theorem box30502_14_gram5_run : box30502_14_gram4_left.bind (run row30502Orientation.signs 9 0x508685939863637260525061765061505320) = box30502_14_gram5_run0 :=
  box30502_14_gram5_run0_eq

def box30502_14_gram5 : Tree 12 := .close 9 0x508685939863637260525061765061505320
private theorem box30502_14_gram5_checked : box30502_14_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box30502_14_gram5_run (by decide +kernel)

private def box30502_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram4_right.bind (run row30502Orientation.signs 32 0xb392b982b38298329231b380b280328031802180816021508230b3209175806580939863b0826152905260526381b0512180712031209186b086508681b56395b6858265b065b1826052986085608160215063205320508681658065605285608520))).map Grid.toRows)
private def box30502_14_gram6_run0 : Option (Grid 12) := box30502_14_gram6_run0Rows.map Grid.ofRows
private theorem box30502_14_gram6_run0_eq : (box30502_14_gram4_right.bind (run row30502Orientation.signs 32 0xb392b982b38298329231b380b280328031802180816021508230b3209175806580939863b0826152905260526381b0512180712031209186b086508681b56395b6858265b065b1826052986085608160215063205320508681658065605285608520)) = box30502_14_gram6_run0 := by decide +kernel

private def box30502_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_14_gram6_run0.bind (run row30502Orientation.signs 17 0xb392b982b38298329231b380b280328031802180816021508230b320917580658093))).map Grid.toRows)
private def box30502_14_gram6_run32 : Option (Grid 12) := box30502_14_gram6_run32Rows.map Grid.ofRows
private theorem box30502_14_gram6_run32_eq : (box30502_14_gram6_run0.bind (run row30502Orientation.signs 17 0xb392b982b38298329231b380b280328031802180816021508230b320917580658093)) = box30502_14_gram6_run32 := by decide +kernel

private theorem box30502_14_gram6_run : box30502_14_gram4_right.bind (run row30502Orientation.signs 49 0xb392b982b38298329231b380b280328031802180816021508230b3209175806580939863b0826152905260526381b0512180712031209186b086508681b56395b6858265b065b1826052986085608160215063205320508681658065605285608520) = box30502_14_gram6_run32 :=
  run_from_eq row30502Orientation.signs 32 17 0xb392b982b38298329231b380b280328031802180816021508230b3209175806580939863b0826152905260526381b0512180712031209186b086508681b56395b6858265b065b1826052986085608160215063205320508681658065605285608520 box30502_14_gram6_run0_eq (box30502_14_gram6_run32_eq)

def box30502_14_gram6 : Tree 12 := .close 49 0xb392b982b38298329231b380b280328031802180816021508230b3209175806580939863b0826152905260526381b0512180712031209186b086508681b56395b6858265b065b1826052986085608160215063205320508681658065605285608520
private theorem box30502_14_gram6_checked : box30502_14_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box30502_14_gram6_run (by decide +kernel)

def box30502_14_gram4 : Tree 12 := .split 4 0x7692539290757032 0 5 (95138355226631) box30502_14_gram5 box30502_14_gram6
private theorem box30502_14_gram4_checked : box30502_14_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30502_14_gram4_run box30502_14_gram4_left_eq box30502_14_gram4_right_eq box30502_14_gram5_checked box30502_14_gram6_checked

def box30502_14_gram2 : Tree 12 := .split 2 0x85929276 2 3 (71334599095632) box30502_14_gram3 box30502_14_gram4
theorem box30502_14_gram2_checked : box30502_14_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30502_14_gram2_run box30502_14_gram2_left_eq box30502_14_gram2_right_eq box30502_14_gram3_checked box30502_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
