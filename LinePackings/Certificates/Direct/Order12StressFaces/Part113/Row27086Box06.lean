module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27086_6_start : Option (Grid 12) := box27086_6_startRows.map Grid.ofRows
private theorem box27086_6_start_eq : (some (angleStart row27086Pattern row27086Cuts (206004498580110, 206373934487043))) = box27086_6_start := by decide +kernel

private def box27086_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_start.bind (run row27086Orientation.signs 12 0xa2533210215064baa0b4a043b05260528091904150212150))).map Grid.toRows)
private def box27086_6_gram0_run0 : Option (Grid 12) := box27086_6_gram0_run0Rows.map Grid.ofRows
private theorem box27086_6_gram0_run0_eq : (box27086_6_start.bind (run row27086Orientation.signs 12 0xa2533210215064baa0b4a043b05260528091904150212150)) = box27086_6_gram0_run0 := by decide +kernel

private theorem box27086_6_gram0_run : box27086_6_start.bind (run row27086Orientation.signs 12 0xa2533210215064baa0b4a043b05260528091904150212150) = box27086_6_gram0_run0 :=
  box27086_6_gram0_run0_eq

private def box27086_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram0_run0 0 0 0 6 (114711474842879) false).map Grid.toRows)
private def box27086_6_gram0_left : Option (Grid 12) := box27086_6_gram0_leftRows.map Grid.ofRows
private theorem box27086_6_gram0_left_eq : splitChild? row27086Orientation.signs box27086_6_gram0_run0 0 0 0 6 (114711474842879) false = box27086_6_gram0_left := by decide +kernel

private def box27086_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram0_run0 0 0 0 6 (114711474842879) true).map Grid.toRows)
private def box27086_6_gram0_right : Option (Grid 12) := box27086_6_gram0_rightRows.map Grid.ofRows
private theorem box27086_6_gram0_right_eq : splitChild? row27086Orientation.signs box27086_6_gram0_run0 0 0 0 6 (114711474842879) true = box27086_6_gram0_right := by decide +kernel

private def box27086_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062))).map Grid.toRows)
private def box27086_6_gram1_run0 : Option (Grid 12) := box27086_6_gram1_run0Rows.map Grid.ofRows
private theorem box27086_6_gram1_run0_eq : (box27086_6_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062)) = box27086_6_gram1_run0 := by decide +kernel

private theorem box27086_6_gram1_run : box27086_6_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062) = box27086_6_gram1_run0 :=
  box27086_6_gram1_run0_eq

private def box27086_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram1_run0 0 0 4 6 (-128094201590957) false).map Grid.toRows)
private def box27086_6_gram1_left : Option (Grid 12) := box27086_6_gram1_leftRows.map Grid.ofRows
private theorem box27086_6_gram1_left_eq : splitChild? row27086Orientation.signs box27086_6_gram1_run0 0 0 4 6 (-128094201590957) false = box27086_6_gram1_left := by decide +kernel

private def box27086_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram1_run0 0 0 4 6 (-128094201590957) true).map Grid.toRows)
private def box27086_6_gram1_right : Option (Grid 12) := box27086_6_gram1_rightRows.map Grid.ofRows
private theorem box27086_6_gram1_right_eq : splitChild? row27086Orientation.signs box27086_6_gram1_run0 0 0 4 6 (-128094201590957) true = box27086_6_gram1_right := by decide +kernel

private def box27086_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram1_left.bind (run row27086Orientation.signs 4 0x40a660a4a0626094))).map Grid.toRows)
private def box27086_6_gram2_run0 : Option (Grid 12) := box27086_6_gram2_run0Rows.map Grid.ofRows
private theorem box27086_6_gram2_run0_eq : (box27086_6_gram1_left.bind (run row27086Orientation.signs 4 0x40a660a4a0626094)) = box27086_6_gram2_run0 := by decide +kernel

private theorem box27086_6_gram2_run : box27086_6_gram1_left.bind (run row27086Orientation.signs 4 0x40a660a4a0626094) = box27086_6_gram2_run0 :=
  box27086_6_gram2_run0_eq

def box27086_6_gram2 : Tree 12 := .close 4 0x40a660a4a0626094
private theorem box27086_6_gram2_checked : box27086_6_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27086_6_gram2_run (by decide +kernel)

private def box27086_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram1_right.bind (run row27086Orientation.signs 7 0x98408430841090a680a6a096a964))).map Grid.toRows)
private def box27086_6_gram3_run0 : Option (Grid 12) := box27086_6_gram3_run0Rows.map Grid.ofRows
private theorem box27086_6_gram3_run0_eq : (box27086_6_gram1_right.bind (run row27086Orientation.signs 7 0x98408430841090a680a6a096a964)) = box27086_6_gram3_run0 := by decide +kernel

private theorem box27086_6_gram3_run : box27086_6_gram1_right.bind (run row27086Orientation.signs 7 0x98408430841090a680a6a096a964) = box27086_6_gram3_run0 :=
  box27086_6_gram3_run0_eq

def box27086_6_gram3 : Tree 12 := .close 7 0x98408430841090a680a6a096a964
private theorem box27086_6_gram3_checked : box27086_6_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27086_6_gram3_run (by decide +kernel)

def box27086_6_gram1 : Tree 12 := .split 2 0xa0629062 4 6 (-128094201590957) box27086_6_gram2 box27086_6_gram3
private theorem box27086_6_gram1_checked : box27086_6_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27086_6_gram1_run box27086_6_gram1_left_eq box27086_6_gram1_right_eq box27086_6_gram2_checked box27086_6_gram3_checked

private def box27086_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram0_right.bind (run row27086Orientation.signs 2 0xb0a4a062))).map Grid.toRows)
private def box27086_6_gram4_run0 : Option (Grid 12) := box27086_6_gram4_run0Rows.map Grid.ofRows
private theorem box27086_6_gram4_run0_eq : (box27086_6_gram0_right.bind (run row27086Orientation.signs 2 0xb0a4a062)) = box27086_6_gram4_run0 := by decide +kernel

private theorem box27086_6_gram4_run : box27086_6_gram0_right.bind (run row27086Orientation.signs 2 0xb0a4a062) = box27086_6_gram4_run0 :=
  box27086_6_gram4_run0_eq

private def box27086_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram4_run0 0 0 4 6 (-128094201590957) false).map Grid.toRows)
private def box27086_6_gram4_left : Option (Grid 12) := box27086_6_gram4_leftRows.map Grid.ofRows
private theorem box27086_6_gram4_left_eq : splitChild? row27086Orientation.signs box27086_6_gram4_run0 0 0 4 6 (-128094201590957) false = box27086_6_gram4_left := by decide +kernel

private def box27086_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram4_run0 0 0 4 6 (-128094201590957) true).map Grid.toRows)
private def box27086_6_gram4_right : Option (Grid 12) := box27086_6_gram4_rightRows.map Grid.ofRows
private theorem box27086_6_gram4_right_eq : splitChild? row27086Orientation.signs box27086_6_gram4_run0 0 0 4 6 (-128094201590957) true = box27086_6_gram4_right := by decide +kernel

private def box27086_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram4_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_6_gram5_run0 : Option (Grid 12) := box27086_6_gram5_run0Rows.map Grid.ofRows
private theorem box27086_6_gram5_run0_eq : (box27086_6_gram4_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_6_gram5_run0 := by decide +kernel

private theorem box27086_6_gram5_run : box27086_6_gram4_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_6_gram5_run0 :=
  box27086_6_gram5_run0_eq

private def box27086_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram5_run0 0 0 0 6 (160542704664961) false).map Grid.toRows)
private def box27086_6_gram5_left : Option (Grid 12) := box27086_6_gram5_leftRows.map Grid.ofRows
private theorem box27086_6_gram5_left_eq : splitChild? row27086Orientation.signs box27086_6_gram5_run0 0 0 0 6 (160542704664961) false = box27086_6_gram5_left := by decide +kernel

private def box27086_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram5_run0 0 0 0 6 (160542704664961) true).map Grid.toRows)
private def box27086_6_gram5_right : Option (Grid 12) := box27086_6_gram5_rightRows.map Grid.ofRows
private theorem box27086_6_gram5_right_eq : splitChild? row27086Orientation.signs box27086_6_gram5_run0 0 0 0 6 (160542704664961) true = box27086_6_gram5_right := by decide +kernel

private def box27086_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram5_left.bind (run row27086Orientation.signs 22 0x6320321063b9b3a932a993a863a8a3b4a983b4a0b3a063a02190ba40a940a3409340931090b6b0a460a4a062))).map Grid.toRows)
private def box27086_6_gram6_run0 : Option (Grid 12) := box27086_6_gram6_run0Rows.map Grid.ofRows
private theorem box27086_6_gram6_run0_eq : (box27086_6_gram5_left.bind (run row27086Orientation.signs 22 0x6320321063b9b3a932a993a863a8a3b4a983b4a0b3a063a02190ba40a940a3409340931090b6b0a460a4a062)) = box27086_6_gram6_run0 := by decide +kernel

private theorem box27086_6_gram6_run : box27086_6_gram5_left.bind (run row27086Orientation.signs 22 0x6320321063b9b3a932a993a863a8a3b4a983b4a0b3a063a02190ba40a940a3409340931090b6b0a460a4a062) = box27086_6_gram6_run0 :=
  box27086_6_gram6_run0_eq

def box27086_6_gram6 : Tree 12 := .close 22 0x6320321063b9b3a932a993a863a8a3b4a983b4a0b3a063a02190ba40a940a3409340931090b6b0a460a4a062
private theorem box27086_6_gram6_checked : box27086_6_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27086_6_gram6_run (by decide +kernel)

private def box27086_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram5_right.bind (run row27086Orientation.signs 32 0x3294423121303210329442319321213032944231932121303210329442319321213032944231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210904242312190321090b6216061406120))).map Grid.toRows)
private def box27086_6_gram7_run0 : Option (Grid 12) := box27086_6_gram7_run0Rows.map Grid.ofRows
private theorem box27086_6_gram7_run0_eq : (box27086_6_gram5_right.bind (run row27086Orientation.signs 32 0x3294423121303210329442319321213032944231932121303210329442319321213032944231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210904242312190321090b6216061406120)) = box27086_6_gram7_run0 := by decide +kernel

private def box27086_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram7_run0.bind (run row27086Orientation.signs 28 0x3294423121303210329442319321213032944231932121303210329442319321213032944231932121903210329490424231932121903210))).map Grid.toRows)
private def box27086_6_gram7_run32 : Option (Grid 12) := box27086_6_gram7_run32Rows.map Grid.ofRows
private theorem box27086_6_gram7_run32_eq : (box27086_6_gram7_run0.bind (run row27086Orientation.signs 28 0x3294423121303210329442319321213032944231932121303210329442319321213032944231932121903210329490424231932121903210)) = box27086_6_gram7_run32 := by decide +kernel

private theorem box27086_6_gram7_run : box27086_6_gram5_right.bind (run row27086Orientation.signs 60 0x3294423121303210329442319321213032944231932121303210329442319321213032944231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210904242312190321090b6216061406120) = box27086_6_gram7_run32 :=
  run_from_eq row27086Orientation.signs 32 28 0x3294423121303210329442319321213032944231932121303210329442319321213032944231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210904242312190321090b6216061406120 box27086_6_gram7_run0_eq (box27086_6_gram7_run32_eq)

private def box27086_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram7_run32 0 0 4 6 (-167234068039000) false).map Grid.toRows)
private def box27086_6_gram7_left : Option (Grid 12) := box27086_6_gram7_leftRows.map Grid.ofRows
private theorem box27086_6_gram7_left_eq : splitChild? row27086Orientation.signs box27086_6_gram7_run32 0 0 4 6 (-167234068039000) false = box27086_6_gram7_left := by decide +kernel

private def box27086_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram7_run32 0 0 4 6 (-167234068039000) true).map Grid.toRows)
private def box27086_6_gram7_right : Option (Grid 12) := box27086_6_gram7_rightRows.map Grid.ofRows
private theorem box27086_6_gram7_right_eq : splitChild? row27086Orientation.signs box27086_6_gram7_run32 0 0 4 6 (-167234068039000) true = box27086_6_gram7_right := by decide +kernel

private def box27086_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram7_left.bind (run row27086Orientation.signs 11 0x32404230321042a632a6634164316340614021402130))).map Grid.toRows)
private def box27086_6_gram8_run0 : Option (Grid 12) := box27086_6_gram8_run0Rows.map Grid.ofRows
private theorem box27086_6_gram8_run0_eq : (box27086_6_gram7_left.bind (run row27086Orientation.signs 11 0x32404230321042a632a6634164316340614021402130)) = box27086_6_gram8_run0 := by decide +kernel

private theorem box27086_6_gram8_run : box27086_6_gram7_left.bind (run row27086Orientation.signs 11 0x32404230321042a632a6634164316340614021402130) = box27086_6_gram8_run0 :=
  box27086_6_gram8_run0_eq

def box27086_6_gram8 : Tree 12 := .close 11 0x32404230321042a632a6634164316340614021402130
private theorem box27086_6_gram8_checked : box27086_6_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27086_6_gram8_run (by decide +kernel)

private def box27086_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram7_right.bind (run row27086Orientation.signs 7 0x324042a632944231932121402130))).map Grid.toRows)
private def box27086_6_gram9_run0 : Option (Grid 12) := box27086_6_gram9_run0Rows.map Grid.ofRows
private theorem box27086_6_gram9_run0_eq : (box27086_6_gram7_right.bind (run row27086Orientation.signs 7 0x324042a632944231932121402130)) = box27086_6_gram9_run0 := by decide +kernel

private theorem box27086_6_gram9_run : box27086_6_gram7_right.bind (run row27086Orientation.signs 7 0x324042a632944231932121402130) = box27086_6_gram9_run0 :=
  box27086_6_gram9_run0_eq

def box27086_6_gram9 : Tree 12 := .close 7 0x324042a632944231932121402130
private theorem box27086_6_gram9_checked : box27086_6_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27086_6_gram9_run (by decide +kernel)

def box27086_6_gram7 : Tree 12 := .split 60 0x3294423121303210329442319321213032944231932121303210329442319321213032944231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210329490424231932121903210904242312190321090b6216061406120 4 6 (-167234068039000) box27086_6_gram8 box27086_6_gram9
private theorem box27086_6_gram7_checked : box27086_6_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27086_6_gram7_run box27086_6_gram7_left_eq box27086_6_gram7_right_eq box27086_6_gram8_checked box27086_6_gram9_checked

def box27086_6_gram5 : Tree 12 := .split 1 0x42a6 0 6 (160542704664961) box27086_6_gram6 box27086_6_gram7
private theorem box27086_6_gram5_checked : box27086_6_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27086_6_gram5_run box27086_6_gram5_left_eq box27086_6_gram5_right_eq box27086_6_gram6_checked box27086_6_gram7_checked

private def box27086_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram4_right.bind (run row27086Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27086_6_gram10_run0 : Option (Grid 12) := box27086_6_gram10_run0Rows.map Grid.ofRows
private theorem box27086_6_gram10_run0_eq : (box27086_6_gram4_right.bind (run row27086Orientation.signs 1 0xa964)) = box27086_6_gram10_run0 := by decide +kernel

private theorem box27086_6_gram10_run : box27086_6_gram4_right.bind (run row27086Orientation.signs 1 0xa964) = box27086_6_gram10_run0 :=
  box27086_6_gram10_run0_eq

private def box27086_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram10_run0 0 0 0 6 (160542704664961) false).map Grid.toRows)
private def box27086_6_gram10_left : Option (Grid 12) := box27086_6_gram10_leftRows.map Grid.ofRows
private theorem box27086_6_gram10_left_eq : splitChild? row27086Orientation.signs box27086_6_gram10_run0 0 0 0 6 (160542704664961) false = box27086_6_gram10_left := by decide +kernel

private def box27086_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram10_run0 0 0 0 6 (160542704664961) true).map Grid.toRows)
private def box27086_6_gram10_right : Option (Grid 12) := box27086_6_gram10_rightRows.map Grid.ofRows
private theorem box27086_6_gram10_right_eq : splitChild? row27086Orientation.signs box27086_6_gram10_run0 0 0 0 6 (160542704664961) true = box27086_6_gram10_right := by decide +kernel

private def box27086_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram10_left.bind (run row27086Orientation.signs 5 0xa09660b4b0a490a4a062))).map Grid.toRows)
private def box27086_6_gram11_run0 : Option (Grid 12) := box27086_6_gram11_run0Rows.map Grid.ofRows
private theorem box27086_6_gram11_run0_eq : (box27086_6_gram10_left.bind (run row27086Orientation.signs 5 0xa09660b4b0a490a4a062)) = box27086_6_gram11_run0 := by decide +kernel

private theorem box27086_6_gram11_run : box27086_6_gram10_left.bind (run row27086Orientation.signs 5 0xa09660b4b0a490a4a062) = box27086_6_gram11_run0 :=
  box27086_6_gram11_run0_eq

def box27086_6_gram11 : Tree 12 := .close 5 0xa09660b4b0a490a4a062
private theorem box27086_6_gram11_checked : box27086_6_gram11.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27086_6_gram11_run (by decide +kernel)

private def box27086_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram10_right.bind (run row27086Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27086_6_gram12_run0 : Option (Grid 12) := box27086_6_gram12_run0Rows.map Grid.ofRows
private theorem box27086_6_gram12_run0_eq : (box27086_6_gram10_right.bind (run row27086Orientation.signs 1 0x90b6)) = box27086_6_gram12_run0 := by decide +kernel

private theorem box27086_6_gram12_run : box27086_6_gram10_right.bind (run row27086Orientation.signs 1 0x90b6) = box27086_6_gram12_run0 :=
  box27086_6_gram12_run0_eq

private def box27086_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram12_run0 0 0 4 6 (-88954335142914) false).map Grid.toRows)
private def box27086_6_gram12_left : Option (Grid 12) := box27086_6_gram12_leftRows.map Grid.ofRows
private theorem box27086_6_gram12_left_eq : splitChild? row27086Orientation.signs box27086_6_gram12_run0 0 0 4 6 (-88954335142914) false = box27086_6_gram12_left := by decide +kernel

private def box27086_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_6_gram12_run0 0 0 4 6 (-88954335142914) true).map Grid.toRows)
private def box27086_6_gram12_right : Option (Grid 12) := box27086_6_gram12_rightRows.map Grid.ofRows
private theorem box27086_6_gram12_right_eq : splitChild? row27086Orientation.signs box27086_6_gram12_run0 0 0 4 6 (-88954335142914) true = box27086_6_gram12_right := by decide +kernel

private def box27086_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram12_left.bind (run row27086Orientation.signs 12 0x32103294214332414231932132404210219042a690a4a964))).map Grid.toRows)
private def box27086_6_gram13_run0 : Option (Grid 12) := box27086_6_gram13_run0Rows.map Grid.ofRows
private theorem box27086_6_gram13_run0_eq : (box27086_6_gram12_left.bind (run row27086Orientation.signs 12 0x32103294214332414231932132404210219042a690a4a964)) = box27086_6_gram13_run0 := by decide +kernel

private theorem box27086_6_gram13_run : box27086_6_gram12_left.bind (run row27086Orientation.signs 12 0x32103294214332414231932132404210219042a690a4a964) = box27086_6_gram13_run0 :=
  box27086_6_gram13_run0_eq

def box27086_6_gram13 : Tree 12 := .close 12 0x32103294214332414231932132404210219042a690a4a964
private theorem box27086_6_gram13_checked : box27086_6_gram13.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27086_6_gram13_run (by decide +kernel)

private def box27086_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_6_gram12_right.bind (run row27086Orientation.signs 4 0x40b6b49660b4b064))).map Grid.toRows)
private def box27086_6_gram14_run0 : Option (Grid 12) := box27086_6_gram14_run0Rows.map Grid.ofRows
private theorem box27086_6_gram14_run0_eq : (box27086_6_gram12_right.bind (run row27086Orientation.signs 4 0x40b6b49660b4b064)) = box27086_6_gram14_run0 := by decide +kernel

private theorem box27086_6_gram14_run : box27086_6_gram12_right.bind (run row27086Orientation.signs 4 0x40b6b49660b4b064) = box27086_6_gram14_run0 :=
  box27086_6_gram14_run0_eq

def box27086_6_gram14 : Tree 12 := .close 4 0x40b6b49660b4b064
private theorem box27086_6_gram14_checked : box27086_6_gram14.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27086_6_gram14_run (by decide +kernel)

def box27086_6_gram12 : Tree 12 := .split 1 0x90b6 4 6 (-88954335142914) box27086_6_gram13 box27086_6_gram14
private theorem box27086_6_gram12_checked : box27086_6_gram12.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27086_6_gram12_run box27086_6_gram12_left_eq box27086_6_gram12_right_eq box27086_6_gram13_checked box27086_6_gram14_checked

def box27086_6_gram10 : Tree 12 := .split 1 0xa964 0 6 (160542704664961) box27086_6_gram11 box27086_6_gram12
private theorem box27086_6_gram10_checked : box27086_6_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27086_6_gram10_run box27086_6_gram10_left_eq box27086_6_gram10_right_eq box27086_6_gram11_checked box27086_6_gram12_checked

def box27086_6_gram4 : Tree 12 := .split 2 0xb0a4a062 4 6 (-128094201590957) box27086_6_gram5 box27086_6_gram10
private theorem box27086_6_gram4_checked : box27086_6_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_6_gram4_run box27086_6_gram4_left_eq box27086_6_gram4_right_eq box27086_6_gram5_checked box27086_6_gram10_checked

def box27086_6_gram0 : Tree 12 := .split 12 0xa2533210215064baa0b4a043b05260528091904150212150 0 6 (114711474842879) box27086_6_gram1 box27086_6_gram4
private theorem box27086_6_gram0_checked : box27086_6_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_6_start = true :=
  Tree.checkToFrom_split_eq box27086_6_gram0_run box27086_6_gram0_left_eq box27086_6_gram0_right_eq box27086_6_gram1_checked box27086_6_gram4_checked

def box27086_6 : CoherenceTree 12 := .box box27086_6_gram0

theorem box27086_6_checked : box27086_6.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27086_6_gram0)
    box27086_6_start_eq box27086_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
