module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box18909_14_start : Option (Grid 12) := box18909_14_startRows.map Grid.ofRows
theorem box18909_14_start_eq : (some (angleStart row18909Pattern row18909Cuts (208959985835573, 209329421742506))) = box18909_14_start := by decide +kernel

def box18909_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_start.bind (run row18909Orientation.signs 11 0x213032102153213032102153a9719571325121303210))).map Grid.toRows)
def box18909_14_gram0_run0 : Option (Grid 12) := box18909_14_gram0_run0Rows.map Grid.ofRows
theorem box18909_14_gram0_run0_eq : (box18909_14_start.bind (run row18909Orientation.signs 11 0x213032102153213032102153a9719571325121303210)) = box18909_14_gram0_run0 := by decide +kernel

theorem box18909_14_gram0_run : box18909_14_start.bind (run row18909Orientation.signs 11 0x213032102153213032102153a9719571325121303210) = box18909_14_gram0_run0 :=
  box18909_14_gram0_run0_eq

def box18909_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram0_run0 0 0 5 9 (71172447042483) false).map Grid.toRows)
def box18909_14_gram0_left : Option (Grid 12) := box18909_14_gram0_leftRows.map Grid.ofRows
theorem box18909_14_gram0_left_eq : splitChild? row18909Orientation.signs box18909_14_gram0_run0 0 0 5 9 (71172447042483) false = box18909_14_gram0_left := by decide +kernel

def box18909_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram0_run0 0 0 5 9 (71172447042483) true).map Grid.toRows)
def box18909_14_gram0_right : Option (Grid 12) := box18909_14_gram0_rightRows.map Grid.ofRows
theorem box18909_14_gram0_right_eq : splitChild? row18909Orientation.signs box18909_14_gram0_run0 0 0 5 9 (71172447042483) true = box18909_14_gram0_right := by decide +kernel

def box18909_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram0_left.bind (run row18909Orientation.signs 25 0x6052502182302130321021533210725321303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_14_gram1_run0 : Option (Grid 12) := box18909_14_gram1_run0Rows.map Grid.ofRows
theorem box18909_14_gram1_run0_eq : (box18909_14_gram0_left.bind (run row18909Orientation.signs 25 0x6052502182302130321021533210725321303210215321303210215321303210215321303210215321303210215321303210)) = box18909_14_gram1_run0 := by decide +kernel

theorem box18909_14_gram1_run : box18909_14_gram0_left.bind (run row18909Orientation.signs 25 0x6052502182302130321021533210725321303210215321303210215321303210215321303210215321303210215321303210) = box18909_14_gram1_run0 :=
  box18909_14_gram1_run0_eq

def box18909_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram1_run0 0 0 3 9 (-102059393727801) false).map Grid.toRows)
def box18909_14_gram1_left : Option (Grid 12) := box18909_14_gram1_leftRows.map Grid.ofRows
theorem box18909_14_gram1_left_eq : splitChild? row18909Orientation.signs box18909_14_gram1_run0 0 0 3 9 (-102059393727801) false = box18909_14_gram1_left := by decide +kernel

def box18909_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram1_run0 0 0 3 9 (-102059393727801) true).map Grid.toRows)
def box18909_14_gram1_right : Option (Grid 12) := box18909_14_gram1_rightRows.map Grid.ofRows
theorem box18909_14_gram1_right_eq : splitChild? row18909Orientation.signs box18909_14_gram1_run0 0 0 3 9 (-102059393727801) true = box18909_14_gram1_right := by decide +kernel

theorem box18909_14_gram25_run : box18909_14_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram1_right

def box18909_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram1_right 0 0 5 9 (4045982333975) false).map Grid.toRows)
def box18909_14_gram25_left : Option (Grid 12) := box18909_14_gram25_leftRows.map Grid.ofRows
theorem box18909_14_gram25_left_eq : splitChild? row18909Orientation.signs box18909_14_gram1_right 0 0 5 9 (4045982333975) false = box18909_14_gram25_left := by decide +kernel

def box18909_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram1_right 0 0 5 9 (4045982333975) true).map Grid.toRows)
def box18909_14_gram25_right : Option (Grid 12) := box18909_14_gram25_rightRows.map Grid.ofRows
theorem box18909_14_gram25_right_eq : splitChild? row18909Orientation.signs box18909_14_gram1_right 0 0 5 9 (4045982333975) true = box18909_14_gram25_right := by decide +kernel

def box18909_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram25_left.bind (run row18909Orientation.signs 6 0x905191757591917575919175))).map Grid.toRows)
def box18909_14_gram26_run0 : Option (Grid 12) := box18909_14_gram26_run0Rows.map Grid.ofRows
theorem box18909_14_gram26_run0_eq : (box18909_14_gram25_left.bind (run row18909Orientation.signs 6 0x905191757591917575919175)) = box18909_14_gram26_run0 := by decide +kernel

theorem box18909_14_gram26_run : box18909_14_gram25_left.bind (run row18909Orientation.signs 6 0x905191757591917575919175) = box18909_14_gram26_run0 :=
  box18909_14_gram26_run0_eq

def box18909_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram26_run0 0 0 1 9 (63433195479558) false).map Grid.toRows)
def box18909_14_gram26_left : Option (Grid 12) := box18909_14_gram26_leftRows.map Grid.ofRows
theorem box18909_14_gram26_left_eq : splitChild? row18909Orientation.signs box18909_14_gram26_run0 0 0 1 9 (63433195479558) false = box18909_14_gram26_left := by decide +kernel

def box18909_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram26_run0 0 0 1 9 (63433195479558) true).map Grid.toRows)
def box18909_14_gram26_right : Option (Grid 12) := box18909_14_gram26_rightRows.map Grid.ofRows
theorem box18909_14_gram26_right_eq : splitChild? row18909Orientation.signs box18909_14_gram26_run0 0 0 1 9 (63433195479558) true = box18909_14_gram26_right := by decide +kernel

def box18909_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram26_left.bind (run row18909Orientation.signs 1 0x9375))).map Grid.toRows)
def box18909_14_gram27_run0 : Option (Grid 12) := box18909_14_gram27_run0Rows.map Grid.ofRows
theorem box18909_14_gram27_run0_eq : (box18909_14_gram26_left.bind (run row18909Orientation.signs 1 0x9375)) = box18909_14_gram27_run0 := by decide +kernel

theorem box18909_14_gram27_run : box18909_14_gram26_left.bind (run row18909Orientation.signs 1 0x9375) = box18909_14_gram27_run0 :=
  box18909_14_gram27_run0_eq

def box18909_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram27_run0 0 0 5 9 (-29517250020279) false).map Grid.toRows)
def box18909_14_gram27_left : Option (Grid 12) := box18909_14_gram27_leftRows.map Grid.ofRows
theorem box18909_14_gram27_left_eq : splitChild? row18909Orientation.signs box18909_14_gram27_run0 0 0 5 9 (-29517250020279) false = box18909_14_gram27_left := by decide +kernel

def box18909_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram27_run0 0 0 5 9 (-29517250020279) true).map Grid.toRows)
def box18909_14_gram27_right : Option (Grid 12) := box18909_14_gram27_rightRows.map Grid.ofRows
theorem box18909_14_gram27_right_eq : splitChild? row18909Orientation.signs box18909_14_gram27_run0 0 0 5 9 (-29517250020279) true = box18909_14_gram27_right := by decide +kernel

theorem box18909_14_gram57_run : box18909_14_gram25_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram25_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram25_right

def box18909_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram25_right 0 0 1 9 (86138926586426) false).map Grid.toRows)
def box18909_14_gram57_left : Option (Grid 12) := box18909_14_gram57_leftRows.map Grid.ofRows
theorem box18909_14_gram57_left_eq : splitChild? row18909Orientation.signs box18909_14_gram25_right 0 0 1 9 (86138926586426) false = box18909_14_gram57_left := by decide +kernel

def box18909_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram25_right 0 0 1 9 (86138926586426) true).map Grid.toRows)
def box18909_14_gram57_right : Option (Grid 12) := box18909_14_gram57_rightRows.map Grid.ofRows
theorem box18909_14_gram57_right_eq : splitChild? row18909Orientation.signs box18909_14_gram25_right 0 0 1 9 (86138926586426) true = box18909_14_gram57_right := by decide +kernel

theorem box18909_14_gram58_run : box18909_14_gram57_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram57_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram57_left

def box18909_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram57_left 0 0 3 9 (-65418877993256) false).map Grid.toRows)
def box18909_14_gram58_left : Option (Grid 12) := box18909_14_gram58_leftRows.map Grid.ofRows
theorem box18909_14_gram58_left_eq : splitChild? row18909Orientation.signs box18909_14_gram57_left 0 0 3 9 (-65418877993256) false = box18909_14_gram58_left := by decide +kernel

def box18909_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram57_left 0 0 3 9 (-65418877993256) true).map Grid.toRows)
def box18909_14_gram58_right : Option (Grid 12) := box18909_14_gram58_rightRows.map Grid.ofRows
theorem box18909_14_gram58_right_eq : splitChild? row18909Orientation.signs box18909_14_gram57_left 0 0 3 9 (-65418877993256) true = box18909_14_gram58_right := by decide +kernel

def box18909_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram58_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_14_gram59_run0 : Option (Grid 12) := box18909_14_gram59_run0Rows.map Grid.ofRows
theorem box18909_14_gram59_run0_eq : (box18909_14_gram58_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_14_gram59_run0 := by decide +kernel

theorem box18909_14_gram59_run : box18909_14_gram58_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_14_gram59_run0 :=
  box18909_14_gram59_run0_eq

def box18909_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram59_run0 0 0 5 9 (37609214688229) false).map Grid.toRows)
def box18909_14_gram59_left : Option (Grid 12) := box18909_14_gram59_leftRows.map Grid.ofRows
theorem box18909_14_gram59_left_eq : splitChild? row18909Orientation.signs box18909_14_gram59_run0 0 0 5 9 (37609214688229) false = box18909_14_gram59_left := by decide +kernel

def box18909_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram59_run0 0 0 5 9 (37609214688229) true).map Grid.toRows)
def box18909_14_gram59_right : Option (Grid 12) := box18909_14_gram59_rightRows.map Grid.ofRows
theorem box18909_14_gram59_right_eq : splitChild? row18909Orientation.signs box18909_14_gram59_run0 0 0 5 9 (37609214688229) true = box18909_14_gram59_right := by decide +kernel

theorem box18909_14_gram112_run : box18909_14_gram58_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram58_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram58_right

def box18909_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram58_right 0 0 5 9 (37609214688229) false).map Grid.toRows)
def box18909_14_gram112_left : Option (Grid 12) := box18909_14_gram112_leftRows.map Grid.ofRows
theorem box18909_14_gram112_left_eq : splitChild? row18909Orientation.signs box18909_14_gram58_right 0 0 5 9 (37609214688229) false = box18909_14_gram112_left := by decide +kernel

def box18909_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram58_right 0 0 5 9 (37609214688229) true).map Grid.toRows)
def box18909_14_gram112_right : Option (Grid 12) := box18909_14_gram112_rightRows.map Grid.ofRows
theorem box18909_14_gram112_right_eq : splitChild? row18909Orientation.signs box18909_14_gram58_right 0 0 5 9 (37609214688229) true = box18909_14_gram112_right := by decide +kernel

def box18909_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram0_right.bind (run row18909Orientation.signs 21 0x605250218230213032102153213032102153213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box18909_14_gram172_run0 : Option (Grid 12) := box18909_14_gram172_run0Rows.map Grid.ofRows
theorem box18909_14_gram172_run0_eq : (box18909_14_gram0_right.bind (run row18909Orientation.signs 21 0x605250218230213032102153213032102153213032102153213032102153213032102153213032102153)) = box18909_14_gram172_run0 := by decide +kernel

theorem box18909_14_gram172_run : box18909_14_gram0_right.bind (run row18909Orientation.signs 21 0x605250218230213032102153213032102153213032102153213032102153213032102153213032102153) = box18909_14_gram172_run0 :=
  box18909_14_gram172_run0_eq

def box18909_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram172_run0 0 0 3 9 (-119053892000608) false).map Grid.toRows)
def box18909_14_gram172_left : Option (Grid 12) := box18909_14_gram172_leftRows.map Grid.ofRows
theorem box18909_14_gram172_left_eq : splitChild? row18909Orientation.signs box18909_14_gram172_run0 0 0 3 9 (-119053892000608) false = box18909_14_gram172_left := by decide +kernel

def box18909_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram172_run0 0 0 3 9 (-119053892000608) true).map Grid.toRows)
def box18909_14_gram172_right : Option (Grid 12) := box18909_14_gram172_rightRows.map Grid.ofRows
theorem box18909_14_gram172_right_eq : splitChild? row18909Orientation.signs box18909_14_gram172_run0 0 0 3 9 (-119053892000608) true = box18909_14_gram172_right := by decide +kernel

theorem box18909_14_gram198_run : box18909_14_gram172_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram172_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram172_right

def box18909_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram172_right 0 0 5 9 (132895103601479) false).map Grid.toRows)
def box18909_14_gram198_left : Option (Grid 12) := box18909_14_gram198_leftRows.map Grid.ofRows
theorem box18909_14_gram198_left_eq : splitChild? row18909Orientation.signs box18909_14_gram172_right 0 0 5 9 (132895103601479) false = box18909_14_gram198_left := by decide +kernel

def box18909_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram172_right 0 0 5 9 (132895103601479) true).map Grid.toRows)
def box18909_14_gram198_right : Option (Grid 12) := box18909_14_gram198_rightRows.map Grid.ofRows
theorem box18909_14_gram198_right_eq : splitChild? row18909Orientation.signs box18909_14_gram172_right 0 0 5 9 (132895103601479) true = box18909_14_gram198_right := by decide +kernel

theorem box18909_14_gram199_run : box18909_14_gram198_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram198_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram198_left

def box18909_14_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram198_left 0 0 1 9 (86138926586426) false).map Grid.toRows)
def box18909_14_gram199_left : Option (Grid 12) := box18909_14_gram199_leftRows.map Grid.ofRows
theorem box18909_14_gram199_left_eq : splitChild? row18909Orientation.signs box18909_14_gram198_left 0 0 1 9 (86138926586426) false = box18909_14_gram199_left := by decide +kernel

def box18909_14_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram198_left 0 0 1 9 (86138926586426) true).map Grid.toRows)
def box18909_14_gram199_right : Option (Grid 12) := box18909_14_gram199_rightRows.map Grid.ofRows
theorem box18909_14_gram199_right_eq : splitChild? row18909Orientation.signs box18909_14_gram198_left 0 0 1 9 (86138926586426) true = box18909_14_gram199_right := by decide +kernel

theorem box18909_14_gram200_run : box18909_14_gram199_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram199_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram199_left

def box18909_14_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram199_left 0 0 3 9 (-73916127129659) false).map Grid.toRows)
def box18909_14_gram200_left : Option (Grid 12) := box18909_14_gram200_leftRows.map Grid.ofRows
theorem box18909_14_gram200_left_eq : splitChild? row18909Orientation.signs box18909_14_gram199_left 0 0 3 9 (-73916127129659) false = box18909_14_gram200_left := by decide +kernel

def box18909_14_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram199_left 0 0 3 9 (-73916127129659) true).map Grid.toRows)
def box18909_14_gram200_right : Option (Grid 12) := box18909_14_gram200_rightRows.map Grid.ofRows
theorem box18909_14_gram200_right_eq : splitChild? row18909Orientation.signs box18909_14_gram199_left 0 0 3 9 (-73916127129659) true = box18909_14_gram200_right := by decide +kernel

theorem box18909_14_gram201_run : box18909_14_gram200_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram200_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram200_left

def box18909_14_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram200_left 0 0 5 9 (102033775321981) false).map Grid.toRows)
def box18909_14_gram201_left : Option (Grid 12) := box18909_14_gram201_leftRows.map Grid.ofRows
theorem box18909_14_gram201_left_eq : splitChild? row18909Orientation.signs box18909_14_gram200_left 0 0 5 9 (102033775321981) false = box18909_14_gram201_left := by decide +kernel

def box18909_14_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram200_left 0 0 5 9 (102033775321981) true).map Grid.toRows)
def box18909_14_gram201_right : Option (Grid 12) := box18909_14_gram201_rightRows.map Grid.ofRows
theorem box18909_14_gram201_right_eq : splitChild? row18909Orientation.signs box18909_14_gram200_left 0 0 5 9 (102033775321981) true = box18909_14_gram201_right := by decide +kernel

def box18909_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram201_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_14_gram202_run0 : Option (Grid 12) := box18909_14_gram202_run0Rows.map Grid.ofRows
theorem box18909_14_gram202_run0_eq : (box18909_14_gram201_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_14_gram202_run0 := by decide +kernel

theorem box18909_14_gram202_run : box18909_14_gram201_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_14_gram202_run0 :=
  box18909_14_gram202_run0_eq

def box18909_14_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram202_run0 0 0 1 9 (57458644422568) false).map Grid.toRows)
def box18909_14_gram202_left : Option (Grid 12) := box18909_14_gram202_leftRows.map Grid.ofRows
theorem box18909_14_gram202_left_eq : splitChild? row18909Orientation.signs box18909_14_gram202_run0 0 0 1 9 (57458644422568) false = box18909_14_gram202_left := by decide +kernel

def box18909_14_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram202_run0 0 0 1 9 (57458644422568) true).map Grid.toRows)
def box18909_14_gram202_right : Option (Grid 12) := box18909_14_gram202_rightRows.map Grid.ofRows
theorem box18909_14_gram202_right_eq : splitChild? row18909Orientation.signs box18909_14_gram202_run0 0 0 1 9 (57458644422568) true = box18909_14_gram202_right := by decide +kernel

theorem box18909_14_gram231_run : box18909_14_gram201_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram201_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram201_right

def box18909_14_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram201_right 0 0 1 9 (57458644422568) false).map Grid.toRows)
def box18909_14_gram231_left : Option (Grid 12) := box18909_14_gram231_leftRows.map Grid.ofRows
theorem box18909_14_gram231_left_eq : splitChild? row18909Orientation.signs box18909_14_gram201_right 0 0 1 9 (57458644422568) false = box18909_14_gram231_left := by decide +kernel

def box18909_14_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram201_right 0 0 1 9 (57458644422568) true).map Grid.toRows)
def box18909_14_gram231_right : Option (Grid 12) := box18909_14_gram231_rightRows.map Grid.ofRows
theorem box18909_14_gram231_right_eq : splitChild? row18909Orientation.signs box18909_14_gram201_right 0 0 1 9 (57458644422568) true = box18909_14_gram231_right := by decide +kernel

def box18909_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram231_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_14_gram237_run0 : Option (Grid 12) := box18909_14_gram237_run0Rows.map Grid.ofRows
theorem box18909_14_gram237_run0_eq : (box18909_14_gram231_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_14_gram237_run0 := by decide +kernel

theorem box18909_14_gram237_run : box18909_14_gram231_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_14_gram237_run0 :=
  box18909_14_gram237_run0_eq

def box18909_14_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram237_run0 0 0 3 9 (-96485009565134) false).map Grid.toRows)
def box18909_14_gram237_left : Option (Grid 12) := box18909_14_gram237_leftRows.map Grid.ofRows
theorem box18909_14_gram237_left_eq : splitChild? row18909Orientation.signs box18909_14_gram237_run0 0 0 3 9 (-96485009565134) false = box18909_14_gram237_left := by decide +kernel

def box18909_14_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram237_run0 0 0 3 9 (-96485009565134) true).map Grid.toRows)
def box18909_14_gram237_right : Option (Grid 12) := box18909_14_gram237_rightRows.map Grid.ofRows
theorem box18909_14_gram237_right_eq : splitChild? row18909Orientation.signs box18909_14_gram237_run0 0 0 3 9 (-96485009565134) true = box18909_14_gram237_right := by decide +kernel

def box18909_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram199_right.bind (run row18909Orientation.signs 2 0x91744251))).map Grid.toRows)
def box18909_14_gram275_run0 : Option (Grid 12) := box18909_14_gram275_run0Rows.map Grid.ofRows
theorem box18909_14_gram275_run0_eq : (box18909_14_gram199_right.bind (run row18909Orientation.signs 2 0x91744251)) = box18909_14_gram275_run0 := by decide +kernel

theorem box18909_14_gram275_run : box18909_14_gram199_right.bind (run row18909Orientation.signs 2 0x91744251) = box18909_14_gram275_run0 :=
  box18909_14_gram275_run0_eq

def box18909_14_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram275_run0 0 0 3 9 (-73916127129659) false).map Grid.toRows)
def box18909_14_gram275_left : Option (Grid 12) := box18909_14_gram275_leftRows.map Grid.ofRows
theorem box18909_14_gram275_left_eq : splitChild? row18909Orientation.signs box18909_14_gram275_run0 0 0 3 9 (-73916127129659) false = box18909_14_gram275_left := by decide +kernel

def box18909_14_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram275_run0 0 0 3 9 (-73916127129659) true).map Grid.toRows)
def box18909_14_gram275_right : Option (Grid 12) := box18909_14_gram275_rightRows.map Grid.ofRows
theorem box18909_14_gram275_right_eq : splitChild? row18909Orientation.signs box18909_14_gram275_run0 0 0 3 9 (-73916127129659) true = box18909_14_gram275_right := by decide +kernel

theorem box18909_14_gram297_run : box18909_14_gram275_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram275_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram275_right

def box18909_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram275_right 0 0 5 9 (102033775321981) false).map Grid.toRows)
def box18909_14_gram297_left : Option (Grid 12) := box18909_14_gram297_leftRows.map Grid.ofRows
theorem box18909_14_gram297_left_eq : splitChild? row18909Orientation.signs box18909_14_gram275_right 0 0 5 9 (102033775321981) false = box18909_14_gram297_left := by decide +kernel

def box18909_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram275_right 0 0 5 9 (102033775321981) true).map Grid.toRows)
def box18909_14_gram297_right : Option (Grid 12) := box18909_14_gram297_rightRows.map Grid.ofRows
theorem box18909_14_gram297_right_eq : splitChild? row18909Orientation.signs box18909_14_gram275_right 0 0 5 9 (102033775321981) true = box18909_14_gram297_right := by decide +kernel

theorem box18909_14_gram315_run : box18909_14_gram297_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram297_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram297_right

def box18909_14_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram297_right 0 0 1 9 (111856970156419) false).map Grid.toRows)
def box18909_14_gram315_left : Option (Grid 12) := box18909_14_gram315_leftRows.map Grid.ofRows
theorem box18909_14_gram315_left_eq : splitChild? row18909Orientation.signs box18909_14_gram297_right 0 0 1 9 (111856970156419) false = box18909_14_gram315_left := by decide +kernel

def box18909_14_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram297_right 0 0 1 9 (111856970156419) true).map Grid.toRows)
def box18909_14_gram315_right : Option (Grid 12) := box18909_14_gram315_rightRows.map Grid.ofRows
theorem box18909_14_gram315_right_eq : splitChild? row18909Orientation.signs box18909_14_gram297_right 0 0 1 9 (111856970156419) true = box18909_14_gram315_right := by decide +kernel

theorem box18909_14_gram340_run : box18909_14_gram198_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram198_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram198_right

def box18909_14_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram198_right 0 0 1 9 (86138926586426) false).map Grid.toRows)
def box18909_14_gram340_left : Option (Grid 12) := box18909_14_gram340_leftRows.map Grid.ofRows
theorem box18909_14_gram340_left_eq : splitChild? row18909Orientation.signs box18909_14_gram198_right 0 0 1 9 (86138926586426) false = box18909_14_gram340_left := by decide +kernel

def box18909_14_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram198_right 0 0 1 9 (86138926586426) true).map Grid.toRows)
def box18909_14_gram340_right : Option (Grid 12) := box18909_14_gram340_rightRows.map Grid.ofRows
theorem box18909_14_gram340_right_eq : splitChild? row18909Orientation.signs box18909_14_gram198_right 0 0 1 9 (86138926586426) true = box18909_14_gram340_right := by decide +kernel

def box18909_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram340_right.bind (run row18909Orientation.signs 4 0x917474919174a971))).map Grid.toRows)
def box18909_14_gram352_run0 : Option (Grid 12) := box18909_14_gram352_run0Rows.map Grid.ofRows
theorem box18909_14_gram352_run0_eq : (box18909_14_gram340_right.bind (run row18909Orientation.signs 4 0x917474919174a971)) = box18909_14_gram352_run0 := by decide +kernel

theorem box18909_14_gram352_run : box18909_14_gram340_right.bind (run row18909Orientation.signs 4 0x917474919174a971) = box18909_14_gram352_run0 :=
  box18909_14_gram352_run0_eq

def box18909_14_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram352_run0 0 0 3 9 (-73916127129659) false).map Grid.toRows)
def box18909_14_gram352_left : Option (Grid 12) := box18909_14_gram352_leftRows.map Grid.ofRows
theorem box18909_14_gram352_left_eq : splitChild? row18909Orientation.signs box18909_14_gram352_run0 0 0 3 9 (-73916127129659) false = box18909_14_gram352_left := by decide +kernel

def box18909_14_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram352_run0 0 0 3 9 (-73916127129659) true).map Grid.toRows)
def box18909_14_gram352_right : Option (Grid 12) := box18909_14_gram352_rightRows.map Grid.ofRows
theorem box18909_14_gram352_right_eq : splitChild? row18909Orientation.signs box18909_14_gram352_run0 0 0 3 9 (-73916127129659) true = box18909_14_gram352_right := by decide +kernel

def box18909_14_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram352_right.bind (run row18909Orientation.signs 4 0x6152659292539532))).map Grid.toRows)
def box18909_14_gram366_run0 : Option (Grid 12) := box18909_14_gram366_run0Rows.map Grid.ofRows
theorem box18909_14_gram366_run0_eq : (box18909_14_gram352_right.bind (run row18909Orientation.signs 4 0x6152659292539532)) = box18909_14_gram366_run0 := by decide +kernel

theorem box18909_14_gram366_run : box18909_14_gram352_right.bind (run row18909Orientation.signs 4 0x6152659292539532) = box18909_14_gram366_run0 :=
  box18909_14_gram366_run0_eq

def box18909_14_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram366_run0 0 0 5 9 (161016747493192) false).map Grid.toRows)
def box18909_14_gram366_left : Option (Grid 12) := box18909_14_gram366_leftRows.map Grid.ofRows
theorem box18909_14_gram366_left_eq : splitChild? row18909Orientation.signs box18909_14_gram366_run0 0 0 5 9 (161016747493192) false = box18909_14_gram366_left := by decide +kernel

def box18909_14_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram366_run0 0 0 5 9 (161016747493192) true).map Grid.toRows)
def box18909_14_gram366_right : Option (Grid 12) := box18909_14_gram366_rightRows.map Grid.ofRows
theorem box18909_14_gram366_right_eq : splitChild? row18909Orientation.signs box18909_14_gram366_run0 0 0 5 9 (161016747493192) true = box18909_14_gram366_right := by decide +kernel

def box18909_14_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram366_left.bind (run row18909Orientation.signs 2 0x63959051))).map Grid.toRows)
def box18909_14_gram367_run0 : Option (Grid 12) := box18909_14_gram367_run0Rows.map Grid.ofRows
theorem box18909_14_gram367_run0_eq : (box18909_14_gram366_left.bind (run row18909Orientation.signs 2 0x63959051)) = box18909_14_gram367_run0 := by decide +kernel

theorem box18909_14_gram367_run : box18909_14_gram366_left.bind (run row18909Orientation.signs 2 0x63959051) = box18909_14_gram367_run0 :=
  box18909_14_gram367_run0_eq

def box18909_14_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram367_run0 0 0 1 9 (111856970156419) false).map Grid.toRows)
def box18909_14_gram367_left : Option (Grid 12) := box18909_14_gram367_leftRows.map Grid.ofRows
theorem box18909_14_gram367_left_eq : splitChild? row18909Orientation.signs box18909_14_gram367_run0 0 0 1 9 (111856970156419) false = box18909_14_gram367_left := by decide +kernel

def box18909_14_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram367_run0 0 0 1 9 (111856970156419) true).map Grid.toRows)
def box18909_14_gram367_right : Option (Grid 12) := box18909_14_gram367_rightRows.map Grid.ofRows
theorem box18909_14_gram367_right_eq : splitChild? row18909Orientation.signs box18909_14_gram367_run0 0 0 1 9 (111856970156419) true = box18909_14_gram367_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
