module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box20987_11_start : Option (Grid 12) := box20987_11_startRows.map Grid.ofRows
theorem box20987_11_start_eq : (some (angleStart row20987Pattern row20987Cuts (207851678114774, 208221114021707))) = box20987_11_start := by decide +kernel

def box20987_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_start.bind (run row20987Orientation.signs 6 0xb47565435471853163406310))).map Grid.toRows)
def box20987_11_gram0_run0 : Option (Grid 12) := box20987_11_gram0_run0Rows.map Grid.ofRows
theorem box20987_11_gram0_run0_eq : (box20987_11_start.bind (run row20987Orientation.signs 6 0xb47565435471853163406310)) = box20987_11_gram0_run0 := by decide +kernel

theorem box20987_11_gram0_run : box20987_11_start.bind (run row20987Orientation.signs 6 0xb47565435471853163406310) = box20987_11_gram0_run0 :=
  box20987_11_gram0_run0_eq

def box20987_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram0_run0 0 0 0 11 (69981236944334) false).map Grid.toRows)
def box20987_11_gram0_left : Option (Grid 12) := box20987_11_gram0_leftRows.map Grid.ofRows
theorem box20987_11_gram0_left_eq : splitChild? row20987Orientation.signs box20987_11_gram0_run0 0 0 0 11 (69981236944334) false = box20987_11_gram0_left := by decide +kernel

def box20987_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram0_run0 0 0 0 11 (69981236944334) true).map Grid.toRows)
def box20987_11_gram0_right : Option (Grid 12) := box20987_11_gram0_rightRows.map Grid.ofRows
theorem box20987_11_gram0_right_eq : splitChild? row20987Orientation.signs box20987_11_gram0_run0 0 0 0 11 (69981236944334) true = box20987_11_gram0_right := by decide +kernel

def box20987_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram0_right.bind (run row20987Orientation.signs 16 0x5021213032102153213032102153703221303210215321303210215321303210))).map Grid.toRows)
def box20987_11_gram16_run0 : Option (Grid 12) := box20987_11_gram16_run0Rows.map Grid.ofRows
theorem box20987_11_gram16_run0_eq : (box20987_11_gram0_right.bind (run row20987Orientation.signs 16 0x5021213032102153213032102153703221303210215321303210215321303210)) = box20987_11_gram16_run0 := by decide +kernel

theorem box20987_11_gram16_run : box20987_11_gram0_right.bind (run row20987Orientation.signs 16 0x5021213032102153213032102153703221303210215321303210215321303210) = box20987_11_gram16_run0 :=
  box20987_11_gram16_run0_eq

def box20987_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram16_run0 0 0 0 11 (139101175483020) false).map Grid.toRows)
def box20987_11_gram16_left : Option (Grid 12) := box20987_11_gram16_leftRows.map Grid.ofRows
theorem box20987_11_gram16_left_eq : splitChild? row20987Orientation.signs box20987_11_gram16_run0 0 0 0 11 (139101175483020) false = box20987_11_gram16_left := by decide +kernel

def box20987_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram16_run0 0 0 0 11 (139101175483020) true).map Grid.toRows)
def box20987_11_gram16_right : Option (Grid 12) := box20987_11_gram16_rightRows.map Grid.ofRows
theorem box20987_11_gram16_right_eq : splitChild? row20987Orientation.signs box20987_11_gram16_run0 0 0 0 11 (139101175483020) true = box20987_11_gram16_right := by decide +kernel

theorem box20987_11_gram17_run : box20987_11_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_11_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_11_gram16_left

def box20987_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram16_left 0 0 0 7 (79807585442340) false).map Grid.toRows)
def box20987_11_gram17_left : Option (Grid 12) := box20987_11_gram17_leftRows.map Grid.ofRows
theorem box20987_11_gram17_left_eq : splitChild? row20987Orientation.signs box20987_11_gram16_left 0 0 0 7 (79807585442340) false = box20987_11_gram17_left := by decide +kernel

def box20987_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram16_left 0 0 0 7 (79807585442340) true).map Grid.toRows)
def box20987_11_gram17_right : Option (Grid 12) := box20987_11_gram17_rightRows.map Grid.ofRows
theorem box20987_11_gram17_right_eq : splitChild? row20987Orientation.signs box20987_11_gram16_left 0 0 0 7 (79807585442340) true = box20987_11_gram17_right := by decide +kernel

def box20987_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram17_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_11_gram19_run0 : Option (Grid 12) := box20987_11_gram19_run0Rows.map Grid.ofRows
theorem box20987_11_gram19_run0_eq : (box20987_11_gram17_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_11_gram19_run0 := by decide +kernel

theorem box20987_11_gram19_run : box20987_11_gram17_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_11_gram19_run0 :=
  box20987_11_gram19_run0_eq

def box20987_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram19_run0 0 0 0 11 (104541206213677) false).map Grid.toRows)
def box20987_11_gram19_left : Option (Grid 12) := box20987_11_gram19_leftRows.map Grid.ofRows
theorem box20987_11_gram19_left_eq : splitChild? row20987Orientation.signs box20987_11_gram19_run0 0 0 0 11 (104541206213677) false = box20987_11_gram19_left := by decide +kernel

def box20987_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram19_run0 0 0 0 11 (104541206213677) true).map Grid.toRows)
def box20987_11_gram19_right : Option (Grid 12) := box20987_11_gram19_rightRows.map Grid.ofRows
theorem box20987_11_gram19_right_eq : splitChild? row20987Orientation.signs box20987_11_gram19_run0 0 0 0 11 (104541206213677) true = box20987_11_gram19_right := by decide +kernel

theorem box20987_11_gram38_run : box20987_11_gram16_right.bind (run row20987Orientation.signs 0 0x0) = box20987_11_gram16_right :=
  run_from_zero row20987Orientation.signs 0 box20987_11_gram16_right

def box20987_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram16_right 0 0 0 7 (79807585442340) false).map Grid.toRows)
def box20987_11_gram38_left : Option (Grid 12) := box20987_11_gram38_leftRows.map Grid.ofRows
theorem box20987_11_gram38_left_eq : splitChild? row20987Orientation.signs box20987_11_gram16_right 0 0 0 7 (79807585442340) false = box20987_11_gram38_left := by decide +kernel

def box20987_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram16_right 0 0 0 7 (79807585442340) true).map Grid.toRows)
def box20987_11_gram38_right : Option (Grid 12) := box20987_11_gram38_rightRows.map Grid.ofRows
theorem box20987_11_gram38_right_eq : splitChild? row20987Orientation.signs box20987_11_gram16_right 0 0 0 7 (79807585442340) true = box20987_11_gram38_right := by decide +kernel

def box20987_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram38_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_11_gram40_run0 : Option (Grid 12) := box20987_11_gram40_run0Rows.map Grid.ofRows
theorem box20987_11_gram40_run0_eq : (box20987_11_gram38_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_11_gram40_run0 := by decide +kernel

theorem box20987_11_gram40_run : box20987_11_gram38_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_11_gram40_run0 :=
  box20987_11_gram40_run0_eq

def box20987_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram40_run0 0 0 0 11 (173661144752363) false).map Grid.toRows)
def box20987_11_gram40_left : Option (Grid 12) := box20987_11_gram40_leftRows.map Grid.ofRows
theorem box20987_11_gram40_left_eq : splitChild? row20987Orientation.signs box20987_11_gram40_run0 0 0 0 11 (173661144752363) false = box20987_11_gram40_left := by decide +kernel

def box20987_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram40_run0 0 0 0 11 (173661144752363) true).map Grid.toRows)
def box20987_11_gram40_right : Option (Grid 12) := box20987_11_gram40_rightRows.map Grid.ofRows
theorem box20987_11_gram40_right_eq : splitChild? row20987Orientation.signs box20987_11_gram40_run0 0 0 0 11 (173661144752363) true = box20987_11_gram40_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
