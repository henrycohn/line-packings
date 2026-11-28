module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box21995_11_start : Option (Grid 12) := box21995_11_startRows.map Grid.ofRows
theorem box21995_11_start_eq : (some (angleStart row21995Pattern row21995Cuts (207851678114774, 208221114021707))) = box21995_11_start := by decide +kernel

def box21995_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_start.bind (run row21995Orientation.signs 9 0x805150212130321071852153325121303210))).map Grid.toRows)
def box21995_11_gram0_run0 : Option (Grid 12) := box21995_11_gram0_run0Rows.map Grid.ofRows
theorem box21995_11_gram0_run0_eq : (box21995_11_start.bind (run row21995Orientation.signs 9 0x805150212130321071852153325121303210)) = box21995_11_gram0_run0 := by decide +kernel

theorem box21995_11_gram0_run : box21995_11_start.bind (run row21995Orientation.signs 9 0x805150212130321071852153325121303210) = box21995_11_gram0_run0 :=
  box21995_11_gram0_run0_eq

def box21995_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram0_run0 0 0 1 11 (115052523533644) false).map Grid.toRows)
def box21995_11_gram0_left : Option (Grid 12) := box21995_11_gram0_leftRows.map Grid.ofRows
theorem box21995_11_gram0_left_eq : splitChild? row21995Orientation.signs box21995_11_gram0_run0 0 0 1 11 (115052523533644) false = box21995_11_gram0_left := by decide +kernel

def box21995_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram0_run0 0 0 1 11 (115052523533644) true).map Grid.toRows)
def box21995_11_gram0_right : Option (Grid 12) := box21995_11_gram0_rightRows.map Grid.ofRows
theorem box21995_11_gram0_right_eq : splitChild? row21995Orientation.signs box21995_11_gram0_run0 0 0 1 11 (115052523533644) true = box21995_11_gram0_right := by decide +kernel

def box21995_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram0_left.bind (run row21995Orientation.signs 12 0x502121303210215321303210215321303210215332102153))).map Grid.toRows)
def box21995_11_gram1_run0 : Option (Grid 12) := box21995_11_gram1_run0Rows.map Grid.ofRows
theorem box21995_11_gram1_run0_eq : (box21995_11_gram0_left.bind (run row21995Orientation.signs 12 0x502121303210215321303210215321303210215332102153)) = box21995_11_gram1_run0 := by decide +kernel

theorem box21995_11_gram1_run : box21995_11_gram0_left.bind (run row21995Orientation.signs 12 0x502121303210215321303210215321303210215332102153) = box21995_11_gram1_run0 :=
  box21995_11_gram1_run0_eq

def box21995_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram1_run0 0 0 1 11 (70274246969371) false).map Grid.toRows)
def box21995_11_gram1_left : Option (Grid 12) := box21995_11_gram1_leftRows.map Grid.ofRows
theorem box21995_11_gram1_left_eq : splitChild? row21995Orientation.signs box21995_11_gram1_run0 0 0 1 11 (70274246969371) false = box21995_11_gram1_left := by decide +kernel

def box21995_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram1_run0 0 0 1 11 (70274246969371) true).map Grid.toRows)
def box21995_11_gram1_right : Option (Grid 12) := box21995_11_gram1_rightRows.map Grid.ofRows
theorem box21995_11_gram1_right_eq : splitChild? row21995Orientation.signs box21995_11_gram1_run0 0 0 1 11 (70274246969371) true = box21995_11_gram1_right := by decide +kernel

theorem box21995_11_gram2_run : box21995_11_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram1_left

def box21995_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram1_left 0 0 0 5 (165254104200589) false).map Grid.toRows)
def box21995_11_gram2_left : Option (Grid 12) := box21995_11_gram2_leftRows.map Grid.ofRows
theorem box21995_11_gram2_left_eq : splitChild? row21995Orientation.signs box21995_11_gram1_left 0 0 0 5 (165254104200589) false = box21995_11_gram2_left := by decide +kernel

def box21995_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram1_left 0 0 0 5 (165254104200589) true).map Grid.toRows)
def box21995_11_gram2_right : Option (Grid 12) := box21995_11_gram2_rightRows.map Grid.ofRows
theorem box21995_11_gram2_right_eq : splitChild? row21995Orientation.signs box21995_11_gram1_left 0 0 0 5 (165254104200589) true = box21995_11_gram2_right := by decide +kernel

def box21995_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram2_right.bind (run row21995Orientation.signs 2 0x70327385))).map Grid.toRows)
def box21995_11_gram4_run0 : Option (Grid 12) := box21995_11_gram4_run0Rows.map Grid.ofRows
theorem box21995_11_gram4_run0_eq : (box21995_11_gram2_right.bind (run row21995Orientation.signs 2 0x70327385)) = box21995_11_gram4_run0 := by decide +kernel

theorem box21995_11_gram4_run : box21995_11_gram2_right.bind (run row21995Orientation.signs 2 0x70327385) = box21995_11_gram4_run0 :=
  box21995_11_gram4_run0_eq

def box21995_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram4_run0 0 0 1 11 (47885108687234) false).map Grid.toRows)
def box21995_11_gram4_left : Option (Grid 12) := box21995_11_gram4_leftRows.map Grid.ofRows
theorem box21995_11_gram4_left_eq : splitChild? row21995Orientation.signs box21995_11_gram4_run0 0 0 1 11 (47885108687234) false = box21995_11_gram4_left := by decide +kernel

def box21995_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram4_run0 0 0 1 11 (47885108687234) true).map Grid.toRows)
def box21995_11_gram4_right : Option (Grid 12) := box21995_11_gram4_rightRows.map Grid.ofRows
theorem box21995_11_gram4_right_eq : splitChild? row21995Orientation.signs box21995_11_gram4_run0 0 0 1 11 (47885108687234) true = box21995_11_gram4_right := by decide +kernel

theorem box21995_11_gram12_run : box21995_11_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram4_right

def box21995_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram4_right 0 0 0 5 (186737609111148) false).map Grid.toRows)
def box21995_11_gram12_left : Option (Grid 12) := box21995_11_gram12_leftRows.map Grid.ofRows
theorem box21995_11_gram12_left_eq : splitChild? row21995Orientation.signs box21995_11_gram4_right 0 0 0 5 (186737609111148) false = box21995_11_gram12_left := by decide +kernel

def box21995_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram4_right 0 0 0 5 (186737609111148) true).map Grid.toRows)
def box21995_11_gram12_right : Option (Grid 12) := box21995_11_gram12_rightRows.map Grid.ofRows
theorem box21995_11_gram12_right_eq : splitChild? row21995Orientation.signs box21995_11_gram4_right 0 0 0 5 (186737609111148) true = box21995_11_gram12_right := by decide +kernel

theorem box21995_11_gram35_run : box21995_11_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram1_right

def box21995_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram1_right 0 0 0 5 (165254104200589) false).map Grid.toRows)
def box21995_11_gram35_left : Option (Grid 12) := box21995_11_gram35_leftRows.map Grid.ofRows
theorem box21995_11_gram35_left_eq : splitChild? row21995Orientation.signs box21995_11_gram1_right 0 0 0 5 (165254104200589) false = box21995_11_gram35_left := by decide +kernel

def box21995_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram1_right 0 0 0 5 (165254104200589) true).map Grid.toRows)
def box21995_11_gram35_right : Option (Grid 12) := box21995_11_gram35_rightRows.map Grid.ofRows
theorem box21995_11_gram35_right_eq : splitChild? row21995Orientation.signs box21995_11_gram1_right 0 0 0 5 (165254104200589) true = box21995_11_gram35_right := by decide +kernel

theorem box21995_11_gram37_run : box21995_11_gram35_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram35_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram35_right

def box21995_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram35_right 0 0 1 11 (92663385251507) false).map Grid.toRows)
def box21995_11_gram37_left : Option (Grid 12) := box21995_11_gram37_leftRows.map Grid.ofRows
theorem box21995_11_gram37_left_eq : splitChild? row21995Orientation.signs box21995_11_gram35_right 0 0 1 11 (92663385251507) false = box21995_11_gram37_left := by decide +kernel

def box21995_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram35_right 0 0 1 11 (92663385251507) true).map Grid.toRows)
def box21995_11_gram37_right : Option (Grid 12) := box21995_11_gram37_rightRows.map Grid.ofRows
theorem box21995_11_gram37_right_eq : splitChild? row21995Orientation.signs box21995_11_gram35_right 0 0 1 11 (92663385251507) true = box21995_11_gram37_right := by decide +kernel

theorem box21995_11_gram38_run : box21995_11_gram37_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram37_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram37_left

def box21995_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram37_left 0 0 0 5 (186737609111148) false).map Grid.toRows)
def box21995_11_gram38_left : Option (Grid 12) := box21995_11_gram38_leftRows.map Grid.ofRows
theorem box21995_11_gram38_left_eq : splitChild? row21995Orientation.signs box21995_11_gram37_left 0 0 0 5 (186737609111148) false = box21995_11_gram38_left := by decide +kernel

def box21995_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram37_left 0 0 0 5 (186737609111148) true).map Grid.toRows)
def box21995_11_gram38_right : Option (Grid 12) := box21995_11_gram38_rightRows.map Grid.ofRows
theorem box21995_11_gram38_right_eq : splitChild? row21995Orientation.signs box21995_11_gram37_left 0 0 0 5 (186737609111148) true = box21995_11_gram38_right := by decide +kernel

def box21995_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram38_left.bind (run row21995Orientation.signs 3 0x703232505310))).map Grid.toRows)
def box21995_11_gram39_run0 : Option (Grid 12) := box21995_11_gram39_run0Rows.map Grid.ofRows
theorem box21995_11_gram39_run0_eq : (box21995_11_gram38_left.bind (run row21995Orientation.signs 3 0x703232505310)) = box21995_11_gram39_run0 := by decide +kernel

theorem box21995_11_gram39_run : box21995_11_gram38_left.bind (run row21995Orientation.signs 3 0x703232505310) = box21995_11_gram39_run0 :=
  box21995_11_gram39_run0_eq

def box21995_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram39_run0 0 0 1 11 (81468816110439) false).map Grid.toRows)
def box21995_11_gram39_left : Option (Grid 12) := box21995_11_gram39_leftRows.map Grid.ofRows
theorem box21995_11_gram39_left_eq : splitChild? row21995Orientation.signs box21995_11_gram39_run0 0 0 1 11 (81468816110439) false = box21995_11_gram39_left := by decide +kernel

def box21995_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram39_run0 0 0 1 11 (81468816110439) true).map Grid.toRows)
def box21995_11_gram39_right : Option (Grid 12) := box21995_11_gram39_rightRows.map Grid.ofRows
theorem box21995_11_gram39_right_eq : splitChild? row21995Orientation.signs box21995_11_gram39_run0 0 0 1 11 (81468816110439) true = box21995_11_gram39_right := by decide +kernel

theorem box21995_11_gram55_run : box21995_11_gram39_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram39_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram39_right

def box21995_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram39_right 0 0 0 5 (175995856655868) false).map Grid.toRows)
def box21995_11_gram55_left : Option (Grid 12) := box21995_11_gram55_leftRows.map Grid.ofRows
theorem box21995_11_gram55_left_eq : splitChild? row21995Orientation.signs box21995_11_gram39_right 0 0 0 5 (175995856655868) false = box21995_11_gram55_left := by decide +kernel

def box21995_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram39_right 0 0 0 5 (175995856655868) true).map Grid.toRows)
def box21995_11_gram55_right : Option (Grid 12) := box21995_11_gram55_rightRows.map Grid.ofRows
theorem box21995_11_gram55_right_eq : splitChild? row21995Orientation.signs box21995_11_gram39_right 0 0 0 5 (175995856655868) true = box21995_11_gram55_right := by decide +kernel

theorem box21995_11_gram72_run : box21995_11_gram38_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram38_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram38_right

def box21995_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram38_right 0 0 1 11 (81468816110439) false).map Grid.toRows)
def box21995_11_gram72_left : Option (Grid 12) := box21995_11_gram72_leftRows.map Grid.ofRows
theorem box21995_11_gram72_left_eq : splitChild? row21995Orientation.signs box21995_11_gram38_right 0 0 1 11 (81468816110439) false = box21995_11_gram72_left := by decide +kernel

def box21995_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram38_right 0 0 1 11 (81468816110439) true).map Grid.toRows)
def box21995_11_gram72_right : Option (Grid 12) := box21995_11_gram72_rightRows.map Grid.ofRows
theorem box21995_11_gram72_right_eq : splitChild? row21995Orientation.signs box21995_11_gram38_right 0 0 1 11 (81468816110439) true = box21995_11_gram72_right := by decide +kernel

theorem box21995_11_gram101_run : box21995_11_gram37_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram37_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram37_right

def box21995_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram37_right 0 0 0 5 (186737609111148) false).map Grid.toRows)
def box21995_11_gram101_left : Option (Grid 12) := box21995_11_gram101_leftRows.map Grid.ofRows
theorem box21995_11_gram101_left_eq : splitChild? row21995Orientation.signs box21995_11_gram37_right 0 0 0 5 (186737609111148) false = box21995_11_gram101_left := by decide +kernel

def box21995_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram37_right 0 0 0 5 (186737609111148) true).map Grid.toRows)
def box21995_11_gram101_right : Option (Grid 12) := box21995_11_gram101_rightRows.map Grid.ofRows
theorem box21995_11_gram101_right_eq : splitChild? row21995Orientation.signs box21995_11_gram37_right 0 0 0 5 (186737609111148) true = box21995_11_gram101_right := by decide +kernel

def box21995_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram101_left.bind (run row21995Orientation.signs 1 0x7032))).map Grid.toRows)
def box21995_11_gram102_run0 : Option (Grid 12) := box21995_11_gram102_run0Rows.map Grid.ofRows
theorem box21995_11_gram102_run0_eq : (box21995_11_gram101_left.bind (run row21995Orientation.signs 1 0x7032)) = box21995_11_gram102_run0 := by decide +kernel

theorem box21995_11_gram102_run : box21995_11_gram101_left.bind (run row21995Orientation.signs 1 0x7032) = box21995_11_gram102_run0 :=
  box21995_11_gram102_run0_eq

def box21995_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram102_run0 0 0 1 11 (103857954392575) false).map Grid.toRows)
def box21995_11_gram102_left : Option (Grid 12) := box21995_11_gram102_leftRows.map Grid.ofRows
theorem box21995_11_gram102_left_eq : splitChild? row21995Orientation.signs box21995_11_gram102_run0 0 0 1 11 (103857954392575) false = box21995_11_gram102_left := by decide +kernel

def box21995_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram102_run0 0 0 1 11 (103857954392575) true).map Grid.toRows)
def box21995_11_gram102_right : Option (Grid 12) := box21995_11_gram102_rightRows.map Grid.ofRows
theorem box21995_11_gram102_right_eq : splitChild? row21995Orientation.signs box21995_11_gram102_run0 0 0 1 11 (103857954392575) true = box21995_11_gram102_right := by decide +kernel

theorem box21995_11_gram103_run : box21995_11_gram102_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram102_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram102_left

def box21995_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram102_left 0 0 0 5 (175995856655868) false).map Grid.toRows)
def box21995_11_gram103_left : Option (Grid 12) := box21995_11_gram103_leftRows.map Grid.ofRows
theorem box21995_11_gram103_left_eq : splitChild? row21995Orientation.signs box21995_11_gram102_left 0 0 0 5 (175995856655868) false = box21995_11_gram103_left := by decide +kernel

def box21995_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram102_left 0 0 0 5 (175995856655868) true).map Grid.toRows)
def box21995_11_gram103_right : Option (Grid 12) := box21995_11_gram103_rightRows.map Grid.ofRows
theorem box21995_11_gram103_right_eq : splitChild? row21995Orientation.signs box21995_11_gram102_left 0 0 0 5 (175995856655868) true = box21995_11_gram103_right := by decide +kernel

theorem box21995_11_gram126_run : box21995_11_gram102_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram102_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram102_right

def box21995_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram102_right 0 0 0 5 (175995856655868) false).map Grid.toRows)
def box21995_11_gram126_left : Option (Grid 12) := box21995_11_gram126_leftRows.map Grid.ofRows
theorem box21995_11_gram126_left_eq : splitChild? row21995Orientation.signs box21995_11_gram102_right 0 0 0 5 (175995856655868) false = box21995_11_gram126_left := by decide +kernel

def box21995_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram102_right 0 0 0 5 (175995856655868) true).map Grid.toRows)
def box21995_11_gram126_right : Option (Grid 12) := box21995_11_gram126_rightRows.map Grid.ofRows
theorem box21995_11_gram126_right_eq : splitChild? row21995Orientation.signs box21995_11_gram102_right 0 0 0 5 (175995856655868) true = box21995_11_gram126_right := by decide +kernel

theorem box21995_11_gram134_run : box21995_11_gram126_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram126_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram126_right

def box21995_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram126_right 0 0 1 11 (109455238963109) false).map Grid.toRows)
def box21995_11_gram134_left : Option (Grid 12) := box21995_11_gram134_leftRows.map Grid.ofRows
theorem box21995_11_gram134_left_eq : splitChild? row21995Orientation.signs box21995_11_gram126_right 0 0 1 11 (109455238963109) false = box21995_11_gram134_left := by decide +kernel

def box21995_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram126_right 0 0 1 11 (109455238963109) true).map Grid.toRows)
def box21995_11_gram134_right : Option (Grid 12) := box21995_11_gram134_rightRows.map Grid.ofRows
theorem box21995_11_gram134_right_eq : splitChild? row21995Orientation.signs box21995_11_gram126_right 0 0 1 11 (109455238963109) true = box21995_11_gram134_right := by decide +kernel

theorem box21995_11_gram149_run : box21995_11_gram101_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram101_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram101_right

def box21995_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram101_right 0 0 1 11 (103857954392575) false).map Grid.toRows)
def box21995_11_gram149_left : Option (Grid 12) := box21995_11_gram149_leftRows.map Grid.ofRows
theorem box21995_11_gram149_left_eq : splitChild? row21995Orientation.signs box21995_11_gram101_right 0 0 1 11 (103857954392575) false = box21995_11_gram149_left := by decide +kernel

def box21995_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram101_right 0 0 1 11 (103857954392575) true).map Grid.toRows)
def box21995_11_gram149_right : Option (Grid 12) := box21995_11_gram149_rightRows.map Grid.ofRows
theorem box21995_11_gram149_right_eq : splitChild? row21995Orientation.signs box21995_11_gram101_right 0 0 1 11 (103857954392575) true = box21995_11_gram149_right := by decide +kernel

theorem box21995_11_gram150_run : box21995_11_gram149_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram149_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram149_left

def box21995_11_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram149_left 0 0 0 5 (197479361566427) false).map Grid.toRows)
def box21995_11_gram150_left : Option (Grid 12) := box21995_11_gram150_leftRows.map Grid.ofRows
theorem box21995_11_gram150_left_eq : splitChild? row21995Orientation.signs box21995_11_gram149_left 0 0 0 5 (197479361566427) false = box21995_11_gram150_left := by decide +kernel

def box21995_11_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram149_left 0 0 0 5 (197479361566427) true).map Grid.toRows)
def box21995_11_gram150_right : Option (Grid 12) := box21995_11_gram150_rightRows.map Grid.ofRows
theorem box21995_11_gram150_right_eq : splitChild? row21995Orientation.signs box21995_11_gram149_left 0 0 0 5 (197479361566427) true = box21995_11_gram150_right := by decide +kernel

def box21995_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram149_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
def box21995_11_gram177_run0 : Option (Grid 12) := box21995_11_gram177_run0Rows.map Grid.ofRows
theorem box21995_11_gram177_run0_eq : (box21995_11_gram149_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_11_gram177_run0 := by decide +kernel

theorem box21995_11_gram177_run : box21995_11_gram149_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_11_gram177_run0 :=
  box21995_11_gram177_run0_eq

def box21995_11_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram177_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
def box21995_11_gram177_left : Option (Grid 12) := box21995_11_gram177_leftRows.map Grid.ofRows
theorem box21995_11_gram177_left_eq : splitChild? row21995Orientation.signs box21995_11_gram177_run0 0 0 0 5 (197479361566427) false = box21995_11_gram177_left := by decide +kernel

def box21995_11_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram177_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
def box21995_11_gram177_right : Option (Grid 12) := box21995_11_gram177_rightRows.map Grid.ofRows
theorem box21995_11_gram177_right_eq : splitChild? row21995Orientation.signs box21995_11_gram177_run0 0 0 0 5 (197479361566427) true = box21995_11_gram177_right := by decide +kernel

theorem box21995_11_gram178_run : box21995_11_gram177_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram177_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram177_left

def box21995_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram177_left 0 0 1 11 (109455238963109) false).map Grid.toRows)
def box21995_11_gram178_left : Option (Grid 12) := box21995_11_gram178_leftRows.map Grid.ofRows
theorem box21995_11_gram178_left_eq : splitChild? row21995Orientation.signs box21995_11_gram177_left 0 0 1 11 (109455238963109) false = box21995_11_gram178_left := by decide +kernel

def box21995_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram177_left 0 0 1 11 (109455238963109) true).map Grid.toRows)
def box21995_11_gram178_right : Option (Grid 12) := box21995_11_gram178_rightRows.map Grid.ofRows
theorem box21995_11_gram178_right_eq : splitChild? row21995Orientation.signs box21995_11_gram177_left 0 0 1 11 (109455238963109) true = box21995_11_gram178_right := by decide +kernel

def box21995_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram0_right.bind (run row21995Orientation.signs 13 0x502121303210215321303210215321303210215398b121303210))).map Grid.toRows)
def box21995_11_gram208_run0 : Option (Grid 12) := box21995_11_gram208_run0Rows.map Grid.ofRows
theorem box21995_11_gram208_run0_eq : (box21995_11_gram0_right.bind (run row21995Orientation.signs 13 0x502121303210215321303210215321303210215398b121303210)) = box21995_11_gram208_run0 := by decide +kernel

theorem box21995_11_gram208_run : box21995_11_gram0_right.bind (run row21995Orientation.signs 13 0x502121303210215321303210215321303210215398b121303210) = box21995_11_gram208_run0 :=
  box21995_11_gram208_run0_eq

def box21995_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram208_run0 0 0 1 11 (159830800097917) false).map Grid.toRows)
def box21995_11_gram208_left : Option (Grid 12) := box21995_11_gram208_leftRows.map Grid.ofRows
theorem box21995_11_gram208_left_eq : splitChild? row21995Orientation.signs box21995_11_gram208_run0 0 0 1 11 (159830800097917) false = box21995_11_gram208_left := by decide +kernel

def box21995_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram208_run0 0 0 1 11 (159830800097917) true).map Grid.toRows)
def box21995_11_gram208_right : Option (Grid 12) := box21995_11_gram208_rightRows.map Grid.ofRows
theorem box21995_11_gram208_right_eq : splitChild? row21995Orientation.signs box21995_11_gram208_run0 0 0 1 11 (159830800097917) true = box21995_11_gram208_right := by decide +kernel

theorem box21995_11_gram209_run : box21995_11_gram208_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram208_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram208_left

def box21995_11_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram208_left 0 0 0 5 (165254104200589) false).map Grid.toRows)
def box21995_11_gram209_left : Option (Grid 12) := box21995_11_gram209_leftRows.map Grid.ofRows
theorem box21995_11_gram209_left_eq : splitChild? row21995Orientation.signs box21995_11_gram208_left 0 0 0 5 (165254104200589) false = box21995_11_gram209_left := by decide +kernel

def box21995_11_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram208_left 0 0 0 5 (165254104200589) true).map Grid.toRows)
def box21995_11_gram209_right : Option (Grid 12) := box21995_11_gram209_rightRows.map Grid.ofRows
theorem box21995_11_gram209_right_eq : splitChild? row21995Orientation.signs box21995_11_gram208_left 0 0 0 5 (165254104200589) true = box21995_11_gram209_right := by decide +kernel

theorem box21995_11_gram211_run : box21995_11_gram209_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram209_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram209_right

def box21995_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram209_right 0 0 1 11 (137441661815780) false).map Grid.toRows)
def box21995_11_gram211_left : Option (Grid 12) := box21995_11_gram211_leftRows.map Grid.ofRows
theorem box21995_11_gram211_left_eq : splitChild? row21995Orientation.signs box21995_11_gram209_right 0 0 1 11 (137441661815780) false = box21995_11_gram211_left := by decide +kernel

def box21995_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram209_right 0 0 1 11 (137441661815780) true).map Grid.toRows)
def box21995_11_gram211_right : Option (Grid 12) := box21995_11_gram211_rightRows.map Grid.ofRows
theorem box21995_11_gram211_right_eq : splitChild? row21995Orientation.signs box21995_11_gram209_right 0 0 1 11 (137441661815780) true = box21995_11_gram211_right := by decide +kernel

theorem box21995_11_gram212_run : box21995_11_gram211_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram211_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram211_left

def box21995_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram211_left 0 0 0 5 (186737609111148) false).map Grid.toRows)
def box21995_11_gram212_left : Option (Grid 12) := box21995_11_gram212_leftRows.map Grid.ofRows
theorem box21995_11_gram212_left_eq : splitChild? row21995Orientation.signs box21995_11_gram211_left 0 0 0 5 (186737609111148) false = box21995_11_gram212_left := by decide +kernel

def box21995_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram211_left 0 0 0 5 (186737609111148) true).map Grid.toRows)
def box21995_11_gram212_right : Option (Grid 12) := box21995_11_gram212_rightRows.map Grid.ofRows
theorem box21995_11_gram212_right_eq : splitChild? row21995Orientation.signs box21995_11_gram211_left 0 0 0 5 (186737609111148) true = box21995_11_gram212_right := by decide +kernel

theorem box21995_11_gram213_run : box21995_11_gram212_left.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram212_left :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram212_left

def box21995_11_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram212_left 0 0 1 11 (126247092674712) false).map Grid.toRows)
def box21995_11_gram213_left : Option (Grid 12) := box21995_11_gram213_leftRows.map Grid.ofRows
theorem box21995_11_gram213_left_eq : splitChild? row21995Orientation.signs box21995_11_gram212_left 0 0 1 11 (126247092674712) false = box21995_11_gram213_left := by decide +kernel

def box21995_11_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram212_left 0 0 1 11 (126247092674712) true).map Grid.toRows)
def box21995_11_gram213_right : Option (Grid 12) := box21995_11_gram213_rightRows.map Grid.ofRows
theorem box21995_11_gram213_right_eq : splitChild? row21995Orientation.signs box21995_11_gram212_left 0 0 1 11 (126247092674712) true = box21995_11_gram213_right := by decide +kernel

theorem box21995_11_gram242_run : box21995_11_gram212_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram212_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram212_right

def box21995_11_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram212_right 0 0 1 11 (126247092674712) false).map Grid.toRows)
def box21995_11_gram242_left : Option (Grid 12) := box21995_11_gram242_leftRows.map Grid.ofRows
theorem box21995_11_gram242_left_eq : splitChild? row21995Orientation.signs box21995_11_gram212_right 0 0 1 11 (126247092674712) false = box21995_11_gram242_left := by decide +kernel

def box21995_11_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram212_right 0 0 1 11 (126247092674712) true).map Grid.toRows)
def box21995_11_gram242_right : Option (Grid 12) := box21995_11_gram242_rightRows.map Grid.ofRows
theorem box21995_11_gram242_right_eq : splitChild? row21995Orientation.signs box21995_11_gram212_right 0 0 1 11 (126247092674712) true = box21995_11_gram242_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
