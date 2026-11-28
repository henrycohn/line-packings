module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box22839_15_start : Option (Grid 12) := box22839_15_startRows.map Grid.ofRows
theorem box22839_15_start_eq : (some (angleStart row22839Pattern row22839Cuts (209329421742506, 209698857649439))) = box22839_15_start := by decide +kernel

def box22839_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_start.bind (run row22839Orientation.signs 13 0x503150212130321064a9b3a9a093215385715371735185312130))).map Grid.toRows)
def box22839_15_gram0_run0 : Option (Grid 12) := box22839_15_gram0_run0Rows.map Grid.ofRows
theorem box22839_15_gram0_run0_eq : (box22839_15_start.bind (run row22839Orientation.signs 13 0x503150212130321064a9b3a9a093215385715371735185312130)) = box22839_15_gram0_run0 := by decide +kernel

theorem box22839_15_gram0_run : box22839_15_start.bind (run row22839Orientation.signs 13 0x503150212130321064a9b3a9a093215385715371735185312130) = box22839_15_gram0_run0 :=
  box22839_15_gram0_run0_eq

def box22839_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram0_run0 0 0 4 5 (110502101559669) false).map Grid.toRows)
def box22839_15_gram0_left : Option (Grid 12) := box22839_15_gram0_leftRows.map Grid.ofRows
theorem box22839_15_gram0_left_eq : splitChild? row22839Orientation.signs box22839_15_gram0_run0 0 0 4 5 (110502101559669) false = box22839_15_gram0_left := by decide +kernel

def box22839_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram0_run0 0 0 4 5 (110502101559669) true).map Grid.toRows)
def box22839_15_gram0_right : Option (Grid 12) := box22839_15_gram0_rightRows.map Grid.ofRows
theorem box22839_15_gram0_right_eq : splitChild? row22839Orientation.signs box22839_15_gram0_run0 0 0 4 5 (110502101559669) true = box22839_15_gram0_right := by decide +kernel

def box22839_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram0_left.bind (run row22839Orientation.signs 11 0x21303210a5872153213032102153a743435195413210))).map Grid.toRows)
def box22839_15_gram1_run0 : Option (Grid 12) := box22839_15_gram1_run0Rows.map Grid.ofRows
theorem box22839_15_gram1_run0_eq : (box22839_15_gram0_left.bind (run row22839Orientation.signs 11 0x21303210a5872153213032102153a743435195413210)) = box22839_15_gram1_run0 := by decide +kernel

theorem box22839_15_gram1_run : box22839_15_gram0_left.bind (run row22839Orientation.signs 11 0x21303210a5872153213032102153a743435195413210) = box22839_15_gram1_run0 :=
  box22839_15_gram1_run0_eq

def box22839_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram1_run0 0 0 4 5 (72127992568280) false).map Grid.toRows)
def box22839_15_gram1_left : Option (Grid 12) := box22839_15_gram1_leftRows.map Grid.ofRows
theorem box22839_15_gram1_left_eq : splitChild? row22839Orientation.signs box22839_15_gram1_run0 0 0 4 5 (72127992568280) false = box22839_15_gram1_left := by decide +kernel

def box22839_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram1_run0 0 0 4 5 (72127992568280) true).map Grid.toRows)
def box22839_15_gram1_right : Option (Grid 12) := box22839_15_gram1_rightRows.map Grid.ofRows
theorem box22839_15_gram1_right_eq : splitChild? row22839Orientation.signs box22839_15_gram1_run0 0 0 4 5 (72127992568280) true = box22839_15_gram1_right := by decide +kernel

theorem box22839_15_gram7_run : box22839_15_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram1_right

def box22839_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram1_right 0 0 0 5 (181427897104867) false).map Grid.toRows)
def box22839_15_gram7_left : Option (Grid 12) := box22839_15_gram7_leftRows.map Grid.ofRows
theorem box22839_15_gram7_left_eq : splitChild? row22839Orientation.signs box22839_15_gram1_right 0 0 0 5 (181427897104867) false = box22839_15_gram7_left := by decide +kernel

def box22839_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram1_right 0 0 0 5 (181427897104867) true).map Grid.toRows)
def box22839_15_gram7_right : Option (Grid 12) := box22839_15_gram7_rightRows.map Grid.ofRows
theorem box22839_15_gram7_right_eq : splitChild? row22839Orientation.signs box22839_15_gram1_right 0 0 0 5 (181427897104867) true = box22839_15_gram7_right := by decide +kernel

theorem box22839_15_gram11_run : box22839_15_gram7_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram7_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram7_right

def box22839_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram7_right 0 0 4 5 (91315047063974) false).map Grid.toRows)
def box22839_15_gram11_left : Option (Grid 12) := box22839_15_gram11_leftRows.map Grid.ofRows
theorem box22839_15_gram11_left_eq : splitChild? row22839Orientation.signs box22839_15_gram7_right 0 0 4 5 (91315047063974) false = box22839_15_gram11_left := by decide +kernel

def box22839_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram7_right 0 0 4 5 (91315047063974) true).map Grid.toRows)
def box22839_15_gram11_right : Option (Grid 12) := box22839_15_gram11_rightRows.map Grid.ofRows
theorem box22839_15_gram11_right_eq : splitChild? row22839Orientation.signs box22839_15_gram7_right 0 0 4 5 (91315047063974) true = box22839_15_gram11_right := by decide +kernel

def box22839_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram0_right.bind (run row22839Orientation.signs 6 0x437575323210215321303210))).map Grid.toRows)
def box22839_15_gram42_run0 : Option (Grid 12) := box22839_15_gram42_run0Rows.map Grid.ofRows
theorem box22839_15_gram42_run0_eq : (box22839_15_gram0_right.bind (run row22839Orientation.signs 6 0x437575323210215321303210)) = box22839_15_gram42_run0 := by decide +kernel

theorem box22839_15_gram42_run : box22839_15_gram0_right.bind (run row22839Orientation.signs 6 0x437575323210215321303210) = box22839_15_gram42_run0 :=
  box22839_15_gram42_run0_eq

def box22839_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram42_run0 0 0 4 5 (144903180253703) false).map Grid.toRows)
def box22839_15_gram42_left : Option (Grid 12) := box22839_15_gram42_leftRows.map Grid.ofRows
theorem box22839_15_gram42_left_eq : splitChild? row22839Orientation.signs box22839_15_gram42_run0 0 0 4 5 (144903180253703) false = box22839_15_gram42_left := by decide +kernel

def box22839_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram42_run0 0 0 4 5 (144903180253703) true).map Grid.toRows)
def box22839_15_gram42_right : Option (Grid 12) := box22839_15_gram42_rightRows.map Grid.ofRows
theorem box22839_15_gram42_right_eq : splitChild? row22839Orientation.signs box22839_15_gram42_run0 0 0 4 5 (144903180253703) true = box22839_15_gram42_right := by decide +kernel

def box22839_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_15_gram42_left.bind (run row22839Orientation.signs 3 0x649040519541))).map Grid.toRows)
def box22839_15_gram43_run0 : Option (Grid 12) := box22839_15_gram43_run0Rows.map Grid.ofRows
theorem box22839_15_gram43_run0_eq : (box22839_15_gram42_left.bind (run row22839Orientation.signs 3 0x649040519541)) = box22839_15_gram43_run0 := by decide +kernel

theorem box22839_15_gram43_run : box22839_15_gram42_left.bind (run row22839Orientation.signs 3 0x649040519541) = box22839_15_gram43_run0 :=
  box22839_15_gram43_run0_eq

def box22839_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram43_run0 0 0 0 5 (181427897104867) false).map Grid.toRows)
def box22839_15_gram43_left : Option (Grid 12) := box22839_15_gram43_leftRows.map Grid.ofRows
theorem box22839_15_gram43_left_eq : splitChild? row22839Orientation.signs box22839_15_gram43_run0 0 0 0 5 (181427897104867) false = box22839_15_gram43_left := by decide +kernel

def box22839_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram43_run0 0 0 0 5 (181427897104867) true).map Grid.toRows)
def box22839_15_gram43_right : Option (Grid 12) := box22839_15_gram43_rightRows.map Grid.ofRows
theorem box22839_15_gram43_right_eq : splitChild? row22839Orientation.signs box22839_15_gram43_run0 0 0 0 5 (181427897104867) true = box22839_15_gram43_right := by decide +kernel

theorem box22839_15_gram47_run : box22839_15_gram43_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram43_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram43_right

def box22839_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram43_right 0 0 4 5 (127702640906686) false).map Grid.toRows)
def box22839_15_gram47_left : Option (Grid 12) := box22839_15_gram47_leftRows.map Grid.ofRows
theorem box22839_15_gram47_left_eq : splitChild? row22839Orientation.signs box22839_15_gram43_right 0 0 4 5 (127702640906686) false = box22839_15_gram47_left := by decide +kernel

def box22839_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram43_right 0 0 4 5 (127702640906686) true).map Grid.toRows)
def box22839_15_gram47_right : Option (Grid 12) := box22839_15_gram47_rightRows.map Grid.ofRows
theorem box22839_15_gram47_right_eq : splitChild? row22839Orientation.signs box22839_15_gram43_right 0 0 4 5 (127702640906686) true = box22839_15_gram47_right := by decide +kernel

theorem box22839_15_gram48_run : box22839_15_gram47_left.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram47_left :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram47_left

def box22839_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram47_left 0 0 0 5 (195563377377153) false).map Grid.toRows)
def box22839_15_gram48_left : Option (Grid 12) := box22839_15_gram48_leftRows.map Grid.ofRows
theorem box22839_15_gram48_left_eq : splitChild? row22839Orientation.signs box22839_15_gram47_left 0 0 0 5 (195563377377153) false = box22839_15_gram48_left := by decide +kernel

def box22839_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram47_left 0 0 0 5 (195563377377153) true).map Grid.toRows)
def box22839_15_gram48_right : Option (Grid 12) := box22839_15_gram48_rightRows.map Grid.ofRows
theorem box22839_15_gram48_right_eq : splitChild? row22839Orientation.signs box22839_15_gram47_left 0 0 0 5 (195563377377153) true = box22839_15_gram48_right := by decide +kernel

theorem box22839_15_gram60_run : box22839_15_gram48_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram48_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram48_right

def box22839_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram48_right 0 0 4 5 (119102371233177) false).map Grid.toRows)
def box22839_15_gram60_left : Option (Grid 12) := box22839_15_gram60_leftRows.map Grid.ofRows
theorem box22839_15_gram60_left_eq : splitChild? row22839Orientation.signs box22839_15_gram48_right 0 0 4 5 (119102371233177) false = box22839_15_gram60_left := by decide +kernel

def box22839_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram48_right 0 0 4 5 (119102371233177) true).map Grid.toRows)
def box22839_15_gram60_right : Option (Grid 12) := box22839_15_gram60_rightRows.map Grid.ofRows
theorem box22839_15_gram60_right_eq : splitChild? row22839Orientation.signs box22839_15_gram48_right 0 0 4 5 (119102371233177) true = box22839_15_gram60_right := by decide +kernel

theorem box22839_15_gram87_run : box22839_15_gram47_right.bind (run row22839Orientation.signs 0 0x0) = box22839_15_gram47_right :=
  run_from_zero row22839Orientation.signs 0 box22839_15_gram47_right

def box22839_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram47_right 0 0 0 5 (195563377377153) false).map Grid.toRows)
def box22839_15_gram87_left : Option (Grid 12) := box22839_15_gram87_leftRows.map Grid.ofRows
theorem box22839_15_gram87_left_eq : splitChild? row22839Orientation.signs box22839_15_gram47_right 0 0 0 5 (195563377377153) false = box22839_15_gram87_left := by decide +kernel

def box22839_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_15_gram47_right 0 0 0 5 (195563377377153) true).map Grid.toRows)
def box22839_15_gram87_right : Option (Grid 12) := box22839_15_gram87_rightRows.map Grid.ofRows
theorem box22839_15_gram87_right_eq : splitChild? row22839Orientation.signs box22839_15_gram47_right 0 0 0 5 (195563377377153) true = box22839_15_gram87_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
