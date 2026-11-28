module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box22839_11_start : Option (Grid 12) := box22839_11_startRows.map Grid.ofRows
theorem box22839_11_start_eq : (some (angleStart row22839Pattern row22839Cuts (207851678114774, 208221114021707))) = box22839_11_start := by decide +kernel

def box22839_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_start.bind (run row22839Orientation.signs 15 0x80515031502164902130321064a9b3a92153857153717351853121303210))).map Grid.toRows)
def box22839_11_gram0_run0 : Option (Grid 12) := box22839_11_gram0_run0Rows.map Grid.ofRows
theorem box22839_11_gram0_run0_eq : (box22839_11_start.bind (run row22839Orientation.signs 15 0x80515031502164902130321064a9b3a92153857153717351853121303210)) = box22839_11_gram0_run0 := by decide +kernel

theorem box22839_11_gram0_run : box22839_11_start.bind (run row22839Orientation.signs 15 0x80515031502164902130321064a9b3a92153857153717351853121303210) = box22839_11_gram0_run0 :=
  box22839_11_gram0_run0_eq

def box22839_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram0_run0 0 0 4 5 (115842285743861) false).map Grid.toRows)
def box22839_11_gram0_left : Option (Grid 12) := box22839_11_gram0_leftRows.map Grid.ofRows
theorem box22839_11_gram0_left_eq : splitChild? row22839Orientation.signs box22839_11_gram0_run0 0 0 4 5 (115842285743861) false = box22839_11_gram0_left := by decide +kernel

def box22839_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram0_run0 0 0 4 5 (115842285743861) true).map Grid.toRows)
def box22839_11_gram0_right : Option (Grid 12) := box22839_11_gram0_rightRows.map Grid.ofRows
theorem box22839_11_gram0_right_eq : splitChild? row22839Orientation.signs box22839_11_gram0_run0 0 0 4 5 (115842285743861) true = box22839_11_gram0_right := by decide +kernel

def box22839_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram0_left.bind (run row22839Orientation.signs 16 0x213032102153213032102153213032102153213032102153a743435195413210))).map Grid.toRows)
def box22839_11_gram1_run0 : Option (Grid 12) := box22839_11_gram1_run0Rows.map Grid.ofRows
theorem box22839_11_gram1_run0_eq : (box22839_11_gram0_left.bind (run row22839Orientation.signs 16 0x213032102153213032102153213032102153213032102153a743435195413210)) = box22839_11_gram1_run0 := by decide +kernel

theorem box22839_11_gram1_run : box22839_11_gram0_left.bind (run row22839Orientation.signs 16 0x213032102153213032102153213032102153213032102153a743435195413210) = box22839_11_gram1_run0 :=
  box22839_11_gram1_run0_eq

def box22839_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram1_run0 0 0 4 5 (72733187333311) false).map Grid.toRows)
def box22839_11_gram1_left : Option (Grid 12) := box22839_11_gram1_leftRows.map Grid.ofRows
theorem box22839_11_gram1_left_eq : splitChild? row22839Orientation.signs box22839_11_gram1_run0 0 0 4 5 (72733187333311) false = box22839_11_gram1_left := by decide +kernel

def box22839_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram1_run0 0 0 4 5 (72733187333311) true).map Grid.toRows)
def box22839_11_gram1_right : Option (Grid 12) := box22839_11_gram1_rightRows.map Grid.ofRows
theorem box22839_11_gram1_right_eq : splitChild? row22839Orientation.signs box22839_11_gram1_run0 0 0 4 5 (72733187333311) true = box22839_11_gram1_right := by decide +kernel

theorem box22839_11_gram11_run : box22839_11_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_11_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_11_gram1_right

def box22839_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram1_right 0 0 0 5 (171973061526451) false).map Grid.toRows)
def box22839_11_gram11_left : Option (Grid 12) := box22839_11_gram11_leftRows.map Grid.ofRows
theorem box22839_11_gram11_left_eq : splitChild? row22839Orientation.signs box22839_11_gram1_right 0 0 0 5 (171973061526451) false = box22839_11_gram11_left := by decide +kernel

def box22839_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram1_right 0 0 0 5 (171973061526451) true).map Grid.toRows)
def box22839_11_gram11_right : Option (Grid 12) := box22839_11_gram11_rightRows.map Grid.ofRows
theorem box22839_11_gram11_right_eq : splitChild? row22839Orientation.signs box22839_11_gram1_right 0 0 0 5 (171973061526451) true = box22839_11_gram11_right := by decide +kernel

def box22839_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram0_right.bind (run row22839Orientation.signs 17 0x21303210548721538430213032104375215375324390213032102153213032102153))).map Grid.toRows)
def box22839_11_gram44_run0 : Option (Grid 12) := box22839_11_gram44_run0Rows.map Grid.ofRows
theorem box22839_11_gram44_run0_eq : (box22839_11_gram0_right.bind (run row22839Orientation.signs 17 0x21303210548721538430213032104375215375324390213032102153213032102153)) = box22839_11_gram44_run0 := by decide +kernel

theorem box22839_11_gram44_run : box22839_11_gram0_right.bind (run row22839Orientation.signs 17 0x21303210548721538430213032104375215375324390213032102153213032102153) = box22839_11_gram44_run0 :=
  box22839_11_gram44_run0_eq

def box22839_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram44_run0 0 0 4 5 (155610097269169) false).map Grid.toRows)
def box22839_11_gram44_left : Option (Grid 12) := box22839_11_gram44_leftRows.map Grid.ofRows
theorem box22839_11_gram44_left_eq : splitChild? row22839Orientation.signs box22839_11_gram44_run0 0 0 4 5 (155610097269169) false = box22839_11_gram44_left := by decide +kernel

def box22839_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram44_run0 0 0 4 5 (155610097269169) true).map Grid.toRows)
def box22839_11_gram44_right : Option (Grid 12) := box22839_11_gram44_rightRows.map Grid.ofRows
theorem box22839_11_gram44_right_eq : splitChild? row22839Orientation.signs box22839_11_gram44_run0 0 0 4 5 (155610097269169) true = box22839_11_gram44_right := by decide +kernel

def box22839_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram44_left.bind (run row22839Orientation.signs 2 0x40519541))).map Grid.toRows)
def box22839_11_gram45_run0 : Option (Grid 12) := box22839_11_gram45_run0Rows.map Grid.ofRows
theorem box22839_11_gram45_run0_eq : (box22839_11_gram44_left.bind (run row22839Orientation.signs 2 0x40519541)) = box22839_11_gram45_run0 := by decide +kernel

theorem box22839_11_gram45_run : box22839_11_gram44_left.bind (run row22839Orientation.signs 2 0x40519541) = box22839_11_gram45_run0 :=
  box22839_11_gram45_run0_eq

def box22839_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram45_run0 0 0 0 5 (171973061526451) false).map Grid.toRows)
def box22839_11_gram45_left : Option (Grid 12) := box22839_11_gram45_leftRows.map Grid.ofRows
theorem box22839_11_gram45_left_eq : splitChild? row22839Orientation.signs box22839_11_gram45_run0 0 0 0 5 (171973061526451) false = box22839_11_gram45_left := by decide +kernel

def box22839_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram45_run0 0 0 0 5 (171973061526451) true).map Grid.toRows)
def box22839_11_gram45_right : Option (Grid 12) := box22839_11_gram45_rightRows.map Grid.ofRows
theorem box22839_11_gram45_right_eq : splitChild? row22839Orientation.signs box22839_11_gram45_run0 0 0 0 5 (171973061526451) true = box22839_11_gram45_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
