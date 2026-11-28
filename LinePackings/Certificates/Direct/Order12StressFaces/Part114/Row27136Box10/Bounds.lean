module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27136_10_start : Option (Grid 12) := box27136_10_startRows.map Grid.ofRows
theorem box27136_10_start_eq : (some (angleStart row27136Pattern row27136Cuts (207482242207841, 207851678114774))) = box27136_10_start := by decide +kernel

def box27136_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_start.bind (run row27136Orientation.signs 18 0x2130321092767692213032109276a6974297719454a350a3ba53a0438491904121303210))).map Grid.toRows)
def box27136_10_gram0_run0 : Option (Grid 12) := box27136_10_gram0_run0Rows.map Grid.ofRows
theorem box27136_10_gram0_run0_eq : (box27136_10_start.bind (run row27136Orientation.signs 18 0x2130321092767692213032109276a6974297719454a350a3ba53a0438491904121303210)) = box27136_10_gram0_run0 := by decide +kernel

theorem box27136_10_gram0_run : box27136_10_start.bind (run row27136Orientation.signs 18 0x2130321092767692213032109276a6974297719454a350a3ba53a0438491904121303210) = box27136_10_gram0_run0 :=
  box27136_10_gram0_run0_eq

def box27136_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram0_run0 0 0 3 7 (118224929257558) false).map Grid.toRows)
def box27136_10_gram0_left : Option (Grid 12) := box27136_10_gram0_leftRows.map Grid.ofRows
theorem box27136_10_gram0_left_eq : splitChild? row27136Orientation.signs box27136_10_gram0_run0 0 0 3 7 (118224929257558) false = box27136_10_gram0_left := by decide +kernel

def box27136_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram0_run0 0 0 3 7 (118224929257558) true).map Grid.toRows)
def box27136_10_gram0_right : Option (Grid 12) := box27136_10_gram0_rightRows.map Grid.ofRows
theorem box27136_10_gram0_right_eq : splitChild? row27136Orientation.signs box27136_10_gram0_run0 0 0 3 7 (118224929257558) true = box27136_10_gram0_right := by decide +kernel

theorem box27136_10_gram20_run : box27136_10_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_10_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_10_gram0_right

def box27136_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram0_right 0 0 4 7 (-82768564379476) false).map Grid.toRows)
def box27136_10_gram20_left : Option (Grid 12) := box27136_10_gram20_leftRows.map Grid.ofRows
theorem box27136_10_gram20_left_eq : splitChild? row27136Orientation.signs box27136_10_gram0_right 0 0 4 7 (-82768564379476) false = box27136_10_gram20_left := by decide +kernel

def box27136_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram0_right 0 0 4 7 (-82768564379476) true).map Grid.toRows)
def box27136_10_gram20_right : Option (Grid 12) := box27136_10_gram20_rightRows.map Grid.ofRows
theorem box27136_10_gram20_right_eq : splitChild? row27136Orientation.signs box27136_10_gram0_right 0 0 4 7 (-82768564379476) true = box27136_10_gram20_right := by decide +kernel

def box27136_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram20_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974))).map Grid.toRows)
def box27136_10_gram22_run0 : Option (Grid 12) := box27136_10_gram22_run0Rows.map Grid.ofRows
theorem box27136_10_gram22_run0_eq : (box27136_10_gram20_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974)) = box27136_10_gram22_run0 := by decide +kernel

theorem box27136_10_gram22_run : box27136_10_gram20_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974) = box27136_10_gram22_run0 :=
  box27136_10_gram22_run0_eq

def box27136_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram22_run0 0 0 3 7 (163038303686166) false).map Grid.toRows)
def box27136_10_gram22_left : Option (Grid 12) := box27136_10_gram22_leftRows.map Grid.ofRows
theorem box27136_10_gram22_left_eq : splitChild? row27136Orientation.signs box27136_10_gram22_run0 0 0 3 7 (163038303686166) false = box27136_10_gram22_left := by decide +kernel

def box27136_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram22_run0 0 0 3 7 (163038303686166) true).map Grid.toRows)
def box27136_10_gram22_right : Option (Grid 12) := box27136_10_gram22_rightRows.map Grid.ofRows
theorem box27136_10_gram22_right_eq : splitChild? row27136Orientation.signs box27136_10_gram22_run0 0 0 3 7 (163038303686166) true = box27136_10_gram22_right := by decide +kernel

theorem box27136_10_gram23_run : box27136_10_gram22_left.bind (run row27136Orientation.signs 0 0x0) = box27136_10_gram22_left :=
  run_from_zero row27136Orientation.signs 0 box27136_10_gram22_left

def box27136_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram22_left 0 0 4 7 (-53587141621863) false).map Grid.toRows)
def box27136_10_gram23_left : Option (Grid 12) := box27136_10_gram23_leftRows.map Grid.ofRows
theorem box27136_10_gram23_left_eq : splitChild? row27136Orientation.signs box27136_10_gram22_left 0 0 4 7 (-53587141621863) false = box27136_10_gram23_left := by decide +kernel

def box27136_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram22_left 0 0 4 7 (-53587141621863) true).map Grid.toRows)
def box27136_10_gram23_right : Option (Grid 12) := box27136_10_gram23_rightRows.map Grid.ofRows
theorem box27136_10_gram23_right_eq : splitChild? row27136Orientation.signs box27136_10_gram22_left 0 0 4 7 (-53587141621863) true = box27136_10_gram23_right := by decide +kernel

theorem box27136_10_gram51_run : box27136_10_gram23_right.bind (run row27136Orientation.signs 0 0x0) = box27136_10_gram23_right :=
  run_from_zero row27136Orientation.signs 0 box27136_10_gram23_right

def box27136_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram23_right 0 0 3 7 (140631616471862) false).map Grid.toRows)
def box27136_10_gram51_left : Option (Grid 12) := box27136_10_gram51_leftRows.map Grid.ofRows
theorem box27136_10_gram51_left_eq : splitChild? row27136Orientation.signs box27136_10_gram23_right 0 0 3 7 (140631616471862) false = box27136_10_gram51_left := by decide +kernel

def box27136_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram23_right 0 0 3 7 (140631616471862) true).map Grid.toRows)
def box27136_10_gram51_right : Option (Grid 12) := box27136_10_gram51_rightRows.map Grid.ofRows
theorem box27136_10_gram51_right_eq : splitChild? row27136Orientation.signs box27136_10_gram23_right 0 0 3 7 (140631616471862) true = box27136_10_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
