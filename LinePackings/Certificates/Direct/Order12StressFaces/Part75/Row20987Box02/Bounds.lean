module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box20987_2_start : Option (Grid 12) := box20987_2_startRows.map Grid.ofRows
theorem box20987_2_start_eq : (some (angleStart row20987Pattern row20987Cuts (204526754952379, 204896190859312))) = box20987_2_start := by decide +kernel

def box20987_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_start.bind (run row20987Orientation.signs 7 0x5471b47542532153853163406310))).map Grid.toRows)
def box20987_2_gram0_run0 : Option (Grid 12) := box20987_2_gram0_run0Rows.map Grid.ofRows
theorem box20987_2_gram0_run0_eq : (box20987_2_start.bind (run row20987Orientation.signs 7 0x5471b47542532153853163406310)) = box20987_2_gram0_run0 := by decide +kernel

theorem box20987_2_gram0_run : box20987_2_start.bind (run row20987Orientation.signs 7 0x5471b47542532153853163406310) = box20987_2_gram0_run0 :=
  box20987_2_gram0_run0_eq

def box20987_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram0_run0 0 0 0 11 (60207610776687) false).map Grid.toRows)
def box20987_2_gram0_left : Option (Grid 12) := box20987_2_gram0_leftRows.map Grid.ofRows
theorem box20987_2_gram0_left_eq : splitChild? row20987Orientation.signs box20987_2_gram0_run0 0 0 0 11 (60207610776687) false = box20987_2_gram0_left := by decide +kernel

def box20987_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram0_run0 0 0 0 11 (60207610776687) true).map Grid.toRows)
def box20987_2_gram0_right : Option (Grid 12) := box20987_2_gram0_rightRows.map Grid.ofRows
theorem box20987_2_gram0_right_eq : splitChild? row20987Orientation.signs box20987_2_gram0_run0 0 0 0 11 (60207610776687) true = box20987_2_gram0_right := by decide +kernel

def box20987_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram0_right.bind (run row20987Orientation.signs 15 0x705454105021213032102153703221303210215321303210215321303210))).map Grid.toRows)
def box20987_2_gram14_run0 : Option (Grid 12) := box20987_2_gram14_run0Rows.map Grid.ofRows
theorem box20987_2_gram14_run0_eq : (box20987_2_gram0_right.bind (run row20987Orientation.signs 15 0x705454105021213032102153703221303210215321303210215321303210)) = box20987_2_gram14_run0 := by decide +kernel

theorem box20987_2_gram14_run : box20987_2_gram0_right.bind (run row20987Orientation.signs 15 0x705454105021213032102153703221303210215321303210215321303210) = box20987_2_gram14_run0 :=
  box20987_2_gram14_run0_eq

def box20987_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram14_run0 0 0 0 11 (132551900817999) false).map Grid.toRows)
def box20987_2_gram14_left : Option (Grid 12) := box20987_2_gram14_leftRows.map Grid.ofRows
theorem box20987_2_gram14_left_eq : splitChild? row20987Orientation.signs box20987_2_gram14_run0 0 0 0 11 (132551900817999) false = box20987_2_gram14_left := by decide +kernel

def box20987_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram14_run0 0 0 0 11 (132551900817999) true).map Grid.toRows)
def box20987_2_gram14_right : Option (Grid 12) := box20987_2_gram14_rightRows.map Grid.ofRows
theorem box20987_2_gram14_right_eq : splitChild? row20987Orientation.signs box20987_2_gram14_run0 0 0 0 11 (132551900817999) true = box20987_2_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
