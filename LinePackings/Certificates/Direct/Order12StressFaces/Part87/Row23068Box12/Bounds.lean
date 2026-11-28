module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box23068_12_start : Option (Grid 12) := box23068_12_startRows.map Grid.ofRows
theorem box23068_12_start_eq : (some (angleStart row23068Pattern row23068Cuts (208221114021707, 208590549928640))) = box23068_12_start := by decide +kernel

def box23068_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_start.bind (run row23068Orientation.signs 3 0x8273b4814390))).map Grid.toRows)
def box23068_12_gram0_run0 : Option (Grid 12) := box23068_12_gram0_run0Rows.map Grid.ofRows
theorem box23068_12_gram0_run0_eq : (box23068_12_start.bind (run row23068Orientation.signs 3 0x8273b4814390)) = box23068_12_gram0_run0 := by decide +kernel

theorem box23068_12_gram0_run : box23068_12_start.bind (run row23068Orientation.signs 3 0x8273b4814390) = box23068_12_gram0_run0 :=
  box23068_12_gram0_run0_eq

def box23068_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram0_run0 0 0 1 11 (83679897846478) false).map Grid.toRows)
def box23068_12_gram0_left : Option (Grid 12) := box23068_12_gram0_leftRows.map Grid.ofRows
theorem box23068_12_gram0_left_eq : splitChild? row23068Orientation.signs box23068_12_gram0_run0 0 0 1 11 (83679897846478) false = box23068_12_gram0_left := by decide +kernel

def box23068_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram0_run0 0 0 1 11 (83679897846478) true).map Grid.toRows)
def box23068_12_gram0_right : Option (Grid 12) := box23068_12_gram0_rightRows.map Grid.ofRows
theorem box23068_12_gram0_right_eq : splitChild? row23068Orientation.signs box23068_12_gram0_run0 0 0 1 11 (83679897846478) true = box23068_12_gram0_right := by decide +kernel

def box23068_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram0_left.bind (run row23068Orientation.signs 17 0x50212130712032102153703221303210215321303210215321303210215321303210))).map Grid.toRows)
def box23068_12_gram1_run0 : Option (Grid 12) := box23068_12_gram1_run0Rows.map Grid.ofRows
theorem box23068_12_gram1_run0_eq : (box23068_12_gram0_left.bind (run row23068Orientation.signs 17 0x50212130712032102153703221303210215321303210215321303210215321303210)) = box23068_12_gram1_run0 := by decide +kernel

theorem box23068_12_gram1_run : box23068_12_gram0_left.bind (run row23068Orientation.signs 17 0x50212130712032102153703221303210215321303210215321303210215321303210) = box23068_12_gram1_run0 :=
  box23068_12_gram1_run0_eq

def box23068_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram1_run0 0 0 0 5 (165627414820491) false).map Grid.toRows)
def box23068_12_gram1_left : Option (Grid 12) := box23068_12_gram1_leftRows.map Grid.ofRows
theorem box23068_12_gram1_left_eq : splitChild? row23068Orientation.signs box23068_12_gram1_run0 0 0 0 5 (165627414820491) false = box23068_12_gram1_left := by decide +kernel

def box23068_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram1_run0 0 0 0 5 (165627414820491) true).map Grid.toRows)
def box23068_12_gram1_right : Option (Grid 12) := box23068_12_gram1_rightRows.map Grid.ofRows
theorem box23068_12_gram1_right_eq : splitChild? row23068Orientation.signs box23068_12_gram1_run0 0 0 0 5 (165627414820491) true = box23068_12_gram1_right := by decide +kernel

theorem box23068_12_gram3_run : box23068_12_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_12_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_12_gram1_right

def box23068_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram1_right 0 0 1 11 (55134029665468) false).map Grid.toRows)
def box23068_12_gram3_left : Option (Grid 12) := box23068_12_gram3_leftRows.map Grid.ofRows
theorem box23068_12_gram3_left_eq : splitChild? row23068Orientation.signs box23068_12_gram1_right 0 0 1 11 (55134029665468) false = box23068_12_gram3_left := by decide +kernel

def box23068_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram1_right 0 0 1 11 (55134029665468) true).map Grid.toRows)
def box23068_12_gram3_right : Option (Grid 12) := box23068_12_gram3_rightRows.map Grid.ofRows
theorem box23068_12_gram3_right_eq : splitChild? row23068Orientation.signs box23068_12_gram1_right 0 0 1 11 (55134029665468) true = box23068_12_gram3_right := by decide +kernel

def box23068_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051))).map Grid.toRows)
def box23068_12_gram4_run0 : Option (Grid 12) := box23068_12_gram4_run0Rows.map Grid.ofRows
theorem box23068_12_gram4_run0_eq : (box23068_12_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051)) = box23068_12_gram4_run0 := by decide +kernel

theorem box23068_12_gram4_run : box23068_12_gram3_left.bind (run row23068Orientation.signs 4 0x54b1b941b460b051) = box23068_12_gram4_run0 :=
  box23068_12_gram4_run0_eq

def box23068_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram4_run0 0 0 0 5 (187108982374565) false).map Grid.toRows)
def box23068_12_gram4_left : Option (Grid 12) := box23068_12_gram4_leftRows.map Grid.ofRows
theorem box23068_12_gram4_left_eq : splitChild? row23068Orientation.signs box23068_12_gram4_run0 0 0 0 5 (187108982374565) false = box23068_12_gram4_left := by decide +kernel

def box23068_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram4_run0 0 0 0 5 (187108982374565) true).map Grid.toRows)
def box23068_12_gram4_right : Option (Grid 12) := box23068_12_gram4_rightRows.map Grid.ofRows
theorem box23068_12_gram4_right_eq : splitChild? row23068Orientation.signs box23068_12_gram4_run0 0 0 0 5 (187108982374565) true = box23068_12_gram4_right := by decide +kernel

def box23068_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram4_left.bind (run row23068Orientation.signs 25 0x709471327032746076402130321061524051213032107632703254b14390b460746021303210635240516570715021505310))).map Grid.toRows)
def box23068_12_gram5_run0 : Option (Grid 12) := box23068_12_gram5_run0Rows.map Grid.ofRows
theorem box23068_12_gram5_run0_eq : (box23068_12_gram4_left.bind (run row23068Orientation.signs 25 0x709471327032746076402130321061524051213032107632703254b14390b460746021303210635240516570715021505310)) = box23068_12_gram5_run0 := by decide +kernel

theorem box23068_12_gram5_run : box23068_12_gram4_left.bind (run row23068Orientation.signs 25 0x709471327032746076402130321061524051213032107632703254b14390b460746021303210635240516570715021505310) = box23068_12_gram5_run0 :=
  box23068_12_gram5_run0_eq

def box23068_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram5_run0 0 0 1 11 (40861095574963) false).map Grid.toRows)
def box23068_12_gram5_left : Option (Grid 12) := box23068_12_gram5_leftRows.map Grid.ofRows
theorem box23068_12_gram5_left_eq : splitChild? row23068Orientation.signs box23068_12_gram5_run0 0 0 1 11 (40861095574963) false = box23068_12_gram5_left := by decide +kernel

def box23068_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram5_run0 0 0 1 11 (40861095574963) true).map Grid.toRows)
def box23068_12_gram5_right : Option (Grid 12) := box23068_12_gram5_rightRows.map Grid.ofRows
theorem box23068_12_gram5_right_eq : splitChild? row23068Orientation.signs box23068_12_gram5_run0 0 0 1 11 (40861095574963) true = box23068_12_gram5_right := by decide +kernel

def box23068_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram3_right.bind (run row23068Orientation.signs 1 0x85b1))).map Grid.toRows)
def box23068_12_gram25_run0 : Option (Grid 12) := box23068_12_gram25_run0Rows.map Grid.ofRows
theorem box23068_12_gram25_run0_eq : (box23068_12_gram3_right.bind (run row23068Orientation.signs 1 0x85b1)) = box23068_12_gram25_run0 := by decide +kernel

theorem box23068_12_gram25_run : box23068_12_gram3_right.bind (run row23068Orientation.signs 1 0x85b1) = box23068_12_gram25_run0 :=
  box23068_12_gram25_run0_eq

def box23068_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram25_run0 0 0 0 5 (187108982374565) false).map Grid.toRows)
def box23068_12_gram25_left : Option (Grid 12) := box23068_12_gram25_leftRows.map Grid.ofRows
theorem box23068_12_gram25_left_eq : splitChild? row23068Orientation.signs box23068_12_gram25_run0 0 0 0 5 (187108982374565) false = box23068_12_gram25_left := by decide +kernel

def box23068_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram25_run0 0 0 0 5 (187108982374565) true).map Grid.toRows)
def box23068_12_gram25_right : Option (Grid 12) := box23068_12_gram25_rightRows.map Grid.ofRows
theorem box23068_12_gram25_right_eq : splitChild? row23068Orientation.signs box23068_12_gram25_run0 0 0 0 5 (187108982374565) true = box23068_12_gram25_right := by decide +kernel

def box23068_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram25_left.bind (run row23068Orientation.signs 1 0x8051))).map Grid.toRows)
def box23068_12_gram26_run0 : Option (Grid 12) := box23068_12_gram26_run0Rows.map Grid.ofRows
theorem box23068_12_gram26_run0_eq : (box23068_12_gram25_left.bind (run row23068Orientation.signs 1 0x8051)) = box23068_12_gram26_run0 := by decide +kernel

theorem box23068_12_gram26_run : box23068_12_gram25_left.bind (run row23068Orientation.signs 1 0x8051) = box23068_12_gram26_run0 :=
  box23068_12_gram26_run0_eq

def box23068_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram26_run0 0 0 1 11 (69406963755973) false).map Grid.toRows)
def box23068_12_gram26_left : Option (Grid 12) := box23068_12_gram26_leftRows.map Grid.ofRows
theorem box23068_12_gram26_left_eq : splitChild? row23068Orientation.signs box23068_12_gram26_run0 0 0 1 11 (69406963755973) false = box23068_12_gram26_left := by decide +kernel

def box23068_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram26_run0 0 0 1 11 (69406963755973) true).map Grid.toRows)
def box23068_12_gram26_right : Option (Grid 12) := box23068_12_gram26_rightRows.map Grid.ofRows
theorem box23068_12_gram26_right_eq : splitChild? row23068Orientation.signs box23068_12_gram26_run0 0 0 1 11 (69406963755973) true = box23068_12_gram26_right := by decide +kernel

def box23068_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram25_right.bind (run row23068Orientation.signs 2 0x61b57150))).map Grid.toRows)
def box23068_12_gram49_run0 : Option (Grid 12) := box23068_12_gram49_run0Rows.map Grid.ofRows
theorem box23068_12_gram49_run0_eq : (box23068_12_gram25_right.bind (run row23068Orientation.signs 2 0x61b57150)) = box23068_12_gram49_run0 := by decide +kernel

theorem box23068_12_gram49_run : box23068_12_gram25_right.bind (run row23068Orientation.signs 2 0x61b57150) = box23068_12_gram49_run0 :=
  box23068_12_gram49_run0_eq

def box23068_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram49_run0 0 0 1 11 (69406963755973) false).map Grid.toRows)
def box23068_12_gram49_left : Option (Grid 12) := box23068_12_gram49_leftRows.map Grid.ofRows
theorem box23068_12_gram49_left_eq : splitChild? row23068Orientation.signs box23068_12_gram49_run0 0 0 1 11 (69406963755973) false = box23068_12_gram49_left := by decide +kernel

def box23068_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram49_run0 0 0 1 11 (69406963755973) true).map Grid.toRows)
def box23068_12_gram49_right : Option (Grid 12) := box23068_12_gram49_rightRows.map Grid.ofRows
theorem box23068_12_gram49_right_eq : splitChild? row23068Orientation.signs box23068_12_gram49_run0 0 0 1 11 (69406963755973) true = box23068_12_gram49_right := by decide +kernel

def box23068_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram0_right.bind (run row23068Orientation.signs 17 0x50212130712032102153213032102153703221303210215321303210215321303210))).map Grid.toRows)
def box23068_12_gram78_run0 : Option (Grid 12) := box23068_12_gram78_run0Rows.map Grid.ofRows
theorem box23068_12_gram78_run0_eq : (box23068_12_gram0_right.bind (run row23068Orientation.signs 17 0x50212130712032102153213032102153703221303210215321303210215321303210)) = box23068_12_gram78_run0 := by decide +kernel

theorem box23068_12_gram78_run : box23068_12_gram0_right.bind (run row23068Orientation.signs 17 0x50212130712032102153213032102153703221303210215321303210215321303210) = box23068_12_gram78_run0 :=
  box23068_12_gram78_run0_eq

def box23068_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram78_run0 0 0 0 5 (165627414820491) false).map Grid.toRows)
def box23068_12_gram78_left : Option (Grid 12) := box23068_12_gram78_leftRows.map Grid.ofRows
theorem box23068_12_gram78_left_eq : splitChild? row23068Orientation.signs box23068_12_gram78_run0 0 0 0 5 (165627414820491) false = box23068_12_gram78_left := by decide +kernel

def box23068_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram78_run0 0 0 0 5 (165627414820491) true).map Grid.toRows)
def box23068_12_gram78_right : Option (Grid 12) := box23068_12_gram78_rightRows.map Grid.ofRows
theorem box23068_12_gram78_right_eq : splitChild? row23068Orientation.signs box23068_12_gram78_run0 0 0 0 5 (165627414820491) true = box23068_12_gram78_right := by decide +kernel

theorem box23068_12_gram80_run : box23068_12_gram78_right.bind (run row23068Orientation.signs 0 0x0) = box23068_12_gram78_right :=
  run_from_zero row23068Orientation.signs 0 box23068_12_gram78_right

def box23068_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram78_right 0 0 1 11 (110989572523989) false).map Grid.toRows)
def box23068_12_gram80_left : Option (Grid 12) := box23068_12_gram80_leftRows.map Grid.ofRows
theorem box23068_12_gram80_left_eq : splitChild? row23068Orientation.signs box23068_12_gram78_right 0 0 1 11 (110989572523989) false = box23068_12_gram80_left := by decide +kernel

def box23068_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram78_right 0 0 1 11 (110989572523989) true).map Grid.toRows)
def box23068_12_gram80_right : Option (Grid 12) := box23068_12_gram80_rightRows.map Grid.ofRows
theorem box23068_12_gram80_right_eq : splitChild? row23068Orientation.signs box23068_12_gram78_right 0 0 1 11 (110989572523989) true = box23068_12_gram80_right := by decide +kernel

theorem box23068_12_gram81_run : box23068_12_gram80_left.bind (run row23068Orientation.signs 0 0x0) = box23068_12_gram80_left :=
  run_from_zero row23068Orientation.signs 0 box23068_12_gram80_left

def box23068_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram80_left 0 0 0 5 (187108982374565) false).map Grid.toRows)
def box23068_12_gram81_left : Option (Grid 12) := box23068_12_gram81_leftRows.map Grid.ofRows
theorem box23068_12_gram81_left_eq : splitChild? row23068Orientation.signs box23068_12_gram80_left 0 0 0 5 (187108982374565) false = box23068_12_gram81_left := by decide +kernel

def box23068_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram80_left 0 0 0 5 (187108982374565) true).map Grid.toRows)
def box23068_12_gram81_right : Option (Grid 12) := box23068_12_gram81_rightRows.map Grid.ofRows
theorem box23068_12_gram81_right_eq : splitChild? row23068Orientation.signs box23068_12_gram80_left 0 0 0 5 (187108982374565) true = box23068_12_gram81_right := by decide +kernel

def box23068_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram81_left.bind (run row23068Orientation.signs 14 0x6052213065103210605221306510321061b5605265b061b0b0512150))).map Grid.toRows)
def box23068_12_gram82_run0 : Option (Grid 12) := box23068_12_gram82_run0Rows.map Grid.ofRows
theorem box23068_12_gram82_run0_eq : (box23068_12_gram81_left.bind (run row23068Orientation.signs 14 0x6052213065103210605221306510321061b5605265b061b0b0512150)) = box23068_12_gram82_run0 := by decide +kernel

theorem box23068_12_gram82_run : box23068_12_gram81_left.bind (run row23068Orientation.signs 14 0x6052213065103210605221306510321061b5605265b061b0b0512150) = box23068_12_gram82_run0 :=
  box23068_12_gram82_run0_eq

def box23068_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram82_run0 0 0 1 11 (97334735185233) false).map Grid.toRows)
def box23068_12_gram82_left : Option (Grid 12) := box23068_12_gram82_leftRows.map Grid.ofRows
theorem box23068_12_gram82_left_eq : splitChild? row23068Orientation.signs box23068_12_gram82_run0 0 0 1 11 (97334735185233) false = box23068_12_gram82_left := by decide +kernel

def box23068_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram82_run0 0 0 1 11 (97334735185233) true).map Grid.toRows)
def box23068_12_gram82_right : Option (Grid 12) := box23068_12_gram82_rightRows.map Grid.ofRows
theorem box23068_12_gram82_right_eq : splitChild? row23068Orientation.signs box23068_12_gram82_run0 0 0 1 11 (97334735185233) true = box23068_12_gram82_right := by decide +kernel

def box23068_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram81_right.bind (run row23068Orientation.signs 6 0x713232102153715021505310))).map Grid.toRows)
def box23068_12_gram103_run0 : Option (Grid 12) := box23068_12_gram103_run0Rows.map Grid.ofRows
theorem box23068_12_gram103_run0_eq : (box23068_12_gram81_right.bind (run row23068Orientation.signs 6 0x713232102153715021505310)) = box23068_12_gram103_run0 := by decide +kernel

theorem box23068_12_gram103_run : box23068_12_gram81_right.bind (run row23068Orientation.signs 6 0x713232102153715021505310) = box23068_12_gram103_run0 :=
  box23068_12_gram103_run0_eq

def box23068_12_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram103_run0 0 0 1 11 (97334735185233) false).map Grid.toRows)
def box23068_12_gram103_left : Option (Grid 12) := box23068_12_gram103_leftRows.map Grid.ofRows
theorem box23068_12_gram103_left_eq : splitChild? row23068Orientation.signs box23068_12_gram103_run0 0 0 1 11 (97334735185233) false = box23068_12_gram103_left := by decide +kernel

def box23068_12_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_12_gram103_run0 0 0 1 11 (97334735185233) true).map Grid.toRows)
def box23068_12_gram103_right : Option (Grid 12) := box23068_12_gram103_rightRows.map Grid.ofRows
theorem box23068_12_gram103_right_eq : splitChild? row23068Orientation.signs box23068_12_gram103_run0 0 0 1 11 (97334735185233) true = box23068_12_gram103_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
