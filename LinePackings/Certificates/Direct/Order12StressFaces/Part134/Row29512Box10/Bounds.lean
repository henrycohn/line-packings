module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box29512_10_start : Option (Grid 12) := box29512_10_startRows.map Grid.ofRows
theorem box29512_10_start_eq : (some (angleStart row29512Pattern row29512Cuts (207482242207841, 207851678114774))) = box29512_10_start := by decide +kernel

def box29512_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_start.bind (run row29512Orientation.signs 10 0xa74054a3a153a043953142703270734071407310))).map Grid.toRows)
def box29512_10_gram0_run0 : Option (Grid 12) := box29512_10_gram0_run0Rows.map Grid.ofRows
theorem box29512_10_gram0_run0_eq : (box29512_10_start.bind (run row29512Orientation.signs 10 0xa74054a3a153a043953142703270734071407310)) = box29512_10_gram0_run0 := by decide +kernel

theorem box29512_10_gram0_run : box29512_10_start.bind (run row29512Orientation.signs 10 0xa74054a3a153a043953142703270734071407310) = box29512_10_gram0_run0 :=
  box29512_10_gram0_run0_eq

def box29512_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram0_run0 0 0 4 8 (-116128698489512) false).map Grid.toRows)
def box29512_10_gram0_left : Option (Grid 12) := box29512_10_gram0_leftRows.map Grid.ofRows
theorem box29512_10_gram0_left_eq : splitChild? row29512Orientation.signs box29512_10_gram0_run0 0 0 4 8 (-116128698489512) false = box29512_10_gram0_left := by decide +kernel

def box29512_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram0_run0 0 0 4 8 (-116128698489512) true).map Grid.toRows)
def box29512_10_gram0_right : Option (Grid 12) := box29512_10_gram0_rightRows.map Grid.ofRows
theorem box29512_10_gram0_right_eq : splitChild? row29512Orientation.signs box29512_10_gram0_run0 0 0 4 8 (-116128698489512) true = box29512_10_gram0_right := by decide +kernel

theorem box29512_10_gram42_run : box29512_10_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram0_right

def box29512_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram0_right 0 0 0 8 (118224929257558) false).map Grid.toRows)
def box29512_10_gram42_left : Option (Grid 12) := box29512_10_gram42_leftRows.map Grid.ofRows
theorem box29512_10_gram42_left_eq : splitChild? row29512Orientation.signs box29512_10_gram0_right 0 0 0 8 (118224929257558) false = box29512_10_gram42_left := by decide +kernel

def box29512_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram0_right 0 0 0 8 (118224929257558) true).map Grid.toRows)
def box29512_10_gram42_right : Option (Grid 12) := box29512_10_gram42_rightRows.map Grid.ofRows
theorem box29512_10_gram42_right_eq : splitChild? row29512Orientation.signs box29512_10_gram0_right 0 0 0 8 (118224929257558) true = box29512_10_gram42_right := by decide +kernel

theorem box29512_10_gram48_run : box29512_10_gram42_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram42_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram42_right

def box29512_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram42_right 0 0 4 8 (-70267208676881) false).map Grid.toRows)
def box29512_10_gram48_left : Option (Grid 12) := box29512_10_gram48_leftRows.map Grid.ofRows
theorem box29512_10_gram48_left_eq : splitChild? row29512Orientation.signs box29512_10_gram42_right 0 0 4 8 (-70267208676881) false = box29512_10_gram48_left := by decide +kernel

def box29512_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram42_right 0 0 4 8 (-70267208676881) true).map Grid.toRows)
def box29512_10_gram48_right : Option (Grid 12) := box29512_10_gram48_rightRows.map Grid.ofRows
theorem box29512_10_gram48_right_eq : splitChild? row29512Orientation.signs box29512_10_gram42_right 0 0 4 8 (-70267208676881) true = box29512_10_gram48_right := by decide +kernel

theorem box29512_10_gram49_run : box29512_10_gram48_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram48_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram48_left

def box29512_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram48_left 0 0 0 8 (163038303686166) false).map Grid.toRows)
def box29512_10_gram49_left : Option (Grid 12) := box29512_10_gram49_leftRows.map Grid.ofRows
theorem box29512_10_gram49_left_eq : splitChild? row29512Orientation.signs box29512_10_gram48_left 0 0 0 8 (163038303686166) false = box29512_10_gram49_left := by decide +kernel

def box29512_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram48_left 0 0 0 8 (163038303686166) true).map Grid.toRows)
def box29512_10_gram49_right : Option (Grid 12) := box29512_10_gram49_rightRows.map Grid.ofRows
theorem box29512_10_gram49_right_eq : splitChild? row29512Orientation.signs box29512_10_gram48_left 0 0 0 8 (163038303686166) true = box29512_10_gram49_right := by decide +kernel

def box29512_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram49_right.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
def box29512_10_gram59_run0 : Option (Grid 12) := box29512_10_gram59_run0Rows.map Grid.ofRows
theorem box29512_10_gram59_run0_eq : (box29512_10_gram49_right.bind (run row29512Orientation.signs 1 0x8340)) = box29512_10_gram59_run0 := by decide +kernel

theorem box29512_10_gram59_run : box29512_10_gram49_right.bind (run row29512Orientation.signs 1 0x8340) = box29512_10_gram59_run0 :=
  box29512_10_gram59_run0_eq

def box29512_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram59_run0 0 0 4 8 (-93197953583197) false).map Grid.toRows)
def box29512_10_gram59_left : Option (Grid 12) := box29512_10_gram59_leftRows.map Grid.ofRows
theorem box29512_10_gram59_left_eq : splitChild? row29512Orientation.signs box29512_10_gram59_run0 0 0 4 8 (-93197953583197) false = box29512_10_gram59_left := by decide +kernel

def box29512_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram59_run0 0 0 4 8 (-93197953583197) true).map Grid.toRows)
def box29512_10_gram59_right : Option (Grid 12) := box29512_10_gram59_rightRows.map Grid.ofRows
theorem box29512_10_gram59_right_eq : splitChild? row29512Orientation.signs box29512_10_gram59_run0 0 0 4 8 (-93197953583197) true = box29512_10_gram59_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
