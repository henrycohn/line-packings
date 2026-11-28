module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29512 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29512_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29512Pattern row29512Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box29512_9_start : Option (Grid 12) := box29512_9_startRows.map Grid.ofRows
theorem box29512_9_start_eq : (some (angleStart row29512Pattern row29512Cuts (207112806300908, 207482242207841))) = box29512_9_start := by decide +kernel

def box29512_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_start.bind (run row29512Orientation.signs 9 0xa740a98654a3a04342703270734071407310))).map Grid.toRows)
def box29512_9_gram0_run0 : Option (Grid 12) := box29512_9_gram0_run0Rows.map Grid.ofRows
theorem box29512_9_gram0_run0_eq : (box29512_9_start.bind (run row29512Orientation.signs 9 0xa740a98654a3a04342703270734071407310)) = box29512_9_gram0_run0 := by decide +kernel

theorem box29512_9_gram0_run : box29512_9_start.bind (run row29512Orientation.signs 9 0xa740a98654a3a04342703270734071407310) = box29512_9_gram0_run0 :=
  box29512_9_gram0_run0_eq

def box29512_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram0_run0 0 0 4 8 (-115399824534878) false).map Grid.toRows)
def box29512_9_gram0_left : Option (Grid 12) := box29512_9_gram0_leftRows.map Grid.ofRows
theorem box29512_9_gram0_left_eq : splitChild? row29512Orientation.signs box29512_9_gram0_run0 0 0 4 8 (-115399824534878) false = box29512_9_gram0_left := by decide +kernel

def box29512_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram0_run0 0 0 4 8 (-115399824534878) true).map Grid.toRows)
def box29512_9_gram0_right : Option (Grid 12) := box29512_9_gram0_rightRows.map Grid.ofRows
theorem box29512_9_gram0_right_eq : splitChild? row29512Orientation.signs box29512_9_gram0_run0 0 0 4 8 (-115399824534878) true = box29512_9_gram0_right := by decide +kernel

theorem box29512_9_gram40_run : box29512_9_gram0_right.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram0_right :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram0_right

def box29512_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram0_right 0 0 0 8 (117528569079968) false).map Grid.toRows)
def box29512_9_gram40_left : Option (Grid 12) := box29512_9_gram40_leftRows.map Grid.ofRows
theorem box29512_9_gram40_left_eq : splitChild? row29512Orientation.signs box29512_9_gram0_right 0 0 0 8 (117528569079968) false = box29512_9_gram40_left := by decide +kernel

def box29512_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram0_right 0 0 0 8 (117528569079968) true).map Grid.toRows)
def box29512_9_gram40_right : Option (Grid 12) := box29512_9_gram40_rightRows.map Grid.ofRows
theorem box29512_9_gram40_right_eq : splitChild? row29512Orientation.signs box29512_9_gram0_right 0 0 0 8 (117528569079968) true = box29512_9_gram40_right := by decide +kernel

theorem box29512_9_gram42_run : box29512_9_gram40_right.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram40_right :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram40_right

def box29512_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram40_right 0 0 4 8 (-69358615698396) false).map Grid.toRows)
def box29512_9_gram42_left : Option (Grid 12) := box29512_9_gram42_leftRows.map Grid.ofRows
theorem box29512_9_gram42_left_eq : splitChild? row29512Orientation.signs box29512_9_gram40_right 0 0 4 8 (-69358615698396) false = box29512_9_gram42_left := by decide +kernel

def box29512_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram40_right 0 0 4 8 (-69358615698396) true).map Grid.toRows)
def box29512_9_gram42_right : Option (Grid 12) := box29512_9_gram42_rightRows.map Grid.ofRows
theorem box29512_9_gram42_right_eq : splitChild? row29512Orientation.signs box29512_9_gram40_right 0 0 4 8 (-69358615698396) true = box29512_9_gram42_right := by decide +kernel

theorem box29512_9_gram43_run : box29512_9_gram42_left.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram42_left :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram42_left

def box29512_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram42_left 0 0 0 8 (162505405643904) false).map Grid.toRows)
def box29512_9_gram43_left : Option (Grid 12) := box29512_9_gram43_leftRows.map Grid.ofRows
theorem box29512_9_gram43_left_eq : splitChild? row29512Orientation.signs box29512_9_gram42_left 0 0 0 8 (162505405643904) false = box29512_9_gram43_left := by decide +kernel

def box29512_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram42_left 0 0 0 8 (162505405643904) true).map Grid.toRows)
def box29512_9_gram43_right : Option (Grid 12) := box29512_9_gram43_rightRows.map Grid.ofRows
theorem box29512_9_gram43_right_eq : splitChild? row29512Orientation.signs box29512_9_gram42_left 0 0 0 8 (162505405643904) true = box29512_9_gram43_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
