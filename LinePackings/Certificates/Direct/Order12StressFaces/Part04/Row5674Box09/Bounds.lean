module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box5674_9_start : Option (Grid 12) := box5674_9_startRows.map Grid.ofRows
theorem box5674_9_start_eq : (some (angleStart row5674Pattern row5674Cuts (207112806300908, 207482242207841))) = box5674_9_start := by decide +kernel

def box5674_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_start.bind (run row5674Orientation.signs 8 0x3261213032102130321032612130321021303210b1636592326121303210))).map Grid.toRows)
def box5674_9_gram0_run0 : Option (Grid 12) := box5674_9_gram0_run0Rows.map Grid.ofRows
theorem box5674_9_gram0_run0_eq : (box5674_9_start.bind (run row5674Orientation.signs 8 0x3261213032102130321032612130321021303210b1636592326121303210)) = box5674_9_gram0_run0 := by decide +kernel

def box5674_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram0_run0.bind (run row5674Orientation.signs 7 0x3261213032102130321032612130))).map Grid.toRows)
def box5674_9_gram0_run8 : Option (Grid 12) := box5674_9_gram0_run8Rows.map Grid.ofRows
theorem box5674_9_gram0_run8_eq : (box5674_9_gram0_run0.bind (run row5674Orientation.signs 7 0x3261213032102130321032612130)) = box5674_9_gram0_run8 := by decide +kernel

theorem box5674_9_gram0_run : box5674_9_start.bind (run row5674Orientation.signs 15 0x3261213032102130321032612130321021303210b1636592326121303210) = box5674_9_gram0_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x3261213032102130321032612130321021303210b1636592326121303210 box5674_9_gram0_run0_eq (box5674_9_gram0_run8_eq)

def box5674_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram0_run8 0 0 7 9 (-115399824534878) false).map Grid.toRows)
def box5674_9_gram0_left : Option (Grid 12) := box5674_9_gram0_leftRows.map Grid.ofRows
theorem box5674_9_gram0_left_eq : splitChild? row5674Orientation.signs box5674_9_gram0_run8 0 0 7 9 (-115399824534878) false = box5674_9_gram0_left := by decide +kernel

def box5674_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram0_run8 0 0 7 9 (-115399824534878) true).map Grid.toRows)
def box5674_9_gram0_right : Option (Grid 12) := box5674_9_gram0_rightRows.map Grid.ofRows
theorem box5674_9_gram0_right_eq : splitChild? row5674Orientation.signs box5674_9_gram0_run8 0 0 7 9 (-115399824534878) true = box5674_9_gram0_right := by decide +kernel

def box5674_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram0_left.bind (run row5674Orientation.signs 8 0x603272305320321021303210916250626032326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_9_gram1_run0 : Option (Grid 12) := box5674_9_gram1_run0Rows.map Grid.ofRows
theorem box5674_9_gram1_run0_eq : (box5674_9_gram0_left.bind (run row5674Orientation.signs 8 0x603272305320321021303210916250626032326121303210326121303210326121303210326121303210)) = box5674_9_gram1_run0 := by decide +kernel

def box5674_9_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram1_run0.bind (run row5674Orientation.signs 8 0x6032723053203210213032109162506260323261213032103261))).map Grid.toRows)
def box5674_9_gram1_run8 : Option (Grid 12) := box5674_9_gram1_run8Rows.map Grid.ofRows
theorem box5674_9_gram1_run8_eq : (box5674_9_gram1_run0.bind (run row5674Orientation.signs 8 0x6032723053203210213032109162506260323261213032103261)) = box5674_9_gram1_run8 := by decide +kernel

def box5674_9_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram1_run8.bind (run row5674Orientation.signs 5 0x60327230532032102130))).map Grid.toRows)
def box5674_9_gram1_run16 : Option (Grid 12) := box5674_9_gram1_run16Rows.map Grid.ofRows
theorem box5674_9_gram1_run16_eq : (box5674_9_gram1_run8.bind (run row5674Orientation.signs 5 0x60327230532032102130)) = box5674_9_gram1_run16 := by decide +kernel

theorem box5674_9_gram1_run : box5674_9_gram0_left.bind (run row5674Orientation.signs 21 0x603272305320321021303210916250626032326121303210326121303210326121303210326121303210) = box5674_9_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x603272305320321021303210916250626032326121303210326121303210326121303210326121303210 box5674_9_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x6032723053203210213032109162506260323261213032103261 box5674_9_gram1_run8_eq (box5674_9_gram1_run16_eq))

def box5674_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram1_run16 0 0 1 9 (107463224817129) false).map Grid.toRows)
def box5674_9_gram1_left : Option (Grid 12) := box5674_9_gram1_leftRows.map Grid.ofRows
theorem box5674_9_gram1_left_eq : splitChild? row5674Orientation.signs box5674_9_gram1_run16 0 0 1 9 (107463224817129) false = box5674_9_gram1_left := by decide +kernel

def box5674_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram1_run16 0 0 1 9 (107463224817129) true).map Grid.toRows)
def box5674_9_gram1_right : Option (Grid 12) := box5674_9_gram1_rightRows.map Grid.ofRows
theorem box5674_9_gram1_right_eq : splitChild? row5674Orientation.signs box5674_9_gram1_run16 0 0 1 9 (107463224817129) true = box5674_9_gram1_right := by decide +kernel

theorem box5674_9_gram2_run : box5674_9_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram1_left

def box5674_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram1_left 0 0 3 9 (-128630928968585) false).map Grid.toRows)
def box5674_9_gram2_left : Option (Grid 12) := box5674_9_gram2_leftRows.map Grid.ofRows
theorem box5674_9_gram2_left_eq : splitChild? row5674Orientation.signs box5674_9_gram1_left 0 0 3 9 (-128630928968585) false = box5674_9_gram2_left := by decide +kernel

def box5674_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram1_left 0 0 3 9 (-128630928968585) true).map Grid.toRows)
def box5674_9_gram2_right : Option (Grid 12) := box5674_9_gram2_rightRows.map Grid.ofRows
theorem box5674_9_gram2_right_eq : splitChild? row5674Orientation.signs box5674_9_gram1_left 0 0 3 9 (-128630928968585) true = box5674_9_gram2_right := by decide +kernel

theorem box5674_9_gram3_run : box5674_9_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram2_left

def box5674_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram2_left 0 0 7 9 (-161441033371360) false).map Grid.toRows)
def box5674_9_gram3_left : Option (Grid 12) := box5674_9_gram3_leftRows.map Grid.ofRows
theorem box5674_9_gram3_left_eq : splitChild? row5674Orientation.signs box5674_9_gram2_left 0 0 7 9 (-161441033371360) false = box5674_9_gram3_left := by decide +kernel

def box5674_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram2_left 0 0 7 9 (-161441033371360) true).map Grid.toRows)
def box5674_9_gram3_right : Option (Grid 12) := box5674_9_gram3_rightRows.map Grid.ofRows
theorem box5674_9_gram3_right_eq : splitChild? row5674Orientation.signs box5674_9_gram2_left 0 0 7 9 (-161441033371360) true = box5674_9_gram3_right := by decide +kernel

theorem box5674_9_gram19_run : box5674_9_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram3_right

def box5674_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram3_right 0 0 1 9 (65390315839521) false).map Grid.toRows)
def box5674_9_gram19_left : Option (Grid 12) := box5674_9_gram19_leftRows.map Grid.ofRows
theorem box5674_9_gram19_left_eq : splitChild? row5674Orientation.signs box5674_9_gram3_right 0 0 1 9 (65390315839521) false = box5674_9_gram19_left := by decide +kernel

def box5674_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram3_right 0 0 1 9 (65390315839521) true).map Grid.toRows)
def box5674_9_gram19_right : Option (Grid 12) := box5674_9_gram19_rightRows.map Grid.ofRows
theorem box5674_9_gram19_right_eq : splitChild? row5674Orientation.signs box5674_9_gram3_right 0 0 1 9 (65390315839521) true = box5674_9_gram19_right := by decide +kernel

def box5674_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram0_right.bind (run row5674Orientation.signs 8 0x32107230213032106032326121303210326121303210326121303210))).map Grid.toRows)
def box5674_9_gram72_run0 : Option (Grid 12) := box5674_9_gram72_run0Rows.map Grid.ofRows
theorem box5674_9_gram72_run0_eq : (box5674_9_gram0_right.bind (run row5674Orientation.signs 8 0x32107230213032106032326121303210326121303210326121303210)) = box5674_9_gram72_run0 := by decide +kernel

def box5674_9_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram72_run0.bind (run row5674Orientation.signs 6 0x321072302130321060323261))).map Grid.toRows)
def box5674_9_gram72_run8 : Option (Grid 12) := box5674_9_gram72_run8Rows.map Grid.ofRows
theorem box5674_9_gram72_run8_eq : (box5674_9_gram72_run0.bind (run row5674Orientation.signs 6 0x321072302130321060323261)) = box5674_9_gram72_run8 := by decide +kernel

theorem box5674_9_gram72_run : box5674_9_gram0_right.bind (run row5674Orientation.signs 14 0x32107230213032106032326121303210326121303210326121303210) = box5674_9_gram72_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x32107230213032106032326121303210326121303210326121303210 box5674_9_gram72_run0_eq (box5674_9_gram72_run8_eq)

def box5674_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram72_run8 0 0 1 9 (107463224817129) false).map Grid.toRows)
def box5674_9_gram72_left : Option (Grid 12) := box5674_9_gram72_leftRows.map Grid.ofRows
theorem box5674_9_gram72_left_eq : splitChild? row5674Orientation.signs box5674_9_gram72_run8 0 0 1 9 (107463224817129) false = box5674_9_gram72_left := by decide +kernel

def box5674_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram72_run8 0 0 1 9 (107463224817129) true).map Grid.toRows)
def box5674_9_gram72_right : Option (Grid 12) := box5674_9_gram72_rightRows.map Grid.ofRows
theorem box5674_9_gram72_right_eq : splitChild? row5674Orientation.signs box5674_9_gram72_run8 0 0 1 9 (107463224817129) true = box5674_9_gram72_right := by decide +kernel

theorem box5674_9_gram73_run : box5674_9_gram72_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram72_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram72_left

def box5674_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram72_left 0 0 3 9 (-128630928968585) false).map Grid.toRows)
def box5674_9_gram73_left : Option (Grid 12) := box5674_9_gram73_leftRows.map Grid.ofRows
theorem box5674_9_gram73_left_eq : splitChild? row5674Orientation.signs box5674_9_gram72_left 0 0 3 9 (-128630928968585) false = box5674_9_gram73_left := by decide +kernel

def box5674_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram72_left 0 0 3 9 (-128630928968585) true).map Grid.toRows)
def box5674_9_gram73_right : Option (Grid 12) := box5674_9_gram73_rightRows.map Grid.ofRows
theorem box5674_9_gram73_right_eq : splitChild? row5674Orientation.signs box5674_9_gram72_left 0 0 3 9 (-128630928968585) true = box5674_9_gram73_right := by decide +kernel

theorem box5674_9_gram74_run : box5674_9_gram73_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram73_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram73_left

def box5674_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram73_left 0 0 7 9 (-69358615698396) false).map Grid.toRows)
def box5674_9_gram74_left : Option (Grid 12) := box5674_9_gram74_leftRows.map Grid.ofRows
theorem box5674_9_gram74_left_eq : splitChild? row5674Orientation.signs box5674_9_gram73_left 0 0 7 9 (-69358615698396) false = box5674_9_gram74_left := by decide +kernel

def box5674_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram73_left 0 0 7 9 (-69358615698396) true).map Grid.toRows)
def box5674_9_gram74_right : Option (Grid 12) := box5674_9_gram74_rightRows.map Grid.ofRows
theorem box5674_9_gram74_right_eq : splitChild? row5674Orientation.signs box5674_9_gram73_left 0 0 7 9 (-69358615698396) true = box5674_9_gram74_right := by decide +kernel

theorem box5674_9_gram75_run : box5674_9_gram74_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram74_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram74_left

def box5674_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram74_left 0 0 1 9 (65390315839521) false).map Grid.toRows)
def box5674_9_gram75_left : Option (Grid 12) := box5674_9_gram75_leftRows.map Grid.ofRows
theorem box5674_9_gram75_left_eq : splitChild? row5674Orientation.signs box5674_9_gram74_left 0 0 1 9 (65390315839521) false = box5674_9_gram75_left := by decide +kernel

def box5674_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram74_left 0 0 1 9 (65390315839521) true).map Grid.toRows)
def box5674_9_gram75_right : Option (Grid 12) := box5674_9_gram75_rightRows.map Grid.ofRows
theorem box5674_9_gram75_right_eq : splitChild? row5674Orientation.signs box5674_9_gram74_left 0 0 1 9 (65390315839521) true = box5674_9_gram75_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
