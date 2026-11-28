module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27679_9_start : Option (Grid 12) := box27679_9_startRows.map Grid.ofRows
theorem box27679_9_start_eq : (some (angleStart row27679Pattern row27679Cuts (207112806300908, 207482242207841))) = box27679_9_start := by decide +kernel

def box27679_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_start.bind (run row27679Orientation.signs 10 0x321021303210b184756371639753853121303210))).map Grid.toRows)
def box27679_9_gram0_run0 : Option (Grid 12) := box27679_9_gram0_run0Rows.map Grid.ofRows
theorem box27679_9_gram0_run0_eq : (box27679_9_start.bind (run row27679Orientation.signs 10 0x321021303210b184756371639753853121303210)) = box27679_9_gram0_run0 := by decide +kernel

theorem box27679_9_gram0_run : box27679_9_start.bind (run row27679Orientation.signs 10 0x321021303210b184756371639753853121303210) = box27679_9_gram0_run0 :=
  box27679_9_gram0_run0_eq

def box27679_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram0_run0 0 0 3 4 (126982558150671) false).map Grid.toRows)
def box27679_9_gram0_left : Option (Grid 12) := box27679_9_gram0_leftRows.map Grid.ofRows
theorem box27679_9_gram0_left_eq : splitChild? row27679Orientation.signs box27679_9_gram0_run0 0 0 3 4 (126982558150671) false = box27679_9_gram0_left := by decide +kernel

def box27679_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram0_run0 0 0 3 4 (126982558150671) true).map Grid.toRows)
def box27679_9_gram0_right : Option (Grid 12) := box27679_9_gram0_rightRows.map Grid.ofRows
theorem box27679_9_gram0_right_eq : splitChild? row27679Orientation.signs box27679_9_gram0_run0 0 0 3 4 (126982558150671) true = box27679_9_gram0_right := by decide +kernel

def box27679_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431))).map Grid.toRows)
def box27679_9_gram1_run0 : Option (Grid 12) := box27679_9_gram1_run0Rows.map Grid.ofRows
theorem box27679_9_gram1_run0_eq : (box27679_9_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431)) = box27679_9_gram1_run0 := by decide +kernel

theorem box27679_9_gram1_run : box27679_9_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431) = box27679_9_gram1_run0 :=
  box27679_9_gram1_run0_eq

def box27679_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram1_run0 0 0 1 7 (-99105104960547) false).map Grid.toRows)
def box27679_9_gram1_left : Option (Grid 12) := box27679_9_gram1_leftRows.map Grid.ofRows
theorem box27679_9_gram1_left_eq : splitChild? row27679Orientation.signs box27679_9_gram1_run0 0 0 1 7 (-99105104960547) false = box27679_9_gram1_left := by decide +kernel

def box27679_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram1_run0 0 0 1 7 (-99105104960547) true).map Grid.toRows)
def box27679_9_gram1_right : Option (Grid 12) := box27679_9_gram1_rightRows.map Grid.ofRows
theorem box27679_9_gram1_right_eq : splitChild? row27679Orientation.signs box27679_9_gram1_run0 0 0 1 7 (-99105104960547) true = box27679_9_gram1_right := by decide +kernel

theorem box27679_9_gram15_run : box27679_9_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram1_right

def box27679_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram1_right 0 0 1 7 (-61211255911231) false).map Grid.toRows)
def box27679_9_gram15_left : Option (Grid 12) := box27679_9_gram15_leftRows.map Grid.ofRows
theorem box27679_9_gram15_left_eq : splitChild? row27679Orientation.signs box27679_9_gram1_right 0 0 1 7 (-61211255911231) false = box27679_9_gram15_left := by decide +kernel

def box27679_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram1_right 0 0 1 7 (-61211255911231) true).map Grid.toRows)
def box27679_9_gram15_right : Option (Grid 12) := box27679_9_gram15_rightRows.map Grid.ofRows
theorem box27679_9_gram15_right_eq : splitChild? row27679Orientation.signs box27679_9_gram1_right 0 0 1 7 (-61211255911231) true = box27679_9_gram15_right := by decide +kernel

def box27679_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_9_gram50_run0 : Option (Grid 12) := box27679_9_gram50_run0Rows.map Grid.ofRows
theorem box27679_9_gram50_run0_eq : (box27679_9_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_9_gram50_run0 := by decide +kernel

theorem box27679_9_gram50_run : box27679_9_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_9_gram50_run0 :=
  box27679_9_gram50_run0_eq

def box27679_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram50_run0 0 0 1 7 (-99105104960547) false).map Grid.toRows)
def box27679_9_gram50_left : Option (Grid 12) := box27679_9_gram50_leftRows.map Grid.ofRows
theorem box27679_9_gram50_left_eq : splitChild? row27679Orientation.signs box27679_9_gram50_run0 0 0 1 7 (-99105104960547) false = box27679_9_gram50_left := by decide +kernel

def box27679_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram50_run0 0 0 1 7 (-99105104960547) true).map Grid.toRows)
def box27679_9_gram50_right : Option (Grid 12) := box27679_9_gram50_rightRows.map Grid.ofRows
theorem box27679_9_gram50_right_eq : splitChild? row27679Orientation.signs box27679_9_gram50_run0 0 0 1 7 (-99105104960547) true = box27679_9_gram50_right := by decide +kernel

def box27679_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram50_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_9_gram51_run0 : Option (Grid 12) := box27679_9_gram51_run0Rows.map Grid.ofRows
theorem box27679_9_gram51_run0_eq : (box27679_9_gram50_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_9_gram51_run0 := by decide +kernel

theorem box27679_9_gram51_run : box27679_9_gram50_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_9_gram51_run0 :=
  box27679_9_gram51_run0_eq

def box27679_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram51_run0 0 0 3 4 (166704933016332) false).map Grid.toRows)
def box27679_9_gram51_left : Option (Grid 12) := box27679_9_gram51_leftRows.map Grid.ofRows
theorem box27679_9_gram51_left_eq : splitChild? row27679Orientation.signs box27679_9_gram51_run0 0 0 3 4 (166704933016332) false = box27679_9_gram51_left := by decide +kernel

def box27679_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram51_run0 0 0 3 4 (166704933016332) true).map Grid.toRows)
def box27679_9_gram51_right : Option (Grid 12) := box27679_9_gram51_rightRows.map Grid.ofRows
theorem box27679_9_gram51_right_eq : splitChild? row27679Orientation.signs box27679_9_gram51_run0 0 0 3 4 (166704933016332) true = box27679_9_gram51_right := by decide +kernel

def box27679_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram51_left.bind (run row27679Orientation.signs 2 0x91434031))).map Grid.toRows)
def box27679_9_gram52_run0 : Option (Grid 12) := box27679_9_gram52_run0Rows.map Grid.ofRows
theorem box27679_9_gram52_run0_eq : (box27679_9_gram51_left.bind (run row27679Orientation.signs 2 0x91434031)) = box27679_9_gram52_run0 := by decide +kernel

theorem box27679_9_gram52_run : box27679_9_gram51_left.bind (run row27679Orientation.signs 2 0x91434031) = box27679_9_gram52_run0 :=
  box27679_9_gram52_run0_eq

def box27679_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram52_run0 0 0 1 7 (-136998954009864) false).map Grid.toRows)
def box27679_9_gram52_left : Option (Grid 12) := box27679_9_gram52_leftRows.map Grid.ofRows
theorem box27679_9_gram52_left_eq : splitChild? row27679Orientation.signs box27679_9_gram52_run0 0 0 1 7 (-136998954009864) false = box27679_9_gram52_left := by decide +kernel

def box27679_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram52_run0 0 0 1 7 (-136998954009864) true).map Grid.toRows)
def box27679_9_gram52_right : Option (Grid 12) := box27679_9_gram52_rightRows.map Grid.ofRows
theorem box27679_9_gram52_right_eq : splitChild? row27679Orientation.signs box27679_9_gram52_run0 0 0 1 7 (-136998954009864) true = box27679_9_gram52_right := by decide +kernel

theorem box27679_9_gram54_run : box27679_9_gram52_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram52_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram52_right

def box27679_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram52_right 0 0 3 4 (146843745583501) false).map Grid.toRows)
def box27679_9_gram54_left : Option (Grid 12) := box27679_9_gram54_leftRows.map Grid.ofRows
theorem box27679_9_gram54_left_eq : splitChild? row27679Orientation.signs box27679_9_gram52_right 0 0 3 4 (146843745583501) false = box27679_9_gram54_left := by decide +kernel

def box27679_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram52_right 0 0 3 4 (146843745583501) true).map Grid.toRows)
def box27679_9_gram54_right : Option (Grid 12) := box27679_9_gram54_rightRows.map Grid.ofRows
theorem box27679_9_gram54_right_eq : splitChild? row27679Orientation.signs box27679_9_gram52_right 0 0 3 4 (146843745583501) true = box27679_9_gram54_right := by decide +kernel

def box27679_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram54_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_9_gram70_run0 : Option (Grid 12) := box27679_9_gram70_run0Rows.map Grid.ofRows
theorem box27679_9_gram70_run0_eq : (box27679_9_gram54_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_9_gram70_run0 := by decide +kernel

theorem box27679_9_gram70_run : box27679_9_gram54_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_9_gram70_run0 :=
  box27679_9_gram70_run0_eq

def box27679_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram70_run0 0 0 1 7 (-118052029485206) false).map Grid.toRows)
def box27679_9_gram70_left : Option (Grid 12) := box27679_9_gram70_leftRows.map Grid.ofRows
theorem box27679_9_gram70_left_eq : splitChild? row27679Orientation.signs box27679_9_gram70_run0 0 0 1 7 (-118052029485206) false = box27679_9_gram70_left := by decide +kernel

def box27679_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram70_run0 0 0 1 7 (-118052029485206) true).map Grid.toRows)
def box27679_9_gram70_right : Option (Grid 12) := box27679_9_gram70_rightRows.map Grid.ofRows
theorem box27679_9_gram70_right_eq : splitChild? row27679Orientation.signs box27679_9_gram70_run0 0 0 1 7 (-118052029485206) true = box27679_9_gram70_right := by decide +kernel

theorem box27679_9_gram80_run : box27679_9_gram70_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram70_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram70_right

def box27679_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram70_right 0 0 3 4 (156774339299916) false).map Grid.toRows)
def box27679_9_gram80_left : Option (Grid 12) := box27679_9_gram80_leftRows.map Grid.ofRows
theorem box27679_9_gram80_left_eq : splitChild? row27679Orientation.signs box27679_9_gram70_right 0 0 3 4 (156774339299916) false = box27679_9_gram80_left := by decide +kernel

def box27679_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram70_right 0 0 3 4 (156774339299916) true).map Grid.toRows)
def box27679_9_gram80_right : Option (Grid 12) := box27679_9_gram80_rightRows.map Grid.ofRows
theorem box27679_9_gram80_right_eq : splitChild? row27679Orientation.signs box27679_9_gram70_right 0 0 3 4 (156774339299916) true = box27679_9_gram80_right := by decide +kernel

theorem box27679_9_gram114_run : box27679_9_gram50_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram50_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram50_right

def box27679_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram50_right 0 0 3 4 (166704933016332) false).map Grid.toRows)
def box27679_9_gram114_left : Option (Grid 12) := box27679_9_gram114_leftRows.map Grid.ofRows
theorem box27679_9_gram114_left_eq : splitChild? row27679Orientation.signs box27679_9_gram50_right 0 0 3 4 (166704933016332) false = box27679_9_gram114_left := by decide +kernel

def box27679_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram50_right 0 0 3 4 (166704933016332) true).map Grid.toRows)
def box27679_9_gram114_right : Option (Grid 12) := box27679_9_gram114_rightRows.map Grid.ofRows
theorem box27679_9_gram114_right_eq : splitChild? row27679Orientation.signs box27679_9_gram50_right 0 0 3 4 (166704933016332) true = box27679_9_gram114_right := by decide +kernel

def box27679_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram114_left.bind (run row27679Orientation.signs 3 0xb08380434031))).map Grid.toRows)
def box27679_9_gram115_run0 : Option (Grid 12) := box27679_9_gram115_run0Rows.map Grid.ofRows
theorem box27679_9_gram115_run0_eq : (box27679_9_gram114_left.bind (run row27679Orientation.signs 3 0xb08380434031)) = box27679_9_gram115_run0 := by decide +kernel

theorem box27679_9_gram115_run : box27679_9_gram114_left.bind (run row27679Orientation.signs 3 0xb08380434031) = box27679_9_gram115_run0 :=
  box27679_9_gram115_run0_eq

def box27679_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram115_run0 0 0 1 7 (-61211255911231) false).map Grid.toRows)
def box27679_9_gram115_left : Option (Grid 12) := box27679_9_gram115_leftRows.map Grid.ofRows
theorem box27679_9_gram115_left_eq : splitChild? row27679Orientation.signs box27679_9_gram115_run0 0 0 1 7 (-61211255911231) false = box27679_9_gram115_left := by decide +kernel

def box27679_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram115_run0 0 0 1 7 (-61211255911231) true).map Grid.toRows)
def box27679_9_gram115_right : Option (Grid 12) := box27679_9_gram115_rightRows.map Grid.ofRows
theorem box27679_9_gram115_right_eq : splitChild? row27679Orientation.signs box27679_9_gram115_run0 0 0 1 7 (-61211255911231) true = box27679_9_gram115_right := by decide +kernel

theorem box27679_9_gram116_run : box27679_9_gram115_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram115_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram115_left

def box27679_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram115_left 0 0 3 4 (146843745583501) false).map Grid.toRows)
def box27679_9_gram116_left : Option (Grid 12) := box27679_9_gram116_leftRows.map Grid.ofRows
theorem box27679_9_gram116_left_eq : splitChild? row27679Orientation.signs box27679_9_gram115_left 0 0 3 4 (146843745583501) false = box27679_9_gram116_left := by decide +kernel

def box27679_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram115_left 0 0 3 4 (146843745583501) true).map Grid.toRows)
def box27679_9_gram116_right : Option (Grid 12) := box27679_9_gram116_rightRows.map Grid.ofRows
theorem box27679_9_gram116_right_eq : splitChild? row27679Orientation.signs box27679_9_gram115_left 0 0 3 4 (146843745583501) true = box27679_9_gram116_right := by decide +kernel

def box27679_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram116_left.bind (run row27679Orientation.signs 1 0x5431))).map Grid.toRows)
def box27679_9_gram117_run0 : Option (Grid 12) := box27679_9_gram117_run0Rows.map Grid.ofRows
theorem box27679_9_gram117_run0_eq : (box27679_9_gram116_left.bind (run row27679Orientation.signs 1 0x5431)) = box27679_9_gram117_run0 := by decide +kernel

theorem box27679_9_gram117_run : box27679_9_gram116_left.bind (run row27679Orientation.signs 1 0x5431) = box27679_9_gram117_run0 :=
  box27679_9_gram117_run0_eq

def box27679_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram117_run0 0 0 1 7 (-80158180435889) false).map Grid.toRows)
def box27679_9_gram117_left : Option (Grid 12) := box27679_9_gram117_leftRows.map Grid.ofRows
theorem box27679_9_gram117_left_eq : splitChild? row27679Orientation.signs box27679_9_gram117_run0 0 0 1 7 (-80158180435889) false = box27679_9_gram117_left := by decide +kernel

def box27679_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram117_run0 0 0 1 7 (-80158180435889) true).map Grid.toRows)
def box27679_9_gram117_right : Option (Grid 12) := box27679_9_gram117_rightRows.map Grid.ofRows
theorem box27679_9_gram117_right_eq : splitChild? row27679Orientation.signs box27679_9_gram117_run0 0 0 1 7 (-80158180435889) true = box27679_9_gram117_right := by decide +kernel

theorem box27679_9_gram118_run : box27679_9_gram117_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram117_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram117_left

def box27679_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram117_left 0 0 3 4 (136913151867086) false).map Grid.toRows)
def box27679_9_gram118_left : Option (Grid 12) := box27679_9_gram118_leftRows.map Grid.ofRows
theorem box27679_9_gram118_left_eq : splitChild? row27679Orientation.signs box27679_9_gram117_left 0 0 3 4 (136913151867086) false = box27679_9_gram118_left := by decide +kernel

def box27679_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram117_left 0 0 3 4 (136913151867086) true).map Grid.toRows)
def box27679_9_gram118_right : Option (Grid 12) := box27679_9_gram118_rightRows.map Grid.ofRows
theorem box27679_9_gram118_right_eq : splitChild? row27679Orientation.signs box27679_9_gram117_left 0 0 3 4 (136913151867086) true = box27679_9_gram118_right := by decide +kernel

theorem box27679_9_gram137_run : box27679_9_gram117_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram117_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram117_right

def box27679_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram117_right 0 0 3 4 (136913151867086) false).map Grid.toRows)
def box27679_9_gram137_left : Option (Grid 12) := box27679_9_gram137_leftRows.map Grid.ofRows
theorem box27679_9_gram137_left_eq : splitChild? row27679Orientation.signs box27679_9_gram117_right 0 0 3 4 (136913151867086) false = box27679_9_gram137_left := by decide +kernel

def box27679_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram117_right 0 0 3 4 (136913151867086) true).map Grid.toRows)
def box27679_9_gram137_right : Option (Grid 12) := box27679_9_gram137_rightRows.map Grid.ofRows
theorem box27679_9_gram137_right_eq : splitChild? row27679Orientation.signs box27679_9_gram117_right 0 0 3 4 (136913151867086) true = box27679_9_gram137_right := by decide +kernel

def box27679_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram116_right.bind (run row27679Orientation.signs 2 0xb1939143))).map Grid.toRows)
def box27679_9_gram156_run0 : Option (Grid 12) := box27679_9_gram156_run0Rows.map Grid.ofRows
theorem box27679_9_gram156_run0_eq : (box27679_9_gram116_right.bind (run row27679Orientation.signs 2 0xb1939143)) = box27679_9_gram156_run0 := by decide +kernel

theorem box27679_9_gram156_run : box27679_9_gram116_right.bind (run row27679Orientation.signs 2 0xb1939143) = box27679_9_gram156_run0 :=
  box27679_9_gram156_run0_eq

def box27679_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram156_run0 0 0 1 7 (-80158180435889) false).map Grid.toRows)
def box27679_9_gram156_left : Option (Grid 12) := box27679_9_gram156_leftRows.map Grid.ofRows
theorem box27679_9_gram156_left_eq : splitChild? row27679Orientation.signs box27679_9_gram156_run0 0 0 1 7 (-80158180435889) false = box27679_9_gram156_left := by decide +kernel

def box27679_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram156_run0 0 0 1 7 (-80158180435889) true).map Grid.toRows)
def box27679_9_gram156_right : Option (Grid 12) := box27679_9_gram156_rightRows.map Grid.ofRows
theorem box27679_9_gram156_right_eq : splitChild? row27679Orientation.signs box27679_9_gram156_run0 0 0 1 7 (-80158180435889) true = box27679_9_gram156_right := by decide +kernel

theorem box27679_9_gram157_run : box27679_9_gram156_left.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram156_left :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram156_left

def box27679_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram156_left 0 0 3 4 (156774339299916) false).map Grid.toRows)
def box27679_9_gram157_left : Option (Grid 12) := box27679_9_gram157_leftRows.map Grid.ofRows
theorem box27679_9_gram157_left_eq : splitChild? row27679Orientation.signs box27679_9_gram156_left 0 0 3 4 (156774339299916) false = box27679_9_gram157_left := by decide +kernel

def box27679_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram156_left 0 0 3 4 (156774339299916) true).map Grid.toRows)
def box27679_9_gram157_right : Option (Grid 12) := box27679_9_gram157_rightRows.map Grid.ofRows
theorem box27679_9_gram157_right_eq : splitChild? row27679Orientation.signs box27679_9_gram156_left 0 0 3 4 (156774339299916) true = box27679_9_gram157_right := by decide +kernel

theorem box27679_9_gram193_run : box27679_9_gram115_right.bind (run row27679Orientation.signs 0 0x0) = box27679_9_gram115_right :=
  run_from_zero row27679Orientation.signs 0 box27679_9_gram115_right

def box27679_9_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram115_right 0 0 3 4 (146843745583501) false).map Grid.toRows)
def box27679_9_gram193_left : Option (Grid 12) := box27679_9_gram193_leftRows.map Grid.ofRows
theorem box27679_9_gram193_left_eq : splitChild? row27679Orientation.signs box27679_9_gram115_right 0 0 3 4 (146843745583501) false = box27679_9_gram193_left := by decide +kernel

def box27679_9_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram115_right 0 0 3 4 (146843745583501) true).map Grid.toRows)
def box27679_9_gram193_right : Option (Grid 12) := box27679_9_gram193_rightRows.map Grid.ofRows
theorem box27679_9_gram193_right_eq : splitChild? row27679Orientation.signs box27679_9_gram115_right 0 0 3 4 (146843745583501) true = box27679_9_gram193_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
