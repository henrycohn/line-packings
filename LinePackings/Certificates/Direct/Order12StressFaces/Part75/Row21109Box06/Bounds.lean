module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21109_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box21109_6_start : Option (Grid 12) := box21109_6_startRows.map Grid.ofRows
theorem box21109_6_start_eq : (some (angleStart row21109Pattern row21109Cuts (207112806300908, 207482242207841))) = box21109_6_start := by decide +kernel

def box21109_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_start.bind (run row21109Orientation.signs 32 0x804354815021213032107054845321535481502121303210b083845321535410b375b593543242315021213032102153805150212130321074857385847595a32153a0439043324021306310))).map Grid.toRows)
def box21109_6_gram0_run0 : Option (Grid 12) := box21109_6_gram0_run0Rows.map Grid.ofRows
theorem box21109_6_gram0_run0_eq : (box21109_6_start.bind (run row21109Orientation.signs 32 0x804354815021213032107054845321535481502121303210b083845321535410b375b593543242315021213032102153805150212130321074857385847595a32153a0439043324021306310)) = box21109_6_gram0_run0 := by decide +kernel

def box21109_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram0_run0.bind (run row21109Orientation.signs 6 0x804354815021213032107054))).map Grid.toRows)
def box21109_6_gram0_run32 : Option (Grid 12) := box21109_6_gram0_run32Rows.map Grid.ofRows
theorem box21109_6_gram0_run32_eq : (box21109_6_gram0_run0.bind (run row21109Orientation.signs 6 0x804354815021213032107054)) = box21109_6_gram0_run32 := by decide +kernel

theorem box21109_6_gram0_run : box21109_6_start.bind (run row21109Orientation.signs 38 0x804354815021213032107054845321535481502121303210b083845321535410b375b593543242315021213032102153805150212130321074857385847595a32153a0439043324021306310) = box21109_6_gram0_run32 :=
  run_from_eq row21109Orientation.signs 32 6 0x804354815021213032107054845321535481502121303210b083845321535410b375b593543242315021213032102153805150212130321074857385847595a32153a0439043324021306310 box21109_6_gram0_run0_eq (box21109_6_gram0_run32_eq)

def box21109_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram0_run32 0 0 0 7 (143233483144914) false).map Grid.toRows)
def box21109_6_gram0_left : Option (Grid 12) := box21109_6_gram0_leftRows.map Grid.ofRows
theorem box21109_6_gram0_left_eq : splitChild? row21109Orientation.signs box21109_6_gram0_run32 0 0 0 7 (143233483144914) false = box21109_6_gram0_left := by decide +kernel

def box21109_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram0_run32 0 0 0 7 (143233483144914) true).map Grid.toRows)
def box21109_6_gram0_right : Option (Grid 12) := box21109_6_gram0_rightRows.map Grid.ofRows
theorem box21109_6_gram0_right_eq : splitChild? row21109Orientation.signs box21109_6_gram0_run32 0 0 0 7 (143233483144914) true = box21109_6_gram0_right := by decide +kernel

theorem box21109_6_gram2_run : box21109_6_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_6_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_6_gram0_right

def box21109_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram0_right 0 0 1 2 (83508573173160) false).map Grid.toRows)
def box21109_6_gram2_left : Option (Grid 12) := box21109_6_gram2_leftRows.map Grid.ofRows
theorem box21109_6_gram2_left_eq : splitChild? row21109Orientation.signs box21109_6_gram0_right 0 0 1 2 (83508573173160) false = box21109_6_gram2_left := by decide +kernel

def box21109_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram0_right 0 0 1 2 (83508573173160) true).map Grid.toRows)
def box21109_6_gram2_right : Option (Grid 12) := box21109_6_gram2_rightRows.map Grid.ofRows
theorem box21109_6_gram2_right_eq : splitChild? row21109Orientation.signs box21109_6_gram0_right 0 0 1 2 (83508573173160) true = box21109_6_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
