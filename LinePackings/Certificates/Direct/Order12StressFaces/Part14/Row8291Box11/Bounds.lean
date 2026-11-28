module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8291_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box8291_11_start : Option (Grid 12) := box8291_11_startRows.map Grid.ofRows
theorem box8291_11_start_eq : (some (angleStart row8291Pattern row8291Cuts (207851678114774, 208221114021707))) = box8291_11_start := by decide +kernel

def box8291_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_11_start.bind (run row8291Orientation.signs 18 0xb96443717031321087a9b4a892a682a6a28651a4a864b254714360428341a04140212140))).map Grid.toRows)
def box8291_11_gram0_run0 : Option (Grid 12) := box8291_11_gram0_run0Rows.map Grid.ofRows
theorem box8291_11_gram0_run0_eq : (box8291_11_start.bind (run row8291Orientation.signs 18 0xb96443717031321087a9b4a892a682a6a28651a4a864b254714360428341a04140212140)) = box8291_11_gram0_run0 := by decide +kernel

theorem box8291_11_gram0_run : box8291_11_start.bind (run row8291Orientation.signs 18 0xb96443717031321087a9b4a892a682a6a28651a4a864b254714360428341a04140212140) = box8291_11_gram0_run0 :=
  box8291_11_gram0_run0_eq

def box8291_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram0_run0 0 0 0 6 (115052523533644) false).map Grid.toRows)
def box8291_11_gram0_left : Option (Grid 12) := box8291_11_gram0_leftRows.map Grid.ofRows
theorem box8291_11_gram0_left_eq : splitChild? row8291Orientation.signs box8291_11_gram0_run0 0 0 0 6 (115052523533644) false = box8291_11_gram0_left := by decide +kernel

def box8291_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_11_gram0_run0 0 0 0 6 (115052523533644) true).map Grid.toRows)
def box8291_11_gram0_right : Option (Grid 12) := box8291_11_gram0_rightRows.map Grid.ofRows
theorem box8291_11_gram0_right_eq : splitChild? row8291Orientation.signs box8291_11_gram0_run0 0 0 0 6 (115052523533644) true = box8291_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
