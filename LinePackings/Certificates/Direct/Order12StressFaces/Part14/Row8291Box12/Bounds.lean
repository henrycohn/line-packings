module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8291_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box8291_12_start : Option (Grid 12) := box8291_12_startRows.map Grid.ofRows
theorem box8291_12_start_eq : (some (angleStart row8291Pattern row8291Cuts (208221114021707, 208590549928640))) = box8291_12_start := by decide +kernel

def box8291_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_start.bind (run row8291Orientation.signs 15 0x321043714021214087a9b4a892a682a651a4b374a864b25471438341a041))).map Grid.toRows)
def box8291_12_gram0_run0 : Option (Grid 12) := box8291_12_gram0_run0Rows.map Grid.ofRows
theorem box8291_12_gram0_run0_eq : (box8291_12_start.bind (run row8291Orientation.signs 15 0x321043714021214087a9b4a892a682a651a4b374a864b25471438341a041)) = box8291_12_gram0_run0 := by decide +kernel

theorem box8291_12_gram0_run : box8291_12_start.bind (run row8291Orientation.signs 15 0x321043714021214087a9b4a892a682a651a4b374a864b25471438341a041) = box8291_12_gram0_run0 :=
  box8291_12_gram0_run0_eq

def box8291_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram0_run0 0 0 0 6 (115134239152676) false).map Grid.toRows)
def box8291_12_gram0_left : Option (Grid 12) := box8291_12_gram0_leftRows.map Grid.ofRows
theorem box8291_12_gram0_left_eq : splitChild? row8291Orientation.signs box8291_12_gram0_run0 0 0 0 6 (115134239152676) false = box8291_12_gram0_left := by decide +kernel

def box8291_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram0_run0 0 0 0 6 (115134239152676) true).map Grid.toRows)
def box8291_12_gram0_right : Option (Grid 12) := box8291_12_gram0_rightRows.map Grid.ofRows
theorem box8291_12_gram0_right_eq : splitChild? row8291Orientation.signs box8291_12_gram0_run0 0 0 0 6 (115134239152676) true = box8291_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
