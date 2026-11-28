module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30378_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30378_14_start : Option (Grid 12) := box30378_14_startRows.map Grid.ofRows
theorem box30378_14_start_eq : (some (angleStart row30378Pattern row30378Cuts (208959985835573, 209329421742506))) = box30378_14_start := by decide +kernel

def box30378_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_start.bind (run row30378Orientation.signs 11 0x87ba75b9b7a9a9b798a7ba9797ba87baba97b796b286))).map Grid.toRows)
def box30378_14_gram0_run0 : Option (Grid 12) := box30378_14_gram0_run0Rows.map Grid.ofRows
theorem box30378_14_gram0_run0_eq : (box30378_14_start.bind (run row30378Orientation.signs 11 0x87ba75b9b7a9a9b798a7ba9797ba87baba97b796b286)) = box30378_14_gram0_run0 := by decide +kernel

theorem box30378_14_gram0_run : box30378_14_start.bind (run row30378Orientation.signs 11 0x87ba75b9b7a9a9b798a7ba9797ba87baba97b796b286) = box30378_14_gram0_run0 :=
  box30378_14_gram0_run0_eq

def box30378_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram0_run0 0 0 7 8 (123453186481597) false).map Grid.toRows)
def box30378_14_gram0_left : Option (Grid 12) := box30378_14_gram0_leftRows.map Grid.ofRows
theorem box30378_14_gram0_left_eq : splitChild? row30378Orientation.signs box30378_14_gram0_run0 0 0 7 8 (123453186481597) false = box30378_14_gram0_left := by decide +kernel

def box30378_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram0_run0 0 0 7 8 (123453186481597) true).map Grid.toRows)
def box30378_14_gram0_right : Option (Grid 12) := box30378_14_gram0_rightRows.map Grid.ofRows
theorem box30378_14_gram0_right_eq : splitChild? row30378Orientation.signs box30378_14_gram0_run0 0 0 7 8 (123453186481597) true = box30378_14_gram0_right := by decide +kernel

def box30378_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram0_right.bind (run row30378Orientation.signs 6 0x92b696ba96b798a7978398b7))).map Grid.toRows)
def box30378_14_gram6_run0 : Option (Grid 12) := box30378_14_gram6_run0Rows.map Grid.ofRows
theorem box30378_14_gram6_run0_eq : (box30378_14_gram0_right.bind (run row30378Orientation.signs 6 0x92b696ba96b798a7978398b7)) = box30378_14_gram6_run0 := by decide +kernel

theorem box30378_14_gram6_run : box30378_14_gram0_right.bind (run row30378Orientation.signs 6 0x92b696ba96b798a7978398b7) = box30378_14_gram6_run0 :=
  box30378_14_gram6_run0_eq

def box30378_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram6_run0 0 0 7 8 (154954110179406) false).map Grid.toRows)
def box30378_14_gram6_left : Option (Grid 12) := box30378_14_gram6_leftRows.map Grid.ofRows
theorem box30378_14_gram6_left_eq : splitChild? row30378Orientation.signs box30378_14_gram6_run0 0 0 7 8 (154954110179406) false = box30378_14_gram6_left := by decide +kernel

def box30378_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram6_run0 0 0 7 8 (154954110179406) true).map Grid.toRows)
def box30378_14_gram6_right : Option (Grid 12) := box30378_14_gram6_rightRows.map Grid.ofRows
theorem box30378_14_gram6_right_eq : splitChild? row30378Orientation.signs box30378_14_gram6_run0 0 0 7 8 (154954110179406) true = box30378_14_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
