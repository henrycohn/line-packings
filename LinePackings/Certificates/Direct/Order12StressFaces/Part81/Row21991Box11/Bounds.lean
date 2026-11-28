module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21991_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21991_11_start : Option (Grid 12) := box21991_11_startRows.map Grid.ofRows
theorem box21991_11_start_eq : (some (angleStart row21991Pattern row21991Cuts (208221114021707, 208590549928640))) = box21991_11_start := by decide +kernel

def box21991_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_start.bind (run row21991Orientation.signs 24 0x215321303210215321303210215380515021213032107385718521532130321097ba85b7a58721533251946021303210))).map Grid.toRows)
def box21991_11_gram0_run0 : Option (Grid 12) := box21991_11_gram0_run0Rows.map Grid.ofRows
theorem box21991_11_gram0_run0_eq : (box21991_11_start.bind (run row21991Orientation.signs 24 0x215321303210215321303210215380515021213032107385718521532130321097ba85b7a58721533251946021303210)) = box21991_11_gram0_run0 := by decide +kernel

theorem box21991_11_gram0_run : box21991_11_start.bind (run row21991Orientation.signs 24 0x215321303210215321303210215380515021213032107385718521532130321097ba85b7a58721533251946021303210) = box21991_11_gram0_run0 :=
  box21991_11_gram0_run0_eq

def box21991_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram0_run0 0 0 0 7 (134566209802713) false).map Grid.toRows)
def box21991_11_gram0_left : Option (Grid 12) := box21991_11_gram0_leftRows.map Grid.ofRows
theorem box21991_11_gram0_left_eq : splitChild? row21991Orientation.signs box21991_11_gram0_run0 0 0 0 7 (134566209802713) false = box21991_11_gram0_left := by decide +kernel

def box21991_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram0_run0 0 0 0 7 (134566209802713) true).map Grid.toRows)
def box21991_11_gram0_right : Option (Grid 12) := box21991_11_gram0_rightRows.map Grid.ofRows
theorem box21991_11_gram0_right_eq : splitChild? row21991Orientation.signs box21991_11_gram0_run0 0 0 0 7 (134566209802713) true = box21991_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
