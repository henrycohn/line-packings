module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21991_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21991_12_start : Option (Grid 12) := box21991_12_startRows.map Grid.ofRows
theorem box21991_12_start_eq : (some (angleStart row21991Pattern row21991Cuts (208590549928640, 208959985835573))) = box21991_12_start := by decide +kernel

def box21991_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_start.bind (run row21991Orientation.signs 17 0x805150212130321071852153321097bab3a9a5b785b7a58773852153946021303210))).map Grid.toRows)
def box21991_12_gram0_run0 : Option (Grid 12) := box21991_12_gram0_run0Rows.map Grid.ofRows
theorem box21991_12_gram0_run0_eq : (box21991_12_start.bind (run row21991Orientation.signs 17 0x805150212130321071852153321097bab3a9a5b785b7a58773852153946021303210)) = box21991_12_gram0_run0 := by decide +kernel

theorem box21991_12_gram0_run : box21991_12_start.bind (run row21991Orientation.signs 17 0x805150212130321071852153321097bab3a9a5b785b7a58773852153946021303210) = box21991_12_gram0_run0 :=
  box21991_12_gram0_run0_eq

def box21991_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram0_run0 0 0 0 7 (135426574732754) false).map Grid.toRows)
def box21991_12_gram0_left : Option (Grid 12) := box21991_12_gram0_leftRows.map Grid.ofRows
theorem box21991_12_gram0_left_eq : splitChild? row21991Orientation.signs box21991_12_gram0_run0 0 0 0 7 (135426574732754) false = box21991_12_gram0_left := by decide +kernel

def box21991_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram0_run0 0 0 0 7 (135426574732754) true).map Grid.toRows)
def box21991_12_gram0_right : Option (Grid 12) := box21991_12_gram0_rightRows.map Grid.ofRows
theorem box21991_12_gram0_right_eq : splitChild? row21991Orientation.signs box21991_12_gram0_run0 0 0 0 7 (135426574732754) true = box21991_12_gram0_right := by decide +kernel

def box21991_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram0_right.bind (run row21991Orientation.signs 5 0x50212130321082a7a253))).map Grid.toRows)
def box21991_12_gram4_run0 : Option (Grid 12) := box21991_12_gram4_run0Rows.map Grid.ofRows
theorem box21991_12_gram4_run0_eq : (box21991_12_gram0_right.bind (run row21991Orientation.signs 5 0x50212130321082a7a253)) = box21991_12_gram4_run0 := by decide +kernel

theorem box21991_12_gram4_run : box21991_12_gram0_right.bind (run row21991Orientation.signs 5 0x50212130321082a7a253) = box21991_12_gram4_run0 :=
  box21991_12_gram4_run0_eq

def box21991_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram4_run0 0 0 0 8 (148429061917799) false).map Grid.toRows)
def box21991_12_gram4_left : Option (Grid 12) := box21991_12_gram4_leftRows.map Grid.ofRows
theorem box21991_12_gram4_left_eq : splitChild? row21991Orientation.signs box21991_12_gram4_run0 0 0 0 8 (148429061917799) false = box21991_12_gram4_left := by decide +kernel

def box21991_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram4_run0 0 0 0 8 (148429061917799) true).map Grid.toRows)
def box21991_12_gram4_right : Option (Grid 12) := box21991_12_gram4_rightRows.map Grid.ofRows
theorem box21991_12_gram4_right_eq : splitChild? row21991Orientation.signs box21991_12_gram4_run0 0 0 0 8 (148429061917799) true = box21991_12_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
