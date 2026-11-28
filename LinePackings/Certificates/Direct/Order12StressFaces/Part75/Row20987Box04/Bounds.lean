module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box20987_4_start : Option (Grid 12) := box20987_4_startRows.map Grid.ofRows
theorem box20987_4_start_eq : (some (angleStart row20987Pattern row20987Cuts (205265626766245, 205635062673177))) = box20987_4_start := by decide +kernel

def box20987_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_start.bind (run row20987Orientation.signs 8 0x21535471853132606340213063103210))).map Grid.toRows)
def box20987_4_gram0_run0 : Option (Grid 12) := box20987_4_gram0_run0Rows.map Grid.ofRows
theorem box20987_4_gram0_run0_eq : (box20987_4_start.bind (run row20987Orientation.signs 8 0x21535471853132606340213063103210)) = box20987_4_gram0_run0 := by decide +kernel

theorem box20987_4_gram0_run : box20987_4_start.bind (run row20987Orientation.signs 8 0x21535471853132606340213063103210) = box20987_4_gram0_run0 :=
  box20987_4_gram0_run0_eq

def box20987_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram0_run0 0 0 0 11 (60689357013308) false).map Grid.toRows)
def box20987_4_gram0_left : Option (Grid 12) := box20987_4_gram0_leftRows.map Grid.ofRows
theorem box20987_4_gram0_left_eq : splitChild? row20987Orientation.signs box20987_4_gram0_run0 0 0 0 11 (60689357013308) false = box20987_4_gram0_left := by decide +kernel

def box20987_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram0_run0 0 0 0 11 (60689357013308) true).map Grid.toRows)
def box20987_4_gram0_right : Option (Grid 12) := box20987_4_gram0_rightRows.map Grid.ofRows
theorem box20987_4_gram0_right_eq : splitChild? row20987Orientation.signs box20987_4_gram0_run0 0 0 0 11 (60689357013308) true = box20987_4_gram0_right := by decide +kernel

def box20987_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram0_right.bind (run row20987Orientation.signs 17 0x70545410502121303210215321303210215370322130321021532130321021303210))).map Grid.toRows)
def box20987_4_gram14_run0 : Option (Grid 12) := box20987_4_gram14_run0Rows.map Grid.ofRows
theorem box20987_4_gram14_run0_eq : (box20987_4_gram0_right.bind (run row20987Orientation.signs 17 0x70545410502121303210215321303210215370322130321021532130321021303210)) = box20987_4_gram14_run0 := by decide +kernel

theorem box20987_4_gram14_run : box20987_4_gram0_right.bind (run row20987Orientation.signs 17 0x70545410502121303210215321303210215370322130321021532130321021303210) = box20987_4_gram14_run0 :=
  box20987_4_gram14_run0_eq

def box20987_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram14_run0 0 0 0 11 (133162209843242) false).map Grid.toRows)
def box20987_4_gram14_left : Option (Grid 12) := box20987_4_gram14_leftRows.map Grid.ofRows
theorem box20987_4_gram14_left_eq : splitChild? row20987Orientation.signs box20987_4_gram14_run0 0 0 0 11 (133162209843242) false = box20987_4_gram14_left := by decide +kernel

def box20987_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram14_run0 0 0 0 11 (133162209843242) true).map Grid.toRows)
def box20987_4_gram14_right : Option (Grid 12) := box20987_4_gram14_rightRows.map Grid.ofRows
theorem box20987_4_gram14_right_eq : splitChild? row20987Orientation.signs box20987_4_gram14_run0 0 0 0 11 (133162209843242) true = box20987_4_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
