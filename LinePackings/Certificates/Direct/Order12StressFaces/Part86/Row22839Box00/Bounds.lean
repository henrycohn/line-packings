module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box22839_0_start : Option (Grid 12) := box22839_0_startRows.map Grid.ofRows
theorem box22839_0_start_eq : (some (angleStart row22839Pattern row22839Cuts (203787883138514, 204157319045446))) = box22839_0_start := by decide +kernel

def box22839_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_start.bind (run row22839Orientation.signs 14 0xa39898a3215321303210b8a9a398b9a6215385718531649021303210))).map Grid.toRows)
def box22839_0_gram0_run0 : Option (Grid 12) := box22839_0_gram0_run0Rows.map Grid.ofRows
theorem box22839_0_gram0_run0_eq : (box22839_0_start.bind (run row22839Orientation.signs 14 0xa39898a3215321303210b8a9a398b9a6215385718531649021303210)) = box22839_0_gram0_run0 := by decide +kernel

theorem box22839_0_gram0_run : box22839_0_start.bind (run row22839Orientation.signs 14 0xa39898a3215321303210b8a9a398b9a6215385718531649021303210) = box22839_0_gram0_run0 :=
  box22839_0_gram0_run0_eq

def box22839_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram0_run0 0 0 4 5 (111320701832466) false).map Grid.toRows)
def box22839_0_gram0_left : Option (Grid 12) := box22839_0_gram0_leftRows.map Grid.ofRows
theorem box22839_0_gram0_left_eq : splitChild? row22839Orientation.signs box22839_0_gram0_run0 0 0 4 5 (111320701832466) false = box22839_0_gram0_left := by decide +kernel

def box22839_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram0_run0 0 0 4 5 (111320701832466) true).map Grid.toRows)
def box22839_0_gram0_right : Option (Grid 12) := box22839_0_gram0_rightRows.map Grid.ofRows
theorem box22839_0_gram0_right_eq : splitChild? row22839Orientation.signs box22839_0_gram0_run0 0 0 4 5 (111320701832466) true = box22839_0_gram0_right := by decide +kernel

def box22839_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_0_gram0_right.bind (run row22839Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box22839_0_gram16_run0 : Option (Grid 12) := box22839_0_gram16_run0Rows.map Grid.ofRows
theorem box22839_0_gram16_run0_eq : (box22839_0_gram0_right.bind (run row22839Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box22839_0_gram16_run0 := by decide +kernel

theorem box22839_0_gram16_run : box22839_0_gram0_right.bind (run row22839Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box22839_0_gram16_run0 :=
  box22839_0_gram16_run0_eq

def box22839_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram16_run0 0 0 4 5 (157739010438956) false).map Grid.toRows)
def box22839_0_gram16_left : Option (Grid 12) := box22839_0_gram16_leftRows.map Grid.ofRows
theorem box22839_0_gram16_left_eq : splitChild? row22839Orientation.signs box22839_0_gram16_run0 0 0 4 5 (157739010438956) false = box22839_0_gram16_left := by decide +kernel

def box22839_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_0_gram16_run0 0 0 4 5 (157739010438956) true).map Grid.toRows)
def box22839_0_gram16_right : Option (Grid 12) := box22839_0_gram16_rightRows.map Grid.ofRows
theorem box22839_0_gram16_right_eq : splitChild? row22839Orientation.signs box22839_0_gram16_run0 0 0 4 5 (157739010438956) true = box22839_0_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
