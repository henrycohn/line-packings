module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box22839_4_start : Option (Grid 12) := box22839_4_startRows.map Grid.ofRows
theorem box22839_4_start_eq : (some (angleStart row22839Pattern row22839Cuts (205265626766245, 205635062673177))) = box22839_4_start := by decide +kernel

def box22839_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_start.bind (run row22839Orientation.signs 12 0x98a321303210b8a9a398a093215385715371735185316490))).map Grid.toRows)
def box22839_4_gram0_run0 : Option (Grid 12) := box22839_4_gram0_run0Rows.map Grid.ofRows
theorem box22839_4_gram0_run0_eq : (box22839_4_start.bind (run row22839Orientation.signs 12 0x98a321303210b8a9a398a093215385715371735185316490)) = box22839_4_gram0_run0 := by decide +kernel

theorem box22839_4_gram0_run : box22839_4_start.bind (run row22839Orientation.signs 12 0x98a321303210b8a9a398a093215385715371735185316490) = box22839_4_gram0_run0 :=
  box22839_4_gram0_run0_eq

def box22839_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram0_run0 0 0 4 5 (114066519206825) false).map Grid.toRows)
def box22839_4_gram0_left : Option (Grid 12) := box22839_4_gram0_leftRows.map Grid.ofRows
theorem box22839_4_gram0_left_eq : splitChild? row22839Orientation.signs box22839_4_gram0_run0 0 0 4 5 (114066519206825) false = box22839_4_gram0_left := by decide +kernel

def box22839_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram0_run0 0 0 4 5 (114066519206825) true).map Grid.toRows)
def box22839_4_gram0_right : Option (Grid 12) := box22839_4_gram0_rightRows.map Grid.ofRows
theorem box22839_4_gram0_right_eq : splitChild? row22839Orientation.signs box22839_4_gram0_run0 0 0 4 5 (114066519206825) true = box22839_4_gram0_right := by decide +kernel

def box22839_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram0_right.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box22839_4_gram28_run0 : Option (Grid 12) := box22839_4_gram28_run0Rows.map Grid.ofRows
theorem box22839_4_gram28_run0_eq : (box22839_4_gram0_right.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box22839_4_gram28_run0 := by decide +kernel

theorem box22839_4_gram28_run : box22839_4_gram0_right.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box22839_4_gram28_run0 :=
  box22839_4_gram28_run0_eq

def box22839_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram28_run0 0 0 4 5 (159850790940001) false).map Grid.toRows)
def box22839_4_gram28_left : Option (Grid 12) := box22839_4_gram28_leftRows.map Grid.ofRows
theorem box22839_4_gram28_left_eq : splitChild? row22839Orientation.signs box22839_4_gram28_run0 0 0 4 5 (159850790940001) false = box22839_4_gram28_left := by decide +kernel

def box22839_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram28_run0 0 0 4 5 (159850790940001) true).map Grid.toRows)
def box22839_4_gram28_right : Option (Grid 12) := box22839_4_gram28_rightRows.map Grid.ofRows
theorem box22839_4_gram28_right_eq : splitChild? row22839Orientation.signs box22839_4_gram28_run0 0 0 4 5 (159850790940001) true = box22839_4_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
