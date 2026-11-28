module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27679_14_start : Option (Grid 12) := box27679_14_startRows.map Grid.ofRows
theorem box27679_14_start_eq : (some (angleStart row27679Pattern row27679Cuts (208959985835573, 209329421742506))) = box27679_14_start := by decide +kernel

def box27679_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_start.bind (run row27679Orientation.signs 7 0x213032102130b184756371638531))).map Grid.toRows)
def box27679_14_gram0_run0 : Option (Grid 12) := box27679_14_gram0_run0Rows.map Grid.ofRows
theorem box27679_14_gram0_run0_eq : (box27679_14_start.bind (run row27679Orientation.signs 7 0x213032102130b184756371638531)) = box27679_14_gram0_run0 := by decide +kernel

theorem box27679_14_gram0_run : box27679_14_start.bind (run row27679Orientation.signs 7 0x213032102130b184756371638531) = box27679_14_gram0_run0 :=
  box27679_14_gram0_run0_eq

def box27679_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram0_run0 0 0 3 4 (126587037229733) false).map Grid.toRows)
def box27679_14_gram0_left : Option (Grid 12) := box27679_14_gram0_leftRows.map Grid.ofRows
theorem box27679_14_gram0_left_eq : splitChild? row27679Orientation.signs box27679_14_gram0_run0 0 0 3 4 (126587037229733) false = box27679_14_gram0_left := by decide +kernel

def box27679_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram0_run0 0 0 3 4 (126587037229733) true).map Grid.toRows)
def box27679_14_gram0_right : Option (Grid 12) := box27679_14_gram0_rightRows.map Grid.ofRows
theorem box27679_14_gram0_right_eq : splitChild? row27679Orientation.signs box27679_14_gram0_run0 0 0 3 4 (126587037229733) true = box27679_14_gram0_right := by decide +kernel

def box27679_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431))).map Grid.toRows)
def box27679_14_gram1_run0 : Option (Grid 12) := box27679_14_gram1_run0Rows.map Grid.ofRows
theorem box27679_14_gram1_run0_eq : (box27679_14_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431)) = box27679_14_gram1_run0 := by decide +kernel

theorem box27679_14_gram1_run : box27679_14_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431) = box27679_14_gram1_run0 :=
  box27679_14_gram1_run0_eq

def box27679_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram1_run0 0 0 1 7 (-96436964145977) false).map Grid.toRows)
def box27679_14_gram1_left : Option (Grid 12) := box27679_14_gram1_leftRows.map Grid.ofRows
theorem box27679_14_gram1_left_eq : splitChild? row27679Orientation.signs box27679_14_gram1_run0 0 0 1 7 (-96436964145977) false = box27679_14_gram1_left := by decide +kernel

def box27679_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram1_run0 0 0 1 7 (-96436964145977) true).map Grid.toRows)
def box27679_14_gram1_right : Option (Grid 12) := box27679_14_gram1_rightRows.map Grid.ofRows
theorem box27679_14_gram1_right_eq : splitChild? row27679Orientation.signs box27679_14_gram1_run0 0 0 1 7 (-96436964145977) true = box27679_14_gram1_right := by decide +kernel

theorem box27679_14_gram15_run : box27679_14_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram1_right

def box27679_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram1_right 0 0 1 7 (-62607663202344) false).map Grid.toRows)
def box27679_14_gram15_left : Option (Grid 12) := box27679_14_gram15_leftRows.map Grid.ofRows
theorem box27679_14_gram15_left_eq : splitChild? row27679Orientation.signs box27679_14_gram1_right 0 0 1 7 (-62607663202344) false = box27679_14_gram15_left := by decide +kernel

def box27679_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram1_right 0 0 1 7 (-62607663202344) true).map Grid.toRows)
def box27679_14_gram15_right : Option (Grid 12) := box27679_14_gram15_rightRows.map Grid.ofRows
theorem box27679_14_gram15_right_eq : splitChild? row27679Orientation.signs box27679_14_gram1_right 0 0 1 7 (-62607663202344) true = box27679_14_gram15_right := by decide +kernel

def box27679_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_14_gram46_run0 : Option (Grid 12) := box27679_14_gram46_run0Rows.map Grid.ofRows
theorem box27679_14_gram46_run0_eq : (box27679_14_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_14_gram46_run0 := by decide +kernel

theorem box27679_14_gram46_run : box27679_14_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_14_gram46_run0 :=
  box27679_14_gram46_run0_eq

def box27679_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram46_run0 0 0 1 7 (-96436964145977) false).map Grid.toRows)
def box27679_14_gram46_left : Option (Grid 12) := box27679_14_gram46_leftRows.map Grid.ofRows
theorem box27679_14_gram46_left_eq : splitChild? row27679Orientation.signs box27679_14_gram46_run0 0 0 1 7 (-96436964145977) false = box27679_14_gram46_left := by decide +kernel

def box27679_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram46_run0 0 0 1 7 (-96436964145977) true).map Grid.toRows)
def box27679_14_gram46_right : Option (Grid 12) := box27679_14_gram46_rightRows.map Grid.ofRows
theorem box27679_14_gram46_right_eq : splitChild? row27679Orientation.signs box27679_14_gram46_run0 0 0 1 7 (-96436964145977) true = box27679_14_gram46_right := by decide +kernel

theorem box27679_14_gram47_run : box27679_14_gram46_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram46_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram46_left

def box27679_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram46_left 0 0 3 4 (164184541844309) false).map Grid.toRows)
def box27679_14_gram47_left : Option (Grid 12) := box27679_14_gram47_leftRows.map Grid.ofRows
theorem box27679_14_gram47_left_eq : splitChild? row27679Orientation.signs box27679_14_gram46_left 0 0 3 4 (164184541844309) false = box27679_14_gram47_left := by decide +kernel

def box27679_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram46_left 0 0 3 4 (164184541844309) true).map Grid.toRows)
def box27679_14_gram47_right : Option (Grid 12) := box27679_14_gram47_rightRows.map Grid.ofRows
theorem box27679_14_gram47_right_eq : splitChild? row27679Orientation.signs box27679_14_gram46_left 0 0 3 4 (164184541844309) true = box27679_14_gram47_right := by decide +kernel

def box27679_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram47_left.bind (run row27679Orientation.signs 3 0x914340313210))).map Grid.toRows)
def box27679_14_gram48_run0 : Option (Grid 12) := box27679_14_gram48_run0Rows.map Grid.ofRows
theorem box27679_14_gram48_run0_eq : (box27679_14_gram47_left.bind (run row27679Orientation.signs 3 0x914340313210)) = box27679_14_gram48_run0 := by decide +kernel

theorem box27679_14_gram48_run : box27679_14_gram47_left.bind (run row27679Orientation.signs 3 0x914340313210) = box27679_14_gram48_run0 :=
  box27679_14_gram48_run0_eq

def box27679_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram48_run0 0 0 1 7 (-130266265089610) false).map Grid.toRows)
def box27679_14_gram48_left : Option (Grid 12) := box27679_14_gram48_leftRows.map Grid.ofRows
theorem box27679_14_gram48_left_eq : splitChild? row27679Orientation.signs box27679_14_gram48_run0 0 0 1 7 (-130266265089610) false = box27679_14_gram48_left := by decide +kernel

def box27679_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram48_run0 0 0 1 7 (-130266265089610) true).map Grid.toRows)
def box27679_14_gram48_right : Option (Grid 12) := box27679_14_gram48_rightRows.map Grid.ofRows
theorem box27679_14_gram48_right_eq : splitChild? row27679Orientation.signs box27679_14_gram48_run0 0 0 1 7 (-130266265089610) true = box27679_14_gram48_right := by decide +kernel

theorem box27679_14_gram50_run : box27679_14_gram48_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram48_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram48_right

def box27679_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram48_right 0 0 3 4 (145385789537021) false).map Grid.toRows)
def box27679_14_gram50_left : Option (Grid 12) := box27679_14_gram50_leftRows.map Grid.ofRows
theorem box27679_14_gram50_left_eq : splitChild? row27679Orientation.signs box27679_14_gram48_right 0 0 3 4 (145385789537021) false = box27679_14_gram50_left := by decide +kernel

def box27679_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram48_right 0 0 3 4 (145385789537021) true).map Grid.toRows)
def box27679_14_gram50_right : Option (Grid 12) := box27679_14_gram50_rightRows.map Grid.ofRows
theorem box27679_14_gram50_right_eq : splitChild? row27679Orientation.signs box27679_14_gram48_right 0 0 3 4 (145385789537021) true = box27679_14_gram50_right := by decide +kernel

def box27679_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram50_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
def box27679_14_gram51_run0 : Option (Grid 12) := box27679_14_gram51_run0Rows.map Grid.ofRows
theorem box27679_14_gram51_run0_eq : (box27679_14_gram50_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_14_gram51_run0 := by decide +kernel

theorem box27679_14_gram51_run : box27679_14_gram50_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_14_gram51_run0 :=
  box27679_14_gram51_run0_eq

def box27679_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram51_run0 0 0 1 7 (-113351614617794) false).map Grid.toRows)
def box27679_14_gram51_left : Option (Grid 12) := box27679_14_gram51_leftRows.map Grid.ofRows
theorem box27679_14_gram51_left_eq : splitChild? row27679Orientation.signs box27679_14_gram51_run0 0 0 1 7 (-113351614617794) false = box27679_14_gram51_left := by decide +kernel

def box27679_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram51_run0 0 0 1 7 (-113351614617794) true).map Grid.toRows)
def box27679_14_gram51_right : Option (Grid 12) := box27679_14_gram51_rightRows.map Grid.ofRows
theorem box27679_14_gram51_right_eq : splitChild? row27679Orientation.signs box27679_14_gram51_run0 0 0 1 7 (-113351614617794) true = box27679_14_gram51_right := by decide +kernel

theorem box27679_14_gram61_run : box27679_14_gram51_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram51_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram51_right

def box27679_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram51_right 0 0 3 4 (135986413383377) false).map Grid.toRows)
def box27679_14_gram61_left : Option (Grid 12) := box27679_14_gram61_leftRows.map Grid.ofRows
theorem box27679_14_gram61_left_eq : splitChild? row27679Orientation.signs box27679_14_gram51_right 0 0 3 4 (135986413383377) false = box27679_14_gram61_left := by decide +kernel

def box27679_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram51_right 0 0 3 4 (135986413383377) true).map Grid.toRows)
def box27679_14_gram61_right : Option (Grid 12) := box27679_14_gram61_rightRows.map Grid.ofRows
theorem box27679_14_gram61_right_eq : splitChild? row27679Orientation.signs box27679_14_gram51_right 0 0 3 4 (135986413383377) true = box27679_14_gram61_right := by decide +kernel

def box27679_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram50_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_14_gram76_run0 : Option (Grid 12) := box27679_14_gram76_run0Rows.map Grid.ofRows
theorem box27679_14_gram76_run0_eq : (box27679_14_gram50_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_14_gram76_run0 := by decide +kernel

theorem box27679_14_gram76_run : box27679_14_gram50_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_14_gram76_run0 :=
  box27679_14_gram76_run0_eq

def box27679_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram76_run0 0 0 1 7 (-113351614617794) false).map Grid.toRows)
def box27679_14_gram76_left : Option (Grid 12) := box27679_14_gram76_leftRows.map Grid.ofRows
theorem box27679_14_gram76_left_eq : splitChild? row27679Orientation.signs box27679_14_gram76_run0 0 0 1 7 (-113351614617794) false = box27679_14_gram76_left := by decide +kernel

def box27679_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram76_run0 0 0 1 7 (-113351614617794) true).map Grid.toRows)
def box27679_14_gram76_right : Option (Grid 12) := box27679_14_gram76_rightRows.map Grid.ofRows
theorem box27679_14_gram76_right_eq : splitChild? row27679Orientation.signs box27679_14_gram76_run0 0 0 1 7 (-113351614617794) true = box27679_14_gram76_right := by decide +kernel

def box27679_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram76_left.bind (run row27679Orientation.signs 1 0x7531))).map Grid.toRows)
def box27679_14_gram77_run0 : Option (Grid 12) := box27679_14_gram77_run0Rows.map Grid.ofRows
theorem box27679_14_gram77_run0_eq : (box27679_14_gram76_left.bind (run row27679Orientation.signs 1 0x7531)) = box27679_14_gram77_run0 := by decide +kernel

theorem box27679_14_gram77_run : box27679_14_gram76_left.bind (run row27679Orientation.signs 1 0x7531) = box27679_14_gram77_run0 :=
  box27679_14_gram77_run0_eq

def box27679_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram77_run0 0 0 3 4 (154785165690665) false).map Grid.toRows)
def box27679_14_gram77_left : Option (Grid 12) := box27679_14_gram77_leftRows.map Grid.ofRows
theorem box27679_14_gram77_left_eq : splitChild? row27679Orientation.signs box27679_14_gram77_run0 0 0 3 4 (154785165690665) false = box27679_14_gram77_left := by decide +kernel

def box27679_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram77_run0 0 0 3 4 (154785165690665) true).map Grid.toRows)
def box27679_14_gram77_right : Option (Grid 12) := box27679_14_gram77_rightRows.map Grid.ofRows
theorem box27679_14_gram77_right_eq : splitChild? row27679Orientation.signs box27679_14_gram77_run0 0 0 3 4 (154785165690665) true = box27679_14_gram77_right := by decide +kernel

theorem box27679_14_gram96_run : box27679_14_gram76_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram76_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram76_right

def box27679_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram76_right 0 0 3 4 (154785165690665) false).map Grid.toRows)
def box27679_14_gram96_left : Option (Grid 12) := box27679_14_gram96_leftRows.map Grid.ofRows
theorem box27679_14_gram96_left_eq : splitChild? row27679Orientation.signs box27679_14_gram76_right 0 0 3 4 (154785165690665) false = box27679_14_gram96_left := by decide +kernel

def box27679_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram76_right 0 0 3 4 (154785165690665) true).map Grid.toRows)
def box27679_14_gram96_right : Option (Grid 12) := box27679_14_gram96_rightRows.map Grid.ofRows
theorem box27679_14_gram96_right_eq : splitChild? row27679Orientation.signs box27679_14_gram76_right 0 0 3 4 (154785165690665) true = box27679_14_gram96_right := by decide +kernel

def box27679_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram96_left.bind (run row27679Orientation.signs 2 0x75415431))).map Grid.toRows)
def box27679_14_gram97_run0 : Option (Grid 12) := box27679_14_gram97_run0Rows.map Grid.ofRows
theorem box27679_14_gram97_run0_eq : (box27679_14_gram96_left.bind (run row27679Orientation.signs 2 0x75415431)) = box27679_14_gram97_run0 := by decide +kernel

theorem box27679_14_gram97_run : box27679_14_gram96_left.bind (run row27679Orientation.signs 2 0x75415431) = box27679_14_gram97_run0 :=
  box27679_14_gram97_run0_eq

def box27679_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram97_run0 0 0 1 7 (-104894289381886) false).map Grid.toRows)
def box27679_14_gram97_left : Option (Grid 12) := box27679_14_gram97_leftRows.map Grid.ofRows
theorem box27679_14_gram97_left_eq : splitChild? row27679Orientation.signs box27679_14_gram97_run0 0 0 1 7 (-104894289381886) false = box27679_14_gram97_left := by decide +kernel

def box27679_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram97_run0 0 0 1 7 (-104894289381886) true).map Grid.toRows)
def box27679_14_gram97_right : Option (Grid 12) := box27679_14_gram97_rightRows.map Grid.ofRows
theorem box27679_14_gram97_right_eq : splitChild? row27679Orientation.signs box27679_14_gram97_run0 0 0 1 7 (-104894289381886) true = box27679_14_gram97_right := by decide +kernel

theorem box27679_14_gram109_run : box27679_14_gram97_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram97_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram97_right

def box27679_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram97_right 0 0 3 4 (150085477613843) false).map Grid.toRows)
def box27679_14_gram109_left : Option (Grid 12) := box27679_14_gram109_leftRows.map Grid.ofRows
theorem box27679_14_gram109_left_eq : splitChild? row27679Orientation.signs box27679_14_gram97_right 0 0 3 4 (150085477613843) false = box27679_14_gram109_left := by decide +kernel

def box27679_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram97_right 0 0 3 4 (150085477613843) true).map Grid.toRows)
def box27679_14_gram109_right : Option (Grid 12) := box27679_14_gram109_rightRows.map Grid.ofRows
theorem box27679_14_gram109_right_eq : splitChild? row27679Orientation.signs box27679_14_gram97_right 0 0 3 4 (150085477613843) true = box27679_14_gram109_right := by decide +kernel

def box27679_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram96_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_14_gram124_run0 : Option (Grid 12) := box27679_14_gram124_run0Rows.map Grid.ofRows
theorem box27679_14_gram124_run0_eq : (box27679_14_gram96_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_14_gram124_run0 := by decide +kernel

theorem box27679_14_gram124_run : box27679_14_gram96_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_14_gram124_run0 :=
  box27679_14_gram124_run0_eq

def box27679_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram124_run0 0 0 1 7 (-104894289381886) false).map Grid.toRows)
def box27679_14_gram124_left : Option (Grid 12) := box27679_14_gram124_leftRows.map Grid.ofRows
theorem box27679_14_gram124_left_eq : splitChild? row27679Orientation.signs box27679_14_gram124_run0 0 0 1 7 (-104894289381886) false = box27679_14_gram124_left := by decide +kernel

def box27679_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram124_run0 0 0 1 7 (-104894289381886) true).map Grid.toRows)
def box27679_14_gram124_right : Option (Grid 12) := box27679_14_gram124_rightRows.map Grid.ofRows
theorem box27679_14_gram124_right_eq : splitChild? row27679Orientation.signs box27679_14_gram124_run0 0 0 1 7 (-104894289381886) true = box27679_14_gram124_right := by decide +kernel

def box27679_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram124_left.bind (run row27679Orientation.signs 1 0x7531))).map Grid.toRows)
def box27679_14_gram125_run0 : Option (Grid 12) := box27679_14_gram125_run0Rows.map Grid.ofRows
theorem box27679_14_gram125_run0_eq : (box27679_14_gram124_left.bind (run row27679Orientation.signs 1 0x7531)) = box27679_14_gram125_run0 := by decide +kernel

theorem box27679_14_gram125_run : box27679_14_gram124_left.bind (run row27679Orientation.signs 1 0x7531) = box27679_14_gram125_run0 :=
  box27679_14_gram125_run0_eq

def box27679_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram125_run0 0 0 3 4 (159484853767487) false).map Grid.toRows)
def box27679_14_gram125_left : Option (Grid 12) := box27679_14_gram125_leftRows.map Grid.ofRows
theorem box27679_14_gram125_left_eq : splitChild? row27679Orientation.signs box27679_14_gram125_run0 0 0 3 4 (159484853767487) false = box27679_14_gram125_left := by decide +kernel

def box27679_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram125_run0 0 0 3 4 (159484853767487) true).map Grid.toRows)
def box27679_14_gram125_right : Option (Grid 12) := box27679_14_gram125_rightRows.map Grid.ofRows
theorem box27679_14_gram125_right_eq : splitChild? row27679Orientation.signs box27679_14_gram125_run0 0 0 3 4 (159484853767487) true = box27679_14_gram125_right := by decide +kernel

def box27679_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram125_left.bind (run row27679Orientation.signs 4 0x9143904380434031))).map Grid.toRows)
def box27679_14_gram126_run0 : Option (Grid 12) := box27679_14_gram126_run0Rows.map Grid.ofRows
theorem box27679_14_gram126_run0_eq : (box27679_14_gram125_left.bind (run row27679Orientation.signs 4 0x9143904380434031)) = box27679_14_gram126_run0 := by decide +kernel

theorem box27679_14_gram126_run : box27679_14_gram125_left.bind (run row27679Orientation.signs 4 0x9143904380434031) = box27679_14_gram126_run0 :=
  box27679_14_gram126_run0_eq

def box27679_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram126_run0 0 0 1 7 (-109122951999840) false).map Grid.toRows)
def box27679_14_gram126_left : Option (Grid 12) := box27679_14_gram126_leftRows.map Grid.ofRows
theorem box27679_14_gram126_left_eq : splitChild? row27679Orientation.signs box27679_14_gram126_run0 0 0 1 7 (-109122951999840) false = box27679_14_gram126_left := by decide +kernel

def box27679_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram126_run0 0 0 1 7 (-109122951999840) true).map Grid.toRows)
def box27679_14_gram126_right : Option (Grid 12) := box27679_14_gram126_rightRows.map Grid.ofRows
theorem box27679_14_gram126_right_eq : splitChild? row27679Orientation.signs box27679_14_gram126_run0 0 0 1 7 (-109122951999840) true = box27679_14_gram126_right := by decide +kernel

theorem box27679_14_gram138_run : box27679_14_gram124_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram124_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram124_right

def box27679_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram124_right 0 0 3 4 (159484853767487) false).map Grid.toRows)
def box27679_14_gram138_left : Option (Grid 12) := box27679_14_gram138_leftRows.map Grid.ofRows
theorem box27679_14_gram138_left_eq : splitChild? row27679Orientation.signs box27679_14_gram124_right 0 0 3 4 (159484853767487) false = box27679_14_gram138_left := by decide +kernel

def box27679_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram124_right 0 0 3 4 (159484853767487) true).map Grid.toRows)
def box27679_14_gram138_right : Option (Grid 12) := box27679_14_gram138_rightRows.map Grid.ofRows
theorem box27679_14_gram138_right_eq : splitChild? row27679Orientation.signs box27679_14_gram124_right 0 0 3 4 (159484853767487) true = box27679_14_gram138_right := by decide +kernel

theorem box27679_14_gram162_run : box27679_14_gram46_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram46_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram46_right

def box27679_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram46_right 0 0 3 4 (164184541844309) false).map Grid.toRows)
def box27679_14_gram162_left : Option (Grid 12) := box27679_14_gram162_leftRows.map Grid.ofRows
theorem box27679_14_gram162_left_eq : splitChild? row27679Orientation.signs box27679_14_gram46_right 0 0 3 4 (164184541844309) false = box27679_14_gram162_left := by decide +kernel

def box27679_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram46_right 0 0 3 4 (164184541844309) true).map Grid.toRows)
def box27679_14_gram162_right : Option (Grid 12) := box27679_14_gram162_rightRows.map Grid.ofRows
theorem box27679_14_gram162_right_eq : splitChild? row27679Orientation.signs box27679_14_gram46_right 0 0 3 4 (164184541844309) true = box27679_14_gram162_right := by decide +kernel

def box27679_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram162_left.bind (run row27679Orientation.signs 2 0xb1939143))).map Grid.toRows)
def box27679_14_gram163_run0 : Option (Grid 12) := box27679_14_gram163_run0Rows.map Grid.ofRows
theorem box27679_14_gram163_run0_eq : (box27679_14_gram162_left.bind (run row27679Orientation.signs 2 0xb1939143)) = box27679_14_gram163_run0 := by decide +kernel

theorem box27679_14_gram163_run : box27679_14_gram162_left.bind (run row27679Orientation.signs 2 0xb1939143) = box27679_14_gram163_run0 :=
  box27679_14_gram163_run0_eq

def box27679_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram163_run0 0 0 1 7 (-62607663202344) false).map Grid.toRows)
def box27679_14_gram163_left : Option (Grid 12) := box27679_14_gram163_leftRows.map Grid.ofRows
theorem box27679_14_gram163_left_eq : splitChild? row27679Orientation.signs box27679_14_gram163_run0 0 0 1 7 (-62607663202344) false = box27679_14_gram163_left := by decide +kernel

def box27679_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram163_run0 0 0 1 7 (-62607663202344) true).map Grid.toRows)
def box27679_14_gram163_right : Option (Grid 12) := box27679_14_gram163_rightRows.map Grid.ofRows
theorem box27679_14_gram163_right_eq : splitChild? row27679Orientation.signs box27679_14_gram163_run0 0 0 1 7 (-62607663202344) true = box27679_14_gram163_right := by decide +kernel

theorem box27679_14_gram164_run : box27679_14_gram163_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram163_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram163_left

def box27679_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram163_left 0 0 3 4 (145385789537021) false).map Grid.toRows)
def box27679_14_gram164_left : Option (Grid 12) := box27679_14_gram164_leftRows.map Grid.ofRows
theorem box27679_14_gram164_left_eq : splitChild? row27679Orientation.signs box27679_14_gram163_left 0 0 3 4 (145385789537021) false = box27679_14_gram164_left := by decide +kernel

def box27679_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram163_left 0 0 3 4 (145385789537021) true).map Grid.toRows)
def box27679_14_gram164_right : Option (Grid 12) := box27679_14_gram164_rightRows.map Grid.ofRows
theorem box27679_14_gram164_right_eq : splitChild? row27679Orientation.signs box27679_14_gram163_left 0 0 3 4 (145385789537021) true = box27679_14_gram164_right := by decide +kernel

def box27679_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram164_left.bind (run row27679Orientation.signs 4 0xb193b08391435431))).map Grid.toRows)
def box27679_14_gram165_run0 : Option (Grid 12) := box27679_14_gram165_run0Rows.map Grid.ofRows
theorem box27679_14_gram165_run0_eq : (box27679_14_gram164_left.bind (run row27679Orientation.signs 4 0xb193b08391435431)) = box27679_14_gram165_run0 := by decide +kernel

theorem box27679_14_gram165_run : box27679_14_gram164_left.bind (run row27679Orientation.signs 4 0xb193b08391435431) = box27679_14_gram165_run0 :=
  box27679_14_gram165_run0_eq

def box27679_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram165_run0 0 0 1 7 (-79522313674161) false).map Grid.toRows)
def box27679_14_gram165_left : Option (Grid 12) := box27679_14_gram165_leftRows.map Grid.ofRows
theorem box27679_14_gram165_left_eq : splitChild? row27679Orientation.signs box27679_14_gram165_run0 0 0 1 7 (-79522313674161) false = box27679_14_gram165_left := by decide +kernel

def box27679_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram165_run0 0 0 1 7 (-79522313674161) true).map Grid.toRows)
def box27679_14_gram165_right : Option (Grid 12) := box27679_14_gram165_rightRows.map Grid.ofRows
theorem box27679_14_gram165_right_eq : splitChild? row27679Orientation.signs box27679_14_gram165_run0 0 0 1 7 (-79522313674161) true = box27679_14_gram165_right := by decide +kernel

theorem box27679_14_gram166_run : box27679_14_gram165_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram165_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram165_left

def box27679_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram165_left 0 0 3 4 (135986413383377) false).map Grid.toRows)
def box27679_14_gram166_left : Option (Grid 12) := box27679_14_gram166_leftRows.map Grid.ofRows
theorem box27679_14_gram166_left_eq : splitChild? row27679Orientation.signs box27679_14_gram165_left 0 0 3 4 (135986413383377) false = box27679_14_gram166_left := by decide +kernel

def box27679_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram165_left 0 0 3 4 (135986413383377) true).map Grid.toRows)
def box27679_14_gram166_right : Option (Grid 12) := box27679_14_gram166_rightRows.map Grid.ofRows
theorem box27679_14_gram166_right_eq : splitChild? row27679Orientation.signs box27679_14_gram165_left 0 0 3 4 (135986413383377) true = box27679_14_gram166_right := by decide +kernel

def box27679_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram166_left.bind (run row27679Orientation.signs 6 0x914390438043643154314031))).map Grid.toRows)
def box27679_14_gram167_run0 : Option (Grid 12) := box27679_14_gram167_run0Rows.map Grid.ofRows
theorem box27679_14_gram167_run0_eq : (box27679_14_gram166_left.bind (run row27679Orientation.signs 6 0x914390438043643154314031)) = box27679_14_gram167_run0 := by decide +kernel

theorem box27679_14_gram167_run : box27679_14_gram166_left.bind (run row27679Orientation.signs 6 0x914390438043643154314031) = box27679_14_gram167_run0 :=
  box27679_14_gram167_run0_eq

def box27679_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram167_run0 0 0 1 7 (-87979638910069) false).map Grid.toRows)
def box27679_14_gram167_left : Option (Grid 12) := box27679_14_gram167_leftRows.map Grid.ofRows
theorem box27679_14_gram167_left_eq : splitChild? row27679Orientation.signs box27679_14_gram167_run0 0 0 1 7 (-87979638910069) false = box27679_14_gram167_left := by decide +kernel

def box27679_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram167_run0 0 0 1 7 (-87979638910069) true).map Grid.toRows)
def box27679_14_gram167_right : Option (Grid 12) := box27679_14_gram167_rightRows.map Grid.ofRows
theorem box27679_14_gram167_right_eq : splitChild? row27679Orientation.signs box27679_14_gram167_run0 0 0 1 7 (-87979638910069) true = box27679_14_gram167_right := by decide +kernel

def box27679_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram167_right.bind (run row27679Orientation.signs 32 0x85baa387a840a09575a3a973a4535341a3875471a490a840a09575a3a97353415031a490a073a45354715341a38775a35471a897a097a387a08775a3b59350439871847154717031a897a397a387a8b481738073756398719571974173417041))).map Grid.toRows)
def box27679_14_gram173_run0 : Option (Grid 12) := box27679_14_gram173_run0Rows.map Grid.ofRows
theorem box27679_14_gram173_run0_eq : (box27679_14_gram167_right.bind (run row27679Orientation.signs 32 0x85baa387a840a09575a3a973a4535341a3875471a490a840a09575a3a97353415031a490a073a45354715341a38775a35471a897a097a387a08775a3b59350439871847154717031a897a397a387a8b481738073756398719571974173417041)) = box27679_14_gram173_run0 := by decide +kernel

def box27679_14_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram173_run0.bind (run row27679Orientation.signs 16 0x85baa387a840a09575a3a973a4535341a3875471a490a840a09575a3a9735341))).map Grid.toRows)
def box27679_14_gram173_run32 : Option (Grid 12) := box27679_14_gram173_run32Rows.map Grid.ofRows
theorem box27679_14_gram173_run32_eq : (box27679_14_gram173_run0.bind (run row27679Orientation.signs 16 0x85baa387a840a09575a3a973a4535341a3875471a490a840a09575a3a9735341)) = box27679_14_gram173_run32 := by decide +kernel

theorem box27679_14_gram173_run : box27679_14_gram167_right.bind (run row27679Orientation.signs 48 0x85baa387a840a09575a3a973a4535341a3875471a490a840a09575a3a97353415031a490a073a45354715341a38775a35471a897a097a387a08775a3b59350439871847154717031a897a397a387a8b481738073756398719571974173417041) = box27679_14_gram173_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x85baa387a840a09575a3a973a4535341a3875471a490a840a09575a3a97353415031a490a073a45354715341a38775a35471a897a097a387a08775a3b59350439871847154717031a897a397a387a8b481738073756398719571974173417041 box27679_14_gram173_run0_eq (box27679_14_gram173_run32_eq)

def box27679_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram173_run32 0 0 3 4 (131286725306555) false).map Grid.toRows)
def box27679_14_gram173_left : Option (Grid 12) := box27679_14_gram173_leftRows.map Grid.ofRows
theorem box27679_14_gram173_left_eq : splitChild? row27679Orientation.signs box27679_14_gram173_run32 0 0 3 4 (131286725306555) false = box27679_14_gram173_left := by decide +kernel

def box27679_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram173_run32 0 0 3 4 (131286725306555) true).map Grid.toRows)
def box27679_14_gram173_right : Option (Grid 12) := box27679_14_gram173_rightRows.map Grid.ofRows
theorem box27679_14_gram173_right_eq : splitChild? row27679Orientation.signs box27679_14_gram173_run32 0 0 3 4 (131286725306555) true = box27679_14_gram173_right := by decide +kernel

def box27679_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram173_right.bind (run row27679Orientation.signs 30 0x85ba75a3b691a395a9719571a1976197a387a18797415341a840a397a095b38475a3b19381738073a453984391439043804385715471734170414031))).map Grid.toRows)
def box27679_14_gram177_run0 : Option (Grid 12) := box27679_14_gram177_run0Rows.map Grid.ofRows
theorem box27679_14_gram177_run0_eq : (box27679_14_gram173_right.bind (run row27679Orientation.signs 30 0x85ba75a3b691a395a9719571a1976197a387a18797415341a840a397a095b38475a3b19381738073a453984391439043804385715471734170414031)) = box27679_14_gram177_run0 := by decide +kernel

theorem box27679_14_gram177_run : box27679_14_gram173_right.bind (run row27679Orientation.signs 30 0x85ba75a3b691a395a9719571a1976197a387a18797415341a840a397a095b38475a3b19381738073a453984391439043804385715471734170414031) = box27679_14_gram177_run0 :=
  box27679_14_gram177_run0_eq

def box27679_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram177_run0 0 0 1 7 (-83750976292115) false).map Grid.toRows)
def box27679_14_gram177_left : Option (Grid 12) := box27679_14_gram177_leftRows.map Grid.ofRows
theorem box27679_14_gram177_left_eq : splitChild? row27679Orientation.signs box27679_14_gram177_run0 0 0 1 7 (-83750976292115) false = box27679_14_gram177_left := by decide +kernel

def box27679_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram177_run0 0 0 1 7 (-83750976292115) true).map Grid.toRows)
def box27679_14_gram177_right : Option (Grid 12) := box27679_14_gram177_rightRows.map Grid.ofRows
theorem box27679_14_gram177_right_eq : splitChild? row27679Orientation.signs box27679_14_gram177_run0 0 0 1 7 (-83750976292115) true = box27679_14_gram177_right := by decide +kernel

def box27679_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram166_right.bind (run row27679Orientation.signs 2 0xb3847341))).map Grid.toRows)
def box27679_14_gram184_run0 : Option (Grid 12) := box27679_14_gram184_run0Rows.map Grid.ofRows
theorem box27679_14_gram184_run0_eq : (box27679_14_gram166_right.bind (run row27679Orientation.signs 2 0xb3847341)) = box27679_14_gram184_run0 := by decide +kernel

theorem box27679_14_gram184_run : box27679_14_gram166_right.bind (run row27679Orientation.signs 2 0xb3847341) = box27679_14_gram184_run0 :=
  box27679_14_gram184_run0_eq

def box27679_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram184_run0 0 0 1 7 (-87979638910069) false).map Grid.toRows)
def box27679_14_gram184_left : Option (Grid 12) := box27679_14_gram184_leftRows.map Grid.ofRows
theorem box27679_14_gram184_left_eq : splitChild? row27679Orientation.signs box27679_14_gram184_run0 0 0 1 7 (-87979638910069) false = box27679_14_gram184_left := by decide +kernel

def box27679_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram184_run0 0 0 1 7 (-87979638910069) true).map Grid.toRows)
def box27679_14_gram184_right : Option (Grid 12) := box27679_14_gram184_rightRows.map Grid.ofRows
theorem box27679_14_gram184_right_eq : splitChild? row27679Orientation.signs box27679_14_gram184_run0 0 0 1 7 (-87979638910069) true = box27679_14_gram184_right := by decide +kernel

def box27679_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram184_left.bind (run row27679Orientation.signs 2 0x75417031))).map Grid.toRows)
def box27679_14_gram185_run0 : Option (Grid 12) := box27679_14_gram185_run0Rows.map Grid.ofRows
theorem box27679_14_gram185_run0_eq : (box27679_14_gram184_left.bind (run row27679Orientation.signs 2 0x75417031)) = box27679_14_gram185_run0 := by decide +kernel

theorem box27679_14_gram185_run : box27679_14_gram184_left.bind (run row27679Orientation.signs 2 0x75417031) = box27679_14_gram185_run0 :=
  box27679_14_gram185_run0_eq

def box27679_14_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram185_run0 0 0 3 4 (140686101460199) false).map Grid.toRows)
def box27679_14_gram185_left : Option (Grid 12) := box27679_14_gram185_leftRows.map Grid.ofRows
theorem box27679_14_gram185_left_eq : splitChild? row27679Orientation.signs box27679_14_gram185_run0 0 0 3 4 (140686101460199) false = box27679_14_gram185_left := by decide +kernel

def box27679_14_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram185_run0 0 0 3 4 (140686101460199) true).map Grid.toRows)
def box27679_14_gram185_right : Option (Grid 12) := box27679_14_gram185_rightRows.map Grid.ofRows
theorem box27679_14_gram185_right_eq : splitChild? row27679Orientation.signs box27679_14_gram185_run0 0 0 3 4 (140686101460199) true = box27679_14_gram185_right := by decide +kernel

def box27679_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram185_right.bind (run row27679Orientation.signs 19 0x75a3a387a897a3979741763198408430b3848193817380739843914390438043734170414031))).map Grid.toRows)
def box27679_14_gram191_run0 : Option (Grid 12) := box27679_14_gram191_run0Rows.map Grid.ofRows
theorem box27679_14_gram191_run0_eq : (box27679_14_gram185_right.bind (run row27679Orientation.signs 19 0x75a3a387a897a3979741763198408430b3848193817380739843914390438043734170414031)) = box27679_14_gram191_run0 := by decide +kernel

theorem box27679_14_gram191_run : box27679_14_gram185_right.bind (run row27679Orientation.signs 19 0x75a3a387a897a3979741763198408430b3848193817380739843914390438043734170414031) = box27679_14_gram191_run0 :=
  box27679_14_gram191_run0_eq

def box27679_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram191_run0 0 0 1 7 (-92208301528023) false).map Grid.toRows)
def box27679_14_gram191_left : Option (Grid 12) := box27679_14_gram191_leftRows.map Grid.ofRows
theorem box27679_14_gram191_left_eq : splitChild? row27679Orientation.signs box27679_14_gram191_run0 0 0 1 7 (-92208301528023) false = box27679_14_gram191_left := by decide +kernel

def box27679_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram191_run0 0 0 1 7 (-92208301528023) true).map Grid.toRows)
def box27679_14_gram191_right : Option (Grid 12) := box27679_14_gram191_rightRows.map Grid.ofRows
theorem box27679_14_gram191_right_eq : splitChild? row27679Orientation.signs box27679_14_gram191_run0 0 0 1 7 (-92208301528023) true = box27679_14_gram191_right := by decide +kernel

def box27679_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram184_right.bind (run row27679Orientation.signs 2 0x76537031))).map Grid.toRows)
def box27679_14_gram198_run0 : Option (Grid 12) := box27679_14_gram198_run0Rows.map Grid.ofRows
theorem box27679_14_gram198_run0_eq : (box27679_14_gram184_right.bind (run row27679Orientation.signs 2 0x76537031)) = box27679_14_gram198_run0 := by decide +kernel

theorem box27679_14_gram198_run : box27679_14_gram184_right.bind (run row27679Orientation.signs 2 0x76537031) = box27679_14_gram198_run0 :=
  box27679_14_gram198_run0_eq

def box27679_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram198_run0 0 0 3 4 (140686101460199) false).map Grid.toRows)
def box27679_14_gram198_left : Option (Grid 12) := box27679_14_gram198_leftRows.map Grid.ofRows
theorem box27679_14_gram198_left_eq : splitChild? row27679Orientation.signs box27679_14_gram198_run0 0 0 3 4 (140686101460199) false = box27679_14_gram198_left := by decide +kernel

def box27679_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram198_run0 0 0 3 4 (140686101460199) true).map Grid.toRows)
def box27679_14_gram198_right : Option (Grid 12) := box27679_14_gram198_rightRows.map Grid.ofRows
theorem box27679_14_gram198_right_eq : splitChild? row27679Orientation.signs box27679_14_gram198_run0 0 0 3 4 (140686101460199) true = box27679_14_gram198_right := by decide +kernel

def box27679_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram165_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741))).map Grid.toRows)
def box27679_14_gram213_run0 : Option (Grid 12) := box27679_14_gram213_run0Rows.map Grid.ofRows
theorem box27679_14_gram213_run0_eq : (box27679_14_gram165_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741)) = box27679_14_gram213_run0 := by decide +kernel

theorem box27679_14_gram213_run : box27679_14_gram165_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741) = box27679_14_gram213_run0 :=
  box27679_14_gram213_run0_eq

def box27679_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram213_run0 0 0 3 4 (135986413383377) false).map Grid.toRows)
def box27679_14_gram213_left : Option (Grid 12) := box27679_14_gram213_leftRows.map Grid.ofRows
theorem box27679_14_gram213_left_eq : splitChild? row27679Orientation.signs box27679_14_gram213_run0 0 0 3 4 (135986413383377) false = box27679_14_gram213_left := by decide +kernel

def box27679_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram213_run0 0 0 3 4 (135986413383377) true).map Grid.toRows)
def box27679_14_gram213_right : Option (Grid 12) := box27679_14_gram213_rightRows.map Grid.ofRows
theorem box27679_14_gram213_right_eq : splitChild? row27679Orientation.signs box27679_14_gram213_run0 0 0 3 4 (135986413383377) true = box27679_14_gram213_right := by decide +kernel

def box27679_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram213_left.bind (run row27679Orientation.signs 5 0xb1939843914390434031))).map Grid.toRows)
def box27679_14_gram214_run0 : Option (Grid 12) := box27679_14_gram214_run0Rows.map Grid.ofRows
theorem box27679_14_gram214_run0_eq : (box27679_14_gram213_left.bind (run row27679Orientation.signs 5 0xb1939843914390434031)) = box27679_14_gram214_run0 := by decide +kernel

theorem box27679_14_gram214_run : box27679_14_gram213_left.bind (run row27679Orientation.signs 5 0xb1939843914390434031) = box27679_14_gram214_run0 :=
  box27679_14_gram214_run0_eq

def box27679_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram214_run0 0 0 1 7 (-71064988438253) false).map Grid.toRows)
def box27679_14_gram214_left : Option (Grid 12) := box27679_14_gram214_leftRows.map Grid.ofRows
theorem box27679_14_gram214_left_eq : splitChild? row27679Orientation.signs box27679_14_gram214_run0 0 0 1 7 (-71064988438253) false = box27679_14_gram214_left := by decide +kernel

def box27679_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram214_run0 0 0 1 7 (-71064988438253) true).map Grid.toRows)
def box27679_14_gram214_right : Option (Grid 12) := box27679_14_gram214_rightRows.map Grid.ofRows
theorem box27679_14_gram214_right_eq : splitChild? row27679Orientation.signs box27679_14_gram214_run0 0 0 1 7 (-71064988438253) true = box27679_14_gram214_right := by decide +kernel

def box27679_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram214_left.bind (run row27679Orientation.signs 19 0x85ba75a3b5715471534175a35471a387a8b775a3b7819871a397a38781737091957197417341))).map Grid.toRows)
def box27679_14_gram215_run0 : Option (Grid 12) := box27679_14_gram215_run0Rows.map Grid.ofRows
theorem box27679_14_gram215_run0_eq : (box27679_14_gram214_left.bind (run row27679Orientation.signs 19 0x85ba75a3b5715471534175a35471a387a8b775a3b7819871a397a38781737091957197417341)) = box27679_14_gram215_run0 := by decide +kernel

theorem box27679_14_gram215_run : box27679_14_gram214_left.bind (run row27679Orientation.signs 19 0x85ba75a3b5715471534175a35471a387a8b775a3b7819871a397a38781737091957197417341) = box27679_14_gram215_run0 :=
  box27679_14_gram215_run0_eq

def box27679_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram215_run0 0 0 3 4 (131286725306555) false).map Grid.toRows)
def box27679_14_gram215_left : Option (Grid 12) := box27679_14_gram215_leftRows.map Grid.ofRows
theorem box27679_14_gram215_left_eq : splitChild? row27679Orientation.signs box27679_14_gram215_run0 0 0 3 4 (131286725306555) false = box27679_14_gram215_left := by decide +kernel

def box27679_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram215_run0 0 0 3 4 (131286725306555) true).map Grid.toRows)
def box27679_14_gram215_right : Option (Grid 12) := box27679_14_gram215_rightRows.map Grid.ofRows
theorem box27679_14_gram215_right_eq : splitChild? row27679Orientation.signs box27679_14_gram215_run0 0 0 3 4 (131286725306555) true = box27679_14_gram215_right := by decide +kernel

def box27679_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram213_right.bind (run row27679Orientation.signs 4 0xb384b19391437341))).map Grid.toRows)
def box27679_14_gram229_run0 : Option (Grid 12) := box27679_14_gram229_run0Rows.map Grid.ofRows
theorem box27679_14_gram229_run0_eq : (box27679_14_gram213_right.bind (run row27679Orientation.signs 4 0xb384b19391437341)) = box27679_14_gram229_run0 := by decide +kernel

theorem box27679_14_gram229_run : box27679_14_gram213_right.bind (run row27679Orientation.signs 4 0xb384b19391437341) = box27679_14_gram229_run0 :=
  box27679_14_gram229_run0_eq

def box27679_14_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram229_run0 0 0 1 7 (-71064988438253) false).map Grid.toRows)
def box27679_14_gram229_left : Option (Grid 12) := box27679_14_gram229_leftRows.map Grid.ofRows
theorem box27679_14_gram229_left_eq : splitChild? row27679Orientation.signs box27679_14_gram229_run0 0 0 1 7 (-71064988438253) false = box27679_14_gram229_left := by decide +kernel

def box27679_14_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram229_run0 0 0 1 7 (-71064988438253) true).map Grid.toRows)
def box27679_14_gram229_right : Option (Grid 12) := box27679_14_gram229_rightRows.map Grid.ofRows
theorem box27679_14_gram229_right_eq : splitChild? row27679Orientation.signs box27679_14_gram229_run0 0 0 1 7 (-71064988438253) true = box27679_14_gram229_right := by decide +kernel

def box27679_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram229_left.bind (run row27679Orientation.signs 3 0x703176537341))).map Grid.toRows)
def box27679_14_gram230_run0 : Option (Grid 12) := box27679_14_gram230_run0Rows.map Grid.ofRows
theorem box27679_14_gram230_run0_eq : (box27679_14_gram229_left.bind (run row27679Orientation.signs 3 0x703176537341)) = box27679_14_gram230_run0 := by decide +kernel

theorem box27679_14_gram230_run : box27679_14_gram229_left.bind (run row27679Orientation.signs 3 0x703176537341) = box27679_14_gram230_run0 :=
  box27679_14_gram230_run0_eq

def box27679_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram230_run0 0 0 3 4 (140686101460199) false).map Grid.toRows)
def box27679_14_gram230_left : Option (Grid 12) := box27679_14_gram230_leftRows.map Grid.ofRows
theorem box27679_14_gram230_left_eq : splitChild? row27679Orientation.signs box27679_14_gram230_run0 0 0 3 4 (140686101460199) false = box27679_14_gram230_left := by decide +kernel

def box27679_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram230_run0 0 0 3 4 (140686101460199) true).map Grid.toRows)
def box27679_14_gram230_right : Option (Grid 12) := box27679_14_gram230_rightRows.map Grid.ofRows
theorem box27679_14_gram230_right_eq : splitChild? row27679Orientation.signs box27679_14_gram230_run0 0 0 3 4 (140686101460199) true = box27679_14_gram230_right := by decide +kernel

def box27679_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram164_right.bind (run row27679Orientation.signs 3 0xb384b1939143))).map Grid.toRows)
def box27679_14_gram260_run0 : Option (Grid 12) := box27679_14_gram260_run0Rows.map Grid.ofRows
theorem box27679_14_gram260_run0_eq : (box27679_14_gram164_right.bind (run row27679Orientation.signs 3 0xb384b1939143)) = box27679_14_gram260_run0 := by decide +kernel

theorem box27679_14_gram260_run : box27679_14_gram164_right.bind (run row27679Orientation.signs 3 0xb384b1939143) = box27679_14_gram260_run0 :=
  box27679_14_gram260_run0_eq

def box27679_14_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram260_run0 0 0 1 7 (-79522313674161) false).map Grid.toRows)
def box27679_14_gram260_left : Option (Grid 12) := box27679_14_gram260_leftRows.map Grid.ofRows
theorem box27679_14_gram260_left_eq : splitChild? row27679Orientation.signs box27679_14_gram260_run0 0 0 1 7 (-79522313674161) false = box27679_14_gram260_left := by decide +kernel

def box27679_14_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram260_run0 0 0 1 7 (-79522313674161) true).map Grid.toRows)
def box27679_14_gram260_right : Option (Grid 12) := box27679_14_gram260_rightRows.map Grid.ofRows
theorem box27679_14_gram260_right_eq : splitChild? row27679Orientation.signs box27679_14_gram260_run0 0 0 1 7 (-79522313674161) true = box27679_14_gram260_right := by decide +kernel

theorem box27679_14_gram261_run : box27679_14_gram260_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram260_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram260_left

def box27679_14_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram260_left 0 0 3 4 (154785165690665) false).map Grid.toRows)
def box27679_14_gram261_left : Option (Grid 12) := box27679_14_gram261_leftRows.map Grid.ofRows
theorem box27679_14_gram261_left_eq : splitChild? row27679Orientation.signs box27679_14_gram260_left 0 0 3 4 (154785165690665) false = box27679_14_gram261_left := by decide +kernel

def box27679_14_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram260_left 0 0 3 4 (154785165690665) true).map Grid.toRows)
def box27679_14_gram261_right : Option (Grid 12) := box27679_14_gram261_rightRows.map Grid.ofRows
theorem box27679_14_gram261_right_eq : splitChild? row27679Orientation.signs box27679_14_gram260_left 0 0 3 4 (154785165690665) true = box27679_14_gram261_right := by decide +kernel

def box27679_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram261_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
def box27679_14_gram262_run0 : Option (Grid 12) := box27679_14_gram262_run0Rows.map Grid.ofRows
theorem box27679_14_gram262_run0_eq : (box27679_14_gram261_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_14_gram262_run0 := by decide +kernel

theorem box27679_14_gram262_run : box27679_14_gram261_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_14_gram262_run0 :=
  box27679_14_gram262_run0_eq

def box27679_14_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram262_run0 0 0 1 7 (-87979638910069) false).map Grid.toRows)
def box27679_14_gram262_left : Option (Grid 12) := box27679_14_gram262_leftRows.map Grid.ofRows
theorem box27679_14_gram262_left_eq : splitChild? row27679Orientation.signs box27679_14_gram262_run0 0 0 1 7 (-87979638910069) false = box27679_14_gram262_left := by decide +kernel

def box27679_14_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram262_run0 0 0 1 7 (-87979638910069) true).map Grid.toRows)
def box27679_14_gram262_right : Option (Grid 12) := box27679_14_gram262_rightRows.map Grid.ofRows
theorem box27679_14_gram262_right_eq : splitChild? row27679Orientation.signs box27679_14_gram262_run0 0 0 1 7 (-87979638910069) true = box27679_14_gram262_right := by decide +kernel

def box27679_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram262_left.bind (run row27679Orientation.signs 1 0x7653))).map Grid.toRows)
def box27679_14_gram263_run0 : Option (Grid 12) := box27679_14_gram263_run0Rows.map Grid.ofRows
theorem box27679_14_gram263_run0_eq : (box27679_14_gram262_left.bind (run row27679Orientation.signs 1 0x7653)) = box27679_14_gram263_run0 := by decide +kernel

theorem box27679_14_gram263_run : box27679_14_gram262_left.bind (run row27679Orientation.signs 1 0x7653) = box27679_14_gram263_run0 :=
  box27679_14_gram263_run0_eq

def box27679_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram263_run0 0 0 3 4 (150085477613843) false).map Grid.toRows)
def box27679_14_gram263_left : Option (Grid 12) := box27679_14_gram263_leftRows.map Grid.ofRows
theorem box27679_14_gram263_left_eq : splitChild? row27679Orientation.signs box27679_14_gram263_run0 0 0 3 4 (150085477613843) false = box27679_14_gram263_left := by decide +kernel

def box27679_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram263_run0 0 0 3 4 (150085477613843) true).map Grid.toRows)
def box27679_14_gram263_right : Option (Grid 12) := box27679_14_gram263_rightRows.map Grid.ofRows
theorem box27679_14_gram263_right_eq : splitChild? row27679Orientation.signs box27679_14_gram263_run0 0 0 3 4 (150085477613843) true = box27679_14_gram263_right := by decide +kernel

def box27679_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram262_right.bind (run row27679Orientation.signs 2 0x76537031))).map Grid.toRows)
def box27679_14_gram278_run0 : Option (Grid 12) := box27679_14_gram278_run0Rows.map Grid.ofRows
theorem box27679_14_gram278_run0_eq : (box27679_14_gram262_right.bind (run row27679Orientation.signs 2 0x76537031)) = box27679_14_gram278_run0 := by decide +kernel

theorem box27679_14_gram278_run : box27679_14_gram262_right.bind (run row27679Orientation.signs 2 0x76537031) = box27679_14_gram278_run0 :=
  box27679_14_gram278_run0_eq

def box27679_14_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram278_run0 0 0 3 4 (150085477613843) false).map Grid.toRows)
def box27679_14_gram278_left : Option (Grid 12) := box27679_14_gram278_leftRows.map Grid.ofRows
theorem box27679_14_gram278_left_eq : splitChild? row27679Orientation.signs box27679_14_gram278_run0 0 0 3 4 (150085477613843) false = box27679_14_gram278_left := by decide +kernel

def box27679_14_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram278_run0 0 0 3 4 (150085477613843) true).map Grid.toRows)
def box27679_14_gram278_right : Option (Grid 12) := box27679_14_gram278_rightRows.map Grid.ofRows
theorem box27679_14_gram278_right_eq : splitChild? row27679Orientation.signs box27679_14_gram278_run0 0 0 3 4 (150085477613843) true = box27679_14_gram278_right := by decide +kernel

theorem box27679_14_gram293_run : box27679_14_gram261_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram261_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram261_right

def box27679_14_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram261_right 0 0 1 7 (-87979638910069) false).map Grid.toRows)
def box27679_14_gram293_left : Option (Grid 12) := box27679_14_gram293_leftRows.map Grid.ofRows
theorem box27679_14_gram293_left_eq : splitChild? row27679Orientation.signs box27679_14_gram261_right 0 0 1 7 (-87979638910069) false = box27679_14_gram293_left := by decide +kernel

def box27679_14_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram261_right 0 0 1 7 (-87979638910069) true).map Grid.toRows)
def box27679_14_gram293_right : Option (Grid 12) := box27679_14_gram293_rightRows.map Grid.ofRows
theorem box27679_14_gram293_right_eq : splitChild? row27679Orientation.signs box27679_14_gram261_right 0 0 1 7 (-87979638910069) true = box27679_14_gram293_right := by decide +kernel

theorem box27679_14_gram294_run : box27679_14_gram293_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram293_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram293_left

def box27679_14_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram293_left 0 0 3 4 (159484853767487) false).map Grid.toRows)
def box27679_14_gram294_left : Option (Grid 12) := box27679_14_gram294_leftRows.map Grid.ofRows
theorem box27679_14_gram294_left_eq : splitChild? row27679Orientation.signs box27679_14_gram293_left 0 0 3 4 (159484853767487) false = box27679_14_gram294_left := by decide +kernel

def box27679_14_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram293_left 0 0 3 4 (159484853767487) true).map Grid.toRows)
def box27679_14_gram294_right : Option (Grid 12) := box27679_14_gram294_rightRows.map Grid.ofRows
theorem box27679_14_gram294_right_eq : splitChild? row27679Orientation.signs box27679_14_gram293_left 0 0 3 4 (159484853767487) true = box27679_14_gram294_right := by decide +kernel

def box27679_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram293_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
def box27679_14_gram311_run0 : Option (Grid 12) := box27679_14_gram311_run0Rows.map Grid.ofRows
theorem box27679_14_gram311_run0_eq : (box27679_14_gram293_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_14_gram311_run0 := by decide +kernel

theorem box27679_14_gram311_run : box27679_14_gram293_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_14_gram311_run0 :=
  box27679_14_gram311_run0_eq

def box27679_14_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram311_run0 0 0 3 4 (159484853767487) false).map Grid.toRows)
def box27679_14_gram311_left : Option (Grid 12) := box27679_14_gram311_leftRows.map Grid.ofRows
theorem box27679_14_gram311_left_eq : splitChild? row27679Orientation.signs box27679_14_gram311_run0 0 0 3 4 (159484853767487) false = box27679_14_gram311_left := by decide +kernel

def box27679_14_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram311_run0 0 0 3 4 (159484853767487) true).map Grid.toRows)
def box27679_14_gram311_right : Option (Grid 12) := box27679_14_gram311_rightRows.map Grid.ofRows
theorem box27679_14_gram311_right_eq : splitChild? row27679Orientation.signs box27679_14_gram311_run0 0 0 3 4 (159484853767487) true = box27679_14_gram311_right := by decide +kernel

def box27679_14_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram260_right.bind (run row27679Orientation.signs 1 0xb741))).map Grid.toRows)
def box27679_14_gram326_run0 : Option (Grid 12) := box27679_14_gram326_run0Rows.map Grid.ofRows
theorem box27679_14_gram326_run0_eq : (box27679_14_gram260_right.bind (run row27679Orientation.signs 1 0xb741)) = box27679_14_gram326_run0 := by decide +kernel

theorem box27679_14_gram326_run : box27679_14_gram260_right.bind (run row27679Orientation.signs 1 0xb741) = box27679_14_gram326_run0 :=
  box27679_14_gram326_run0_eq

def box27679_14_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram326_run0 0 0 3 4 (154785165690665) false).map Grid.toRows)
def box27679_14_gram326_left : Option (Grid 12) := box27679_14_gram326_leftRows.map Grid.ofRows
theorem box27679_14_gram326_left_eq : splitChild? row27679Orientation.signs box27679_14_gram326_run0 0 0 3 4 (154785165690665) false = box27679_14_gram326_left := by decide +kernel

def box27679_14_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram326_run0 0 0 3 4 (154785165690665) true).map Grid.toRows)
def box27679_14_gram326_right : Option (Grid 12) := box27679_14_gram326_rightRows.map Grid.ofRows
theorem box27679_14_gram326_right_eq : splitChild? row27679Orientation.signs box27679_14_gram326_run0 0 0 3 4 (154785165690665) true = box27679_14_gram326_right := by decide +kernel

def box27679_14_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram326_left.bind (run row27679Orientation.signs 2 0x91437341))).map Grid.toRows)
def box27679_14_gram327_run0 : Option (Grid 12) := box27679_14_gram327_run0Rows.map Grid.ofRows
theorem box27679_14_gram327_run0_eq : (box27679_14_gram326_left.bind (run row27679Orientation.signs 2 0x91437341)) = box27679_14_gram327_run0 := by decide +kernel

theorem box27679_14_gram327_run : box27679_14_gram326_left.bind (run row27679Orientation.signs 2 0x91437341) = box27679_14_gram327_run0 :=
  box27679_14_gram327_run0_eq

def box27679_14_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram327_run0 0 0 1 7 (-71064988438253) false).map Grid.toRows)
def box27679_14_gram327_left : Option (Grid 12) := box27679_14_gram327_leftRows.map Grid.ofRows
theorem box27679_14_gram327_left_eq : splitChild? row27679Orientation.signs box27679_14_gram327_run0 0 0 1 7 (-71064988438253) false = box27679_14_gram327_left := by decide +kernel

def box27679_14_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram327_run0 0 0 1 7 (-71064988438253) true).map Grid.toRows)
def box27679_14_gram327_right : Option (Grid 12) := box27679_14_gram327_rightRows.map Grid.ofRows
theorem box27679_14_gram327_right_eq : splitChild? row27679Orientation.signs box27679_14_gram327_run0 0 0 1 7 (-71064988438253) true = box27679_14_gram327_right := by decide +kernel

def box27679_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram326_right.bind (run row27679Orientation.signs 9 0xa8b7b781b184819398439143904373414031))).map Grid.toRows)
def box27679_14_gram358_run0 : Option (Grid 12) := box27679_14_gram358_run0Rows.map Grid.ofRows
theorem box27679_14_gram358_run0_eq : (box27679_14_gram326_right.bind (run row27679Orientation.signs 9 0xa8b7b781b184819398439143904373414031)) = box27679_14_gram358_run0 := by decide +kernel

theorem box27679_14_gram358_run : box27679_14_gram326_right.bind (run row27679Orientation.signs 9 0xa8b7b781b184819398439143904373414031) = box27679_14_gram358_run0 :=
  box27679_14_gram358_run0_eq

def box27679_14_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram358_run0 0 0 1 7 (-71064988438253) false).map Grid.toRows)
def box27679_14_gram358_left : Option (Grid 12) := box27679_14_gram358_leftRows.map Grid.ofRows
theorem box27679_14_gram358_left_eq : splitChild? row27679Orientation.signs box27679_14_gram358_run0 0 0 1 7 (-71064988438253) false = box27679_14_gram358_left := by decide +kernel

def box27679_14_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram358_run0 0 0 1 7 (-71064988438253) true).map Grid.toRows)
def box27679_14_gram358_right : Option (Grid 12) := box27679_14_gram358_rightRows.map Grid.ofRows
theorem box27679_14_gram358_right_eq : splitChild? row27679Orientation.signs box27679_14_gram358_run0 0 0 1 7 (-71064988438253) true = box27679_14_gram358_right := by decide +kernel

def box27679_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram163_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741))).map Grid.toRows)
def box27679_14_gram381_run0 : Option (Grid 12) := box27679_14_gram381_run0Rows.map Grid.ofRows
theorem box27679_14_gram381_run0_eq : (box27679_14_gram163_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741)) = box27679_14_gram381_run0 := by decide +kernel

theorem box27679_14_gram381_run : box27679_14_gram163_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741) = box27679_14_gram381_run0 :=
  box27679_14_gram381_run0_eq

def box27679_14_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram381_run0 0 0 3 4 (145385789537021) false).map Grid.toRows)
def box27679_14_gram381_left : Option (Grid 12) := box27679_14_gram381_leftRows.map Grid.ofRows
theorem box27679_14_gram381_left_eq : splitChild? row27679Orientation.signs box27679_14_gram381_run0 0 0 3 4 (145385789537021) false = box27679_14_gram381_left := by decide +kernel

def box27679_14_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram381_run0 0 0 3 4 (145385789537021) true).map Grid.toRows)
def box27679_14_gram381_right : Option (Grid 12) := box27679_14_gram381_rightRows.map Grid.ofRows
theorem box27679_14_gram381_right_eq : splitChild? row27679Orientation.signs box27679_14_gram381_run0 0 0 3 4 (145385789537021) true = box27679_14_gram381_right := by decide +kernel

def box27679_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram381_left.bind (run row27679Orientation.signs 4 0x5493914390434031))).map Grid.toRows)
def box27679_14_gram382_run0 : Option (Grid 12) := box27679_14_gram382_run0Rows.map Grid.ofRows
theorem box27679_14_gram382_run0_eq : (box27679_14_gram381_left.bind (run row27679Orientation.signs 4 0x5493914390434031)) = box27679_14_gram382_run0 := by decide +kernel

theorem box27679_14_gram382_run : box27679_14_gram381_left.bind (run row27679Orientation.signs 4 0x5493914390434031) = box27679_14_gram382_run0 :=
  box27679_14_gram382_run0_eq

def box27679_14_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram382_run0 0 0 1 7 (-45693012730527) false).map Grid.toRows)
def box27679_14_gram382_left : Option (Grid 12) := box27679_14_gram382_leftRows.map Grid.ofRows
theorem box27679_14_gram382_left_eq : splitChild? row27679Orientation.signs box27679_14_gram382_run0 0 0 1 7 (-45693012730527) false = box27679_14_gram382_left := by decide +kernel

def box27679_14_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram382_run0 0 0 1 7 (-45693012730527) true).map Grid.toRows)
def box27679_14_gram382_right : Option (Grid 12) := box27679_14_gram382_rightRows.map Grid.ofRows
theorem box27679_14_gram382_right_eq : splitChild? row27679Orientation.signs box27679_14_gram382_run0 0 0 1 7 (-45693012730527) true = box27679_14_gram382_right := by decide +kernel

def box27679_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram382_left.bind (run row27679Orientation.signs 2 0xa1875471))).map Grid.toRows)
def box27679_14_gram383_run0 : Option (Grid 12) := box27679_14_gram383_run0Rows.map Grid.ofRows
theorem box27679_14_gram383_run0_eq : (box27679_14_gram382_left.bind (run row27679Orientation.signs 2 0xa1875471)) = box27679_14_gram383_run0 := by decide +kernel

theorem box27679_14_gram383_run : box27679_14_gram382_left.bind (run row27679Orientation.signs 2 0xa1875471) = box27679_14_gram383_run0 :=
  box27679_14_gram383_run0_eq

def box27679_14_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram383_run0 0 0 3 4 (135986413383377) false).map Grid.toRows)
def box27679_14_gram383_left : Option (Grid 12) := box27679_14_gram383_leftRows.map Grid.ofRows
theorem box27679_14_gram383_left_eq : splitChild? row27679Orientation.signs box27679_14_gram383_run0 0 0 3 4 (135986413383377) false = box27679_14_gram383_left := by decide +kernel

def box27679_14_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram383_run0 0 0 3 4 (135986413383377) true).map Grid.toRows)
def box27679_14_gram383_right : Option (Grid 12) := box27679_14_gram383_rightRows.map Grid.ofRows
theorem box27679_14_gram383_right_eq : splitChild? row27679Orientation.signs box27679_14_gram383_run0 0 0 3 4 (135986413383377) true = box27679_14_gram383_right := by decide +kernel

def box27679_14_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram383_right.bind (run row27679Orientation.signs 11 0xa174a490a091a0515041503154939143904353414031))).map Grid.toRows)
def box27679_14_gram391_run0 : Option (Grid 12) := box27679_14_gram391_run0Rows.map Grid.ofRows
theorem box27679_14_gram391_run0_eq : (box27679_14_gram383_right.bind (run row27679Orientation.signs 11 0xa174a490a091a0515041503154939143904353414031)) = box27679_14_gram391_run0 := by decide +kernel

theorem box27679_14_gram391_run : box27679_14_gram383_right.bind (run row27679Orientation.signs 11 0xa174a490a091a0515041503154939143904353414031) = box27679_14_gram391_run0 :=
  box27679_14_gram391_run0_eq

def box27679_14_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram391_run0 0 0 1 7 (-54150337966436) false).map Grid.toRows)
def box27679_14_gram391_left : Option (Grid 12) := box27679_14_gram391_leftRows.map Grid.ofRows
theorem box27679_14_gram391_left_eq : splitChild? row27679Orientation.signs box27679_14_gram391_run0 0 0 1 7 (-54150337966436) false = box27679_14_gram391_left := by decide +kernel

def box27679_14_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram391_run0 0 0 1 7 (-54150337966436) true).map Grid.toRows)
def box27679_14_gram391_right : Option (Grid 12) := box27679_14_gram391_rightRows.map Grid.ofRows
theorem box27679_14_gram391_right_eq : splitChild? row27679Orientation.signs box27679_14_gram391_run0 0 0 1 7 (-54150337966436) true = box27679_14_gram391_right := by decide +kernel

def box27679_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram381_right.bind (run row27679Orientation.signs 7 0x9140549397539143904373414031))).map Grid.toRows)
def box27679_14_gram409_run0 : Option (Grid 12) := box27679_14_gram409_run0Rows.map Grid.ofRows
theorem box27679_14_gram409_run0_eq : (box27679_14_gram381_right.bind (run row27679Orientation.signs 7 0x9140549397539143904373414031)) = box27679_14_gram409_run0 := by decide +kernel

theorem box27679_14_gram409_run : box27679_14_gram381_right.bind (run row27679Orientation.signs 7 0x9140549397539143904373414031) = box27679_14_gram409_run0 :=
  box27679_14_gram409_run0_eq

def box27679_14_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram409_run0 0 0 1 7 (-45693012730527) false).map Grid.toRows)
def box27679_14_gram409_left : Option (Grid 12) := box27679_14_gram409_leftRows.map Grid.ofRows
theorem box27679_14_gram409_left_eq : splitChild? row27679Orientation.signs box27679_14_gram409_run0 0 0 1 7 (-45693012730527) false = box27679_14_gram409_left := by decide +kernel

def box27679_14_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram409_run0 0 0 1 7 (-45693012730527) true).map Grid.toRows)
def box27679_14_gram409_right : Option (Grid 12) := box27679_14_gram409_rightRows.map Grid.ofRows
theorem box27679_14_gram409_right_eq : splitChild? row27679Orientation.signs box27679_14_gram409_run0 0 0 1 7 (-45693012730527) true = box27679_14_gram409_right := by decide +kernel

theorem box27679_14_gram410_run : box27679_14_gram409_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram409_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram409_left

def box27679_14_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram409_left 0 0 3 4 (154785165690665) false).map Grid.toRows)
def box27679_14_gram410_left : Option (Grid 12) := box27679_14_gram410_leftRows.map Grid.ofRows
theorem box27679_14_gram410_left_eq : splitChild? row27679Orientation.signs box27679_14_gram409_left 0 0 3 4 (154785165690665) false = box27679_14_gram410_left := by decide +kernel

def box27679_14_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram409_left 0 0 3 4 (154785165690665) true).map Grid.toRows)
def box27679_14_gram410_right : Option (Grid 12) := box27679_14_gram410_rightRows.map Grid.ofRows
theorem box27679_14_gram410_right_eq : splitChild? row27679Orientation.signs box27679_14_gram409_left 0 0 3 4 (154785165690665) true = box27679_14_gram410_right := by decide +kernel

def box27679_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram410_left.bind (run row27679Orientation.signs 10 0xa187a174a490a087a07470319043804373414031))).map Grid.toRows)
def box27679_14_gram411_run0 : Option (Grid 12) := box27679_14_gram411_run0Rows.map Grid.ofRows
theorem box27679_14_gram411_run0_eq : (box27679_14_gram410_left.bind (run row27679Orientation.signs 10 0xa187a174a490a087a07470319043804373414031)) = box27679_14_gram411_run0 := by decide +kernel

theorem box27679_14_gram411_run : box27679_14_gram410_left.bind (run row27679Orientation.signs 10 0xa187a174a490a087a07470319043804373414031) = box27679_14_gram411_run0 :=
  box27679_14_gram411_run0_eq

def box27679_14_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram411_run0 0 0 1 7 (-54150337966436) false).map Grid.toRows)
def box27679_14_gram411_left : Option (Grid 12) := box27679_14_gram411_leftRows.map Grid.ofRows
theorem box27679_14_gram411_left_eq : splitChild? row27679Orientation.signs box27679_14_gram411_run0 0 0 1 7 (-54150337966436) false = box27679_14_gram411_left := by decide +kernel

def box27679_14_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram411_run0 0 0 1 7 (-54150337966436) true).map Grid.toRows)
def box27679_14_gram411_right : Option (Grid 12) := box27679_14_gram411_rightRows.map Grid.ofRows
theorem box27679_14_gram411_right_eq : splitChild? row27679Orientation.signs box27679_14_gram411_run0 0 0 1 7 (-54150337966436) true = box27679_14_gram411_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
