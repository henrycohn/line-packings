module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27679_10_start : Option (Grid 12) := box27679_10_startRows.map Grid.ofRows
theorem box27679_10_start_eq : (some (angleStart row27679Pattern row27679Cuts (207482242207841, 207851678114774))) = box27679_10_start := by decide +kernel

def box27679_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_start.bind (run row27679Orientation.signs 5 0xb1847563716385312130))).map Grid.toRows)
def box27679_10_gram0_run0 : Option (Grid 12) := box27679_10_gram0_run0Rows.map Grid.ofRows
theorem box27679_10_gram0_run0_eq : (box27679_10_start.bind (run row27679Orientation.signs 5 0xb1847563716385312130)) = box27679_10_gram0_run0 := by decide +kernel

theorem box27679_10_gram0_run : box27679_10_start.bind (run row27679Orientation.signs 5 0xb1847563716385312130) = box27679_10_gram0_run0 :=
  box27679_10_gram0_run0_eq

def box27679_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram0_run0 0 0 3 4 (126913955578578) false).map Grid.toRows)
def box27679_10_gram0_left : Option (Grid 12) := box27679_10_gram0_leftRows.map Grid.ofRows
theorem box27679_10_gram0_left_eq : splitChild? row27679Orientation.signs box27679_10_gram0_run0 0 0 3 4 (126913955578578) false = box27679_10_gram0_left := by decide +kernel

def box27679_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram0_run0 0 0 3 4 (126913955578578) true).map Grid.toRows)
def box27679_10_gram0_right : Option (Grid 12) := box27679_10_gram0_rightRows.map Grid.ofRows
theorem box27679_10_gram0_right_eq : splitChild? row27679Orientation.signs box27679_10_gram0_run0 0 0 3 4 (126913955578578) true = box27679_10_gram0_right := by decide +kernel

def box27679_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431))).map Grid.toRows)
def box27679_10_gram1_run0 : Option (Grid 12) := box27679_10_gram1_run0Rows.map Grid.ofRows
theorem box27679_10_gram1_run0_eq : (box27679_10_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431)) = box27679_10_gram1_run0 := by decide +kernel

theorem box27679_10_gram1_run : box27679_10_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431) = box27679_10_gram1_run0 :=
  box27679_10_gram1_run0_eq

def box27679_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram1_run0 0 0 1 7 (-98635533798481) false).map Grid.toRows)
def box27679_10_gram1_left : Option (Grid 12) := box27679_10_gram1_leftRows.map Grid.ofRows
theorem box27679_10_gram1_left_eq : splitChild? row27679Orientation.signs box27679_10_gram1_run0 0 0 1 7 (-98635533798481) false = box27679_10_gram1_left := by decide +kernel

def box27679_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram1_run0 0 0 1 7 (-98635533798481) true).map Grid.toRows)
def box27679_10_gram1_right : Option (Grid 12) := box27679_10_gram1_rightRows.map Grid.ofRows
theorem box27679_10_gram1_right_eq : splitChild? row27679Orientation.signs box27679_10_gram1_run0 0 0 1 7 (-98635533798481) true = box27679_10_gram1_right := by decide +kernel

theorem box27679_10_gram15_run : box27679_10_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram1_right

def box27679_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram1_right 0 0 1 7 (-61520626331366) false).map Grid.toRows)
def box27679_10_gram15_left : Option (Grid 12) := box27679_10_gram15_leftRows.map Grid.ofRows
theorem box27679_10_gram15_left_eq : splitChild? row27679Orientation.signs box27679_10_gram1_right 0 0 1 7 (-61520626331366) false = box27679_10_gram15_left := by decide +kernel

def box27679_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram1_right 0 0 1 7 (-61520626331366) true).map Grid.toRows)
def box27679_10_gram15_right : Option (Grid 12) := box27679_10_gram15_rightRows.map Grid.ofRows
theorem box27679_10_gram15_right_eq : splitChild? row27679Orientation.signs box27679_10_gram1_right 0 0 1 7 (-61520626331366) true = box27679_10_gram15_right := by decide +kernel

def box27679_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_10_gram50_run0 : Option (Grid 12) := box27679_10_gram50_run0Rows.map Grid.ofRows
theorem box27679_10_gram50_run0_eq : (box27679_10_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_10_gram50_run0 := by decide +kernel

theorem box27679_10_gram50_run : box27679_10_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_10_gram50_run0 :=
  box27679_10_gram50_run0_eq

def box27679_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram50_run0 0 0 1 7 (-98635533798481) false).map Grid.toRows)
def box27679_10_gram50_left : Option (Grid 12) := box27679_10_gram50_leftRows.map Grid.ofRows
theorem box27679_10_gram50_left_eq : splitChild? row27679Orientation.signs box27679_10_gram50_run0 0 0 1 7 (-98635533798481) false = box27679_10_gram50_left := by decide +kernel

def box27679_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram50_run0 0 0 1 7 (-98635533798481) true).map Grid.toRows)
def box27679_10_gram50_right : Option (Grid 12) := box27679_10_gram50_rightRows.map Grid.ofRows
theorem box27679_10_gram50_right_eq : splitChild? row27679Orientation.signs box27679_10_gram50_run0 0 0 1 7 (-98635533798481) true = box27679_10_gram50_right := by decide +kernel

def box27679_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram50_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
def box27679_10_gram51_run0 : Option (Grid 12) := box27679_10_gram51_run0Rows.map Grid.ofRows
theorem box27679_10_gram51_run0_eq : (box27679_10_gram50_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_10_gram51_run0 := by decide +kernel

theorem box27679_10_gram51_run : box27679_10_gram50_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_10_gram51_run0 :=
  box27679_10_gram51_run0_eq

def box27679_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram51_run0 0 0 3 4 (166219301299176) false).map Grid.toRows)
def box27679_10_gram51_left : Option (Grid 12) := box27679_10_gram51_leftRows.map Grid.ofRows
theorem box27679_10_gram51_left_eq : splitChild? row27679Orientation.signs box27679_10_gram51_run0 0 0 3 4 (166219301299176) false = box27679_10_gram51_left := by decide +kernel

def box27679_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram51_run0 0 0 3 4 (166219301299176) true).map Grid.toRows)
def box27679_10_gram51_right : Option (Grid 12) := box27679_10_gram51_rightRows.map Grid.ofRows
theorem box27679_10_gram51_right_eq : splitChild? row27679Orientation.signs box27679_10_gram51_run0 0 0 3 4 (166219301299176) true = box27679_10_gram51_right := by decide +kernel

def box27679_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram51_left.bind (run row27679Orientation.signs 5 0x32102173914340313210))).map Grid.toRows)
def box27679_10_gram52_run0 : Option (Grid 12) := box27679_10_gram52_run0Rows.map Grid.ofRows
theorem box27679_10_gram52_run0_eq : (box27679_10_gram51_left.bind (run row27679Orientation.signs 5 0x32102173914340313210)) = box27679_10_gram52_run0 := by decide +kernel

theorem box27679_10_gram52_run : box27679_10_gram51_left.bind (run row27679Orientation.signs 5 0x32102173914340313210) = box27679_10_gram52_run0 :=
  box27679_10_gram52_run0_eq

def box27679_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram52_run0 0 0 1 7 (-135750441265597) false).map Grid.toRows)
def box27679_10_gram52_left : Option (Grid 12) := box27679_10_gram52_leftRows.map Grid.ofRows
theorem box27679_10_gram52_left_eq : splitChild? row27679Orientation.signs box27679_10_gram52_run0 0 0 1 7 (-135750441265597) false = box27679_10_gram52_left := by decide +kernel

def box27679_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram52_run0 0 0 1 7 (-135750441265597) true).map Grid.toRows)
def box27679_10_gram52_right : Option (Grid 12) := box27679_10_gram52_rightRows.map Grid.ofRows
theorem box27679_10_gram52_right_eq : splitChild? row27679Orientation.signs box27679_10_gram52_run0 0 0 1 7 (-135750441265597) true = box27679_10_gram52_right := by decide +kernel

theorem box27679_10_gram54_run : box27679_10_gram52_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram52_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram52_right

def box27679_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram52_right 0 0 3 4 (146566628438877) false).map Grid.toRows)
def box27679_10_gram54_left : Option (Grid 12) := box27679_10_gram54_leftRows.map Grid.ofRows
theorem box27679_10_gram54_left_eq : splitChild? row27679Orientation.signs box27679_10_gram52_right 0 0 3 4 (146566628438877) false = box27679_10_gram54_left := by decide +kernel

def box27679_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram52_right 0 0 3 4 (146566628438877) true).map Grid.toRows)
def box27679_10_gram54_right : Option (Grid 12) := box27679_10_gram54_rightRows.map Grid.ofRows
theorem box27679_10_gram54_right_eq : splitChild? row27679Orientation.signs box27679_10_gram52_right 0 0 3 4 (146566628438877) true = box27679_10_gram54_right := by decide +kernel

def box27679_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram54_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_10_gram70_run0 : Option (Grid 12) := box27679_10_gram70_run0Rows.map Grid.ofRows
theorem box27679_10_gram70_run0_eq : (box27679_10_gram54_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_10_gram70_run0 := by decide +kernel

theorem box27679_10_gram70_run : box27679_10_gram54_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_10_gram70_run0 :=
  box27679_10_gram70_run0_eq

def box27679_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram70_run0 0 0 1 7 (-117192987532039) false).map Grid.toRows)
def box27679_10_gram70_left : Option (Grid 12) := box27679_10_gram70_leftRows.map Grid.ofRows
theorem box27679_10_gram70_left_eq : splitChild? row27679Orientation.signs box27679_10_gram70_run0 0 0 1 7 (-117192987532039) false = box27679_10_gram70_left := by decide +kernel

def box27679_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram70_run0 0 0 1 7 (-117192987532039) true).map Grid.toRows)
def box27679_10_gram70_right : Option (Grid 12) := box27679_10_gram70_rightRows.map Grid.ofRows
theorem box27679_10_gram70_right_eq : splitChild? row27679Orientation.signs box27679_10_gram70_run0 0 0 1 7 (-117192987532039) true = box27679_10_gram70_right := by decide +kernel

theorem box27679_10_gram80_run : box27679_10_gram70_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram70_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram70_right

def box27679_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram70_right 0 0 3 4 (156392964869026) false).map Grid.toRows)
def box27679_10_gram80_left : Option (Grid 12) := box27679_10_gram80_leftRows.map Grid.ofRows
theorem box27679_10_gram80_left_eq : splitChild? row27679Orientation.signs box27679_10_gram70_right 0 0 3 4 (156392964869026) false = box27679_10_gram80_left := by decide +kernel

def box27679_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram70_right 0 0 3 4 (156392964869026) true).map Grid.toRows)
def box27679_10_gram80_right : Option (Grid 12) := box27679_10_gram80_rightRows.map Grid.ofRows
theorem box27679_10_gram80_right_eq : splitChild? row27679Orientation.signs box27679_10_gram70_right 0 0 3 4 (156392964869026) true = box27679_10_gram80_right := by decide +kernel

theorem box27679_10_gram118_run : box27679_10_gram50_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram50_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram50_right

def box27679_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram50_right 0 0 3 4 (166219301299176) false).map Grid.toRows)
def box27679_10_gram118_left : Option (Grid 12) := box27679_10_gram118_leftRows.map Grid.ofRows
theorem box27679_10_gram118_left_eq : splitChild? row27679Orientation.signs box27679_10_gram50_right 0 0 3 4 (166219301299176) false = box27679_10_gram118_left := by decide +kernel

def box27679_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram50_right 0 0 3 4 (166219301299176) true).map Grid.toRows)
def box27679_10_gram118_right : Option (Grid 12) := box27679_10_gram118_rightRows.map Grid.ofRows
theorem box27679_10_gram118_right_eq : splitChild? row27679Orientation.signs box27679_10_gram50_right 0 0 3 4 (166219301299176) true = box27679_10_gram118_right := by decide +kernel

def box27679_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram118_left.bind (run row27679Orientation.signs 2 0xb0838043))).map Grid.toRows)
def box27679_10_gram119_run0 : Option (Grid 12) := box27679_10_gram119_run0Rows.map Grid.ofRows
theorem box27679_10_gram119_run0_eq : (box27679_10_gram118_left.bind (run row27679Orientation.signs 2 0xb0838043)) = box27679_10_gram119_run0 := by decide +kernel

theorem box27679_10_gram119_run : box27679_10_gram118_left.bind (run row27679Orientation.signs 2 0xb0838043) = box27679_10_gram119_run0 :=
  box27679_10_gram119_run0_eq

def box27679_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram119_run0 0 0 1 7 (-61520626331366) false).map Grid.toRows)
def box27679_10_gram119_left : Option (Grid 12) := box27679_10_gram119_leftRows.map Grid.ofRows
theorem box27679_10_gram119_left_eq : splitChild? row27679Orientation.signs box27679_10_gram119_run0 0 0 1 7 (-61520626331366) false = box27679_10_gram119_left := by decide +kernel

def box27679_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram119_run0 0 0 1 7 (-61520626331366) true).map Grid.toRows)
def box27679_10_gram119_right : Option (Grid 12) := box27679_10_gram119_rightRows.map Grid.ofRows
theorem box27679_10_gram119_right_eq : splitChild? row27679Orientation.signs box27679_10_gram119_run0 0 0 1 7 (-61520626331366) true = box27679_10_gram119_right := by decide +kernel

theorem box27679_10_gram120_run : box27679_10_gram119_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram119_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram119_left

def box27679_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram119_left 0 0 3 4 (146566628438877) false).map Grid.toRows)
def box27679_10_gram120_left : Option (Grid 12) := box27679_10_gram120_leftRows.map Grid.ofRows
theorem box27679_10_gram120_left_eq : splitChild? row27679Orientation.signs box27679_10_gram119_left 0 0 3 4 (146566628438877) false = box27679_10_gram120_left := by decide +kernel

def box27679_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram119_left 0 0 3 4 (146566628438877) true).map Grid.toRows)
def box27679_10_gram120_right : Option (Grid 12) := box27679_10_gram120_rightRows.map Grid.ofRows
theorem box27679_10_gram120_right_eq : splitChild? row27679Orientation.signs box27679_10_gram119_left 0 0 3 4 (146566628438877) true = box27679_10_gram120_right := by decide +kernel

def box27679_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram120_left.bind (run row27679Orientation.signs 4 0xb193914364315431))).map Grid.toRows)
def box27679_10_gram121_run0 : Option (Grid 12) := box27679_10_gram121_run0Rows.map Grid.ofRows
theorem box27679_10_gram121_run0_eq : (box27679_10_gram120_left.bind (run row27679Orientation.signs 4 0xb193914364315431)) = box27679_10_gram121_run0 := by decide +kernel

theorem box27679_10_gram121_run : box27679_10_gram120_left.bind (run row27679Orientation.signs 4 0xb193914364315431) = box27679_10_gram121_run0 :=
  box27679_10_gram121_run0_eq

def box27679_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram121_run0 0 0 1 7 (-80078080064924) false).map Grid.toRows)
def box27679_10_gram121_left : Option (Grid 12) := box27679_10_gram121_leftRows.map Grid.ofRows
theorem box27679_10_gram121_left_eq : splitChild? row27679Orientation.signs box27679_10_gram121_run0 0 0 1 7 (-80078080064924) false = box27679_10_gram121_left := by decide +kernel

def box27679_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram121_run0 0 0 1 7 (-80078080064924) true).map Grid.toRows)
def box27679_10_gram121_right : Option (Grid 12) := box27679_10_gram121_rightRows.map Grid.ofRows
theorem box27679_10_gram121_right_eq : splitChild? row27679Orientation.signs box27679_10_gram121_run0 0 0 1 7 (-80078080064924) true = box27679_10_gram121_right := by decide +kernel

theorem box27679_10_gram122_run : box27679_10_gram121_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram121_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram121_left

def box27679_10_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram121_left 0 0 3 4 (136740292008727) false).map Grid.toRows)
def box27679_10_gram122_left : Option (Grid 12) := box27679_10_gram122_leftRows.map Grid.ofRows
theorem box27679_10_gram122_left_eq : splitChild? row27679Orientation.signs box27679_10_gram121_left 0 0 3 4 (136740292008727) false = box27679_10_gram122_left := by decide +kernel

def box27679_10_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram121_left 0 0 3 4 (136740292008727) true).map Grid.toRows)
def box27679_10_gram122_right : Option (Grid 12) := box27679_10_gram122_rightRows.map Grid.ofRows
theorem box27679_10_gram122_right_eq : splitChild? row27679Orientation.signs box27679_10_gram121_left 0 0 3 4 (136740292008727) true = box27679_10_gram122_right := by decide +kernel

def box27679_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram122_right.bind (run row27679Orientation.signs 5 0xb3849143904373414031))).map Grid.toRows)
def box27679_10_gram130_run0 : Option (Grid 12) := box27679_10_gram130_run0Rows.map Grid.ofRows
theorem box27679_10_gram130_run0_eq : (box27679_10_gram122_right.bind (run row27679Orientation.signs 5 0xb3849143904373414031)) = box27679_10_gram130_run0 := by decide +kernel

theorem box27679_10_gram130_run : box27679_10_gram122_right.bind (run row27679Orientation.signs 5 0xb3849143904373414031) = box27679_10_gram130_run0 :=
  box27679_10_gram130_run0_eq

def box27679_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram130_run0 0 0 1 7 (-89356806931703) false).map Grid.toRows)
def box27679_10_gram130_left : Option (Grid 12) := box27679_10_gram130_leftRows.map Grid.ofRows
theorem box27679_10_gram130_left_eq : splitChild? row27679Orientation.signs box27679_10_gram130_run0 0 0 1 7 (-89356806931703) false = box27679_10_gram130_left := by decide +kernel

def box27679_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram130_run0 0 0 1 7 (-89356806931703) true).map Grid.toRows)
def box27679_10_gram130_right : Option (Grid 12) := box27679_10_gram130_rightRows.map Grid.ofRows
theorem box27679_10_gram130_right_eq : splitChild? row27679Orientation.signs box27679_10_gram130_run0 0 0 1 7 (-89356806931703) true = box27679_10_gram130_right := by decide +kernel

def box27679_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram121_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741))).map Grid.toRows)
def box27679_10_gram143_run0 : Option (Grid 12) := box27679_10_gram143_run0Rows.map Grid.ofRows
theorem box27679_10_gram143_run0_eq : (box27679_10_gram121_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741)) = box27679_10_gram143_run0 := by decide +kernel

theorem box27679_10_gram143_run : box27679_10_gram121_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741) = box27679_10_gram143_run0 :=
  box27679_10_gram143_run0_eq

def box27679_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram143_run0 0 0 3 4 (136740292008727) false).map Grid.toRows)
def box27679_10_gram143_left : Option (Grid 12) := box27679_10_gram143_leftRows.map Grid.ofRows
theorem box27679_10_gram143_left_eq : splitChild? row27679Orientation.signs box27679_10_gram143_run0 0 0 3 4 (136740292008727) false = box27679_10_gram143_left := by decide +kernel

def box27679_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram143_run0 0 0 3 4 (136740292008727) true).map Grid.toRows)
def box27679_10_gram143_right : Option (Grid 12) := box27679_10_gram143_rightRows.map Grid.ofRows
theorem box27679_10_gram143_right_eq : splitChild? row27679Orientation.signs box27679_10_gram143_run0 0 0 3 4 (136740292008727) true = box27679_10_gram143_right := by decide +kernel

def box27679_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram120_right.bind (run row27679Orientation.signs 3 0xb384b1939143))).map Grid.toRows)
def box27679_10_gram168_run0 : Option (Grid 12) := box27679_10_gram168_run0Rows.map Grid.ofRows
theorem box27679_10_gram168_run0_eq : (box27679_10_gram120_right.bind (run row27679Orientation.signs 3 0xb384b1939143)) = box27679_10_gram168_run0 := by decide +kernel

theorem box27679_10_gram168_run : box27679_10_gram120_right.bind (run row27679Orientation.signs 3 0xb384b1939143) = box27679_10_gram168_run0 :=
  box27679_10_gram168_run0_eq

def box27679_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram168_run0 0 0 1 7 (-80078080064924) false).map Grid.toRows)
def box27679_10_gram168_left : Option (Grid 12) := box27679_10_gram168_leftRows.map Grid.ofRows
theorem box27679_10_gram168_left_eq : splitChild? row27679Orientation.signs box27679_10_gram168_run0 0 0 1 7 (-80078080064924) false = box27679_10_gram168_left := by decide +kernel

def box27679_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram168_run0 0 0 1 7 (-80078080064924) true).map Grid.toRows)
def box27679_10_gram168_right : Option (Grid 12) := box27679_10_gram168_rightRows.map Grid.ofRows
theorem box27679_10_gram168_right_eq : splitChild? row27679Orientation.signs box27679_10_gram168_run0 0 0 1 7 (-80078080064924) true = box27679_10_gram168_right := by decide +kernel

theorem box27679_10_gram169_run : box27679_10_gram168_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram168_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram168_left

def box27679_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram168_left 0 0 3 4 (156392964869026) false).map Grid.toRows)
def box27679_10_gram169_left : Option (Grid 12) := box27679_10_gram169_leftRows.map Grid.ofRows
theorem box27679_10_gram169_left_eq : splitChild? row27679Orientation.signs box27679_10_gram168_left 0 0 3 4 (156392964869026) false = box27679_10_gram169_left := by decide +kernel

def box27679_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram168_left 0 0 3 4 (156392964869026) true).map Grid.toRows)
def box27679_10_gram169_right : Option (Grid 12) := box27679_10_gram169_rightRows.map Grid.ofRows
theorem box27679_10_gram169_right_eq : splitChild? row27679Orientation.signs box27679_10_gram168_left 0 0 3 4 (156392964869026) true = box27679_10_gram169_right := by decide +kernel

theorem box27679_10_gram219_run : box27679_10_gram119_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram119_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram119_right

def box27679_10_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram119_right 0 0 3 4 (146566628438877) false).map Grid.toRows)
def box27679_10_gram219_left : Option (Grid 12) := box27679_10_gram219_leftRows.map Grid.ofRows
theorem box27679_10_gram219_left_eq : splitChild? row27679Orientation.signs box27679_10_gram119_right 0 0 3 4 (146566628438877) false = box27679_10_gram219_left := by decide +kernel

def box27679_10_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram119_right 0 0 3 4 (146566628438877) true).map Grid.toRows)
def box27679_10_gram219_right : Option (Grid 12) := box27679_10_gram219_rightRows.map Grid.ofRows
theorem box27679_10_gram219_right_eq : splitChild? row27679Orientation.signs box27679_10_gram119_right 0 0 3 4 (146566628438877) true = box27679_10_gram219_right := by decide +kernel

def box27679_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram219_left.bind (run row27679Orientation.signs 10 0xa187a8b7b781b7415493b1939143b04390434031))).map Grid.toRows)
def box27679_10_gram220_run0 : Option (Grid 12) := box27679_10_gram220_run0Rows.map Grid.ofRows
theorem box27679_10_gram220_run0_eq : (box27679_10_gram219_left.bind (run row27679Orientation.signs 10 0xa187a8b7b781b7415493b1939143b04390434031)) = box27679_10_gram220_run0 := by decide +kernel

theorem box27679_10_gram220_run : box27679_10_gram219_left.bind (run row27679Orientation.signs 10 0xa187a8b7b781b7415493b1939143b04390434031) = box27679_10_gram220_run0 :=
  box27679_10_gram220_run0_eq

def box27679_10_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram220_run0 0 0 1 7 (-42963172597808) false).map Grid.toRows)
def box27679_10_gram220_left : Option (Grid 12) := box27679_10_gram220_leftRows.map Grid.ofRows
theorem box27679_10_gram220_left_eq : splitChild? row27679Orientation.signs box27679_10_gram220_run0 0 0 1 7 (-42963172597808) false = box27679_10_gram220_left := by decide +kernel

def box27679_10_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram220_run0 0 0 1 7 (-42963172597808) true).map Grid.toRows)
def box27679_10_gram220_right : Option (Grid 12) := box27679_10_gram220_rightRows.map Grid.ofRows
theorem box27679_10_gram220_right_eq : splitChild? row27679Orientation.signs box27679_10_gram220_run0 0 0 1 7 (-42963172597808) true = box27679_10_gram220_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
