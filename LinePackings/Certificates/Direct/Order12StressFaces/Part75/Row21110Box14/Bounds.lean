module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21110_14_start : Option (Grid 12) := box21110_14_startRows.map Grid.ofRows
theorem box21110_14_start_eq : (some (angleStart row21110Pattern row21110Cuts (208959985835573, 209329421742506))) = box21110_14_start := by decide +kernel

def box21110_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_start.bind (run row21110Orientation.signs 4 0x9043853154206310))).map Grid.toRows)
def box21110_14_gram0_run0 : Option (Grid 12) := box21110_14_gram0_run0Rows.map Grid.ofRows
theorem box21110_14_gram0_run0_eq : (box21110_14_start.bind (run row21110Orientation.signs 4 0x9043853154206310)) = box21110_14_gram0_run0 := by decide +kernel

theorem box21110_14_gram0_run : box21110_14_start.bind (run row21110Orientation.signs 4 0x9043853154206310) = box21110_14_gram0_run0 :=
  box21110_14_gram0_run0_eq

def box21110_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram0_run0 0 0 0 7 (129742427613814) false).map Grid.toRows)
def box21110_14_gram0_left : Option (Grid 12) := box21110_14_gram0_leftRows.map Grid.ofRows
theorem box21110_14_gram0_left_eq : splitChild? row21110Orientation.signs box21110_14_gram0_run0 0 0 0 7 (129742427613814) false = box21110_14_gram0_left := by decide +kernel

def box21110_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram0_run0 0 0 0 7 (129742427613814) true).map Grid.toRows)
def box21110_14_gram0_right : Option (Grid 12) := box21110_14_gram0_rightRows.map Grid.ofRows
theorem box21110_14_gram0_right_eq : splitChild? row21110Orientation.signs box21110_14_gram0_run0 0 0 0 7 (129742427613814) true = box21110_14_gram0_right := by decide +kernel

def box21110_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram0_right.bind (run row21110Orientation.signs 5 0x21303210215321303210))).map Grid.toRows)
def box21110_14_gram4_run0 : Option (Grid 12) := box21110_14_gram4_run0Rows.map Grid.ofRows
theorem box21110_14_gram4_run0_eq : (box21110_14_gram0_right.bind (run row21110Orientation.signs 5 0x21303210215321303210)) = box21110_14_gram4_run0 := by decide +kernel

theorem box21110_14_gram4_run : box21110_14_gram0_right.bind (run row21110Orientation.signs 5 0x21303210215321303210) = box21110_14_gram4_run0 :=
  box21110_14_gram4_run0_eq

def box21110_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram4_run0 0 0 0 7 (169535924678160) false).map Grid.toRows)
def box21110_14_gram4_left : Option (Grid 12) := box21110_14_gram4_leftRows.map Grid.ofRows
theorem box21110_14_gram4_left_eq : splitChild? row21110Orientation.signs box21110_14_gram4_run0 0 0 0 7 (169535924678160) false = box21110_14_gram4_left := by decide +kernel

def box21110_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram4_run0 0 0 0 7 (169535924678160) true).map Grid.toRows)
def box21110_14_gram4_right : Option (Grid 12) := box21110_14_gram4_rightRows.map Grid.ofRows
theorem box21110_14_gram4_right_eq : splitChild? row21110Orientation.signs box21110_14_gram4_run0 0 0 0 7 (169535924678160) true = box21110_14_gram4_right := by decide +kernel

theorem box21110_14_gram5_run : box21110_14_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_14_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_14_gram4_left

def box21110_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram4_left 0 0 1 2 (87413832808190) false).map Grid.toRows)
def box21110_14_gram5_left : Option (Grid 12) := box21110_14_gram5_leftRows.map Grid.ofRows
theorem box21110_14_gram5_left_eq : splitChild? row21110Orientation.signs box21110_14_gram4_left 0 0 1 2 (87413832808190) false = box21110_14_gram5_left := by decide +kernel

def box21110_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram4_left 0 0 1 2 (87413832808190) true).map Grid.toRows)
def box21110_14_gram5_right : Option (Grid 12) := box21110_14_gram5_rightRows.map Grid.ofRows
theorem box21110_14_gram5_right_eq : splitChild? row21110Orientation.signs box21110_14_gram4_left 0 0 1 2 (87413832808190) true = box21110_14_gram5_right := by decide +kernel

def box21110_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram5_left.bind (run row21110Orientation.signs 2 0x54105021))).map Grid.toRows)
def box21110_14_gram6_run0 : Option (Grid 12) := box21110_14_gram6_run0Rows.map Grid.ofRows
theorem box21110_14_gram6_run0_eq : (box21110_14_gram5_left.bind (run row21110Orientation.signs 2 0x54105021)) = box21110_14_gram6_run0 := by decide +kernel

theorem box21110_14_gram6_run : box21110_14_gram5_left.bind (run row21110Orientation.signs 2 0x54105021) = box21110_14_gram6_run0 :=
  box21110_14_gram6_run0_eq

def box21110_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram6_run0 0 0 0 7 (149639176145987) false).map Grid.toRows)
def box21110_14_gram6_left : Option (Grid 12) := box21110_14_gram6_leftRows.map Grid.ofRows
theorem box21110_14_gram6_left_eq : splitChild? row21110Orientation.signs box21110_14_gram6_run0 0 0 0 7 (149639176145987) false = box21110_14_gram6_left := by decide +kernel

def box21110_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram6_run0 0 0 0 7 (149639176145987) true).map Grid.toRows)
def box21110_14_gram6_right : Option (Grid 12) := box21110_14_gram6_rightRows.map Grid.ofRows
theorem box21110_14_gram6_right_eq : splitChild? row21110Orientation.signs box21110_14_gram6_run0 0 0 0 7 (149639176145987) true = box21110_14_gram6_right := by decide +kernel

theorem box21110_14_gram12_run : box21110_14_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_14_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_14_gram6_right

def box21110_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram6_right 0 0 1 2 (72483387262767) false).map Grid.toRows)
def box21110_14_gram12_left : Option (Grid 12) := box21110_14_gram12_leftRows.map Grid.ofRows
theorem box21110_14_gram12_left_eq : splitChild? row21110Orientation.signs box21110_14_gram6_right 0 0 1 2 (72483387262767) false = box21110_14_gram12_left := by decide +kernel

def box21110_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram6_right 0 0 1 2 (72483387262767) true).map Grid.toRows)
def box21110_14_gram12_right : Option (Grid 12) := box21110_14_gram12_rightRows.map Grid.ofRows
theorem box21110_14_gram12_right_eq : splitChild? row21110Orientation.signs box21110_14_gram6_right 0 0 1 2 (72483387262767) true = box21110_14_gram12_right := by decide +kernel

def box21110_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram12_right.bind (run row21110Orientation.signs 8 0x90419132927392537321532171203210))).map Grid.toRows)
def box21110_14_gram14_run0 : Option (Grid 12) := box21110_14_gram14_run0Rows.map Grid.ofRows
theorem box21110_14_gram14_run0_eq : (box21110_14_gram12_right.bind (run row21110Orientation.signs 8 0x90419132927392537321532171203210)) = box21110_14_gram14_run0 := by decide +kernel

theorem box21110_14_gram14_run : box21110_14_gram12_right.bind (run row21110Orientation.signs 8 0x90419132927392537321532171203210) = box21110_14_gram14_run0 :=
  box21110_14_gram14_run0_eq

def box21110_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram14_run0 0 0 0 7 (159587550412073) false).map Grid.toRows)
def box21110_14_gram14_left : Option (Grid 12) := box21110_14_gram14_leftRows.map Grid.ofRows
theorem box21110_14_gram14_left_eq : splitChild? row21110Orientation.signs box21110_14_gram14_run0 0 0 0 7 (159587550412073) false = box21110_14_gram14_left := by decide +kernel

def box21110_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram14_run0 0 0 0 7 (159587550412073) true).map Grid.toRows)
def box21110_14_gram14_right : Option (Grid 12) := box21110_14_gram14_rightRows.map Grid.ofRows
theorem box21110_14_gram14_right_eq : splitChild? row21110Orientation.signs box21110_14_gram14_run0 0 0 0 7 (159587550412073) true = box21110_14_gram14_right := by decide +kernel

def box21110_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram14_left.bind (run row21110Orientation.signs 2 0x65436340))).map Grid.toRows)
def box21110_14_gram15_run0 : Option (Grid 12) := box21110_14_gram15_run0Rows.map Grid.ofRows
theorem box21110_14_gram15_run0_eq : (box21110_14_gram14_left.bind (run row21110Orientation.signs 2 0x65436340)) = box21110_14_gram15_run0 := by decide +kernel

theorem box21110_14_gram15_run : box21110_14_gram14_left.bind (run row21110Orientation.signs 2 0x65436340) = box21110_14_gram15_run0 :=
  box21110_14_gram15_run0_eq

def box21110_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram15_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
def box21110_14_gram15_left : Option (Grid 12) := box21110_14_gram15_leftRows.map Grid.ofRows
theorem box21110_14_gram15_left_eq : splitChild? row21110Orientation.signs box21110_14_gram15_run0 0 0 1 2 (79948610035478) false = box21110_14_gram15_left := by decide +kernel

def box21110_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram15_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
def box21110_14_gram15_right : Option (Grid 12) := box21110_14_gram15_rightRows.map Grid.ofRows
theorem box21110_14_gram15_right_eq : splitChild? row21110Orientation.signs box21110_14_gram15_run0 0 0 1 2 (79948610035478) true = box21110_14_gram15_right := by decide +kernel

def box21110_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram14_right.bind (run row21110Orientation.signs 23 0x90769640907696409076964090769640605276216521614065436052652163406140605265216543634061407120))).map Grid.toRows)
def box21110_14_gram28_run0 : Option (Grid 12) := box21110_14_gram28_run0Rows.map Grid.ofRows
theorem box21110_14_gram28_run0_eq : (box21110_14_gram14_right.bind (run row21110Orientation.signs 23 0x90769640907696409076964090769640605276216521614065436052652163406140605265216543634061407120)) = box21110_14_gram28_run0 := by decide +kernel

theorem box21110_14_gram28_run : box21110_14_gram14_right.bind (run row21110Orientation.signs 23 0x90769640907696409076964090769640605276216521614065436052652163406140605265216543634061407120) = box21110_14_gram28_run0 :=
  box21110_14_gram28_run0_eq

def box21110_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram28_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
def box21110_14_gram28_left : Option (Grid 12) := box21110_14_gram28_leftRows.map Grid.ofRows
theorem box21110_14_gram28_left_eq : splitChild? row21110Orientation.signs box21110_14_gram28_run0 0 0 1 2 (79948610035478) false = box21110_14_gram28_left := by decide +kernel

def box21110_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram28_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
def box21110_14_gram28_right : Option (Grid 12) := box21110_14_gram28_rightRows.map Grid.ofRows
theorem box21110_14_gram28_right_eq : splitChild? row21110Orientation.signs box21110_14_gram28_run0 0 0 1 2 (79948610035478) true = box21110_14_gram28_right := by decide +kernel

def box21110_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram5_right.bind (run row21110Orientation.signs 20 0x71329041823142315021541032109132213032109273925373215321213071203210502121303210))).map Grid.toRows)
def box21110_14_gram43_run0 : Option (Grid 12) := box21110_14_gram43_run0Rows.map Grid.ofRows
theorem box21110_14_gram43_run0_eq : (box21110_14_gram5_right.bind (run row21110Orientation.signs 20 0x71329041823142315021541032109132213032109273925373215321213071203210502121303210)) = box21110_14_gram43_run0 := by decide +kernel

theorem box21110_14_gram43_run : box21110_14_gram5_right.bind (run row21110Orientation.signs 20 0x71329041823142315021541032109132213032109273925373215321213071203210502121303210) = box21110_14_gram43_run0 :=
  box21110_14_gram43_run0_eq

def box21110_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram43_run0 0 0 0 7 (149639176145987) false).map Grid.toRows)
def box21110_14_gram43_left : Option (Grid 12) := box21110_14_gram43_leftRows.map Grid.ofRows
theorem box21110_14_gram43_left_eq : splitChild? row21110Orientation.signs box21110_14_gram43_run0 0 0 0 7 (149639176145987) false = box21110_14_gram43_left := by decide +kernel

def box21110_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram43_run0 0 0 0 7 (149639176145987) true).map Grid.toRows)
def box21110_14_gram43_right : Option (Grid 12) := box21110_14_gram43_rightRows.map Grid.ofRows
theorem box21110_14_gram43_right_eq : splitChild? row21110Orientation.signs box21110_14_gram43_run0 0 0 0 7 (149639176145987) true = box21110_14_gram43_right := by decide +kernel

def box21110_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram43_right.bind (run row21110Orientation.signs 4 0x6540614060727621))).map Grid.toRows)
def box21110_14_gram45_run0 : Option (Grid 12) := box21110_14_gram45_run0Rows.map Grid.ofRows
theorem box21110_14_gram45_run0_eq : (box21110_14_gram43_right.bind (run row21110Orientation.signs 4 0x6540614060727621)) = box21110_14_gram45_run0 := by decide +kernel

theorem box21110_14_gram45_run : box21110_14_gram43_right.bind (run row21110Orientation.signs 4 0x6540614060727621) = box21110_14_gram45_run0 :=
  box21110_14_gram45_run0_eq

def box21110_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram45_run0 0 0 1 2 (97394315971239) false).map Grid.toRows)
def box21110_14_gram45_left : Option (Grid 12) := box21110_14_gram45_leftRows.map Grid.ofRows
theorem box21110_14_gram45_left_eq : splitChild? row21110Orientation.signs box21110_14_gram45_run0 0 0 1 2 (97394315971239) false = box21110_14_gram45_left := by decide +kernel

def box21110_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram45_run0 0 0 1 2 (97394315971239) true).map Grid.toRows)
def box21110_14_gram45_right : Option (Grid 12) := box21110_14_gram45_rightRows.map Grid.ofRows
theorem box21110_14_gram45_right_eq : splitChild? row21110Orientation.signs box21110_14_gram45_run0 0 0 1 2 (97394315971239) true = box21110_14_gram45_right := by decide +kernel

theorem box21110_14_gram54_run : box21110_14_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_14_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_14_gram4_right

def box21110_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram4_right 0 0 1 2 (87413832808190) false).map Grid.toRows)
def box21110_14_gram54_left : Option (Grid 12) := box21110_14_gram54_leftRows.map Grid.ofRows
theorem box21110_14_gram54_left_eq : splitChild? row21110Orientation.signs box21110_14_gram4_right 0 0 1 2 (87413832808190) false = box21110_14_gram54_left := by decide +kernel

def box21110_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram4_right 0 0 1 2 (87413832808190) true).map Grid.toRows)
def box21110_14_gram54_right : Option (Grid 12) := box21110_14_gram54_rightRows.map Grid.ofRows
theorem box21110_14_gram54_right_eq : splitChild? row21110Orientation.signs box21110_14_gram4_right 0 0 1 2 (87413832808190) true = box21110_14_gram54_right := by decide +kernel

theorem box21110_14_gram55_run : box21110_14_gram54_left.bind (run row21110Orientation.signs 0 0x0) = box21110_14_gram54_left :=
  run_from_zero row21110Orientation.signs 0 box21110_14_gram54_left

def box21110_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram54_left 0 0 0 7 (189432673210333) false).map Grid.toRows)
def box21110_14_gram55_left : Option (Grid 12) := box21110_14_gram55_leftRows.map Grid.ofRows
theorem box21110_14_gram55_left_eq : splitChild? row21110Orientation.signs box21110_14_gram54_left 0 0 0 7 (189432673210333) false = box21110_14_gram55_left := by decide +kernel

def box21110_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram54_left 0 0 0 7 (189432673210333) true).map Grid.toRows)
def box21110_14_gram55_right : Option (Grid 12) := box21110_14_gram55_rightRows.map Grid.ofRows
theorem box21110_14_gram55_right_eq : splitChild? row21110Orientation.signs box21110_14_gram54_left 0 0 0 7 (189432673210333) true = box21110_14_gram55_right := by decide +kernel

theorem box21110_14_gram56_run : box21110_14_gram55_left.bind (run row21110Orientation.signs 0 0x0) = box21110_14_gram55_left :=
  run_from_zero row21110Orientation.signs 0 box21110_14_gram55_left

def box21110_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram55_left 0 0 1 2 (72483387262767) false).map Grid.toRows)
def box21110_14_gram56_left : Option (Grid 12) := box21110_14_gram56_leftRows.map Grid.ofRows
theorem box21110_14_gram56_left_eq : splitChild? row21110Orientation.signs box21110_14_gram55_left 0 0 1 2 (72483387262767) false = box21110_14_gram56_left := by decide +kernel

def box21110_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram55_left 0 0 1 2 (72483387262767) true).map Grid.toRows)
def box21110_14_gram56_right : Option (Grid 12) := box21110_14_gram56_rightRows.map Grid.ofRows
theorem box21110_14_gram56_right_eq : splitChild? row21110Orientation.signs box21110_14_gram55_left 0 0 1 2 (72483387262767) true = box21110_14_gram56_right := by decide +kernel

def box21110_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram56_right.bind (run row21110Orientation.signs 4 0x5410532150213210))).map Grid.toRows)
def box21110_14_gram58_run0 : Option (Grid 12) := box21110_14_gram58_run0Rows.map Grid.ofRows
theorem box21110_14_gram58_run0_eq : (box21110_14_gram56_right.bind (run row21110Orientation.signs 4 0x5410532150213210)) = box21110_14_gram58_run0 := by decide +kernel

theorem box21110_14_gram58_run : box21110_14_gram56_right.bind (run row21110Orientation.signs 4 0x5410532150213210) = box21110_14_gram58_run0 :=
  box21110_14_gram58_run0_eq

def box21110_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram58_run0 0 0 0 7 (179484298944246) false).map Grid.toRows)
def box21110_14_gram58_left : Option (Grid 12) := box21110_14_gram58_leftRows.map Grid.ofRows
theorem box21110_14_gram58_left_eq : splitChild? row21110Orientation.signs box21110_14_gram58_run0 0 0 0 7 (179484298944246) false = box21110_14_gram58_left := by decide +kernel

def box21110_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram58_run0 0 0 0 7 (179484298944246) true).map Grid.toRows)
def box21110_14_gram58_right : Option (Grid 12) := box21110_14_gram58_rightRows.map Grid.ofRows
theorem box21110_14_gram58_right_eq : splitChild? row21110Orientation.signs box21110_14_gram58_run0 0 0 0 7 (179484298944246) true = box21110_14_gram58_right := by decide +kernel

def box21110_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram58_right.bind (run row21110Orientation.signs 3 0x845365438532))).map Grid.toRows)
def box21110_14_gram70_run0 : Option (Grid 12) := box21110_14_gram70_run0Rows.map Grid.ofRows
theorem box21110_14_gram70_run0_eq : (box21110_14_gram58_right.bind (run row21110Orientation.signs 3 0x845365438532)) = box21110_14_gram70_run0 := by decide +kernel

theorem box21110_14_gram70_run : box21110_14_gram58_right.bind (run row21110Orientation.signs 3 0x845365438532) = box21110_14_gram70_run0 :=
  box21110_14_gram70_run0_eq

def box21110_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram70_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
def box21110_14_gram70_left : Option (Grid 12) := box21110_14_gram70_leftRows.map Grid.ofRows
theorem box21110_14_gram70_left_eq : splitChild? row21110Orientation.signs box21110_14_gram70_run0 0 0 1 2 (79948610035478) false = box21110_14_gram70_left := by decide +kernel

def box21110_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram70_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
def box21110_14_gram70_right : Option (Grid 12) := box21110_14_gram70_rightRows.map Grid.ofRows
theorem box21110_14_gram70_right_eq : splitChild? row21110Orientation.signs box21110_14_gram70_run0 0 0 1 2 (79948610035478) true = box21110_14_gram70_right := by decide +kernel

theorem box21110_14_gram81_run : box21110_14_gram55_right.bind (run row21110Orientation.signs 0 0x0) = box21110_14_gram55_right :=
  run_from_zero row21110Orientation.signs 0 box21110_14_gram55_right

def box21110_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram55_right 0 0 1 2 (72483387262767) false).map Grid.toRows)
def box21110_14_gram81_left : Option (Grid 12) := box21110_14_gram81_leftRows.map Grid.ofRows
theorem box21110_14_gram81_left_eq : splitChild? row21110Orientation.signs box21110_14_gram55_right 0 0 1 2 (72483387262767) false = box21110_14_gram81_left := by decide +kernel

def box21110_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram55_right 0 0 1 2 (72483387262767) true).map Grid.toRows)
def box21110_14_gram81_right : Option (Grid 12) := box21110_14_gram81_rightRows.map Grid.ofRows
theorem box21110_14_gram81_right_eq : splitChild? row21110Orientation.signs box21110_14_gram55_right 0 0 1 2 (72483387262767) true = box21110_14_gram81_right := by decide +kernel

def box21110_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram81_right.bind (run row21110Orientation.signs 4 0x5410852153215021))).map Grid.toRows)
def box21110_14_gram83_run0 : Option (Grid 12) := box21110_14_gram83_run0Rows.map Grid.ofRows
theorem box21110_14_gram83_run0_eq : (box21110_14_gram81_right.bind (run row21110Orientation.signs 4 0x5410852153215021)) = box21110_14_gram83_run0 := by decide +kernel

theorem box21110_14_gram83_run : box21110_14_gram81_right.bind (run row21110Orientation.signs 4 0x5410852153215021) = box21110_14_gram83_run0 :=
  box21110_14_gram83_run0_eq

def box21110_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram83_run0 0 0 0 7 (199381047476419) false).map Grid.toRows)
def box21110_14_gram83_left : Option (Grid 12) := box21110_14_gram83_leftRows.map Grid.ofRows
theorem box21110_14_gram83_left_eq : splitChild? row21110Orientation.signs box21110_14_gram83_run0 0 0 0 7 (199381047476419) false = box21110_14_gram83_left := by decide +kernel

def box21110_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram83_run0 0 0 0 7 (199381047476419) true).map Grid.toRows)
def box21110_14_gram83_right : Option (Grid 12) := box21110_14_gram83_rightRows.map Grid.ofRows
theorem box21110_14_gram83_right_eq : splitChild? row21110Orientation.signs box21110_14_gram83_run0 0 0 0 7 (199381047476419) true = box21110_14_gram83_right := by decide +kernel

def box21110_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram83_left.bind (run row21110Orientation.signs 3 0x845365436140))).map Grid.toRows)
def box21110_14_gram84_run0 : Option (Grid 12) := box21110_14_gram84_run0Rows.map Grid.ofRows
theorem box21110_14_gram84_run0_eq : (box21110_14_gram83_left.bind (run row21110Orientation.signs 3 0x845365436140)) = box21110_14_gram84_run0 := by decide +kernel

theorem box21110_14_gram84_run : box21110_14_gram83_left.bind (run row21110Orientation.signs 3 0x845365436140) = box21110_14_gram84_run0 :=
  box21110_14_gram84_run0_eq

def box21110_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram84_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
def box21110_14_gram84_left : Option (Grid 12) := box21110_14_gram84_leftRows.map Grid.ofRows
theorem box21110_14_gram84_left_eq : splitChild? row21110Orientation.signs box21110_14_gram84_run0 0 0 1 2 (79948610035478) false = box21110_14_gram84_left := by decide +kernel

def box21110_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram84_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
def box21110_14_gram84_right : Option (Grid 12) := box21110_14_gram84_rightRows.map Grid.ofRows
theorem box21110_14_gram84_right_eq : splitChild? row21110Orientation.signs box21110_14_gram84_run0 0 0 1 2 (79948610035478) true = box21110_14_gram84_right := by decide +kernel

def box21110_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram83_right.bind (run row21110Orientation.signs 2 0x84536543))).map Grid.toRows)
def box21110_14_gram97_run0 : Option (Grid 12) := box21110_14_gram97_run0Rows.map Grid.ofRows
theorem box21110_14_gram97_run0_eq : (box21110_14_gram83_right.bind (run row21110Orientation.signs 2 0x84536543)) = box21110_14_gram97_run0 := by decide +kernel

theorem box21110_14_gram97_run : box21110_14_gram83_right.bind (run row21110Orientation.signs 2 0x84536543) = box21110_14_gram97_run0 :=
  box21110_14_gram97_run0_eq

def box21110_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram97_run0 0 0 1 2 (79948610035478) false).map Grid.toRows)
def box21110_14_gram97_left : Option (Grid 12) := box21110_14_gram97_leftRows.map Grid.ofRows
theorem box21110_14_gram97_left_eq : splitChild? row21110Orientation.signs box21110_14_gram97_run0 0 0 1 2 (79948610035478) false = box21110_14_gram97_left := by decide +kernel

def box21110_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram97_run0 0 0 1 2 (79948610035478) true).map Grid.toRows)
def box21110_14_gram97_right : Option (Grid 12) := box21110_14_gram97_rightRows.map Grid.ofRows
theorem box21110_14_gram97_right_eq : splitChild? row21110Orientation.signs box21110_14_gram97_run0 0 0 1 2 (79948610035478) true = box21110_14_gram97_right := by decide +kernel

def box21110_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram54_right.bind (run row21110Orientation.signs 11 0x65402130541032108421502121304210321021303210))).map Grid.toRows)
def box21110_14_gram110_run0 : Option (Grid 12) := box21110_14_gram110_run0Rows.map Grid.ofRows
theorem box21110_14_gram110_run0_eq : (box21110_14_gram54_right.bind (run row21110Orientation.signs 11 0x65402130541032108421502121304210321021303210)) = box21110_14_gram110_run0 := by decide +kernel

theorem box21110_14_gram110_run : box21110_14_gram54_right.bind (run row21110Orientation.signs 11 0x65402130541032108421502121304210321021303210) = box21110_14_gram110_run0 :=
  box21110_14_gram110_run0_eq

def box21110_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram110_run0 0 0 0 7 (189432673210333) false).map Grid.toRows)
def box21110_14_gram110_left : Option (Grid 12) := box21110_14_gram110_leftRows.map Grid.ofRows
theorem box21110_14_gram110_left_eq : splitChild? row21110Orientation.signs box21110_14_gram110_run0 0 0 0 7 (189432673210333) false = box21110_14_gram110_left := by decide +kernel

def box21110_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram110_run0 0 0 0 7 (189432673210333) true).map Grid.toRows)
def box21110_14_gram110_right : Option (Grid 12) := box21110_14_gram110_rightRows.map Grid.ofRows
theorem box21110_14_gram110_right_eq : splitChild? row21110Orientation.signs box21110_14_gram110_run0 0 0 0 7 (189432673210333) true = box21110_14_gram110_right := by decide +kernel

theorem box21110_14_gram111_run : box21110_14_gram110_left.bind (run row21110Orientation.signs 0 0x0) = box21110_14_gram110_left :=
  run_from_zero row21110Orientation.signs 0 box21110_14_gram110_left

def box21110_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram110_left 0 0 1 2 (97394315971239) false).map Grid.toRows)
def box21110_14_gram111_left : Option (Grid 12) := box21110_14_gram111_leftRows.map Grid.ofRows
theorem box21110_14_gram111_left_eq : splitChild? row21110Orientation.signs box21110_14_gram110_left 0 0 1 2 (97394315971239) false = box21110_14_gram111_left := by decide +kernel

def box21110_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram110_left 0 0 1 2 (97394315971239) true).map Grid.toRows)
def box21110_14_gram111_right : Option (Grid 12) := box21110_14_gram111_rightRows.map Grid.ofRows
theorem box21110_14_gram111_right_eq : splitChild? row21110Orientation.signs box21110_14_gram110_left 0 0 1 2 (97394315971239) true = box21110_14_gram111_right := by decide +kernel

def box21110_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram111_left.bind (run row21110Orientation.signs 14 0x90419132927392536542604254314231732153215021712042103210))).map Grid.toRows)
def box21110_14_gram112_run0 : Option (Grid 12) := box21110_14_gram112_run0Rows.map Grid.ofRows
theorem box21110_14_gram112_run0_eq : (box21110_14_gram111_left.bind (run row21110Orientation.signs 14 0x90419132927392536542604254314231732153215021712042103210)) = box21110_14_gram112_run0 := by decide +kernel

theorem box21110_14_gram112_run : box21110_14_gram111_left.bind (run row21110Orientation.signs 14 0x90419132927392536542604254314231732153215021712042103210) = box21110_14_gram112_run0 :=
  box21110_14_gram112_run0_eq

def box21110_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram112_run0 0 0 0 7 (179484298944246) false).map Grid.toRows)
def box21110_14_gram112_left : Option (Grid 12) := box21110_14_gram112_leftRows.map Grid.ofRows
theorem box21110_14_gram112_left_eq : splitChild? row21110Orientation.signs box21110_14_gram112_run0 0 0 0 7 (179484298944246) false = box21110_14_gram112_left := by decide +kernel

def box21110_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram112_run0 0 0 0 7 (179484298944246) true).map Grid.toRows)
def box21110_14_gram112_right : Option (Grid 12) := box21110_14_gram112_rightRows.map Grid.ofRows
theorem box21110_14_gram112_right_eq : splitChild? row21110Orientation.signs box21110_14_gram112_run0 0 0 0 7 (179484298944246) true = box21110_14_gram112_right := by decide +kernel

def box21110_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram110_right.bind (run row21110Orientation.signs 1 0x7320))).map Grid.toRows)
def box21110_14_gram130_run0 : Option (Grid 12) := box21110_14_gram130_run0Rows.map Grid.ofRows
theorem box21110_14_gram130_run0_eq : (box21110_14_gram110_right.bind (run row21110Orientation.signs 1 0x7320)) = box21110_14_gram130_run0 := by decide +kernel

theorem box21110_14_gram130_run : box21110_14_gram110_right.bind (run row21110Orientation.signs 1 0x7320) = box21110_14_gram130_run0 :=
  box21110_14_gram130_run0_eq

def box21110_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram130_run0 0 0 1 2 (97394315971239) false).map Grid.toRows)
def box21110_14_gram130_left : Option (Grid 12) := box21110_14_gram130_leftRows.map Grid.ofRows
theorem box21110_14_gram130_left_eq : splitChild? row21110Orientation.signs box21110_14_gram130_run0 0 0 1 2 (97394315971239) false = box21110_14_gram130_left := by decide +kernel

def box21110_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram130_run0 0 0 1 2 (97394315971239) true).map Grid.toRows)
def box21110_14_gram130_right : Option (Grid 12) := box21110_14_gram130_rightRows.map Grid.ofRows
theorem box21110_14_gram130_right_eq : splitChild? row21110Orientation.signs box21110_14_gram130_run0 0 0 1 2 (97394315971239) true = box21110_14_gram130_right := by decide +kernel

def box21110_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_14_gram130_left.bind (run row21110Orientation.signs 2 0x50213210))).map Grid.toRows)
def box21110_14_gram131_run0 : Option (Grid 12) := box21110_14_gram131_run0Rows.map Grid.ofRows
theorem box21110_14_gram131_run0_eq : (box21110_14_gram130_left.bind (run row21110Orientation.signs 2 0x50213210)) = box21110_14_gram131_run0 := by decide +kernel

theorem box21110_14_gram131_run : box21110_14_gram130_left.bind (run row21110Orientation.signs 2 0x50213210) = box21110_14_gram131_run0 :=
  box21110_14_gram131_run0_eq

def box21110_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram131_run0 0 0 0 7 (199381047476419) false).map Grid.toRows)
def box21110_14_gram131_left : Option (Grid 12) := box21110_14_gram131_leftRows.map Grid.ofRows
theorem box21110_14_gram131_left_eq : splitChild? row21110Orientation.signs box21110_14_gram131_run0 0 0 0 7 (199381047476419) false = box21110_14_gram131_left := by decide +kernel

def box21110_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_14_gram131_run0 0 0 0 7 (199381047476419) true).map Grid.toRows)
def box21110_14_gram131_right : Option (Grid 12) := box21110_14_gram131_rightRows.map Grid.ofRows
theorem box21110_14_gram131_right_eq : splitChild? row21110Orientation.signs box21110_14_gram131_run0 0 0 0 7 (199381047476419) true = box21110_14_gram131_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
