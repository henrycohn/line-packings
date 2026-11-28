module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21110_13_start : Option (Grid 12) := box21110_13_startRows.map Grid.ofRows
theorem box21110_13_start_eq : (some (angleStart row21110Pattern row21110Cuts (208590549928640, 208959985835573))) = box21110_13_start := by decide +kernel

def box21110_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_start.bind (run row21110Orientation.signs 8 0x21539043853132602130542063103210))).map Grid.toRows)
def box21110_13_gram0_run0 : Option (Grid 12) := box21110_13_gram0_run0Rows.map Grid.ofRows
theorem box21110_13_gram0_run0_eq : (box21110_13_start.bind (run row21110Orientation.signs 8 0x21539043853132602130542063103210)) = box21110_13_gram0_run0 := by decide +kernel

theorem box21110_13_gram0_run : box21110_13_start.bind (run row21110Orientation.signs 8 0x21539043853132602130542063103210) = box21110_13_gram0_run0 :=
  box21110_13_gram0_run0_eq

def box21110_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram0_run0 0 0 0 7 (129371456385766) false).map Grid.toRows)
def box21110_13_gram0_left : Option (Grid 12) := box21110_13_gram0_leftRows.map Grid.ofRows
theorem box21110_13_gram0_left_eq : splitChild? row21110Orientation.signs box21110_13_gram0_run0 0 0 0 7 (129371456385766) false = box21110_13_gram0_left := by decide +kernel

def box21110_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram0_run0 0 0 0 7 (129371456385766) true).map Grid.toRows)
def box21110_13_gram0_right : Option (Grid 12) := box21110_13_gram0_rightRows.map Grid.ofRows
theorem box21110_13_gram0_right_eq : splitChild? row21110Orientation.signs box21110_13_gram0_run0 0 0 0 7 (129371456385766) true = box21110_13_gram0_right := by decide +kernel

def box21110_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram0_right.bind (run row21110Orientation.signs 2 0x21303210))).map Grid.toRows)
def box21110_13_gram4_run0 : Option (Grid 12) := box21110_13_gram4_run0Rows.map Grid.ofRows
theorem box21110_13_gram4_run0_eq : (box21110_13_gram0_right.bind (run row21110Orientation.signs 2 0x21303210)) = box21110_13_gram4_run0 := by decide +kernel

theorem box21110_13_gram4_run : box21110_13_gram0_right.bind (run row21110Orientation.signs 2 0x21303210) = box21110_13_gram4_run0 :=
  box21110_13_gram4_run0_eq

def box21110_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram4_run0 0 0 0 7 (169165721110669) false).map Grid.toRows)
def box21110_13_gram4_left : Option (Grid 12) := box21110_13_gram4_leftRows.map Grid.ofRows
theorem box21110_13_gram4_left_eq : splitChild? row21110Orientation.signs box21110_13_gram4_run0 0 0 0 7 (169165721110669) false = box21110_13_gram4_left := by decide +kernel

def box21110_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram4_run0 0 0 0 7 (169165721110669) true).map Grid.toRows)
def box21110_13_gram4_right : Option (Grid 12) := box21110_13_gram4_rightRows.map Grid.ofRows
theorem box21110_13_gram4_right_eq : splitChild? row21110Orientation.signs box21110_13_gram4_run0 0 0 0 7 (169165721110669) true = box21110_13_gram4_right := by decide +kernel

theorem box21110_13_gram5_run : box21110_13_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_13_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_13_gram4_left

def box21110_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram4_left 0 0 1 2 (86627610970558) false).map Grid.toRows)
def box21110_13_gram5_left : Option (Grid 12) := box21110_13_gram5_leftRows.map Grid.ofRows
theorem box21110_13_gram5_left_eq : splitChild? row21110Orientation.signs box21110_13_gram4_left 0 0 1 2 (86627610970558) false = box21110_13_gram5_left := by decide +kernel

def box21110_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram4_left 0 0 1 2 (86627610970558) true).map Grid.toRows)
def box21110_13_gram5_right : Option (Grid 12) := box21110_13_gram5_rightRows.map Grid.ofRows
theorem box21110_13_gram5_right_eq : splitChild? row21110Orientation.signs box21110_13_gram4_left 0 0 1 2 (86627610970558) true = box21110_13_gram5_right := by decide +kernel

def box21110_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram5_left.bind (run row21110Orientation.signs 3 0x541021535021))).map Grid.toRows)
def box21110_13_gram6_run0 : Option (Grid 12) := box21110_13_gram6_run0Rows.map Grid.ofRows
theorem box21110_13_gram6_run0_eq : (box21110_13_gram5_left.bind (run row21110Orientation.signs 3 0x541021535021)) = box21110_13_gram6_run0 := by decide +kernel

theorem box21110_13_gram6_run : box21110_13_gram5_left.bind (run row21110Orientation.signs 3 0x541021535021) = box21110_13_gram6_run0 :=
  box21110_13_gram6_run0_eq

def box21110_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram6_run0 0 0 0 7 (149268588748217) false).map Grid.toRows)
def box21110_13_gram6_left : Option (Grid 12) := box21110_13_gram6_leftRows.map Grid.ofRows
theorem box21110_13_gram6_left_eq : splitChild? row21110Orientation.signs box21110_13_gram6_run0 0 0 0 7 (149268588748217) false = box21110_13_gram6_left := by decide +kernel

def box21110_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram6_run0 0 0 0 7 (149268588748217) true).map Grid.toRows)
def box21110_13_gram6_right : Option (Grid 12) := box21110_13_gram6_rightRows.map Grid.ofRows
theorem box21110_13_gram6_right_eq : splitChild? row21110Orientation.signs box21110_13_gram6_run0 0 0 0 7 (149268588748217) true = box21110_13_gram6_right := by decide +kernel

theorem box21110_13_gram10_run : box21110_13_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_13_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_13_gram6_right

def box21110_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram6_right 0 0 1 2 (71632725077208) false).map Grid.toRows)
def box21110_13_gram10_left : Option (Grid 12) := box21110_13_gram10_leftRows.map Grid.ofRows
theorem box21110_13_gram10_left_eq : splitChild? row21110Orientation.signs box21110_13_gram6_right 0 0 1 2 (71632725077208) false = box21110_13_gram10_left := by decide +kernel

def box21110_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram6_right 0 0 1 2 (71632725077208) true).map Grid.toRows)
def box21110_13_gram10_right : Option (Grid 12) := box21110_13_gram10_rightRows.map Grid.ofRows
theorem box21110_13_gram10_right_eq : splitChild? row21110Orientation.signs box21110_13_gram6_right 0 0 1 2 (71632725077208) true = box21110_13_gram10_right := by decide +kernel

def box21110_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram10_right.bind (run row21110Orientation.signs 10 0xa0519041a1549132927392537321532171203210))).map Grid.toRows)
def box21110_13_gram12_run0 : Option (Grid 12) := box21110_13_gram12_run0Rows.map Grid.ofRows
theorem box21110_13_gram12_run0_eq : (box21110_13_gram10_right.bind (run row21110Orientation.signs 10 0xa0519041a1549132927392537321532171203210)) = box21110_13_gram12_run0 := by decide +kernel

theorem box21110_13_gram12_run : box21110_13_gram10_right.bind (run row21110Orientation.signs 10 0xa0519041a1549132927392537321532171203210) = box21110_13_gram12_run0 :=
  box21110_13_gram12_run0_eq

def box21110_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram12_run0 0 0 0 7 (159217154929443) false).map Grid.toRows)
def box21110_13_gram12_left : Option (Grid 12) := box21110_13_gram12_leftRows.map Grid.ofRows
theorem box21110_13_gram12_left_eq : splitChild? row21110Orientation.signs box21110_13_gram12_run0 0 0 0 7 (159217154929443) false = box21110_13_gram12_left := by decide +kernel

def box21110_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram12_run0 0 0 0 7 (159217154929443) true).map Grid.toRows)
def box21110_13_gram12_right : Option (Grid 12) := box21110_13_gram12_rightRows.map Grid.ofRows
theorem box21110_13_gram12_right_eq : splitChild? row21110Orientation.signs box21110_13_gram12_run0 0 0 0 7 (159217154929443) true = box21110_13_gram12_right := by decide +kernel

def box21110_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram12_left.bind (run row21110Orientation.signs 29 0x96409076964090769640907696409076964063409076605276216521964061409076654360527621652196406340614060526521654363406140))).map Grid.toRows)
def box21110_13_gram13_run0 : Option (Grid 12) := box21110_13_gram13_run0Rows.map Grid.ofRows
theorem box21110_13_gram13_run0_eq : (box21110_13_gram12_left.bind (run row21110Orientation.signs 29 0x96409076964090769640907696409076964063409076605276216521964061409076654360527621652196406340614060526521654363406140)) = box21110_13_gram13_run0 := by decide +kernel

theorem box21110_13_gram13_run : box21110_13_gram12_left.bind (run row21110Orientation.signs 29 0x96409076964090769640907696409076964063409076605276216521964061409076654360527621652196406340614060526521654363406140) = box21110_13_gram13_run0 :=
  box21110_13_gram13_run0_eq

def box21110_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram13_run0 0 0 1 2 (79130168023883) false).map Grid.toRows)
def box21110_13_gram13_left : Option (Grid 12) := box21110_13_gram13_leftRows.map Grid.ofRows
theorem box21110_13_gram13_left_eq : splitChild? row21110Orientation.signs box21110_13_gram13_run0 0 0 1 2 (79130168023883) false = box21110_13_gram13_left := by decide +kernel

def box21110_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram13_run0 0 0 1 2 (79130168023883) true).map Grid.toRows)
def box21110_13_gram13_right : Option (Grid 12) := box21110_13_gram13_rightRows.map Grid.ofRows
theorem box21110_13_gram13_right_eq : splitChild? row21110Orientation.signs box21110_13_gram13_run0 0 0 1 2 (79130168023883) true = box21110_13_gram13_right := by decide +kernel

def box21110_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram12_right.bind (run row21110Orientation.signs 32 0x90769640907696409076964090769640907660527621652196406340614090766543605263406543605276216521964063406140605265216543634061407120))).map Grid.toRows)
def box21110_13_gram22_run0 : Option (Grid 12) := box21110_13_gram22_run0Rows.map Grid.ofRows
theorem box21110_13_gram22_run0_eq : (box21110_13_gram12_right.bind (run row21110Orientation.signs 32 0x90769640907696409076964090769640907660527621652196406340614090766543605263406543605276216521964063406140605265216543634061407120)) = box21110_13_gram22_run0 := by decide +kernel

theorem box21110_13_gram22_run : box21110_13_gram12_right.bind (run row21110Orientation.signs 32 0x90769640907696409076964090769640907660527621652196406340614090766543605263406543605276216521964063406140605265216543634061407120) = box21110_13_gram22_run0 :=
  box21110_13_gram22_run0_eq

def box21110_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram22_run0 0 0 1 2 (79130168023883) false).map Grid.toRows)
def box21110_13_gram22_left : Option (Grid 12) := box21110_13_gram22_leftRows.map Grid.ofRows
theorem box21110_13_gram22_left_eq : splitChild? row21110Orientation.signs box21110_13_gram22_run0 0 0 1 2 (79130168023883) false = box21110_13_gram22_left := by decide +kernel

def box21110_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram22_run0 0 0 1 2 (79130168023883) true).map Grid.toRows)
def box21110_13_gram22_right : Option (Grid 12) := box21110_13_gram22_rightRows.map Grid.ofRows
theorem box21110_13_gram22_right_eq : splitChild? row21110Orientation.signs box21110_13_gram22_run0 0 0 1 2 (79130168023883) true = box21110_13_gram22_right := by decide +kernel

theorem box21110_13_gram42_run : box21110_13_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_13_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_13_gram4_right

def box21110_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram4_right 0 0 1 2 (86627610970558) false).map Grid.toRows)
def box21110_13_gram42_left : Option (Grid 12) := box21110_13_gram42_leftRows.map Grid.ofRows
theorem box21110_13_gram42_left_eq : splitChild? row21110Orientation.signs box21110_13_gram4_right 0 0 1 2 (86627610970558) false = box21110_13_gram42_left := by decide +kernel

def box21110_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram4_right 0 0 1 2 (86627610970558) true).map Grid.toRows)
def box21110_13_gram42_right : Option (Grid 12) := box21110_13_gram42_rightRows.map Grid.ofRows
theorem box21110_13_gram42_right_eq : splitChild? row21110Orientation.signs box21110_13_gram4_right 0 0 1 2 (86627610970558) true = box21110_13_gram42_right := by decide +kernel

def box21110_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram42_left.bind (run row21110Orientation.signs 1 0x2153))).map Grid.toRows)
def box21110_13_gram43_run0 : Option (Grid 12) := box21110_13_gram43_run0Rows.map Grid.ofRows
theorem box21110_13_gram43_run0_eq : (box21110_13_gram42_left.bind (run row21110Orientation.signs 1 0x2153)) = box21110_13_gram43_run0 := by decide +kernel

theorem box21110_13_gram43_run : box21110_13_gram42_left.bind (run row21110Orientation.signs 1 0x2153) = box21110_13_gram43_run0 :=
  box21110_13_gram43_run0_eq

def box21110_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram43_run0 0 0 0 7 (189062853473121) false).map Grid.toRows)
def box21110_13_gram43_left : Option (Grid 12) := box21110_13_gram43_leftRows.map Grid.ofRows
theorem box21110_13_gram43_left_eq : splitChild? row21110Orientation.signs box21110_13_gram43_run0 0 0 0 7 (189062853473121) false = box21110_13_gram43_left := by decide +kernel

def box21110_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram43_run0 0 0 0 7 (189062853473121) true).map Grid.toRows)
def box21110_13_gram43_right : Option (Grid 12) := box21110_13_gram43_rightRows.map Grid.ofRows
theorem box21110_13_gram43_right_eq : splitChild? row21110Orientation.signs box21110_13_gram43_run0 0 0 0 7 (189062853473121) true = box21110_13_gram43_right := by decide +kernel

theorem box21110_13_gram44_run : box21110_13_gram43_left.bind (run row21110Orientation.signs 0 0x0) = box21110_13_gram43_left :=
  run_from_zero row21110Orientation.signs 0 box21110_13_gram43_left

def box21110_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram43_left 0 0 1 2 (71632725077208) false).map Grid.toRows)
def box21110_13_gram44_left : Option (Grid 12) := box21110_13_gram44_leftRows.map Grid.ofRows
theorem box21110_13_gram44_left_eq : splitChild? row21110Orientation.signs box21110_13_gram43_left 0 0 1 2 (71632725077208) false = box21110_13_gram44_left := by decide +kernel

def box21110_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram43_left 0 0 1 2 (71632725077208) true).map Grid.toRows)
def box21110_13_gram44_right : Option (Grid 12) := box21110_13_gram44_rightRows.map Grid.ofRows
theorem box21110_13_gram44_right_eq : splitChild? row21110Orientation.signs box21110_13_gram43_left 0 0 1 2 (71632725077208) true = box21110_13_gram44_right := by decide +kernel

def box21110_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram44_right.bind (run row21110Orientation.signs 24 0x654360526521634061406543605263406543605265216340614060529054654396426340541092535321502142103210))).map Grid.toRows)
def box21110_13_gram46_run0 : Option (Grid 12) := box21110_13_gram46_run0Rows.map Grid.ofRows
theorem box21110_13_gram46_run0_eq : (box21110_13_gram44_right.bind (run row21110Orientation.signs 24 0x654360526521634061406543605263406543605265216340614060529054654396426340541092535321502142103210)) = box21110_13_gram46_run0 := by decide +kernel

theorem box21110_13_gram46_run : box21110_13_gram44_right.bind (run row21110Orientation.signs 24 0x654360526521634061406543605263406543605265216340614060529054654396426340541092535321502142103210) = box21110_13_gram46_run0 :=
  box21110_13_gram46_run0_eq

def box21110_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram46_run0 0 0 0 7 (179114287291895) false).map Grid.toRows)
def box21110_13_gram46_left : Option (Grid 12) := box21110_13_gram46_leftRows.map Grid.ofRows
theorem box21110_13_gram46_left_eq : splitChild? row21110Orientation.signs box21110_13_gram46_run0 0 0 0 7 (179114287291895) false = box21110_13_gram46_left := by decide +kernel

def box21110_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram46_run0 0 0 0 7 (179114287291895) true).map Grid.toRows)
def box21110_13_gram46_right : Option (Grid 12) := box21110_13_gram46_rightRows.map Grid.ofRows
theorem box21110_13_gram46_right_eq : splitChild? row21110Orientation.signs box21110_13_gram46_run0 0 0 0 7 (179114287291895) true = box21110_13_gram46_right := by decide +kernel

theorem box21110_13_gram69_run : box21110_13_gram43_right.bind (run row21110Orientation.signs 0 0x0) = box21110_13_gram43_right :=
  run_from_zero row21110Orientation.signs 0 box21110_13_gram43_right

def box21110_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram43_right 0 0 1 2 (71632725077208) false).map Grid.toRows)
def box21110_13_gram69_left : Option (Grid 12) := box21110_13_gram69_leftRows.map Grid.ofRows
theorem box21110_13_gram69_left_eq : splitChild? row21110Orientation.signs box21110_13_gram43_right 0 0 1 2 (71632725077208) false = box21110_13_gram69_left := by decide +kernel

def box21110_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram43_right 0 0 1 2 (71632725077208) true).map Grid.toRows)
def box21110_13_gram69_right : Option (Grid 12) := box21110_13_gram69_rightRows.map Grid.ofRows
theorem box21110_13_gram69_right_eq : splitChild? row21110Orientation.signs box21110_13_gram43_right 0 0 1 2 (71632725077208) true = box21110_13_gram69_right := by decide +kernel

def box21110_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram69_right.bind (run row21110Orientation.signs 4 0x5410532150213210))).map Grid.toRows)
def box21110_13_gram71_run0 : Option (Grid 12) := box21110_13_gram71_run0Rows.map Grid.ofRows
theorem box21110_13_gram71_run0_eq : (box21110_13_gram69_right.bind (run row21110Orientation.signs 4 0x5410532150213210)) = box21110_13_gram71_run0 := by decide +kernel

theorem box21110_13_gram71_run : box21110_13_gram69_right.bind (run row21110Orientation.signs 4 0x5410532150213210) = box21110_13_gram71_run0 :=
  box21110_13_gram71_run0_eq

def box21110_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram71_run0 0 0 0 7 (199011419654347) false).map Grid.toRows)
def box21110_13_gram71_left : Option (Grid 12) := box21110_13_gram71_leftRows.map Grid.ofRows
theorem box21110_13_gram71_left_eq : splitChild? row21110Orientation.signs box21110_13_gram71_run0 0 0 0 7 (199011419654347) false = box21110_13_gram71_left := by decide +kernel

def box21110_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram71_run0 0 0 0 7 (199011419654347) true).map Grid.toRows)
def box21110_13_gram71_right : Option (Grid 12) := box21110_13_gram71_rightRows.map Grid.ofRows
theorem box21110_13_gram71_right_eq : splitChild? row21110Orientation.signs box21110_13_gram71_run0 0 0 0 7 (199011419654347) true = box21110_13_gram71_right := by decide +kernel

def box21110_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram71_left.bind (run row21110Orientation.signs 3 0x845365438532))).map Grid.toRows)
def box21110_13_gram72_run0 : Option (Grid 12) := box21110_13_gram72_run0Rows.map Grid.ofRows
theorem box21110_13_gram72_run0_eq : (box21110_13_gram71_left.bind (run row21110Orientation.signs 3 0x845365438532)) = box21110_13_gram72_run0 := by decide +kernel

theorem box21110_13_gram72_run : box21110_13_gram71_left.bind (run row21110Orientation.signs 3 0x845365438532) = box21110_13_gram72_run0 :=
  box21110_13_gram72_run0_eq

def box21110_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram72_run0 0 0 1 2 (79130168023883) false).map Grid.toRows)
def box21110_13_gram72_left : Option (Grid 12) := box21110_13_gram72_leftRows.map Grid.ofRows
theorem box21110_13_gram72_left_eq : splitChild? row21110Orientation.signs box21110_13_gram72_run0 0 0 1 2 (79130168023883) false = box21110_13_gram72_left := by decide +kernel

def box21110_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram72_run0 0 0 1 2 (79130168023883) true).map Grid.toRows)
def box21110_13_gram72_right : Option (Grid 12) := box21110_13_gram72_rightRows.map Grid.ofRows
theorem box21110_13_gram72_right_eq : splitChild? row21110Orientation.signs box21110_13_gram72_run0 0 0 1 2 (79130168023883) true = box21110_13_gram72_right := by decide +kernel

def box21110_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram71_right.bind (run row21110Orientation.signs 16 0x8132827161406052813282718453654381328271634060528532654363407120))).map Grid.toRows)
def box21110_13_gram83_run0 : Option (Grid 12) := box21110_13_gram83_run0Rows.map Grid.ofRows
theorem box21110_13_gram83_run0_eq : (box21110_13_gram71_right.bind (run row21110Orientation.signs 16 0x8132827161406052813282718453654381328271634060528532654363407120)) = box21110_13_gram83_run0 := by decide +kernel

theorem box21110_13_gram83_run : box21110_13_gram71_right.bind (run row21110Orientation.signs 16 0x8132827161406052813282718453654381328271634060528532654363407120) = box21110_13_gram83_run0 :=
  box21110_13_gram83_run0_eq

def box21110_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram83_run0 0 0 1 2 (79130168023883) false).map Grid.toRows)
def box21110_13_gram83_left : Option (Grid 12) := box21110_13_gram83_leftRows.map Grid.ofRows
theorem box21110_13_gram83_left_eq : splitChild? row21110Orientation.signs box21110_13_gram83_run0 0 0 1 2 (79130168023883) false = box21110_13_gram83_left := by decide +kernel

def box21110_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram83_run0 0 0 1 2 (79130168023883) true).map Grid.toRows)
def box21110_13_gram83_right : Option (Grid 12) := box21110_13_gram83_rightRows.map Grid.ofRows
theorem box21110_13_gram83_right_eq : splitChild? row21110Orientation.signs box21110_13_gram83_run0 0 0 1 2 (79130168023883) true = box21110_13_gram83_right := by decide +kernel

def box21110_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_13_gram42_right.bind (run row21110Orientation.signs 4 0x8471213071203210))).map Grid.toRows)
def box21110_13_gram94_run0 : Option (Grid 12) := box21110_13_gram94_run0Rows.map Grid.ofRows
theorem box21110_13_gram94_run0_eq : (box21110_13_gram42_right.bind (run row21110Orientation.signs 4 0x8471213071203210)) = box21110_13_gram94_run0 := by decide +kernel

theorem box21110_13_gram94_run : box21110_13_gram42_right.bind (run row21110Orientation.signs 4 0x8471213071203210) = box21110_13_gram94_run0 :=
  box21110_13_gram94_run0_eq

def box21110_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram94_run0 0 0 0 7 (189062853473121) false).map Grid.toRows)
def box21110_13_gram94_left : Option (Grid 12) := box21110_13_gram94_leftRows.map Grid.ofRows
theorem box21110_13_gram94_left_eq : splitChild? row21110Orientation.signs box21110_13_gram94_run0 0 0 0 7 (189062853473121) false = box21110_13_gram94_left := by decide +kernel

def box21110_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram94_run0 0 0 0 7 (189062853473121) true).map Grid.toRows)
def box21110_13_gram94_right : Option (Grid 12) := box21110_13_gram94_rightRows.map Grid.ofRows
theorem box21110_13_gram94_right_eq : splitChild? row21110Orientation.signs box21110_13_gram94_run0 0 0 0 7 (189062853473121) true = box21110_13_gram94_right := by decide +kernel

theorem box21110_13_gram95_run : box21110_13_gram94_left.bind (run row21110Orientation.signs 0 0x0) = box21110_13_gram94_left :=
  run_from_zero row21110Orientation.signs 0 box21110_13_gram94_left

def box21110_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram94_left 0 0 1 2 (96637891140012) false).map Grid.toRows)
def box21110_13_gram95_left : Option (Grid 12) := box21110_13_gram95_leftRows.map Grid.ofRows
theorem box21110_13_gram95_left_eq : splitChild? row21110Orientation.signs box21110_13_gram94_left 0 0 1 2 (96637891140012) false = box21110_13_gram95_left := by decide +kernel

def box21110_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram94_left 0 0 1 2 (96637891140012) true).map Grid.toRows)
def box21110_13_gram95_right : Option (Grid 12) := box21110_13_gram95_rightRows.map Grid.ofRows
theorem box21110_13_gram95_right_eq : splitChild? row21110Orientation.signs box21110_13_gram94_left 0 0 1 2 (96637891140012) true = box21110_13_gram95_right := by decide +kernel

theorem box21110_13_gram106_run : box21110_13_gram94_right.bind (run row21110Orientation.signs 0 0x0) = box21110_13_gram94_right :=
  run_from_zero row21110Orientation.signs 0 box21110_13_gram94_right

def box21110_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram94_right 0 0 1 2 (96637891140012) false).map Grid.toRows)
def box21110_13_gram106_left : Option (Grid 12) := box21110_13_gram106_leftRows.map Grid.ofRows
theorem box21110_13_gram106_left_eq : splitChild? row21110Orientation.signs box21110_13_gram94_right 0 0 1 2 (96637891140012) false = box21110_13_gram106_left := by decide +kernel

def box21110_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_13_gram94_right 0 0 1 2 (96637891140012) true).map Grid.toRows)
def box21110_13_gram106_right : Option (Grid 12) := box21110_13_gram106_rightRows.map Grid.ofRows
theorem box21110_13_gram106_right_eq : splitChild? row21110Orientation.signs box21110_13_gram94_right 0 0 1 2 (96637891140012) true = box21110_13_gram106_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
