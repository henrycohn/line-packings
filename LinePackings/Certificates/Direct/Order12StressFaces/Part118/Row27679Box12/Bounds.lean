module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27679_12_start : Option (Grid 12) := box27679_12_startRows.map Grid.ofRows
theorem box27679_12_start_eq : (some (angleStart row27679Pattern row27679Cuts (208221114021707, 208590549928640))) = box27679_12_start := by decide +kernel

def box27679_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_start.bind (run row27679Orientation.signs 11 0x32102130321021303210a8b4b1847563716376538531))).map Grid.toRows)
def box27679_12_gram0_run0 : Option (Grid 12) := box27679_12_gram0_run0Rows.map Grid.ofRows
theorem box27679_12_gram0_run0_eq : (box27679_12_start.bind (run row27679Orientation.signs 11 0x32102130321021303210a8b4b1847563716376538531)) = box27679_12_gram0_run0 := by decide +kernel

theorem box27679_12_gram0_run : box27679_12_start.bind (run row27679Orientation.signs 11 0x32102130321021303210a8b4b1847563716376538531) = box27679_12_gram0_run0 :=
  box27679_12_gram0_run0_eq

def box27679_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram0_run0 0 0 3 4 (126761267470040) false).map Grid.toRows)
def box27679_12_gram0_left : Option (Grid 12) := box27679_12_gram0_leftRows.map Grid.ofRows
theorem box27679_12_gram0_left_eq : splitChild? row27679Orientation.signs box27679_12_gram0_run0 0 0 3 4 (126761267470040) false = box27679_12_gram0_left := by decide +kernel

def box27679_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram0_run0 0 0 3 4 (126761267470040) true).map Grid.toRows)
def box27679_12_gram0_right : Option (Grid 12) := box27679_12_gram0_rightRows.map Grid.ofRows
theorem box27679_12_gram0_right_eq : splitChild? row27679Orientation.signs box27679_12_gram0_run0 0 0 3 4 (126761267470040) true = box27679_12_gram0_right := by decide +kernel

def box27679_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431))).map Grid.toRows)
def box27679_12_gram1_run0 : Option (Grid 12) := box27679_12_gram1_run0Rows.map Grid.ofRows
theorem box27679_12_gram1_run0_eq : (box27679_12_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431)) = box27679_12_gram1_run0 := by decide +kernel

theorem box27679_12_gram1_run : box27679_12_gram0_left.bind (run row27679Orientation.signs 4 0x4395549364315431) = box27679_12_gram1_run0 :=
  box27679_12_gram1_run0_eq

def box27679_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram1_run0 0 0 1 7 (-97601671091274) false).map Grid.toRows)
def box27679_12_gram1_left : Option (Grid 12) := box27679_12_gram1_leftRows.map Grid.ofRows
theorem box27679_12_gram1_left_eq : splitChild? row27679Orientation.signs box27679_12_gram1_run0 0 0 1 7 (-97601671091274) false = box27679_12_gram1_left := by decide +kernel

def box27679_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram1_run0 0 0 1 7 (-97601671091274) true).map Grid.toRows)
def box27679_12_gram1_right : Option (Grid 12) := box27679_12_gram1_rightRows.map Grid.ofRows
theorem box27679_12_gram1_right_eq : splitChild? row27679Orientation.signs box27679_12_gram1_run0 0 0 1 7 (-97601671091274) true = box27679_12_gram1_right := by decide +kernel

theorem box27679_12_gram15_run : box27679_12_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram1_right

def box27679_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram1_right 0 0 1 7 (-62094916287866) false).map Grid.toRows)
def box27679_12_gram15_left : Option (Grid 12) := box27679_12_gram15_leftRows.map Grid.ofRows
theorem box27679_12_gram15_left_eq : splitChild? row27679Orientation.signs box27679_12_gram1_right 0 0 1 7 (-62094916287866) false = box27679_12_gram15_left := by decide +kernel

def box27679_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram1_right 0 0 1 7 (-62094916287866) true).map Grid.toRows)
def box27679_12_gram15_right : Option (Grid 12) := box27679_12_gram15_rightRows.map Grid.ofRows
theorem box27679_12_gram15_right_eq : splitChild? row27679Orientation.signs box27679_12_gram1_right 0 0 1 7 (-62094916287866) true = box27679_12_gram15_right := by decide +kernel

def box27679_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_12_gram52_run0 : Option (Grid 12) := box27679_12_gram52_run0Rows.map Grid.ofRows
theorem box27679_12_gram52_run0_eq : (box27679_12_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_12_gram52_run0 := by decide +kernel

theorem box27679_12_gram52_run : box27679_12_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_12_gram52_run0 :=
  box27679_12_gram52_run0_eq

def box27679_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram52_run0 0 0 1 7 (-97601671091274) false).map Grid.toRows)
def box27679_12_gram52_left : Option (Grid 12) := box27679_12_gram52_leftRows.map Grid.ofRows
theorem box27679_12_gram52_left_eq : splitChild? row27679Orientation.signs box27679_12_gram52_run0 0 0 1 7 (-97601671091274) false = box27679_12_gram52_left := by decide +kernel

def box27679_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram52_run0 0 0 1 7 (-97601671091274) true).map Grid.toRows)
def box27679_12_gram52_right : Option (Grid 12) := box27679_12_gram52_rightRows.map Grid.ofRows
theorem box27679_12_gram52_right_eq : splitChild? row27679Orientation.signs box27679_12_gram52_run0 0 0 1 7 (-97601671091274) true = box27679_12_gram52_right := by decide +kernel

theorem box27679_12_gram53_run : box27679_12_gram52_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram52_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram52_left

def box27679_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram52_left 0 0 3 4 (165220792145467) false).map Grid.toRows)
def box27679_12_gram53_left : Option (Grid 12) := box27679_12_gram53_leftRows.map Grid.ofRows
theorem box27679_12_gram53_left_eq : splitChild? row27679Orientation.signs box27679_12_gram52_left 0 0 3 4 (165220792145467) false = box27679_12_gram53_left := by decide +kernel

def box27679_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram52_left 0 0 3 4 (165220792145467) true).map Grid.toRows)
def box27679_12_gram53_right : Option (Grid 12) := box27679_12_gram53_rightRows.map Grid.ofRows
theorem box27679_12_gram53_right_eq : splitChild? row27679Orientation.signs box27679_12_gram52_left 0 0 3 4 (165220792145467) true = box27679_12_gram53_right := by decide +kernel

def box27679_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram53_left.bind (run row27679Orientation.signs 4 0xb083914380434031))).map Grid.toRows)
def box27679_12_gram54_run0 : Option (Grid 12) := box27679_12_gram54_run0Rows.map Grid.ofRows
theorem box27679_12_gram54_run0_eq : (box27679_12_gram53_left.bind (run row27679Orientation.signs 4 0xb083914380434031)) = box27679_12_gram54_run0 := by decide +kernel

theorem box27679_12_gram54_run : box27679_12_gram53_left.bind (run row27679Orientation.signs 4 0xb083914380434031) = box27679_12_gram54_run0 :=
  box27679_12_gram54_run0_eq

def box27679_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram54_run0 0 0 1 7 (-133108425894682) false).map Grid.toRows)
def box27679_12_gram54_left : Option (Grid 12) := box27679_12_gram54_leftRows.map Grid.ofRows
theorem box27679_12_gram54_left_eq : splitChild? row27679Orientation.signs box27679_12_gram54_run0 0 0 1 7 (-133108425894682) false = box27679_12_gram54_left := by decide +kernel

def box27679_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram54_run0 0 0 1 7 (-133108425894682) true).map Grid.toRows)
def box27679_12_gram54_right : Option (Grid 12) := box27679_12_gram54_rightRows.map Grid.ofRows
theorem box27679_12_gram54_right_eq : splitChild? row27679Orientation.signs box27679_12_gram54_run0 0 0 1 7 (-133108425894682) true = box27679_12_gram54_right := by decide +kernel

theorem box27679_12_gram56_run : box27679_12_gram54_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram54_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram54_right

def box27679_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram54_right 0 0 3 4 (145991029807753) false).map Grid.toRows)
def box27679_12_gram56_left : Option (Grid 12) := box27679_12_gram56_leftRows.map Grid.ofRows
theorem box27679_12_gram56_left_eq : splitChild? row27679Orientation.signs box27679_12_gram54_right 0 0 3 4 (145991029807753) false = box27679_12_gram56_left := by decide +kernel

def box27679_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram54_right 0 0 3 4 (145991029807753) true).map Grid.toRows)
def box27679_12_gram56_right : Option (Grid 12) := box27679_12_gram56_rightRows.map Grid.ofRows
theorem box27679_12_gram56_right_eq : splitChild? row27679Orientation.signs box27679_12_gram54_right 0 0 3 4 (145991029807753) true = box27679_12_gram56_right := by decide +kernel

def box27679_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram56_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_12_gram76_run0 : Option (Grid 12) := box27679_12_gram76_run0Rows.map Grid.ofRows
theorem box27679_12_gram76_run0_eq : (box27679_12_gram56_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_12_gram76_run0 := by decide +kernel

theorem box27679_12_gram76_run : box27679_12_gram56_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_12_gram76_run0 :=
  box27679_12_gram76_run0_eq

def box27679_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram76_run0 0 0 1 7 (-115355048492978) false).map Grid.toRows)
def box27679_12_gram76_left : Option (Grid 12) := box27679_12_gram76_leftRows.map Grid.ofRows
theorem box27679_12_gram76_left_eq : splitChild? row27679Orientation.signs box27679_12_gram76_run0 0 0 1 7 (-115355048492978) false = box27679_12_gram76_left := by decide +kernel

def box27679_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram76_run0 0 0 1 7 (-115355048492978) true).map Grid.toRows)
def box27679_12_gram76_right : Option (Grid 12) := box27679_12_gram76_rightRows.map Grid.ofRows
theorem box27679_12_gram76_right_eq : splitChild? row27679Orientation.signs box27679_12_gram76_run0 0 0 1 7 (-115355048492978) true = box27679_12_gram76_right := by decide +kernel

theorem box27679_12_gram88_run : box27679_12_gram76_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram76_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram76_right

def box27679_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram76_right 0 0 3 4 (155605910976610) false).map Grid.toRows)
def box27679_12_gram88_left : Option (Grid 12) := box27679_12_gram88_leftRows.map Grid.ofRows
theorem box27679_12_gram88_left_eq : splitChild? row27679Orientation.signs box27679_12_gram76_right 0 0 3 4 (155605910976610) false = box27679_12_gram88_left := by decide +kernel

def box27679_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram76_right 0 0 3 4 (155605910976610) true).map Grid.toRows)
def box27679_12_gram88_right : Option (Grid 12) := box27679_12_gram88_rightRows.map Grid.ofRows
theorem box27679_12_gram88_right_eq : splitChild? row27679Orientation.signs box27679_12_gram76_right 0 0 3 4 (155605910976610) true = box27679_12_gram88_right := by decide +kernel

def box27679_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram88_left.bind (run row27679Orientation.signs 6 0xb490b084b083904380434031))).map Grid.toRows)
def box27679_12_gram89_run0 : Option (Grid 12) := box27679_12_gram89_run0Rows.map Grid.ofRows
theorem box27679_12_gram89_run0_eq : (box27679_12_gram88_left.bind (run row27679Orientation.signs 6 0xb490b084b083904380434031)) = box27679_12_gram89_run0 := by decide +kernel

theorem box27679_12_gram89_run : box27679_12_gram88_left.bind (run row27679Orientation.signs 6 0xb490b084b083904380434031) = box27679_12_gram89_run0 :=
  box27679_12_gram89_run0_eq

def box27679_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram89_run0 0 0 1 7 (-106478359792126) false).map Grid.toRows)
def box27679_12_gram89_left : Option (Grid 12) := box27679_12_gram89_leftRows.map Grid.ofRows
theorem box27679_12_gram89_left_eq : splitChild? row27679Orientation.signs box27679_12_gram89_run0 0 0 1 7 (-106478359792126) false = box27679_12_gram89_left := by decide +kernel

def box27679_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram89_run0 0 0 1 7 (-106478359792126) true).map Grid.toRows)
def box27679_12_gram89_right : Option (Grid 12) := box27679_12_gram89_rightRows.map Grid.ofRows
theorem box27679_12_gram89_right_eq : splitChild? row27679Orientation.signs box27679_12_gram89_run0 0 0 1 7 (-106478359792126) true = box27679_12_gram89_right := by decide +kernel

def box27679_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram88_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_12_gram104_run0 : Option (Grid 12) := box27679_12_gram104_run0Rows.map Grid.ofRows
theorem box27679_12_gram104_run0_eq : (box27679_12_gram88_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_12_gram104_run0 := by decide +kernel

theorem box27679_12_gram104_run : box27679_12_gram88_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_12_gram104_run0 :=
  box27679_12_gram104_run0_eq

def box27679_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram104_run0 0 0 1 7 (-106478359792126) false).map Grid.toRows)
def box27679_12_gram104_left : Option (Grid 12) := box27679_12_gram104_leftRows.map Grid.ofRows
theorem box27679_12_gram104_left_eq : splitChild? row27679Orientation.signs box27679_12_gram104_run0 0 0 1 7 (-106478359792126) false = box27679_12_gram104_left := by decide +kernel

def box27679_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram104_run0 0 0 1 7 (-106478359792126) true).map Grid.toRows)
def box27679_12_gram104_right : Option (Grid 12) := box27679_12_gram104_rightRows.map Grid.ofRows
theorem box27679_12_gram104_right_eq : splitChild? row27679Orientation.signs box27679_12_gram104_run0 0 0 1 7 (-106478359792126) true = box27679_12_gram104_right := by decide +kernel

theorem box27679_12_gram136_run : box27679_12_gram52_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram52_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram52_right

def box27679_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram52_right 0 0 3 4 (165220792145467) false).map Grid.toRows)
def box27679_12_gram136_left : Option (Grid 12) := box27679_12_gram136_leftRows.map Grid.ofRows
theorem box27679_12_gram136_left_eq : splitChild? row27679Orientation.signs box27679_12_gram52_right 0 0 3 4 (165220792145467) false = box27679_12_gram136_left := by decide +kernel

def box27679_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram52_right 0 0 3 4 (165220792145467) true).map Grid.toRows)
def box27679_12_gram136_right : Option (Grid 12) := box27679_12_gram136_rightRows.map Grid.ofRows
theorem box27679_12_gram136_right_eq : splitChild? row27679Orientation.signs box27679_12_gram52_right 0 0 3 4 (165220792145467) true = box27679_12_gram136_right := by decide +kernel

def box27679_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram136_left.bind (run row27679Orientation.signs 4 0xb193914091434031))).map Grid.toRows)
def box27679_12_gram137_run0 : Option (Grid 12) := box27679_12_gram137_run0Rows.map Grid.ofRows
theorem box27679_12_gram137_run0_eq : (box27679_12_gram136_left.bind (run row27679Orientation.signs 4 0xb193914091434031)) = box27679_12_gram137_run0 := by decide +kernel

theorem box27679_12_gram137_run : box27679_12_gram136_left.bind (run row27679Orientation.signs 4 0xb193914091434031) = box27679_12_gram137_run0 :=
  box27679_12_gram137_run0_eq

def box27679_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram137_run0 0 0 1 7 (-62094916287866) false).map Grid.toRows)
def box27679_12_gram137_left : Option (Grid 12) := box27679_12_gram137_leftRows.map Grid.ofRows
theorem box27679_12_gram137_left_eq : splitChild? row27679Orientation.signs box27679_12_gram137_run0 0 0 1 7 (-62094916287866) false = box27679_12_gram137_left := by decide +kernel

def box27679_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram137_run0 0 0 1 7 (-62094916287866) true).map Grid.toRows)
def box27679_12_gram137_right : Option (Grid 12) := box27679_12_gram137_rightRows.map Grid.ofRows
theorem box27679_12_gram137_right_eq : splitChild? row27679Orientation.signs box27679_12_gram137_run0 0 0 1 7 (-62094916287866) true = box27679_12_gram137_right := by decide +kernel

theorem box27679_12_gram138_run : box27679_12_gram137_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram137_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram137_left

def box27679_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram137_left 0 0 3 4 (145991029807753) false).map Grid.toRows)
def box27679_12_gram138_left : Option (Grid 12) := box27679_12_gram138_leftRows.map Grid.ofRows
theorem box27679_12_gram138_left_eq : splitChild? row27679Orientation.signs box27679_12_gram137_left 0 0 3 4 (145991029807753) false = box27679_12_gram138_left := by decide +kernel

def box27679_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram137_left 0 0 3 4 (145991029807753) true).map Grid.toRows)
def box27679_12_gram138_right : Option (Grid 12) := box27679_12_gram138_rightRows.map Grid.ofRows
theorem box27679_12_gram138_right_eq : splitChild? row27679Orientation.signs box27679_12_gram137_left 0 0 3 4 (145991029807753) true = box27679_12_gram138_right := by decide +kernel

def box27679_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram138_left.bind (run row27679Orientation.signs 3 0xb19391435431))).map Grid.toRows)
def box27679_12_gram139_run0 : Option (Grid 12) := box27679_12_gram139_run0Rows.map Grid.ofRows
theorem box27679_12_gram139_run0_eq : (box27679_12_gram138_left.bind (run row27679Orientation.signs 3 0xb19391435431)) = box27679_12_gram139_run0 := by decide +kernel

theorem box27679_12_gram139_run : box27679_12_gram138_left.bind (run row27679Orientation.signs 3 0xb19391435431) = box27679_12_gram139_run0 :=
  box27679_12_gram139_run0_eq

def box27679_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram139_run0 0 0 1 7 (-79848293689570) false).map Grid.toRows)
def box27679_12_gram139_left : Option (Grid 12) := box27679_12_gram139_leftRows.map Grid.ofRows
theorem box27679_12_gram139_left_eq : splitChild? row27679Orientation.signs box27679_12_gram139_run0 0 0 1 7 (-79848293689570) false = box27679_12_gram139_left := by decide +kernel

def box27679_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram139_run0 0 0 1 7 (-79848293689570) true).map Grid.toRows)
def box27679_12_gram139_right : Option (Grid 12) := box27679_12_gram139_rightRows.map Grid.ofRows
theorem box27679_12_gram139_right_eq : splitChild? row27679Orientation.signs box27679_12_gram139_run0 0 0 1 7 (-79848293689570) true = box27679_12_gram139_right := by decide +kernel

theorem box27679_12_gram140_run : box27679_12_gram139_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram139_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram139_left

def box27679_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram139_left 0 0 3 4 (136376148638896) false).map Grid.toRows)
def box27679_12_gram140_left : Option (Grid 12) := box27679_12_gram140_leftRows.map Grid.ofRows
theorem box27679_12_gram140_left_eq : splitChild? row27679Orientation.signs box27679_12_gram139_left 0 0 3 4 (136376148638896) false = box27679_12_gram140_left := by decide +kernel

def box27679_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram139_left 0 0 3 4 (136376148638896) true).map Grid.toRows)
def box27679_12_gram140_right : Option (Grid 12) := box27679_12_gram140_rightRows.map Grid.ofRows
theorem box27679_12_gram140_right_eq : splitChild? row27679Orientation.signs box27679_12_gram139_left 0 0 3 4 (136376148638896) true = box27679_12_gram140_right := by decide +kernel

def box27679_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram140_left.bind (run row27679Orientation.signs 8 0xa3879143904375417341643154314031))).map Grid.toRows)
def box27679_12_gram141_run0 : Option (Grid 12) := box27679_12_gram141_run0Rows.map Grid.ofRows
theorem box27679_12_gram141_run0_eq : (box27679_12_gram140_left.bind (run row27679Orientation.signs 8 0xa3879143904375417341643154314031)) = box27679_12_gram141_run0 := by decide +kernel

theorem box27679_12_gram141_run : box27679_12_gram140_left.bind (run row27679Orientation.signs 8 0xa3879143904375417341643154314031) = box27679_12_gram141_run0 :=
  box27679_12_gram141_run0_eq

def box27679_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram141_run0 0 0 1 7 (-88724982390422) false).map Grid.toRows)
def box27679_12_gram141_left : Option (Grid 12) := box27679_12_gram141_leftRows.map Grid.ofRows
theorem box27679_12_gram141_left_eq : splitChild? row27679Orientation.signs box27679_12_gram141_run0 0 0 1 7 (-88724982390422) false = box27679_12_gram141_left := by decide +kernel

def box27679_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram141_run0 0 0 1 7 (-88724982390422) true).map Grid.toRows)
def box27679_12_gram141_right : Option (Grid 12) := box27679_12_gram141_rightRows.map Grid.ofRows
theorem box27679_12_gram141_right_eq : splitChild? row27679Orientation.signs box27679_12_gram141_run0 0 0 1 7 (-88724982390422) true = box27679_12_gram141_right := by decide +kernel

def box27679_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram140_right.bind (run row27679Orientation.signs 3 0xb38491437341))).map Grid.toRows)
def box27679_12_gram150_run0 : Option (Grid 12) := box27679_12_gram150_run0Rows.map Grid.ofRows
theorem box27679_12_gram150_run0_eq : (box27679_12_gram140_right.bind (run row27679Orientation.signs 3 0xb38491437341)) = box27679_12_gram150_run0 := by decide +kernel

theorem box27679_12_gram150_run : box27679_12_gram140_right.bind (run row27679Orientation.signs 3 0xb38491437341) = box27679_12_gram150_run0 :=
  box27679_12_gram150_run0_eq

def box27679_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram150_run0 0 0 1 7 (-88724982390422) false).map Grid.toRows)
def box27679_12_gram150_left : Option (Grid 12) := box27679_12_gram150_leftRows.map Grid.ofRows
theorem box27679_12_gram150_left_eq : splitChild? row27679Orientation.signs box27679_12_gram150_run0 0 0 1 7 (-88724982390422) false = box27679_12_gram150_left := by decide +kernel

def box27679_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram150_run0 0 0 1 7 (-88724982390422) true).map Grid.toRows)
def box27679_12_gram150_right : Option (Grid 12) := box27679_12_gram150_rightRows.map Grid.ofRows
theorem box27679_12_gram150_right_eq : splitChild? row27679Orientation.signs box27679_12_gram150_run0 0 0 1 7 (-88724982390422) true = box27679_12_gram150_right := by decide +kernel

def box27679_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram150_right.bind (run row27679Orientation.signs 7 0xa89798718173b741974173417031))).map Grid.toRows)
def box27679_12_gram160_run0 : Option (Grid 12) := box27679_12_gram160_run0Rows.map Grid.ofRows
theorem box27679_12_gram160_run0_eq : (box27679_12_gram150_right.bind (run row27679Orientation.signs 7 0xa89798718173b741974173417031)) = box27679_12_gram160_run0 := by decide +kernel

theorem box27679_12_gram160_run : box27679_12_gram150_right.bind (run row27679Orientation.signs 7 0xa89798718173b741974173417031) = box27679_12_gram160_run0 :=
  box27679_12_gram160_run0_eq

def box27679_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram160_run0 0 0 3 4 (141183589223324) false).map Grid.toRows)
def box27679_12_gram160_left : Option (Grid 12) := box27679_12_gram160_leftRows.map Grid.ofRows
theorem box27679_12_gram160_left_eq : splitChild? row27679Orientation.signs box27679_12_gram160_run0 0 0 3 4 (141183589223324) false = box27679_12_gram160_left := by decide +kernel

def box27679_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram160_run0 0 0 3 4 (141183589223324) true).map Grid.toRows)
def box27679_12_gram160_right : Option (Grid 12) := box27679_12_gram160_rightRows.map Grid.ofRows
theorem box27679_12_gram160_right_eq : splitChild? row27679Orientation.signs box27679_12_gram160_run0 0 0 3 4 (141183589223324) true = box27679_12_gram160_right := by decide +kernel

def box27679_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram139_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741))).map Grid.toRows)
def box27679_12_gram169_run0 : Option (Grid 12) := box27679_12_gram169_run0Rows.map Grid.ofRows
theorem box27679_12_gram169_run0_eq : (box27679_12_gram139_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741)) = box27679_12_gram169_run0 := by decide +kernel

theorem box27679_12_gram169_run : box27679_12_gram139_right.bind (run row27679Orientation.signs 3 0xa8b7b781b741) = box27679_12_gram169_run0 :=
  box27679_12_gram169_run0_eq

def box27679_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram169_run0 0 0 3 4 (136376148638896) false).map Grid.toRows)
def box27679_12_gram169_left : Option (Grid 12) := box27679_12_gram169_leftRows.map Grid.ofRows
theorem box27679_12_gram169_left_eq : splitChild? row27679Orientation.signs box27679_12_gram169_run0 0 0 3 4 (136376148638896) false = box27679_12_gram169_left := by decide +kernel

def box27679_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram169_run0 0 0 3 4 (136376148638896) true).map Grid.toRows)
def box27679_12_gram169_right : Option (Grid 12) := box27679_12_gram169_rightRows.map Grid.ofRows
theorem box27679_12_gram169_right_eq : splitChild? row27679Orientation.signs box27679_12_gram169_run0 0 0 3 4 (136376148638896) true = box27679_12_gram169_right := by decide +kernel

def box27679_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram169_left.bind (run row27679Orientation.signs 6 0xb19398439143904364314031))).map Grid.toRows)
def box27679_12_gram170_run0 : Option (Grid 12) := box27679_12_gram170_run0Rows.map Grid.ofRows
theorem box27679_12_gram170_run0_eq : (box27679_12_gram169_left.bind (run row27679Orientation.signs 6 0xb19398439143904364314031)) = box27679_12_gram170_run0 := by decide +kernel

theorem box27679_12_gram170_run : box27679_12_gram169_left.bind (run row27679Orientation.signs 6 0xb19398439143904364314031) = box27679_12_gram170_run0 :=
  box27679_12_gram170_run0_eq

def box27679_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram170_run0 0 0 1 7 (-70971604988718) false).map Grid.toRows)
def box27679_12_gram170_left : Option (Grid 12) := box27679_12_gram170_leftRows.map Grid.ofRows
theorem box27679_12_gram170_left_eq : splitChild? row27679Orientation.signs box27679_12_gram170_run0 0 0 1 7 (-70971604988718) false = box27679_12_gram170_left := by decide +kernel

def box27679_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram170_run0 0 0 1 7 (-70971604988718) true).map Grid.toRows)
def box27679_12_gram170_right : Option (Grid 12) := box27679_12_gram170_rightRows.map Grid.ofRows
theorem box27679_12_gram170_right_eq : splitChild? row27679Orientation.signs box27679_12_gram170_run0 0 0 1 7 (-70971604988718) true = box27679_12_gram170_right := by decide +kernel

def box27679_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram169_right.bind (run row27679Orientation.signs 4 0xb193914380437341))).map Grid.toRows)
def box27679_12_gram181_run0 : Option (Grid 12) := box27679_12_gram181_run0Rows.map Grid.ofRows
theorem box27679_12_gram181_run0_eq : (box27679_12_gram169_right.bind (run row27679Orientation.signs 4 0xb193914380437341)) = box27679_12_gram181_run0 := by decide +kernel

theorem box27679_12_gram181_run : box27679_12_gram169_right.bind (run row27679Orientation.signs 4 0xb193914380437341) = box27679_12_gram181_run0 :=
  box27679_12_gram181_run0_eq

def box27679_12_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram181_run0 0 0 1 7 (-70971604988718) false).map Grid.toRows)
def box27679_12_gram181_left : Option (Grid 12) := box27679_12_gram181_leftRows.map Grid.ofRows
theorem box27679_12_gram181_left_eq : splitChild? row27679Orientation.signs box27679_12_gram181_run0 0 0 1 7 (-70971604988718) false = box27679_12_gram181_left := by decide +kernel

def box27679_12_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram181_run0 0 0 1 7 (-70971604988718) true).map Grid.toRows)
def box27679_12_gram181_right : Option (Grid 12) := box27679_12_gram181_rightRows.map Grid.ofRows
theorem box27679_12_gram181_right_eq : splitChild? row27679Orientation.signs box27679_12_gram181_run0 0 0 1 7 (-70971604988718) true = box27679_12_gram181_right := by decide +kernel

def box27679_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram181_left.bind (run row27679Orientation.signs 2 0x97417031))).map Grid.toRows)
def box27679_12_gram182_run0 : Option (Grid 12) := box27679_12_gram182_run0Rows.map Grid.ofRows
theorem box27679_12_gram182_run0_eq : (box27679_12_gram181_left.bind (run row27679Orientation.signs 2 0x97417031)) = box27679_12_gram182_run0 := by decide +kernel

theorem box27679_12_gram182_run : box27679_12_gram181_left.bind (run row27679Orientation.signs 2 0x97417031) = box27679_12_gram182_run0 :=
  box27679_12_gram182_run0_eq

def box27679_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram182_run0 0 0 3 4 (141183589223324) false).map Grid.toRows)
def box27679_12_gram182_left : Option (Grid 12) := box27679_12_gram182_leftRows.map Grid.ofRows
theorem box27679_12_gram182_left_eq : splitChild? row27679Orientation.signs box27679_12_gram182_run0 0 0 3 4 (141183589223324) false = box27679_12_gram182_left := by decide +kernel

def box27679_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram182_run0 0 0 3 4 (141183589223324) true).map Grid.toRows)
def box27679_12_gram182_right : Option (Grid 12) := box27679_12_gram182_rightRows.map Grid.ofRows
theorem box27679_12_gram182_right_eq : splitChild? row27679Orientation.signs box27679_12_gram182_run0 0 0 3 4 (141183589223324) true = box27679_12_gram182_right := by decide +kernel

def box27679_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram138_right.bind (run row27679Orientation.signs 3 0xb384b1939143))).map Grid.toRows)
def box27679_12_gram198_run0 : Option (Grid 12) := box27679_12_gram198_run0Rows.map Grid.ofRows
theorem box27679_12_gram198_run0_eq : (box27679_12_gram138_right.bind (run row27679Orientation.signs 3 0xb384b1939143)) = box27679_12_gram198_run0 := by decide +kernel

theorem box27679_12_gram198_run : box27679_12_gram138_right.bind (run row27679Orientation.signs 3 0xb384b1939143) = box27679_12_gram198_run0 :=
  box27679_12_gram198_run0_eq

def box27679_12_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram198_run0 0 0 1 7 (-79848293689570) false).map Grid.toRows)
def box27679_12_gram198_left : Option (Grid 12) := box27679_12_gram198_leftRows.map Grid.ofRows
theorem box27679_12_gram198_left_eq : splitChild? row27679Orientation.signs box27679_12_gram198_run0 0 0 1 7 (-79848293689570) false = box27679_12_gram198_left := by decide +kernel

def box27679_12_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram198_run0 0 0 1 7 (-79848293689570) true).map Grid.toRows)
def box27679_12_gram198_right : Option (Grid 12) := box27679_12_gram198_rightRows.map Grid.ofRows
theorem box27679_12_gram198_right_eq : splitChild? row27679Orientation.signs box27679_12_gram198_run0 0 0 1 7 (-79848293689570) true = box27679_12_gram198_right := by decide +kernel

theorem box27679_12_gram199_run : box27679_12_gram198_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram198_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram198_left

def box27679_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram198_left 0 0 3 4 (155605910976610) false).map Grid.toRows)
def box27679_12_gram199_left : Option (Grid 12) := box27679_12_gram199_leftRows.map Grid.ofRows
theorem box27679_12_gram199_left_eq : splitChild? row27679Orientation.signs box27679_12_gram198_left 0 0 3 4 (155605910976610) false = box27679_12_gram199_left := by decide +kernel

def box27679_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram198_left 0 0 3 4 (155605910976610) true).map Grid.toRows)
def box27679_12_gram199_right : Option (Grid 12) := box27679_12_gram199_rightRows.map Grid.ofRows
theorem box27679_12_gram199_right_eq : splitChild? row27679Orientation.signs box27679_12_gram198_left 0 0 3 4 (155605910976610) true = box27679_12_gram199_right := by decide +kernel

def box27679_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram199_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
def box27679_12_gram200_run0 : Option (Grid 12) := box27679_12_gram200_run0Rows.map Grid.ofRows
theorem box27679_12_gram200_run0_eq : (box27679_12_gram199_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_12_gram200_run0 := by decide +kernel

theorem box27679_12_gram200_run : box27679_12_gram199_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_12_gram200_run0 :=
  box27679_12_gram200_run0_eq

def box27679_12_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram200_run0 0 0 1 7 (-88724982390422) false).map Grid.toRows)
def box27679_12_gram200_left : Option (Grid 12) := box27679_12_gram200_leftRows.map Grid.ofRows
theorem box27679_12_gram200_left_eq : splitChild? row27679Orientation.signs box27679_12_gram200_run0 0 0 1 7 (-88724982390422) false = box27679_12_gram200_left := by decide +kernel

def box27679_12_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram200_run0 0 0 1 7 (-88724982390422) true).map Grid.toRows)
def box27679_12_gram200_right : Option (Grid 12) := box27679_12_gram200_rightRows.map Grid.ofRows
theorem box27679_12_gram200_right_eq : splitChild? row27679Orientation.signs box27679_12_gram200_run0 0 0 1 7 (-88724982390422) true = box27679_12_gram200_right := by decide +kernel

def box27679_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram199_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
def box27679_12_gram215_run0 : Option (Grid 12) := box27679_12_gram215_run0Rows.map Grid.ofRows
theorem box27679_12_gram215_run0_eq : (box27679_12_gram199_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_12_gram215_run0 := by decide +kernel

theorem box27679_12_gram215_run : box27679_12_gram199_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_12_gram215_run0 :=
  box27679_12_gram215_run0_eq

def box27679_12_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram215_run0 0 0 1 7 (-88724982390422) false).map Grid.toRows)
def box27679_12_gram215_left : Option (Grid 12) := box27679_12_gram215_leftRows.map Grid.ofRows
theorem box27679_12_gram215_left_eq : splitChild? row27679Orientation.signs box27679_12_gram215_run0 0 0 1 7 (-88724982390422) false = box27679_12_gram215_left := by decide +kernel

def box27679_12_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram215_run0 0 0 1 7 (-88724982390422) true).map Grid.toRows)
def box27679_12_gram215_right : Option (Grid 12) := box27679_12_gram215_rightRows.map Grid.ofRows
theorem box27679_12_gram215_right_eq : splitChild? row27679Orientation.signs box27679_12_gram215_run0 0 0 1 7 (-88724982390422) true = box27679_12_gram215_right := by decide +kernel

def box27679_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram137_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741))).map Grid.toRows)
def box27679_12_gram263_run0 : Option (Grid 12) := box27679_12_gram263_run0Rows.map Grid.ofRows
theorem box27679_12_gram263_run0_eq : (box27679_12_gram137_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741)) = box27679_12_gram263_run0 := by decide +kernel

theorem box27679_12_gram263_run : box27679_12_gram137_right.bind (run row27679Orientation.signs 4 0xa187a8b7b781b741) = box27679_12_gram263_run0 :=
  box27679_12_gram263_run0_eq

def box27679_12_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram263_run0 0 0 3 4 (145991029807753) false).map Grid.toRows)
def box27679_12_gram263_left : Option (Grid 12) := box27679_12_gram263_leftRows.map Grid.ofRows
theorem box27679_12_gram263_left_eq : splitChild? row27679Orientation.signs box27679_12_gram263_run0 0 0 3 4 (145991029807753) false = box27679_12_gram263_left := by decide +kernel

def box27679_12_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram263_run0 0 0 3 4 (145991029807753) true).map Grid.toRows)
def box27679_12_gram263_right : Option (Grid 12) := box27679_12_gram263_rightRows.map Grid.ofRows
theorem box27679_12_gram263_right_eq : splitChild? row27679Orientation.signs box27679_12_gram263_run0 0 0 3 4 (145991029807753) true = box27679_12_gram263_right := by decide +kernel

def box27679_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram263_left.bind (run row27679Orientation.signs 4 0x5493914390434031))).map Grid.toRows)
def box27679_12_gram264_run0 : Option (Grid 12) := box27679_12_gram264_run0Rows.map Grid.ofRows
theorem box27679_12_gram264_run0_eq : (box27679_12_gram263_left.bind (run row27679Orientation.signs 4 0x5493914390434031)) = box27679_12_gram264_run0 := by decide +kernel

theorem box27679_12_gram264_run : box27679_12_gram263_left.bind (run row27679Orientation.signs 4 0x5493914390434031) = box27679_12_gram264_run0 :=
  box27679_12_gram264_run0_eq

def box27679_12_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram264_run0 0 0 1 7 (-44341538886162) false).map Grid.toRows)
def box27679_12_gram264_left : Option (Grid 12) := box27679_12_gram264_leftRows.map Grid.ofRows
theorem box27679_12_gram264_left_eq : splitChild? row27679Orientation.signs box27679_12_gram264_run0 0 0 1 7 (-44341538886162) false = box27679_12_gram264_left := by decide +kernel

def box27679_12_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram264_run0 0 0 1 7 (-44341538886162) true).map Grid.toRows)
def box27679_12_gram264_right : Option (Grid 12) := box27679_12_gram264_rightRows.map Grid.ofRows
theorem box27679_12_gram264_right_eq : splitChild? row27679Orientation.signs box27679_12_gram264_run0 0 0 1 7 (-44341538886162) true = box27679_12_gram264_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
