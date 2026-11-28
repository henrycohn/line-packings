module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27919_15_start : Option (Grid 12) := box27919_15_startRows.map Grid.ofRows
theorem box27919_15_start_eq : (some (angleStart row27919Pattern row27919Cuts (209329421742506, 209698857649439))) = box27919_15_start := by decide +kernel

def box27919_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_start.bind (run row27919Orientation.signs 6 0x321092b585b2b15282712150))).map Grid.toRows)
def box27919_15_gram0_run0 : Option (Grid 12) := box27919_15_gram0_run0Rows.map Grid.ofRows
theorem box27919_15_gram0_run0_eq : (box27919_15_start.bind (run row27919Orientation.signs 6 0x321092b585b2b15282712150)) = box27919_15_gram0_run0 := by decide +kernel

theorem box27919_15_gram0_run : box27919_15_start.bind (run row27919Orientation.signs 6 0x321092b585b2b15282712150) = box27919_15_gram0_run0 :=
  box27919_15_gram0_run0_eq

def box27919_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram0_run0 0 0 3 7 (117872381936662) false).map Grid.toRows)
def box27919_15_gram0_left : Option (Grid 12) := box27919_15_gram0_leftRows.map Grid.ofRows
theorem box27919_15_gram0_left_eq : splitChild? row27919Orientation.signs box27919_15_gram0_run0 0 0 3 7 (117872381936662) false = box27919_15_gram0_left := by decide +kernel

def box27919_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram0_run0 0 0 3 7 (117872381936662) true).map Grid.toRows)
def box27919_15_gram0_right : Option (Grid 12) := box27919_15_gram0_rightRows.map Grid.ofRows
theorem box27919_15_gram0_right_eq : splitChild? row27919Orientation.signs box27919_15_gram0_run0 0 0 3 7 (117872381936662) true = box27919_15_gram0_right := by decide +kernel

theorem box27919_15_gram1_run : box27919_15_gram0_left.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram0_left :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram0_left

def box27919_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram0_left 0 0 1 7 (-114391044435157) false).map Grid.toRows)
def box27919_15_gram1_left : Option (Grid 12) := box27919_15_gram1_leftRows.map Grid.ofRows
theorem box27919_15_gram1_left_eq : splitChild? row27919Orientation.signs box27919_15_gram0_left 0 0 1 7 (-114391044435157) false = box27919_15_gram1_left := by decide +kernel

def box27919_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram0_left 0 0 1 7 (-114391044435157) true).map Grid.toRows)
def box27919_15_gram1_right : Option (Grid 12) := box27919_15_gram1_rightRows.map Grid.ofRows
theorem box27919_15_gram1_right_eq : splitChild? row27919Orientation.signs box27919_15_gram0_left 0 0 1 7 (-114391044435157) true = box27919_15_gram1_right := by decide +kernel

theorem box27919_15_gram7_run : box27919_15_gram1_right.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram1_right :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram1_right

def box27919_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram1_right 0 0 3 7 (73874376945132) false).map Grid.toRows)
def box27919_15_gram7_left : Option (Grid 12) := box27919_15_gram7_leftRows.map Grid.ofRows
theorem box27919_15_gram7_left_eq : splitChild? row27919Orientation.signs box27919_15_gram1_right 0 0 3 7 (73874376945132) false = box27919_15_gram7_left := by decide +kernel

def box27919_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram1_right 0 0 3 7 (73874376945132) true).map Grid.toRows)
def box27919_15_gram7_right : Option (Grid 12) := box27919_15_gram7_rightRows.map Grid.ofRows
theorem box27919_15_gram7_right_eq : splitChild? row27919Orientation.signs box27919_15_gram1_right 0 0 3 7 (73874376945132) true = box27919_15_gram7_right := by decide +kernel

theorem box27919_15_gram8_run : box27919_15_gram7_left.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram7_left :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram7_left

def box27919_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram7_left 0 0 1 7 (-72133708194380) false).map Grid.toRows)
def box27919_15_gram8_left : Option (Grid 12) := box27919_15_gram8_leftRows.map Grid.ofRows
theorem box27919_15_gram8_left_eq : splitChild? row27919Orientation.signs box27919_15_gram7_left 0 0 1 7 (-72133708194380) false = box27919_15_gram8_left := by decide +kernel

def box27919_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram7_left 0 0 1 7 (-72133708194380) true).map Grid.toRows)
def box27919_15_gram8_right : Option (Grid 12) := box27919_15_gram8_rightRows.map Grid.ofRows
theorem box27919_15_gram8_right_eq : splitChild? row27919Orientation.signs box27919_15_gram7_left 0 0 1 7 (-72133708194380) true = box27919_15_gram8_right := by decide +kernel

theorem box27919_15_gram9_run : box27919_15_gram8_left.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram8_left :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram8_left

def box27919_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram8_left 0 0 3 7 (51875374449367) false).map Grid.toRows)
def box27919_15_gram9_left : Option (Grid 12) := box27919_15_gram9_leftRows.map Grid.ofRows
theorem box27919_15_gram9_left_eq : splitChild? row27919Orientation.signs box27919_15_gram8_left 0 0 3 7 (51875374449367) false = box27919_15_gram9_left := by decide +kernel

def box27919_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram8_left 0 0 3 7 (51875374449367) true).map Grid.toRows)
def box27919_15_gram9_right : Option (Grid 12) := box27919_15_gram9_rightRows.map Grid.ofRows
theorem box27919_15_gram9_right_eq : splitChild? row27919Orientation.signs box27919_15_gram8_left 0 0 3 7 (51875374449367) true = box27919_15_gram9_right := by decide +kernel

def box27919_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram9_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_15_gram10_run0 : Option (Grid 12) := box27919_15_gram10_run0Rows.map Grid.ofRows
theorem box27919_15_gram10_run0_eq : (box27919_15_gram9_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_15_gram10_run0 := by decide +kernel

theorem box27919_15_gram10_run : box27919_15_gram9_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_15_gram10_run0 :=
  box27919_15_gram10_run0_eq

def box27919_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram10_run0 0 0 1 7 (-93262376314769) false).map Grid.toRows)
def box27919_15_gram10_left : Option (Grid 12) := box27919_15_gram10_leftRows.map Grid.ofRows
theorem box27919_15_gram10_left_eq : splitChild? row27919Orientation.signs box27919_15_gram10_run0 0 0 1 7 (-93262376314769) false = box27919_15_gram10_left := by decide +kernel

def box27919_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram10_run0 0 0 1 7 (-93262376314769) true).map Grid.toRows)
def box27919_15_gram10_right : Option (Grid 12) := box27919_15_gram10_rightRows.map Grid.ofRows
theorem box27919_15_gram10_right_eq : splitChild? row27919Orientation.signs box27919_15_gram10_run0 0 0 1 7 (-93262376314769) true = box27919_15_gram10_right := by decide +kernel

def box27919_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram10_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
def box27919_15_gram26_run0 : Option (Grid 12) := box27919_15_gram26_run0Rows.map Grid.ofRows
theorem box27919_15_gram26_run0_eq : (box27919_15_gram10_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_15_gram26_run0 := by decide +kernel

theorem box27919_15_gram26_run : box27919_15_gram10_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_15_gram26_run0 :=
  box27919_15_gram26_run0_eq

def box27919_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram26_run0 0 0 3 7 (40875873201484) false).map Grid.toRows)
def box27919_15_gram26_left : Option (Grid 12) := box27919_15_gram26_leftRows.map Grid.ofRows
theorem box27919_15_gram26_left_eq : splitChild? row27919Orientation.signs box27919_15_gram26_run0 0 0 3 7 (40875873201484) false = box27919_15_gram26_left := by decide +kernel

def box27919_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram26_run0 0 0 3 7 (40875873201484) true).map Grid.toRows)
def box27919_15_gram26_right : Option (Grid 12) := box27919_15_gram26_rightRows.map Grid.ofRows
theorem box27919_15_gram26_right_eq : splitChild? row27919Orientation.signs box27919_15_gram26_run0 0 0 3 7 (40875873201484) true = box27919_15_gram26_right := by decide +kernel

def box27919_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram26_right.bind (run row27919Orientation.signs 4 0x85b2827332707031))).map Grid.toRows)
def box27919_15_gram36_run0 : Option (Grid 12) := box27919_15_gram36_run0Rows.map Grid.ofRows
theorem box27919_15_gram36_run0_eq : (box27919_15_gram26_right.bind (run row27919Orientation.signs 4 0x85b2827332707031)) = box27919_15_gram36_run0 := by decide +kernel

theorem box27919_15_gram36_run : box27919_15_gram26_right.bind (run row27919Orientation.signs 4 0x85b2827332707031) = box27919_15_gram36_run0 :=
  box27919_15_gram36_run0_eq

def box27919_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram36_run0 0 0 1 7 (-82698042254575) false).map Grid.toRows)
def box27919_15_gram36_left : Option (Grid 12) := box27919_15_gram36_leftRows.map Grid.ofRows
theorem box27919_15_gram36_left_eq : splitChild? row27919Orientation.signs box27919_15_gram36_run0 0 0 1 7 (-82698042254575) false = box27919_15_gram36_left := by decide +kernel

def box27919_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram36_run0 0 0 1 7 (-82698042254575) true).map Grid.toRows)
def box27919_15_gram36_right : Option (Grid 12) := box27919_15_gram36_rightRows.map Grid.ofRows
theorem box27919_15_gram36_right_eq : splitChild? row27919Orientation.signs box27919_15_gram36_run0 0 0 1 7 (-82698042254575) true = box27919_15_gram36_right := by decide +kernel

theorem box27919_15_gram51_run : box27919_15_gram9_right.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram9_right :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram9_right

def box27919_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram9_right 0 0 1 7 (-93262376314769) false).map Grid.toRows)
def box27919_15_gram51_left : Option (Grid 12) := box27919_15_gram51_leftRows.map Grid.ofRows
theorem box27919_15_gram51_left_eq : splitChild? row27919Orientation.signs box27919_15_gram9_right 0 0 1 7 (-93262376314769) false = box27919_15_gram51_left := by decide +kernel

def box27919_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram9_right 0 0 1 7 (-93262376314769) true).map Grid.toRows)
def box27919_15_gram51_right : Option (Grid 12) := box27919_15_gram51_rightRows.map Grid.ofRows
theorem box27919_15_gram51_right_eq : splitChild? row27919Orientation.signs box27919_15_gram9_right 0 0 1 7 (-93262376314769) true = box27919_15_gram51_right := by decide +kernel

def box27919_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram51_left.bind (run row27919Orientation.signs 9 0x435050212130b17585b2b781547182713271))).map Grid.toRows)
def box27919_15_gram52_run0 : Option (Grid 12) := box27919_15_gram52_run0Rows.map Grid.ofRows
theorem box27919_15_gram52_run0_eq : (box27919_15_gram51_left.bind (run row27919Orientation.signs 9 0x435050212130b17585b2b781547182713271)) = box27919_15_gram52_run0 := by decide +kernel

theorem box27919_15_gram52_run : box27919_15_gram51_left.bind (run row27919Orientation.signs 9 0x435050212130b17585b2b781547182713271) = box27919_15_gram52_run0 :=
  box27919_15_gram52_run0_eq

def box27919_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram52_run0 0 0 3 7 (62874875697249) false).map Grid.toRows)
def box27919_15_gram52_left : Option (Grid 12) := box27919_15_gram52_leftRows.map Grid.ofRows
theorem box27919_15_gram52_left_eq : splitChild? row27919Orientation.signs box27919_15_gram52_run0 0 0 3 7 (62874875697249) false = box27919_15_gram52_left := by decide +kernel

def box27919_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram52_run0 0 0 3 7 (62874875697249) true).map Grid.toRows)
def box27919_15_gram52_right : Option (Grid 12) := box27919_15_gram52_rightRows.map Grid.ofRows
theorem box27919_15_gram52_right_eq : splitChild? row27919Orientation.signs box27919_15_gram52_run0 0 0 3 7 (62874875697249) true = box27919_15_gram52_right := by decide +kernel

def box27919_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram52_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_15_gram53_run0 : Option (Grid 12) := box27919_15_gram53_run0Rows.map Grid.ofRows
theorem box27919_15_gram53_run0_eq : (box27919_15_gram52_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_15_gram53_run0 := by decide +kernel

theorem box27919_15_gram53_run : box27919_15_gram52_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_15_gram53_run0 :=
  box27919_15_gram53_run0_eq

def box27919_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram53_run0 0 0 1 7 (-103826710374963) false).map Grid.toRows)
def box27919_15_gram53_left : Option (Grid 12) := box27919_15_gram53_leftRows.map Grid.ofRows
theorem box27919_15_gram53_left_eq : splitChild? row27919Orientation.signs box27919_15_gram53_run0 0 0 1 7 (-103826710374963) false = box27919_15_gram53_left := by decide +kernel

def box27919_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram53_run0 0 0 1 7 (-103826710374963) true).map Grid.toRows)
def box27919_15_gram53_right : Option (Grid 12) := box27919_15_gram53_rightRows.map Grid.ofRows
theorem box27919_15_gram53_right_eq : splitChild? row27919Orientation.signs box27919_15_gram53_run0 0 0 1 7 (-103826710374963) true = box27919_15_gram53_right := by decide +kernel

def box27919_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram52_right.bind (run row27919Orientation.signs 9 0x321097839853213032108573534143713271))).map Grid.toRows)
def box27919_15_gram68_run0 : Option (Grid 12) := box27919_15_gram68_run0Rows.map Grid.ofRows
theorem box27919_15_gram68_run0_eq : (box27919_15_gram52_right.bind (run row27919Orientation.signs 9 0x321097839853213032108573534143713271)) = box27919_15_gram68_run0 := by decide +kernel

theorem box27919_15_gram68_run : box27919_15_gram52_right.bind (run row27919Orientation.signs 9 0x321097839853213032108573534143713271) = box27919_15_gram68_run0 :=
  box27919_15_gram68_run0_eq

def box27919_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram68_run0 0 0 1 7 (-103826710374963) false).map Grid.toRows)
def box27919_15_gram68_left : Option (Grid 12) := box27919_15_gram68_leftRows.map Grid.ofRows
theorem box27919_15_gram68_left_eq : splitChild? row27919Orientation.signs box27919_15_gram68_run0 0 0 1 7 (-103826710374963) false = box27919_15_gram68_left := by decide +kernel

def box27919_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram68_run0 0 0 1 7 (-103826710374963) true).map Grid.toRows)
def box27919_15_gram68_right : Option (Grid 12) := box27919_15_gram68_rightRows.map Grid.ofRows
theorem box27919_15_gram68_right_eq : splitChild? row27919Orientation.signs box27919_15_gram68_run0 0 0 1 7 (-103826710374963) true = box27919_15_gram68_right := by decide +kernel

def box27919_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram51_right.bind (run row27919Orientation.signs 3 0x437554715371))).map Grid.toRows)
def box27919_15_gram85_run0 : Option (Grid 12) := box27919_15_gram85_run0Rows.map Grid.ofRows
theorem box27919_15_gram85_run0_eq : (box27919_15_gram51_right.bind (run row27919Orientation.signs 3 0x437554715371)) = box27919_15_gram85_run0 := by decide +kernel

theorem box27919_15_gram85_run : box27919_15_gram51_right.bind (run row27919Orientation.signs 3 0x437554715371) = box27919_15_gram85_run0 :=
  box27919_15_gram85_run0_eq

def box27919_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram85_run0 0 0 3 7 (62874875697249) false).map Grid.toRows)
def box27919_15_gram85_left : Option (Grid 12) := box27919_15_gram85_leftRows.map Grid.ofRows
theorem box27919_15_gram85_left_eq : splitChild? row27919Orientation.signs box27919_15_gram85_run0 0 0 3 7 (62874875697249) false = box27919_15_gram85_left := by decide +kernel

def box27919_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram85_run0 0 0 3 7 (62874875697249) true).map Grid.toRows)
def box27919_15_gram85_right : Option (Grid 12) := box27919_15_gram85_rightRows.map Grid.ofRows
theorem box27919_15_gram85_right_eq : splitChild? row27919Orientation.signs box27919_15_gram85_run0 0 0 3 7 (62874875697249) true = box27919_15_gram85_right := by decide +kernel

def box27919_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram85_left.bind (run row27919Orientation.signs 3 0x854197838173))).map Grid.toRows)
def box27919_15_gram86_run0 : Option (Grid 12) := box27919_15_gram86_run0Rows.map Grid.ofRows
theorem box27919_15_gram86_run0_eq : (box27919_15_gram85_left.bind (run row27919Orientation.signs 3 0x854197838173)) = box27919_15_gram86_run0 := by decide +kernel

theorem box27919_15_gram86_run : box27919_15_gram85_left.bind (run row27919Orientation.signs 3 0x854197838173) = box27919_15_gram86_run0 :=
  box27919_15_gram86_run0_eq

def box27919_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram86_run0 0 0 1 7 (-82698042254575) false).map Grid.toRows)
def box27919_15_gram86_left : Option (Grid 12) := box27919_15_gram86_leftRows.map Grid.ofRows
theorem box27919_15_gram86_left_eq : splitChild? row27919Orientation.signs box27919_15_gram86_run0 0 0 1 7 (-82698042254575) false = box27919_15_gram86_left := by decide +kernel

def box27919_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram86_run0 0 0 1 7 (-82698042254575) true).map Grid.toRows)
def box27919_15_gram86_right : Option (Grid 12) := box27919_15_gram86_rightRows.map Grid.ofRows
theorem box27919_15_gram86_right_eq : splitChild? row27919Orientation.signs box27919_15_gram86_run0 0 0 1 7 (-82698042254575) true = box27919_15_gram86_right := by decide +kernel

def box27919_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram85_right.bind (run row27919Orientation.signs 6 0x917397839853854181739753))).map Grid.toRows)
def box27919_15_gram107_run0 : Option (Grid 12) := box27919_15_gram107_run0Rows.map Grid.ofRows
theorem box27919_15_gram107_run0_eq : (box27919_15_gram85_right.bind (run row27919Orientation.signs 6 0x917397839853854181739753)) = box27919_15_gram107_run0 := by decide +kernel

theorem box27919_15_gram107_run : box27919_15_gram85_right.bind (run row27919Orientation.signs 6 0x917397839853854181739753) = box27919_15_gram107_run0 :=
  box27919_15_gram107_run0_eq

def box27919_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram107_run0 0 0 1 7 (-82698042254575) false).map Grid.toRows)
def box27919_15_gram107_left : Option (Grid 12) := box27919_15_gram107_leftRows.map Grid.ofRows
theorem box27919_15_gram107_left_eq : splitChild? row27919Orientation.signs box27919_15_gram107_run0 0 0 1 7 (-82698042254575) false = box27919_15_gram107_left := by decide +kernel

def box27919_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram107_run0 0 0 1 7 (-82698042254575) true).map Grid.toRows)
def box27919_15_gram107_right : Option (Grid 12) := box27919_15_gram107_rightRows.map Grid.ofRows
theorem box27919_15_gram107_right_eq : splitChild? row27919Orientation.signs box27919_15_gram107_run0 0 0 1 7 (-82698042254575) true = box27919_15_gram107_right := by decide +kernel

theorem box27919_15_gram135_run : box27919_15_gram7_right.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram7_right :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram7_right

def box27919_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram7_right 0 0 1 7 (-72133708194380) false).map Grid.toRows)
def box27919_15_gram135_left : Option (Grid 12) := box27919_15_gram135_leftRows.map Grid.ofRows
theorem box27919_15_gram135_left_eq : splitChild? row27919Orientation.signs box27919_15_gram7_right 0 0 1 7 (-72133708194380) false = box27919_15_gram135_left := by decide +kernel

def box27919_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram7_right 0 0 1 7 (-72133708194380) true).map Grid.toRows)
def box27919_15_gram135_right : Option (Grid 12) := box27919_15_gram135_rightRows.map Grid.ofRows
theorem box27919_15_gram135_right_eq : splitChild? row27919Orientation.signs box27919_15_gram7_right 0 0 1 7 (-72133708194380) true = box27919_15_gram135_right := by decide +kernel

def box27919_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram135_left.bind (run row27919Orientation.signs 5 0x5021985385b282713271))).map Grid.toRows)
def box27919_15_gram136_run0 : Option (Grid 12) := box27919_15_gram136_run0Rows.map Grid.ofRows
theorem box27919_15_gram136_run0_eq : (box27919_15_gram135_left.bind (run row27919Orientation.signs 5 0x5021985385b282713271)) = box27919_15_gram136_run0 := by decide +kernel

theorem box27919_15_gram136_run : box27919_15_gram135_left.bind (run row27919Orientation.signs 5 0x5021985385b282713271) = box27919_15_gram136_run0 :=
  box27919_15_gram136_run0_eq

def box27919_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram136_run0 0 0 3 7 (95873379440897) false).map Grid.toRows)
def box27919_15_gram136_left : Option (Grid 12) := box27919_15_gram136_leftRows.map Grid.ofRows
theorem box27919_15_gram136_left_eq : splitChild? row27919Orientation.signs box27919_15_gram136_run0 0 0 3 7 (95873379440897) false = box27919_15_gram136_left := by decide +kernel

def box27919_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram136_run0 0 0 3 7 (95873379440897) true).map Grid.toRows)
def box27919_15_gram136_right : Option (Grid 12) := box27919_15_gram136_rightRows.map Grid.ofRows
theorem box27919_15_gram136_right_eq : splitChild? row27919Orientation.signs box27919_15_gram136_run0 0 0 3 7 (95873379440897) true = box27919_15_gram136_right := by decide +kernel

theorem box27919_15_gram137_run : box27919_15_gram136_left.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram136_left :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram136_left

def box27919_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram136_left 0 0 1 7 (-93262376314769) false).map Grid.toRows)
def box27919_15_gram137_left : Option (Grid 12) := box27919_15_gram137_leftRows.map Grid.ofRows
theorem box27919_15_gram137_left_eq : splitChild? row27919Orientation.signs box27919_15_gram136_left 0 0 1 7 (-93262376314769) false = box27919_15_gram137_left := by decide +kernel

def box27919_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram136_left 0 0 1 7 (-93262376314769) true).map Grid.toRows)
def box27919_15_gram137_right : Option (Grid 12) := box27919_15_gram137_rightRows.map Grid.ofRows
theorem box27919_15_gram137_right_eq : splitChild? row27919Orientation.signs box27919_15_gram136_left 0 0 1 7 (-93262376314769) true = box27919_15_gram137_right := by decide +kernel

theorem box27919_15_gram147_run : box27919_15_gram137_right.bind (run row27919Orientation.signs 0 0x0) = box27919_15_gram137_right :=
  run_from_zero row27919Orientation.signs 0 box27919_15_gram137_right

def box27919_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram137_right 0 0 3 7 (84873878193014) false).map Grid.toRows)
def box27919_15_gram147_left : Option (Grid 12) := box27919_15_gram147_leftRows.map Grid.ofRows
theorem box27919_15_gram147_left_eq : splitChild? row27919Orientation.signs box27919_15_gram137_right 0 0 3 7 (84873878193014) false = box27919_15_gram147_left := by decide +kernel

def box27919_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram137_right 0 0 3 7 (84873878193014) true).map Grid.toRows)
def box27919_15_gram147_right : Option (Grid 12) := box27919_15_gram147_rightRows.map Grid.ofRows
theorem box27919_15_gram147_right_eq : splitChild? row27919Orientation.signs box27919_15_gram137_right 0 0 3 7 (84873878193014) true = box27919_15_gram147_right := by decide +kernel

def box27919_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram147_left.bind (run row27919Orientation.signs 6 0x435098759783857397535371))).map Grid.toRows)
def box27919_15_gram148_run0 : Option (Grid 12) := box27919_15_gram148_run0Rows.map Grid.ofRows
theorem box27919_15_gram148_run0_eq : (box27919_15_gram147_left.bind (run row27919Orientation.signs 6 0x435098759783857397535371)) = box27919_15_gram148_run0 := by decide +kernel

theorem box27919_15_gram148_run : box27919_15_gram147_left.bind (run row27919Orientation.signs 6 0x435098759783857397535371) = box27919_15_gram148_run0 :=
  box27919_15_gram148_run0_eq

def box27919_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram148_run0 0 0 1 7 (-82698042254575) false).map Grid.toRows)
def box27919_15_gram148_left : Option (Grid 12) := box27919_15_gram148_leftRows.map Grid.ofRows
theorem box27919_15_gram148_left_eq : splitChild? row27919Orientation.signs box27919_15_gram148_run0 0 0 1 7 (-82698042254575) false = box27919_15_gram148_left := by decide +kernel

def box27919_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram148_run0 0 0 1 7 (-82698042254575) true).map Grid.toRows)
def box27919_15_gram148_right : Option (Grid 12) := box27919_15_gram148_rightRows.map Grid.ofRows
theorem box27919_15_gram148_right_eq : splitChild? row27919Orientation.signs box27919_15_gram148_run0 0 0 1 7 (-82698042254575) true = box27919_15_gram148_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
