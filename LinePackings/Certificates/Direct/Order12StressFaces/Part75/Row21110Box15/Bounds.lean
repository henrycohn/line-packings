module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21110_15_start : Option (Grid 12) := box21110_15_startRows.map Grid.ofRows
theorem box21110_15_start_eq : (some (angleStart row21110Pattern row21110Cuts (209329421742506, 209698857649439))) = box21110_15_start := by decide +kernel

def box21110_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_start.bind (run row21110Orientation.signs 4 0x9043853154206310))).map Grid.toRows)
def box21110_15_gram0_run0 : Option (Grid 12) := box21110_15_gram0_run0Rows.map Grid.ofRows
theorem box21110_15_gram0_run0_eq : (box21110_15_start.bind (run row21110Orientation.signs 4 0x9043853154206310)) = box21110_15_gram0_run0 := by decide +kernel

theorem box21110_15_gram0_run : box21110_15_start.bind (run row21110Orientation.signs 4 0x9043853154206310) = box21110_15_gram0_run0 :=
  box21110_15_gram0_run0_eq

def box21110_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram0_run0 0 0 0 7 (130107493800455) false).map Grid.toRows)
def box21110_15_gram0_left : Option (Grid 12) := box21110_15_gram0_leftRows.map Grid.ofRows
theorem box21110_15_gram0_left_eq : splitChild? row21110Orientation.signs box21110_15_gram0_run0 0 0 0 7 (130107493800455) false = box21110_15_gram0_left := by decide +kernel

def box21110_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram0_run0 0 0 0 7 (130107493800455) true).map Grid.toRows)
def box21110_15_gram0_right : Option (Grid 12) := box21110_15_gram0_rightRows.map Grid.ofRows
theorem box21110_15_gram0_right_eq : splitChild? row21110Orientation.signs box21110_15_gram0_run0 0 0 0 7 (130107493800455) true = box21110_15_gram0_right := by decide +kernel

def box21110_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram0_right.bind (run row21110Orientation.signs 7 0x2130321021533210215321303210))).map Grid.toRows)
def box21110_15_gram4_run0 : Option (Grid 12) := box21110_15_gram4_run0Rows.map Grid.ofRows
theorem box21110_15_gram4_run0_eq : (box21110_15_gram0_right.bind (run row21110Orientation.signs 7 0x2130321021533210215321303210)) = box21110_15_gram4_run0 := by decide +kernel

theorem box21110_15_gram4_run : box21110_15_gram0_right.bind (run row21110Orientation.signs 7 0x2130321021533210215321303210) = box21110_15_gram4_run0 :=
  box21110_15_gram4_run0_eq

def box21110_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram4_run0 0 0 0 7 (169903175724947) false).map Grid.toRows)
def box21110_15_gram4_left : Option (Grid 12) := box21110_15_gram4_leftRows.map Grid.ofRows
theorem box21110_15_gram4_left_eq : splitChild? row21110Orientation.signs box21110_15_gram4_run0 0 0 0 7 (169903175724947) false = box21110_15_gram4_left := by decide +kernel

def box21110_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram4_run0 0 0 0 7 (169903175724947) true).map Grid.toRows)
def box21110_15_gram4_right : Option (Grid 12) := box21110_15_gram4_rightRows.map Grid.ofRows
theorem box21110_15_gram4_right_eq : splitChild? row21110Orientation.signs box21110_15_gram4_run0 0 0 0 7 (169903175724947) true = box21110_15_gram4_right := by decide +kernel

theorem box21110_15_gram5_run : box21110_15_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram4_left

def box21110_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram4_left 0 0 1 2 (88202709898219) false).map Grid.toRows)
def box21110_15_gram5_left : Option (Grid 12) := box21110_15_gram5_leftRows.map Grid.ofRows
theorem box21110_15_gram5_left_eq : splitChild? row21110Orientation.signs box21110_15_gram4_left 0 0 1 2 (88202709898219) false = box21110_15_gram5_left := by decide +kernel

def box21110_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram4_left 0 0 1 2 (88202709898219) true).map Grid.toRows)
def box21110_15_gram5_right : Option (Grid 12) := box21110_15_gram5_rightRows.map Grid.ofRows
theorem box21110_15_gram5_right_eq : splitChild? row21110Orientation.signs box21110_15_gram4_left 0 0 1 2 (88202709898219) true = box21110_15_gram5_right := by decide +kernel

def box21110_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram5_left.bind (run row21110Orientation.signs 2 0x54105021))).map Grid.toRows)
def box21110_15_gram6_run0 : Option (Grid 12) := box21110_15_gram6_run0Rows.map Grid.ofRows
theorem box21110_15_gram6_run0_eq : (box21110_15_gram5_left.bind (run row21110Orientation.signs 2 0x54105021)) = box21110_15_gram6_run0 := by decide +kernel

theorem box21110_15_gram6_run : box21110_15_gram5_left.bind (run row21110Orientation.signs 2 0x54105021) = box21110_15_gram6_run0 :=
  box21110_15_gram6_run0_eq

def box21110_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram6_run0 0 0 0 7 (150005334762701) false).map Grid.toRows)
def box21110_15_gram6_left : Option (Grid 12) := box21110_15_gram6_leftRows.map Grid.ofRows
theorem box21110_15_gram6_left_eq : splitChild? row21110Orientation.signs box21110_15_gram6_run0 0 0 0 7 (150005334762701) false = box21110_15_gram6_left := by decide +kernel

def box21110_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram6_run0 0 0 0 7 (150005334762701) true).map Grid.toRows)
def box21110_15_gram6_right : Option (Grid 12) := box21110_15_gram6_rightRows.map Grid.ofRows
theorem box21110_15_gram6_right_eq : splitChild? row21110Orientation.signs box21110_15_gram6_run0 0 0 0 7 (150005334762701) true = box21110_15_gram6_right := by decide +kernel

theorem box21110_15_gram14_run : box21110_15_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram6_right

def box21110_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram6_right 0 0 1 2 (73336734555358) false).map Grid.toRows)
def box21110_15_gram14_left : Option (Grid 12) := box21110_15_gram14_leftRows.map Grid.ofRows
theorem box21110_15_gram14_left_eq : splitChild? row21110Orientation.signs box21110_15_gram6_right 0 0 1 2 (73336734555358) false = box21110_15_gram14_left := by decide +kernel

def box21110_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram6_right 0 0 1 2 (73336734555358) true).map Grid.toRows)
def box21110_15_gram14_right : Option (Grid 12) := box21110_15_gram14_rightRows.map Grid.ofRows
theorem box21110_15_gram14_right_eq : splitChild? row21110Orientation.signs box21110_15_gram6_right 0 0 1 2 (73336734555358) true = box21110_15_gram14_right := by decide +kernel

def box21110_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram14_right.bind (run row21110Orientation.signs 8 0x90419132927392537321532171203210))).map Grid.toRows)
def box21110_15_gram16_run0 : Option (Grid 12) := box21110_15_gram16_run0Rows.map Grid.ofRows
theorem box21110_15_gram16_run0_eq : (box21110_15_gram14_right.bind (run row21110Orientation.signs 8 0x90419132927392537321532171203210)) = box21110_15_gram16_run0 := by decide +kernel

theorem box21110_15_gram16_run : box21110_15_gram14_right.bind (run row21110Orientation.signs 8 0x90419132927392537321532171203210) = box21110_15_gram16_run0 :=
  box21110_15_gram16_run0_eq

def box21110_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram16_run0 0 0 0 7 (159954255243824) false).map Grid.toRows)
def box21110_15_gram16_left : Option (Grid 12) := box21110_15_gram16_leftRows.map Grid.ofRows
theorem box21110_15_gram16_left_eq : splitChild? row21110Orientation.signs box21110_15_gram16_run0 0 0 0 7 (159954255243824) false = box21110_15_gram16_left := by decide +kernel

def box21110_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram16_run0 0 0 0 7 (159954255243824) true).map Grid.toRows)
def box21110_15_gram16_right : Option (Grid 12) := box21110_15_gram16_rightRows.map Grid.ofRows
theorem box21110_15_gram16_right_eq : splitChild? row21110Orientation.signs box21110_15_gram16_run0 0 0 0 7 (159954255243824) true = box21110_15_gram16_right := by decide +kernel

theorem box21110_15_gram17_run : box21110_15_gram16_left.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram16_left :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram16_left

def box21110_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram16_left 0 0 1 2 (80769722226788) false).map Grid.toRows)
def box21110_15_gram17_left : Option (Grid 12) := box21110_15_gram17_leftRows.map Grid.ofRows
theorem box21110_15_gram17_left_eq : splitChild? row21110Orientation.signs box21110_15_gram16_left 0 0 1 2 (80769722226788) false = box21110_15_gram17_left := by decide +kernel

def box21110_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram16_left 0 0 1 2 (80769722226788) true).map Grid.toRows)
def box21110_15_gram17_right : Option (Grid 12) := box21110_15_gram17_rightRows.map Grid.ofRows
theorem box21110_15_gram17_right_eq : splitChild? row21110Orientation.signs box21110_15_gram16_left 0 0 1 2 (80769722226788) true = box21110_15_gram17_right := by decide +kernel

def box21110_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram17_left.bind (run row21110Orientation.signs 32 0x90769640a0546052a490907665437621964063406140907660527621a350964065436052a251a051634061405410a1549054957365436542a45154314231732153215021712042103210))).map Grid.toRows)
def box21110_15_gram18_run0 : Option (Grid 12) := box21110_15_gram18_run0Rows.map Grid.ofRows
theorem box21110_15_gram18_run0_eq : (box21110_15_gram17_left.bind (run row21110Orientation.signs 32 0x90769640a0546052a490907665437621964063406140907660527621a350964065436052a251a051634061405410a1549054957365436542a45154314231732153215021712042103210)) = box21110_15_gram18_run0 := by decide +kernel

def box21110_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram18_run0.bind (run row21110Orientation.signs 5 0x90769640a0546052a490))).map Grid.toRows)
def box21110_15_gram18_run32 : Option (Grid 12) := box21110_15_gram18_run32Rows.map Grid.ofRows
theorem box21110_15_gram18_run32_eq : (box21110_15_gram18_run0.bind (run row21110Orientation.signs 5 0x90769640a0546052a490)) = box21110_15_gram18_run32 := by decide +kernel

theorem box21110_15_gram18_run : box21110_15_gram17_left.bind (run row21110Orientation.signs 37 0x90769640a0546052a490907665437621964063406140907660527621a350964065436052a251a051634061405410a1549054957365436542a45154314231732153215021712042103210) = box21110_15_gram18_run32 :=
  run_from_eq row21110Orientation.signs 32 5 0x90769640a0546052a490907665437621964063406140907660527621a350964065436052a251a051634061405410a1549054957365436542a45154314231732153215021712042103210 box21110_15_gram18_run0_eq (box21110_15_gram18_run32_eq)

def box21110_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram18_run32 0 0 0 7 (154979795003262) false).map Grid.toRows)
def box21110_15_gram18_left : Option (Grid 12) := box21110_15_gram18_leftRows.map Grid.ofRows
theorem box21110_15_gram18_left_eq : splitChild? row21110Orientation.signs box21110_15_gram18_run32 0 0 0 7 (154979795003262) false = box21110_15_gram18_left := by decide +kernel

def box21110_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram18_run32 0 0 0 7 (154979795003262) true).map Grid.toRows)
def box21110_15_gram18_right : Option (Grid 12) := box21110_15_gram18_rightRows.map Grid.ofRows
theorem box21110_15_gram18_right_eq : splitChild? row21110Orientation.signs box21110_15_gram18_run32 0 0 0 7 (154979795003262) true = box21110_15_gram18_right := by decide +kernel

def box21110_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram18_right.bind (run row21110Orientation.signs 32 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184a254a154a0546052a690a490a64096409076a054845365437621a4909640634061409076a05460528532a49096409076a05465437621a4909640634061407120))).map Grid.toRows)
def box21110_15_gram24_run0 : Option (Grid 12) := box21110_15_gram24_run0Rows.map Grid.ofRows
theorem box21110_15_gram24_run0_eq : (box21110_15_gram18_right.bind (run row21110Orientation.signs 32 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184a254a154a0546052a690a490a64096409076a054845365437621a4909640634061409076a05460528532a49096409076a05465437621a4909640634061407120)) = box21110_15_gram24_run0 := by decide +kernel

def box21110_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram24_run0.bind (run row21110Orientation.signs 32 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184))).map Grid.toRows)
def box21110_15_gram24_run32 : Option (Grid 12) := box21110_15_gram24_run32Rows.map Grid.ofRows
theorem box21110_15_gram24_run32_eq : (box21110_15_gram24_run0.bind (run row21110Orientation.signs 32 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184)) = box21110_15_gram24_run32 := by decide +kernel

def box21110_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram24_run32.bind (run row21110Orientation.signs 32 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271))).map Grid.toRows)
def box21110_15_gram24_run64 : Option (Grid 12) := box21110_15_gram24_run64Rows.map Grid.ofRows
theorem box21110_15_gram24_run64_eq : (box21110_15_gram24_run32.bind (run row21110Orientation.signs 32 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271)) = box21110_15_gram24_run64 := by decide +kernel

def box21110_15_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram24_run64.bind (run row21110Orientation.signs 14 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154))).map Grid.toRows)
def box21110_15_gram24_run96 : Option (Grid 12) := box21110_15_gram24_run96Rows.map Grid.ofRows
theorem box21110_15_gram24_run96_eq : (box21110_15_gram24_run64.bind (run row21110Orientation.signs 14 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154)) = box21110_15_gram24_run96 := by decide +kernel

theorem box21110_15_gram24_run : box21110_15_gram18_right.bind (run row21110Orientation.signs 110 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184a254a154a0546052a690a490a64096409076a054845365437621a4909640634061409076a05460528532a49096409076a05465437621a4909640634061407120) = box21110_15_gram24_run96 :=
  run_from_eq row21110Orientation.signs 32 78 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184a254a154a0546052a690a490a64096409076a054845365437621a4909640634061409076a05460528532a49096409076a05465437621a4909640634061407120 box21110_15_gram24_run0_eq (run_from_eq row21110Orientation.signs 32 46 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271b2617621a490964061409076a254a154a054b1a2605281328271b261a4909640a1409076a254a154a0546543b1a27621a49096406340a1406140b2a69076b184 box21110_15_gram24_run32_eq (run_from_eq row21110Orientation.signs 32 14 0xb083b3a2b1a2b261a254a154b1a2b261a690a490a640a140a254a154a054b1a2b2618043b1a281328271b261a4909076b4a5a254a154a054b583b3a2b1a2853281328271b261a4909640a1409076a354a254a154a054b1a281328271 box21110_15_gram24_run64_eq (box21110_15_gram24_run96_eq)))

def box21110_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram24_run96 0 0 1 2 (77053228391073) false).map Grid.toRows)
def box21110_15_gram24_left : Option (Grid 12) := box21110_15_gram24_leftRows.map Grid.ofRows
theorem box21110_15_gram24_left_eq : splitChild? row21110Orientation.signs box21110_15_gram24_run96 0 0 1 2 (77053228391073) false = box21110_15_gram24_left := by decide +kernel

def box21110_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram24_run96 0 0 1 2 (77053228391073) true).map Grid.toRows)
def box21110_15_gram24_right : Option (Grid 12) := box21110_15_gram24_rightRows.map Grid.ofRows
theorem box21110_15_gram24_right_eq : splitChild? row21110Orientation.signs box21110_15_gram24_run96 0 0 1 2 (77053228391073) true = box21110_15_gram24_right := by decide +kernel

def box21110_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram17_right.bind (run row21110Orientation.signs 23 0x8540a394a4958453953285328271a2519540a1549273807381328271543182314231732153215021712042103210))).map Grid.toRows)
def box21110_15_gram33_run0 : Option (Grid 12) := box21110_15_gram33_run0Rows.map Grid.ofRows
theorem box21110_15_gram33_run0_eq : (box21110_15_gram17_right.bind (run row21110Orientation.signs 23 0x8540a394a4958453953285328271a2519540a1549273807381328271543182314231732153215021712042103210)) = box21110_15_gram33_run0 := by decide +kernel

theorem box21110_15_gram33_run : box21110_15_gram17_right.bind (run row21110Orientation.signs 23 0x8540a394a4958453953285328271a2519540a1549273807381328271543182314231732153215021712042103210) = box21110_15_gram33_run0 :=
  box21110_15_gram33_run0_eq

def box21110_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram33_run0 0 0 0 7 (154979795003262) false).map Grid.toRows)
def box21110_15_gram33_left : Option (Grid 12) := box21110_15_gram33_leftRows.map Grid.ofRows
theorem box21110_15_gram33_left_eq : splitChild? row21110Orientation.signs box21110_15_gram33_run0 0 0 0 7 (154979795003262) false = box21110_15_gram33_left := by decide +kernel

def box21110_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram33_run0 0 0 0 7 (154979795003262) true).map Grid.toRows)
def box21110_15_gram33_right : Option (Grid 12) := box21110_15_gram33_rightRows.map Grid.ofRows
theorem box21110_15_gram33_right_eq : splitChild? row21110Orientation.signs box21110_15_gram33_run0 0 0 0 7 (154979795003262) true = box21110_15_gram33_right := by decide +kernel

def box21110_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram16_right.bind (run row21110Orientation.signs 2 0x65436340))).map Grid.toRows)
def box21110_15_gram42_run0 : Option (Grid 12) := box21110_15_gram42_run0Rows.map Grid.ofRows
theorem box21110_15_gram42_run0_eq : (box21110_15_gram16_right.bind (run row21110Orientation.signs 2 0x65436340)) = box21110_15_gram42_run0 := by decide +kernel

theorem box21110_15_gram42_run : box21110_15_gram16_right.bind (run row21110Orientation.signs 2 0x65436340) = box21110_15_gram42_run0 :=
  box21110_15_gram42_run0_eq

def box21110_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram42_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
def box21110_15_gram42_left : Option (Grid 12) := box21110_15_gram42_leftRows.map Grid.ofRows
theorem box21110_15_gram42_left_eq : splitChild? row21110Orientation.signs box21110_15_gram42_run0 0 0 1 2 (80769722226788) false = box21110_15_gram42_left := by decide +kernel

def box21110_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram42_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
def box21110_15_gram42_right : Option (Grid 12) := box21110_15_gram42_rightRows.map Grid.ofRows
theorem box21110_15_gram42_right_eq : splitChild? row21110Orientation.signs box21110_15_gram42_run0 0 0 1 2 (80769722226788) true = box21110_15_gram42_right := by decide +kernel

def box21110_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram42_left.bind (run row21110Orientation.signs 17 0xa35065436052a251a05163405410a154654363526052654254315321502142103210))).map Grid.toRows)
def box21110_15_gram43_run0 : Option (Grid 12) := box21110_15_gram43_run0Rows.map Grid.ofRows
theorem box21110_15_gram43_run0_eq : (box21110_15_gram42_left.bind (run row21110Orientation.signs 17 0xa35065436052a251a05163405410a154654363526052654254315321502142103210)) = box21110_15_gram43_run0 := by decide +kernel

theorem box21110_15_gram43_run : box21110_15_gram42_left.bind (run row21110Orientation.signs 17 0xa35065436052a251a05163405410a154654363526052654254315321502142103210) = box21110_15_gram43_run0 :=
  box21110_15_gram43_run0_eq

def box21110_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram43_run0 0 0 0 7 (164928715484385) false).map Grid.toRows)
def box21110_15_gram43_left : Option (Grid 12) := box21110_15_gram43_leftRows.map Grid.ofRows
theorem box21110_15_gram43_left_eq : splitChild? row21110Orientation.signs box21110_15_gram43_run0 0 0 0 7 (164928715484385) false = box21110_15_gram43_left := by decide +kernel

def box21110_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram43_run0 0 0 0 7 (164928715484385) true).map Grid.toRows)
def box21110_15_gram43_right : Option (Grid 12) := box21110_15_gram43_rightRows.map Grid.ofRows
theorem box21110_15_gram43_right_eq : splitChild? row21110Orientation.signs box21110_15_gram43_run0 0 0 0 7 (164928715484385) true = box21110_15_gram43_right := by decide +kernel

def box21110_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram42_right.bind (run row21110Orientation.signs 29 0xa394a4909076762196406140907660529642a251a051762165216140a154a054927360526542a451543142317321532150219640712042103210))).map Grid.toRows)
def box21110_15_gram54_run0 : Option (Grid 12) := box21110_15_gram54_run0Rows.map Grid.ofRows
theorem box21110_15_gram54_run0_eq : (box21110_15_gram42_right.bind (run row21110Orientation.signs 29 0xa394a4909076762196406140907660529642a251a051762165216140a154a054927360526542a451543142317321532150219640712042103210)) = box21110_15_gram54_run0 := by decide +kernel

theorem box21110_15_gram54_run : box21110_15_gram42_right.bind (run row21110Orientation.signs 29 0xa394a4909076762196406140907660529642a251a051762165216140a154a054927360526542a451543142317321532150219640712042103210) = box21110_15_gram54_run0 :=
  box21110_15_gram54_run0_eq

def box21110_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram54_run0 0 0 0 7 (164928715484385) false).map Grid.toRows)
def box21110_15_gram54_left : Option (Grid 12) := box21110_15_gram54_leftRows.map Grid.ofRows
theorem box21110_15_gram54_left_eq : splitChild? row21110Orientation.signs box21110_15_gram54_run0 0 0 0 7 (164928715484385) false = box21110_15_gram54_left := by decide +kernel

def box21110_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram54_run0 0 0 0 7 (164928715484385) true).map Grid.toRows)
def box21110_15_gram54_right : Option (Grid 12) := box21110_15_gram54_rightRows.map Grid.ofRows
theorem box21110_15_gram54_right_eq : splitChild? row21110Orientation.signs box21110_15_gram54_run0 0 0 0 7 (164928715484385) true = box21110_15_gram54_right := by decide +kernel

def box21110_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram54_left.bind (run row21110Orientation.signs 30 0xa05481328271a49096409076a0546072813282717621a490964061409076a0546072813282717621a49096406140907696409076a054607276217120))).map Grid.toRows)
def box21110_15_gram55_run0 : Option (Grid 12) := box21110_15_gram55_run0Rows.map Grid.ofRows
theorem box21110_15_gram55_run0_eq : (box21110_15_gram54_left.bind (run row21110Orientation.signs 30 0xa05481328271a49096409076a0546072813282717621a490964061409076a0546072813282717621a49096406140907696409076a054607276217120)) = box21110_15_gram55_run0 := by decide +kernel

theorem box21110_15_gram55_run : box21110_15_gram54_left.bind (run row21110Orientation.signs 30 0xa05481328271a49096409076a0546072813282717621a490964061409076a0546072813282717621a49096406140907696409076a054607276217120) = box21110_15_gram55_run0 :=
  box21110_15_gram55_run0_eq

def box21110_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram55_run0 0 0 1 2 (84486216062503) false).map Grid.toRows)
def box21110_15_gram55_left : Option (Grid 12) := box21110_15_gram55_leftRows.map Grid.ofRows
theorem box21110_15_gram55_left_eq : splitChild? row21110Orientation.signs box21110_15_gram55_run0 0 0 1 2 (84486216062503) false = box21110_15_gram55_left := by decide +kernel

def box21110_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram55_run0 0 0 1 2 (84486216062503) true).map Grid.toRows)
def box21110_15_gram55_right : Option (Grid 12) := box21110_15_gram55_rightRows.map Grid.ofRows
theorem box21110_15_gram55_right_eq : splitChild? row21110Orientation.signs box21110_15_gram55_run0 0 0 1 2 (84486216062503) true = box21110_15_gram55_right := by decide +kernel

def box21110_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram5_right.bind (run row21110Orientation.signs 17 0x90418231213054104210321091327132927392537321502121307120321021303210))).map Grid.toRows)
def box21110_15_gram69_run0 : Option (Grid 12) := box21110_15_gram69_run0Rows.map Grid.ofRows
theorem box21110_15_gram69_run0_eq : (box21110_15_gram5_right.bind (run row21110Orientation.signs 17 0x90418231213054104210321091327132927392537321502121307120321021303210)) = box21110_15_gram69_run0 := by decide +kernel

theorem box21110_15_gram69_run : box21110_15_gram5_right.bind (run row21110Orientation.signs 17 0x90418231213054104210321091327132927392537321502121307120321021303210) = box21110_15_gram69_run0 :=
  box21110_15_gram69_run0_eq

def box21110_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram69_run0 0 0 0 7 (150005334762701) false).map Grid.toRows)
def box21110_15_gram69_left : Option (Grid 12) := box21110_15_gram69_leftRows.map Grid.ofRows
theorem box21110_15_gram69_left_eq : splitChild? row21110Orientation.signs box21110_15_gram69_run0 0 0 0 7 (150005334762701) false = box21110_15_gram69_left := by decide +kernel

def box21110_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram69_run0 0 0 0 7 (150005334762701) true).map Grid.toRows)
def box21110_15_gram69_right : Option (Grid 12) := box21110_15_gram69_rightRows.map Grid.ofRows
theorem box21110_15_gram69_right_eq : splitChild? row21110Orientation.signs box21110_15_gram69_run0 0 0 0 7 (150005334762701) true = box21110_15_gram69_right := by decide +kernel

def box21110_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram69_right.bind (run row21110Orientation.signs 4 0x6140607265407621))).map Grid.toRows)
def box21110_15_gram73_run0 : Option (Grid 12) := box21110_15_gram73_run0Rows.map Grid.ofRows
theorem box21110_15_gram73_run0_eq : (box21110_15_gram69_right.bind (run row21110Orientation.signs 4 0x6140607265407621)) = box21110_15_gram73_run0 := by decide +kernel

theorem box21110_15_gram73_run : box21110_15_gram69_right.bind (run row21110Orientation.signs 4 0x6140607265407621) = box21110_15_gram73_run0 :=
  box21110_15_gram73_run0_eq

def box21110_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram73_run0 0 0 1 2 (98152901343007) false).map Grid.toRows)
def box21110_15_gram73_left : Option (Grid 12) := box21110_15_gram73_leftRows.map Grid.ofRows
theorem box21110_15_gram73_left_eq : splitChild? row21110Orientation.signs box21110_15_gram73_run0 0 0 1 2 (98152901343007) false = box21110_15_gram73_left := by decide +kernel

def box21110_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram73_run0 0 0 1 2 (98152901343007) true).map Grid.toRows)
def box21110_15_gram73_right : Option (Grid 12) := box21110_15_gram73_rightRows.map Grid.ofRows
theorem box21110_15_gram73_right_eq : splitChild? row21110Orientation.signs box21110_15_gram73_run0 0 0 1 2 (98152901343007) true = box21110_15_gram73_right := by decide +kernel

def box21110_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram73_left.bind (run row21110Orientation.signs 18 0x904281328271845385328132827154108132827182314231732153215021712042103210))).map Grid.toRows)
def box21110_15_gram74_run0 : Option (Grid 12) := box21110_15_gram74_run0Rows.map Grid.ofRows
theorem box21110_15_gram74_run0_eq : (box21110_15_gram73_left.bind (run row21110Orientation.signs 18 0x904281328271845385328132827154108132827182314231732153215021712042103210)) = box21110_15_gram74_run0 := by decide +kernel

theorem box21110_15_gram74_run : box21110_15_gram73_left.bind (run row21110Orientation.signs 18 0x904281328271845385328132827154108132827182314231732153215021712042103210) = box21110_15_gram74_run0 :=
  box21110_15_gram74_run0_eq

def box21110_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram74_run0 0 0 0 7 (159954255243824) false).map Grid.toRows)
def box21110_15_gram74_left : Option (Grid 12) := box21110_15_gram74_leftRows.map Grid.ofRows
theorem box21110_15_gram74_left_eq : splitChild? row21110Orientation.signs box21110_15_gram74_run0 0 0 0 7 (159954255243824) false = box21110_15_gram74_left := by decide +kernel

def box21110_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram74_run0 0 0 0 7 (159954255243824) true).map Grid.toRows)
def box21110_15_gram74_right : Option (Grid 12) := box21110_15_gram74_rightRows.map Grid.ofRows
theorem box21110_15_gram74_right_eq : splitChild? row21110Orientation.signs box21110_15_gram74_run0 0 0 0 7 (159954255243824) true = box21110_15_gram74_right := by decide +kernel

theorem box21110_15_gram84_run : box21110_15_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram4_right

def box21110_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram4_right 0 0 1 2 (88202709898219) false).map Grid.toRows)
def box21110_15_gram84_left : Option (Grid 12) := box21110_15_gram84_leftRows.map Grid.ofRows
theorem box21110_15_gram84_left_eq : splitChild? row21110Orientation.signs box21110_15_gram4_right 0 0 1 2 (88202709898219) false = box21110_15_gram84_left := by decide +kernel

def box21110_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram4_right 0 0 1 2 (88202709898219) true).map Grid.toRows)
def box21110_15_gram84_right : Option (Grid 12) := box21110_15_gram84_rightRows.map Grid.ofRows
theorem box21110_15_gram84_right_eq : splitChild? row21110Orientation.signs box21110_15_gram4_right 0 0 1 2 (88202709898219) true = box21110_15_gram84_right := by decide +kernel

theorem box21110_15_gram85_run : box21110_15_gram84_left.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram84_left :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram84_left

def box21110_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram84_left 0 0 0 7 (189801016687193) false).map Grid.toRows)
def box21110_15_gram85_left : Option (Grid 12) := box21110_15_gram85_leftRows.map Grid.ofRows
theorem box21110_15_gram85_left_eq : splitChild? row21110Orientation.signs box21110_15_gram84_left 0 0 0 7 (189801016687193) false = box21110_15_gram85_left := by decide +kernel

def box21110_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram84_left 0 0 0 7 (189801016687193) true).map Grid.toRows)
def box21110_15_gram85_right : Option (Grid 12) := box21110_15_gram85_rightRows.map Grid.ofRows
theorem box21110_15_gram85_right_eq : splitChild? row21110Orientation.signs box21110_15_gram84_left 0 0 0 7 (189801016687193) true = box21110_15_gram85_right := by decide +kernel

theorem box21110_15_gram86_run : box21110_15_gram85_left.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram85_left :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram85_left

def box21110_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram85_left 0 0 1 2 (73336734555358) false).map Grid.toRows)
def box21110_15_gram86_left : Option (Grid 12) := box21110_15_gram86_leftRows.map Grid.ofRows
theorem box21110_15_gram86_left_eq : splitChild? row21110Orientation.signs box21110_15_gram85_left 0 0 1 2 (73336734555358) false = box21110_15_gram86_left := by decide +kernel

def box21110_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram85_left 0 0 1 2 (73336734555358) true).map Grid.toRows)
def box21110_15_gram86_right : Option (Grid 12) := box21110_15_gram86_rightRows.map Grid.ofRows
theorem box21110_15_gram86_right_eq : splitChild? row21110Orientation.signs box21110_15_gram85_left 0 0 1 2 (73336734555358) true = box21110_15_gram86_right := by decide +kernel

def box21110_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram86_right.bind (run row21110Orientation.signs 5 0x54108571532150217120))).map Grid.toRows)
def box21110_15_gram88_run0 : Option (Grid 12) := box21110_15_gram88_run0Rows.map Grid.ofRows
theorem box21110_15_gram88_run0_eq : (box21110_15_gram86_right.bind (run row21110Orientation.signs 5 0x54108571532150217120)) = box21110_15_gram88_run0 := by decide +kernel

theorem box21110_15_gram88_run : box21110_15_gram86_right.bind (run row21110Orientation.signs 5 0x54108571532150217120) = box21110_15_gram88_run0 :=
  box21110_15_gram88_run0_eq

def box21110_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram88_run0 0 0 0 7 (179852096206070) false).map Grid.toRows)
def box21110_15_gram88_left : Option (Grid 12) := box21110_15_gram88_leftRows.map Grid.ofRows
theorem box21110_15_gram88_left_eq : splitChild? row21110Orientation.signs box21110_15_gram88_run0 0 0 0 7 (179852096206070) false = box21110_15_gram88_left := by decide +kernel

def box21110_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram88_run0 0 0 0 7 (179852096206070) true).map Grid.toRows)
def box21110_15_gram88_right : Option (Grid 12) := box21110_15_gram88_rightRows.map Grid.ofRows
theorem box21110_15_gram88_right_eq : splitChild? row21110Orientation.signs box21110_15_gram88_run0 0 0 0 7 (179852096206070) true = box21110_15_gram88_right := by decide +kernel

def box21110_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram88_left.bind (run row21110Orientation.signs 2 0x65436340))).map Grid.toRows)
def box21110_15_gram89_run0 : Option (Grid 12) := box21110_15_gram89_run0Rows.map Grid.ofRows
theorem box21110_15_gram89_run0_eq : (box21110_15_gram88_left.bind (run row21110Orientation.signs 2 0x65436340)) = box21110_15_gram89_run0 := by decide +kernel

theorem box21110_15_gram89_run : box21110_15_gram88_left.bind (run row21110Orientation.signs 2 0x65436340) = box21110_15_gram89_run0 :=
  box21110_15_gram89_run0_eq

def box21110_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram89_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
def box21110_15_gram89_left : Option (Grid 12) := box21110_15_gram89_leftRows.map Grid.ofRows
theorem box21110_15_gram89_left_eq : splitChild? row21110Orientation.signs box21110_15_gram89_run0 0 0 1 2 (80769722226788) false = box21110_15_gram89_left := by decide +kernel

def box21110_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram89_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
def box21110_15_gram89_right : Option (Grid 12) := box21110_15_gram89_rightRows.map Grid.ofRows
theorem box21110_15_gram89_right_eq : splitChild? row21110Orientation.signs box21110_15_gram89_run0 0 0 1 2 (80769722226788) true = box21110_15_gram89_right := by decide +kernel

def box21110_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram88_right.bind (run row21110Orientation.signs 3 0x845365436340))).map Grid.toRows)
def box21110_15_gram104_run0 : Option (Grid 12) := box21110_15_gram104_run0Rows.map Grid.ofRows
theorem box21110_15_gram104_run0_eq : (box21110_15_gram88_right.bind (run row21110Orientation.signs 3 0x845365436340)) = box21110_15_gram104_run0 := by decide +kernel

theorem box21110_15_gram104_run : box21110_15_gram88_right.bind (run row21110Orientation.signs 3 0x845365436340) = box21110_15_gram104_run0 :=
  box21110_15_gram104_run0_eq

def box21110_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram104_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
def box21110_15_gram104_left : Option (Grid 12) := box21110_15_gram104_leftRows.map Grid.ofRows
theorem box21110_15_gram104_left_eq : splitChild? row21110Orientation.signs box21110_15_gram104_run0 0 0 1 2 (80769722226788) false = box21110_15_gram104_left := by decide +kernel

def box21110_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram104_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
def box21110_15_gram104_right : Option (Grid 12) := box21110_15_gram104_rightRows.map Grid.ofRows
theorem box21110_15_gram104_right_eq : splitChild? row21110Orientation.signs box21110_15_gram104_run0 0 0 1 2 (80769722226788) true = box21110_15_gram104_right := by decide +kernel

theorem box21110_15_gram119_run : box21110_15_gram85_right.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram85_right :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram85_right

def box21110_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram85_right 0 0 1 2 (73336734555358) false).map Grid.toRows)
def box21110_15_gram119_left : Option (Grid 12) := box21110_15_gram119_leftRows.map Grid.ofRows
theorem box21110_15_gram119_left_eq : splitChild? row21110Orientation.signs box21110_15_gram85_right 0 0 1 2 (73336734555358) false = box21110_15_gram119_left := by decide +kernel

def box21110_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram85_right 0 0 1 2 (73336734555358) true).map Grid.toRows)
def box21110_15_gram119_right : Option (Grid 12) := box21110_15_gram119_rightRows.map Grid.ofRows
theorem box21110_15_gram119_right_eq : splitChild? row21110Orientation.signs box21110_15_gram85_right 0 0 1 2 (73336734555358) true = box21110_15_gram119_right := by decide +kernel

def box21110_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram119_right.bind (run row21110Orientation.signs 4 0x5410852153215021))).map Grid.toRows)
def box21110_15_gram121_run0 : Option (Grid 12) := box21110_15_gram121_run0Rows.map Grid.ofRows
theorem box21110_15_gram121_run0_eq : (box21110_15_gram119_right.bind (run row21110Orientation.signs 4 0x5410852153215021)) = box21110_15_gram121_run0 := by decide +kernel

theorem box21110_15_gram121_run : box21110_15_gram119_right.bind (run row21110Orientation.signs 4 0x5410852153215021) = box21110_15_gram121_run0 :=
  box21110_15_gram121_run0_eq

def box21110_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram121_run0 0 0 0 7 (199749937168316) false).map Grid.toRows)
def box21110_15_gram121_left : Option (Grid 12) := box21110_15_gram121_leftRows.map Grid.ofRows
theorem box21110_15_gram121_left_eq : splitChild? row21110Orientation.signs box21110_15_gram121_run0 0 0 0 7 (199749937168316) false = box21110_15_gram121_left := by decide +kernel

def box21110_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram121_run0 0 0 0 7 (199749937168316) true).map Grid.toRows)
def box21110_15_gram121_right : Option (Grid 12) := box21110_15_gram121_rightRows.map Grid.ofRows
theorem box21110_15_gram121_right_eq : splitChild? row21110Orientation.signs box21110_15_gram121_run0 0 0 0 7 (199749937168316) true = box21110_15_gram121_right := by decide +kernel

def box21110_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram121_left.bind (run row21110Orientation.signs 3 0x845365436340))).map Grid.toRows)
def box21110_15_gram122_run0 : Option (Grid 12) := box21110_15_gram122_run0Rows.map Grid.ofRows
theorem box21110_15_gram122_run0_eq : (box21110_15_gram121_left.bind (run row21110Orientation.signs 3 0x845365436340)) = box21110_15_gram122_run0 := by decide +kernel

theorem box21110_15_gram122_run : box21110_15_gram121_left.bind (run row21110Orientation.signs 3 0x845365436340) = box21110_15_gram122_run0 :=
  box21110_15_gram122_run0_eq

def box21110_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram122_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
def box21110_15_gram122_left : Option (Grid 12) := box21110_15_gram122_leftRows.map Grid.ofRows
theorem box21110_15_gram122_left_eq : splitChild? row21110Orientation.signs box21110_15_gram122_run0 0 0 1 2 (80769722226788) false = box21110_15_gram122_left := by decide +kernel

def box21110_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram122_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
def box21110_15_gram122_right : Option (Grid 12) := box21110_15_gram122_rightRows.map Grid.ofRows
theorem box21110_15_gram122_right_eq : splitChild? row21110Orientation.signs box21110_15_gram122_run0 0 0 1 2 (80769722226788) true = box21110_15_gram122_right := by decide +kernel

def box21110_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram121_right.bind (run row21110Orientation.signs 3 0x845365436340))).map Grid.toRows)
def box21110_15_gram137_run0 : Option (Grid 12) := box21110_15_gram137_run0Rows.map Grid.ofRows
theorem box21110_15_gram137_run0_eq : (box21110_15_gram121_right.bind (run row21110Orientation.signs 3 0x845365436340)) = box21110_15_gram137_run0 := by decide +kernel

theorem box21110_15_gram137_run : box21110_15_gram121_right.bind (run row21110Orientation.signs 3 0x845365436340) = box21110_15_gram137_run0 :=
  box21110_15_gram137_run0_eq

def box21110_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram137_run0 0 0 1 2 (80769722226788) false).map Grid.toRows)
def box21110_15_gram137_left : Option (Grid 12) := box21110_15_gram137_leftRows.map Grid.ofRows
theorem box21110_15_gram137_left_eq : splitChild? row21110Orientation.signs box21110_15_gram137_run0 0 0 1 2 (80769722226788) false = box21110_15_gram137_left := by decide +kernel

def box21110_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram137_run0 0 0 1 2 (80769722226788) true).map Grid.toRows)
def box21110_15_gram137_right : Option (Grid 12) := box21110_15_gram137_rightRows.map Grid.ofRows
theorem box21110_15_gram137_right_eq : splitChild? row21110Orientation.signs box21110_15_gram137_run0 0 0 1 2 (80769722226788) true = box21110_15_gram137_right := by decide +kernel

def box21110_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram137_left.bind (run row21110Orientation.signs 18 0xb486a3828671a851a25176216140a1546052853281328271543153215021712042103210))).map Grid.toRows)
def box21110_15_gram138_run0 : Option (Grid 12) := box21110_15_gram138_run0Rows.map Grid.ofRows
theorem box21110_15_gram138_run0_eq : (box21110_15_gram137_left.bind (run row21110Orientation.signs 18 0xb486a3828671a851a25176216140a1546052853281328271543153215021712042103210)) = box21110_15_gram138_run0 := by decide +kernel

theorem box21110_15_gram138_run : box21110_15_gram137_left.bind (run row21110Orientation.signs 18 0xb486a3828671a851a25176216140a1546052853281328271543153215021712042103210) = box21110_15_gram138_run0 :=
  box21110_15_gram138_run0_eq

def box21110_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram138_run0 0 0 0 7 (204724397408877) false).map Grid.toRows)
def box21110_15_gram138_left : Option (Grid 12) := box21110_15_gram138_leftRows.map Grid.ofRows
theorem box21110_15_gram138_left_eq : splitChild? row21110Orientation.signs box21110_15_gram138_run0 0 0 0 7 (204724397408877) false = box21110_15_gram138_left := by decide +kernel

def box21110_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram138_run0 0 0 0 7 (204724397408877) true).map Grid.toRows)
def box21110_15_gram138_right : Option (Grid 12) := box21110_15_gram138_rightRows.map Grid.ofRows
theorem box21110_15_gram138_right_eq : splitChild? row21110Orientation.signs box21110_15_gram138_run0 0 0 0 7 (204724397408877) true = box21110_15_gram138_right := by decide +kernel

def box21110_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram137_right.bind (run row21110Orientation.signs 19 0x6140b48660528671762165216140605265428432813282715431423153215021712042103210))).map Grid.toRows)
def box21110_15_gram147_run0 : Option (Grid 12) := box21110_15_gram147_run0Rows.map Grid.ofRows
theorem box21110_15_gram147_run0_eq : (box21110_15_gram137_right.bind (run row21110Orientation.signs 19 0x6140b48660528671762165216140605265428432813282715431423153215021712042103210)) = box21110_15_gram147_run0 := by decide +kernel

theorem box21110_15_gram147_run : box21110_15_gram137_right.bind (run row21110Orientation.signs 19 0x6140b48660528671762165216140605265428432813282715431423153215021712042103210) = box21110_15_gram147_run0 :=
  box21110_15_gram147_run0_eq

def box21110_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram147_run0 0 0 0 7 (204724397408877) false).map Grid.toRows)
def box21110_15_gram147_left : Option (Grid 12) := box21110_15_gram147_leftRows.map Grid.ofRows
theorem box21110_15_gram147_left_eq : splitChild? row21110Orientation.signs box21110_15_gram147_run0 0 0 0 7 (204724397408877) false = box21110_15_gram147_left := by decide +kernel

def box21110_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram147_run0 0 0 0 7 (204724397408877) true).map Grid.toRows)
def box21110_15_gram147_right : Option (Grid 12) := box21110_15_gram147_rightRows.map Grid.ofRows
theorem box21110_15_gram147_right_eq : splitChild? row21110Orientation.signs box21110_15_gram147_run0 0 0 0 7 (204724397408877) true = box21110_15_gram147_right := by decide +kernel

def box21110_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram84_right.bind (run row21110Orientation.signs 4 0x8471213071203210))).map Grid.toRows)
def box21110_15_gram156_run0 : Option (Grid 12) := box21110_15_gram156_run0Rows.map Grid.ofRows
theorem box21110_15_gram156_run0_eq : (box21110_15_gram84_right.bind (run row21110Orientation.signs 4 0x8471213071203210)) = box21110_15_gram156_run0 := by decide +kernel

theorem box21110_15_gram156_run : box21110_15_gram84_right.bind (run row21110Orientation.signs 4 0x8471213071203210) = box21110_15_gram156_run0 :=
  box21110_15_gram156_run0_eq

def box21110_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram156_run0 0 0 0 7 (189801016687193) false).map Grid.toRows)
def box21110_15_gram156_left : Option (Grid 12) := box21110_15_gram156_leftRows.map Grid.ofRows
theorem box21110_15_gram156_left_eq : splitChild? row21110Orientation.signs box21110_15_gram156_run0 0 0 0 7 (189801016687193) false = box21110_15_gram156_left := by decide +kernel

def box21110_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram156_run0 0 0 0 7 (189801016687193) true).map Grid.toRows)
def box21110_15_gram156_right : Option (Grid 12) := box21110_15_gram156_rightRows.map Grid.ofRows
theorem box21110_15_gram156_right_eq : splitChild? row21110Orientation.signs box21110_15_gram156_run0 0 0 0 7 (189801016687193) true = box21110_15_gram156_right := by decide +kernel

theorem box21110_15_gram157_run : box21110_15_gram156_left.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram156_left :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram156_left

def box21110_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram156_left 0 0 1 2 (98152901343007) false).map Grid.toRows)
def box21110_15_gram157_left : Option (Grid 12) := box21110_15_gram157_leftRows.map Grid.ofRows
theorem box21110_15_gram157_left_eq : splitChild? row21110Orientation.signs box21110_15_gram156_left 0 0 1 2 (98152901343007) false = box21110_15_gram157_left := by decide +kernel

def box21110_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram156_left 0 0 1 2 (98152901343007) true).map Grid.toRows)
def box21110_15_gram157_right : Option (Grid 12) := box21110_15_gram157_rightRows.map Grid.ofRows
theorem box21110_15_gram157_right_eq : splitChild? row21110Orientation.signs box21110_15_gram156_left 0 0 1 2 (98152901343007) true = box21110_15_gram157_right := by decide +kernel

def box21110_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram157_left.bind (run row21110Orientation.signs 11 0x90419132654054109273925373215321502171203210))).map Grid.toRows)
def box21110_15_gram158_run0 : Option (Grid 12) := box21110_15_gram158_run0Rows.map Grid.ofRows
theorem box21110_15_gram158_run0_eq : (box21110_15_gram157_left.bind (run row21110Orientation.signs 11 0x90419132654054109273925373215321502171203210)) = box21110_15_gram158_run0 := by decide +kernel

theorem box21110_15_gram158_run : box21110_15_gram157_left.bind (run row21110Orientation.signs 11 0x90419132654054109273925373215321502171203210) = box21110_15_gram158_run0 :=
  box21110_15_gram158_run0_eq

def box21110_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram158_run0 0 0 0 7 (179852096206070) false).map Grid.toRows)
def box21110_15_gram158_left : Option (Grid 12) := box21110_15_gram158_leftRows.map Grid.ofRows
theorem box21110_15_gram158_left_eq : splitChild? row21110Orientation.signs box21110_15_gram158_run0 0 0 0 7 (179852096206070) false = box21110_15_gram158_left := by decide +kernel

def box21110_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram158_run0 0 0 0 7 (179852096206070) true).map Grid.toRows)
def box21110_15_gram158_right : Option (Grid 12) := box21110_15_gram158_rightRows.map Grid.ofRows
theorem box21110_15_gram158_right_eq : splitChild? row21110Orientation.signs box21110_15_gram158_run0 0 0 0 7 (179852096206070) true = box21110_15_gram158_right := by decide +kernel

def box21110_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram158_left.bind (run row21110Orientation.signs 32 0x90769640907696409076964090769640907696409076964090769640907696409076964090766052a051762165219640614065436052652163406140a15490549573605275326521732161407120))).map Grid.toRows)
def box21110_15_gram159_run0 : Option (Grid 12) := box21110_15_gram159_run0Rows.map Grid.ofRows
theorem box21110_15_gram159_run0_eq : (box21110_15_gram158_left.bind (run row21110Orientation.signs 32 0x90769640907696409076964090769640907696409076964090769640907696409076964090766052a051762165219640614065436052652163406140a15490549573605275326521732161407120)) = box21110_15_gram159_run0 := by decide +kernel

def box21110_15_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram159_run0.bind (run row21110Orientation.signs 7 0x9076964090769640907696409076))).map Grid.toRows)
def box21110_15_gram159_run32 : Option (Grid 12) := box21110_15_gram159_run32Rows.map Grid.ofRows
theorem box21110_15_gram159_run32_eq : (box21110_15_gram159_run0.bind (run row21110Orientation.signs 7 0x9076964090769640907696409076)) = box21110_15_gram159_run32 := by decide +kernel

theorem box21110_15_gram159_run : box21110_15_gram158_left.bind (run row21110Orientation.signs 39 0x90769640907696409076964090769640907696409076964090769640907696409076964090766052a051762165219640614065436052652163406140a15490549573605275326521732161407120) = box21110_15_gram159_run32 :=
  run_from_eq row21110Orientation.signs 32 7 0x90769640907696409076964090769640907696409076964090769640907696409076964090766052a051762165219640614065436052652163406140a15490549573605275326521732161407120 box21110_15_gram159_run0_eq (box21110_15_gram159_run32_eq)

def box21110_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram159_run32 0 0 1 2 (93177805620613) false).map Grid.toRows)
def box21110_15_gram159_left : Option (Grid 12) := box21110_15_gram159_leftRows.map Grid.ofRows
theorem box21110_15_gram159_left_eq : splitChild? row21110Orientation.signs box21110_15_gram159_run32 0 0 1 2 (93177805620613) false = box21110_15_gram159_left := by decide +kernel

def box21110_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram159_run32 0 0 1 2 (93177805620613) true).map Grid.toRows)
def box21110_15_gram159_right : Option (Grid 12) := box21110_15_gram159_rightRows.map Grid.ofRows
theorem box21110_15_gram159_right_eq : splitChild? row21110Orientation.signs box21110_15_gram159_run32 0 0 1 2 (93177805620613) true = box21110_15_gram159_right := by decide +kernel

def box21110_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram158_right.bind (run row21110Orientation.signs 6 0x6140a1546052652161407320))).map Grid.toRows)
def box21110_15_gram170_run0 : Option (Grid 12) := box21110_15_gram170_run0Rows.map Grid.ofRows
theorem box21110_15_gram170_run0_eq : (box21110_15_gram158_right.bind (run row21110Orientation.signs 6 0x6140a1546052652161407320)) = box21110_15_gram170_run0 := by decide +kernel

theorem box21110_15_gram170_run : box21110_15_gram158_right.bind (run row21110Orientation.signs 6 0x6140a1546052652161407320) = box21110_15_gram170_run0 :=
  box21110_15_gram170_run0_eq

def box21110_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram170_run0 0 0 1 2 (93177805620613) false).map Grid.toRows)
def box21110_15_gram170_left : Option (Grid 12) := box21110_15_gram170_leftRows.map Grid.ofRows
theorem box21110_15_gram170_left_eq : splitChild? row21110Orientation.signs box21110_15_gram170_run0 0 0 1 2 (93177805620613) false = box21110_15_gram170_left := by decide +kernel

def box21110_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram170_run0 0 0 1 2 (93177805620613) true).map Grid.toRows)
def box21110_15_gram170_right : Option (Grid 12) := box21110_15_gram170_rightRows.map Grid.ofRows
theorem box21110_15_gram170_right_eq : splitChild? row21110Orientation.signs box21110_15_gram170_run0 0 0 1 2 (93177805620613) true = box21110_15_gram170_right := by decide +kernel

def box21110_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram157_right.bind (run row21110Orientation.signs 32 0xb0636052813282714231652173215321502163406140213071205410421032106052652150216140213032106052a05190416521614021303210a15460526542913250216540213054104210321092739253732150212130732071203210))).map Grid.toRows)
def box21110_15_gram177_run0 : Option (Grid 12) := box21110_15_gram177_run0Rows.map Grid.ofRows
theorem box21110_15_gram177_run0_eq : (box21110_15_gram157_right.bind (run row21110Orientation.signs 32 0xb0636052813282714231652173215321502163406140213071205410421032106052652150216140213032106052a05190416521614021303210a15460526542913250216540213054104210321092739253732150212130732071203210)) = box21110_15_gram177_run0 := by decide +kernel

def box21110_15_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram177_run0.bind (run row21110Orientation.signs 15 0xb06360528132827142316521732153215021634061402130712054104210))).map Grid.toRows)
def box21110_15_gram177_run32 : Option (Grid 12) := box21110_15_gram177_run32Rows.map Grid.ofRows
theorem box21110_15_gram177_run32_eq : (box21110_15_gram177_run0.bind (run row21110Orientation.signs 15 0xb06360528132827142316521732153215021634061402130712054104210)) = box21110_15_gram177_run32 := by decide +kernel

theorem box21110_15_gram177_run : box21110_15_gram157_right.bind (run row21110Orientation.signs 47 0xb0636052813282714231652173215321502163406140213071205410421032106052652150216140213032106052a05190416521614021303210a15460526542913250216540213054104210321092739253732150212130732071203210) = box21110_15_gram177_run32 :=
  run_from_eq row21110Orientation.signs 32 15 0xb0636052813282714231652173215321502163406140213071205410421032106052652150216140213032106052a05190416521614021303210a15460526542913250216540213054104210321092739253732150212130732071203210 box21110_15_gram177_run0_eq (box21110_15_gram177_run32_eq)

def box21110_15_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram177_run32 0 0 0 7 (179852096206070) false).map Grid.toRows)
def box21110_15_gram177_left : Option (Grid 12) := box21110_15_gram177_leftRows.map Grid.ofRows
theorem box21110_15_gram177_left_eq : splitChild? row21110Orientation.signs box21110_15_gram177_run32 0 0 0 7 (179852096206070) false = box21110_15_gram177_left := by decide +kernel

def box21110_15_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram177_run32 0 0 0 7 (179852096206070) true).map Grid.toRows)
def box21110_15_gram177_right : Option (Grid 12) := box21110_15_gram177_rightRows.map Grid.ofRows
theorem box21110_15_gram177_right_eq : splitChild? row21110Orientation.signs box21110_15_gram177_run32 0 0 0 7 (179852096206070) true = box21110_15_gram177_right := by decide +kernel

def box21110_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram156_right.bind (run row21110Orientation.signs 1 0x7320))).map Grid.toRows)
def box21110_15_gram188_run0 : Option (Grid 12) := box21110_15_gram188_run0Rows.map Grid.ofRows
theorem box21110_15_gram188_run0_eq : (box21110_15_gram156_right.bind (run row21110Orientation.signs 1 0x7320)) = box21110_15_gram188_run0 := by decide +kernel

theorem box21110_15_gram188_run : box21110_15_gram156_right.bind (run row21110Orientation.signs 1 0x7320) = box21110_15_gram188_run0 :=
  box21110_15_gram188_run0_eq

def box21110_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram188_run0 0 0 1 2 (98152901343007) false).map Grid.toRows)
def box21110_15_gram188_left : Option (Grid 12) := box21110_15_gram188_leftRows.map Grid.ofRows
theorem box21110_15_gram188_left_eq : splitChild? row21110Orientation.signs box21110_15_gram188_run0 0 0 1 2 (98152901343007) false = box21110_15_gram188_left := by decide +kernel

def box21110_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram188_run0 0 0 1 2 (98152901343007) true).map Grid.toRows)
def box21110_15_gram188_right : Option (Grid 12) := box21110_15_gram188_rightRows.map Grid.ofRows
theorem box21110_15_gram188_right_eq : splitChild? row21110Orientation.signs box21110_15_gram188_run0 0 0 1 2 (98152901343007) true = box21110_15_gram188_right := by decide +kernel

def box21110_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram188_left.bind (run row21110Orientation.signs 3 0x654054105021))).map Grid.toRows)
def box21110_15_gram189_run0 : Option (Grid 12) := box21110_15_gram189_run0Rows.map Grid.ofRows
theorem box21110_15_gram189_run0_eq : (box21110_15_gram188_left.bind (run row21110Orientation.signs 3 0x654054105021)) = box21110_15_gram189_run0 := by decide +kernel

theorem box21110_15_gram189_run : box21110_15_gram188_left.bind (run row21110Orientation.signs 3 0x654054105021) = box21110_15_gram189_run0 :=
  box21110_15_gram189_run0_eq

def box21110_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram189_run0 0 0 0 7 (199749937168316) false).map Grid.toRows)
def box21110_15_gram189_left : Option (Grid 12) := box21110_15_gram189_leftRows.map Grid.ofRows
theorem box21110_15_gram189_left_eq : splitChild? row21110Orientation.signs box21110_15_gram189_run0 0 0 0 7 (199749937168316) false = box21110_15_gram189_left := by decide +kernel

def box21110_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram189_run0 0 0 0 7 (199749937168316) true).map Grid.toRows)
def box21110_15_gram189_right : Option (Grid 12) := box21110_15_gram189_rightRows.map Grid.ofRows
theorem box21110_15_gram189_right_eq : splitChild? row21110Orientation.signs box21110_15_gram189_run0 0 0 0 7 (199749937168316) true = box21110_15_gram189_right := by decide +kernel

def box21110_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram189_left.bind (run row21110Orientation.signs 6 0x6140a1546052652161406052))).map Grid.toRows)
def box21110_15_gram190_run0 : Option (Grid 12) := box21110_15_gram190_run0Rows.map Grid.ofRows
theorem box21110_15_gram190_run0_eq : (box21110_15_gram189_left.bind (run row21110Orientation.signs 6 0x6140a1546052652161406052)) = box21110_15_gram190_run0 := by decide +kernel

theorem box21110_15_gram190_run : box21110_15_gram189_left.bind (run row21110Orientation.signs 6 0x6140a1546052652161406052) = box21110_15_gram190_run0 :=
  box21110_15_gram190_run0_eq

def box21110_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram190_run0 0 0 1 2 (93177805620613) false).map Grid.toRows)
def box21110_15_gram190_left : Option (Grid 12) := box21110_15_gram190_leftRows.map Grid.ofRows
theorem box21110_15_gram190_left_eq : splitChild? row21110Orientation.signs box21110_15_gram190_run0 0 0 1 2 (93177805620613) false = box21110_15_gram190_left := by decide +kernel

def box21110_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram190_run0 0 0 1 2 (93177805620613) true).map Grid.toRows)
def box21110_15_gram190_right : Option (Grid 12) := box21110_15_gram190_rightRows.map Grid.ofRows
theorem box21110_15_gram190_right_eq : splitChild? row21110Orientation.signs box21110_15_gram190_run0 0 0 1 2 (93177805620613) true = box21110_15_gram190_right := by decide +kernel

theorem box21110_15_gram197_run : box21110_15_gram189_right.bind (run row21110Orientation.signs 0 0x0) = box21110_15_gram189_right :=
  run_from_zero row21110Orientation.signs 0 box21110_15_gram189_right

def box21110_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram189_right 0 0 1 2 (93177805620613) false).map Grid.toRows)
def box21110_15_gram197_left : Option (Grid 12) := box21110_15_gram197_leftRows.map Grid.ofRows
theorem box21110_15_gram197_left_eq : splitChild? row21110Orientation.signs box21110_15_gram189_right 0 0 1 2 (93177805620613) false = box21110_15_gram197_left := by decide +kernel

def box21110_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram189_right 0 0 1 2 (93177805620613) true).map Grid.toRows)
def box21110_15_gram197_right : Option (Grid 12) := box21110_15_gram197_rightRows.map Grid.ofRows
theorem box21110_15_gram197_right_eq : splitChild? row21110Orientation.signs box21110_15_gram189_right 0 0 1 2 (93177805620613) true = box21110_15_gram197_right := by decide +kernel

def box21110_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram188_right.bind (run row21110Orientation.signs 26 0x60524231652161402130421032106052a051652153215021614021303210a1546052654265402130541042103210502121303210))).map Grid.toRows)
def box21110_15_gram206_run0 : Option (Grid 12) := box21110_15_gram206_run0Rows.map Grid.ofRows
theorem box21110_15_gram206_run0_eq : (box21110_15_gram188_right.bind (run row21110Orientation.signs 26 0x60524231652161402130421032106052a051652153215021614021303210a1546052654265402130541042103210502121303210)) = box21110_15_gram206_run0 := by decide +kernel

theorem box21110_15_gram206_run : box21110_15_gram188_right.bind (run row21110Orientation.signs 26 0x60524231652161402130421032106052a051652153215021614021303210a1546052654265402130541042103210502121303210) = box21110_15_gram206_run0 :=
  box21110_15_gram206_run0_eq

def box21110_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram206_run0 0 0 0 7 (199749937168316) false).map Grid.toRows)
def box21110_15_gram206_left : Option (Grid 12) := box21110_15_gram206_leftRows.map Grid.ofRows
theorem box21110_15_gram206_left_eq : splitChild? row21110Orientation.signs box21110_15_gram206_run0 0 0 0 7 (199749937168316) false = box21110_15_gram206_left := by decide +kernel

def box21110_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram206_run0 0 0 0 7 (199749937168316) true).map Grid.toRows)
def box21110_15_gram206_right : Option (Grid 12) := box21110_15_gram206_rightRows.map Grid.ofRows
theorem box21110_15_gram206_right_eq : splitChild? row21110Orientation.signs box21110_15_gram206_run0 0 0 0 7 (199749937168316) true = box21110_15_gram206_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
