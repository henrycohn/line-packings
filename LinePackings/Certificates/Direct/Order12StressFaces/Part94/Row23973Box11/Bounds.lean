module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23973_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box23973_11_start : Option (Grid 12) := box23973_11_startRows.map Grid.ofRows
theorem box23973_11_start_eq : (some (angleStart row23973Pattern row23973Cuts (207851678114774, 208221114021707))) = box23973_11_start := by decide +kernel

def box23973_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_11_start.bind (run row23973Orientation.signs 32 0x743270324051432150213240214021304253405143215021324021304253432132402140425340514321502121303240214042534051432150212130324042534321213032104251b0418531214021303210))).map Grid.toRows)
def box23973_11_gram0_run0 : Option (Grid 12) := box23973_11_gram0_run0Rows.map Grid.ofRows
theorem box23973_11_gram0_run0_eq : (box23973_11_start.bind (run row23973Orientation.signs 32 0x743270324051432150213240214021304253405143215021324021304253432132402140425340514321502121303240214042534051432150212130324042534321213032104251b0418531214021303210)) = box23973_11_gram0_run0 := by decide +kernel

def box23973_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_11_gram0_run0.bind (run row23973Orientation.signs 9 0x743270324051432150213240214021304253))).map Grid.toRows)
def box23973_11_gram0_run32 : Option (Grid 12) := box23973_11_gram0_run32Rows.map Grid.ofRows
theorem box23973_11_gram0_run32_eq : (box23973_11_gram0_run0.bind (run row23973Orientation.signs 9 0x743270324051432150213240214021304253)) = box23973_11_gram0_run32 := by decide +kernel

theorem box23973_11_gram0_run : box23973_11_start.bind (run row23973Orientation.signs 41 0x743270324051432150213240214021304253405143215021324021304253432132402140425340514321502121303240214042534051432150212130324042534321213032104251b0418531214021303210) = box23973_11_gram0_run32 :=
  run_from_eq row23973Orientation.signs 32 9 0x743270324051432150213240214021304253405143215021324021304253432132402140425340514321502121303240214042534051432150212130324042534321213032104251b0418531214021303210 box23973_11_gram0_run0_eq (box23973_11_gram0_run32_eq)

def box23973_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_11_gram0_run32 0 0 0 7 (158106651100069) false).map Grid.toRows)
def box23973_11_gram0_left : Option (Grid 12) := box23973_11_gram0_leftRows.map Grid.ofRows
theorem box23973_11_gram0_left_eq : splitChild? row23973Orientation.signs box23973_11_gram0_run32 0 0 0 7 (158106651100069) false = box23973_11_gram0_left := by decide +kernel

def box23973_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_11_gram0_run32 0 0 0 7 (158106651100069) true).map Grid.toRows)
def box23973_11_gram0_right : Option (Grid 12) := box23973_11_gram0_rightRows.map Grid.ofRows
theorem box23973_11_gram0_right_eq : splitChild? row23973Orientation.signs box23973_11_gram0_run32 0 0 0 7 (158106651100069) true = box23973_11_gram0_right := by decide +kernel

def box23973_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_11_gram0_right.bind (run row23973Orientation.signs 6 0x324021404051432150212130))).map Grid.toRows)
def box23973_11_gram6_run0 : Option (Grid 12) := box23973_11_gram6_run0Rows.map Grid.ofRows
theorem box23973_11_gram6_run0_eq : (box23973_11_gram0_right.bind (run row23973Orientation.signs 6 0x324021404051432150212130)) = box23973_11_gram6_run0 := by decide +kernel

theorem box23973_11_gram6_run : box23973_11_gram0_right.bind (run row23973Orientation.signs 6 0x324021404051432150212130) = box23973_11_gram6_run0 :=
  box23973_11_gram6_run0_eq

def box23973_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_11_gram6_run0 0 0 0 7 (183163882560888) false).map Grid.toRows)
def box23973_11_gram6_left : Option (Grid 12) := box23973_11_gram6_leftRows.map Grid.ofRows
theorem box23973_11_gram6_left_eq : splitChild? row23973Orientation.signs box23973_11_gram6_run0 0 0 0 7 (183163882560888) false = box23973_11_gram6_left := by decide +kernel

def box23973_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_11_gram6_run0 0 0 0 7 (183163882560888) true).map Grid.toRows)
def box23973_11_gram6_right : Option (Grid 12) := box23973_11_gram6_rightRows.map Grid.ofRows
theorem box23973_11_gram6_right_eq : splitChild? row23973Orientation.signs box23973_11_gram6_run0 0 0 0 7 (183163882560888) true = box23973_11_gram6_right := by decide +kernel

theorem box23973_11_gram16_run : box23973_11_gram6_right.bind (run row23973Orientation.signs 0 0x0) = box23973_11_gram6_right :=
  run_from_zero row23973Orientation.signs 0 box23973_11_gram6_right

def box23973_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_11_gram6_right 0 0 1 2 (81178754127437) false).map Grid.toRows)
def box23973_11_gram16_left : Option (Grid 12) := box23973_11_gram16_leftRows.map Grid.ofRows
theorem box23973_11_gram16_left_eq : splitChild? row23973Orientation.signs box23973_11_gram6_right 0 0 1 2 (81178754127437) false = box23973_11_gram16_left := by decide +kernel

def box23973_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_11_gram6_right 0 0 1 2 (81178754127437) true).map Grid.toRows)
def box23973_11_gram16_right : Option (Grid 12) := box23973_11_gram16_rightRows.map Grid.ofRows
theorem box23973_11_gram16_right_eq : splitChild? row23973Orientation.signs box23973_11_gram6_right 0 0 1 2 (81178754127437) true = box23973_11_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
