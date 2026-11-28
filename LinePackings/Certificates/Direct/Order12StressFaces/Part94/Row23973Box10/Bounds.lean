module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23973_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box23973_10_start : Option (Grid 12) := box23973_10_startRows.map Grid.ofRows
theorem box23973_10_start_eq : (some (angleStart row23973Pattern row23973Cuts (207482242207841, 207851678114774))) = box23973_10_start := by decide +kernel

def box23973_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_start.bind (run row23973Orientation.signs 32 0x74327032405143215021324021304253405143215021324021402130405143215021324021304253405143215021324021304253405143215021324021304253432132402130321042534321213032104251b041214021303210))).map Grid.toRows)
def box23973_10_gram0_run0 : Option (Grid 12) := box23973_10_gram0_run0Rows.map Grid.ofRows
theorem box23973_10_gram0_run0_eq : (box23973_10_start.bind (run row23973Orientation.signs 32 0x74327032405143215021324021304253405143215021324021402130405143215021324021304253405143215021324021304253405143215021324021304253432132402130321042534321213032104251b041214021303210)) = box23973_10_gram0_run0 := by decide +kernel

def box23973_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_10_gram0_run0.bind (run row23973Orientation.signs 13 0x7432703240514321502132402130425340514321502132402140))).map Grid.toRows)
def box23973_10_gram0_run32 : Option (Grid 12) := box23973_10_gram0_run32Rows.map Grid.ofRows
theorem box23973_10_gram0_run32_eq : (box23973_10_gram0_run0.bind (run row23973Orientation.signs 13 0x7432703240514321502132402130425340514321502132402140)) = box23973_10_gram0_run32 := by decide +kernel

theorem box23973_10_gram0_run : box23973_10_start.bind (run row23973Orientation.signs 45 0x74327032405143215021324021304253405143215021324021402130405143215021324021304253405143215021324021304253405143215021324021304253432132402130321042534321213032104251b041214021303210) = box23973_10_gram0_run32 :=
  run_from_eq row23973Orientation.signs 32 13 0x74327032405143215021324021304253405143215021324021402130405143215021324021304253405143215021324021304253405143215021324021304253432132402130321042534321213032104251b041214021303210 box23973_10_gram0_run0_eq (box23973_10_gram0_run32_eq)

def box23973_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram0_run32 0 0 0 7 (157712174621300) false).map Grid.toRows)
def box23973_10_gram0_left : Option (Grid 12) := box23973_10_gram0_leftRows.map Grid.ofRows
theorem box23973_10_gram0_left_eq : splitChild? row23973Orientation.signs box23973_10_gram0_run32 0 0 0 7 (157712174621300) false = box23973_10_gram0_left := by decide +kernel

def box23973_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram0_run32 0 0 0 7 (157712174621300) true).map Grid.toRows)
def box23973_10_gram0_right : Option (Grid 12) := box23973_10_gram0_rightRows.map Grid.ofRows
theorem box23973_10_gram0_right_eq : splitChild? row23973Orientation.signs box23973_10_gram0_run32 0 0 0 7 (157712174621300) true = box23973_10_gram0_right := by decide +kernel

theorem box23973_10_gram4_run : box23973_10_gram0_right.bind (run row23973Orientation.signs 0 0x0) = box23973_10_gram0_right :=
  run_from_zero row23973Orientation.signs 0 box23973_10_gram0_right

def box23973_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram0_right 0 0 1 2 (80309217005769) false).map Grid.toRows)
def box23973_10_gram4_left : Option (Grid 12) := box23973_10_gram4_leftRows.map Grid.ofRows
theorem box23973_10_gram4_left_eq : splitChild? row23973Orientation.signs box23973_10_gram0_right 0 0 1 2 (80309217005769) false = box23973_10_gram4_left := by decide +kernel

def box23973_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_10_gram0_right 0 0 1 2 (80309217005769) true).map Grid.toRows)
def box23973_10_gram4_right : Option (Grid 12) := box23973_10_gram4_rightRows.map Grid.ofRows
theorem box23973_10_gram4_right_eq : splitChild? row23973Orientation.signs box23973_10_gram0_right 0 0 1 2 (80309217005769) true = box23973_10_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
