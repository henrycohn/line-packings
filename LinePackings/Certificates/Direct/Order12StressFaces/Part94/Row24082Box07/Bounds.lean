module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24082Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24082 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box24082_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24082Pattern row24082Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box24082_7_start : Option (Grid 12) := box24082_7_startRows.map Grid.ofRows
theorem box24082_7_start_eq : (some (angleStart row24082Pattern row24082Cuts (209329421742506, 209698857649439))) = box24082_7_start := by decide +kernel

def box24082_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24082_7_start.bind (run row24082Orientation.signs 32 0x425340514321502132402140213042534051432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402130425340514321502132402140213042534051432150213240213042533240432121303210b041214021303210))).map Grid.toRows)
def box24082_7_gram0_run0 : Option (Grid 12) := box24082_7_gram0_run0Rows.map Grid.ofRows
theorem box24082_7_gram0_run0_eq : (box24082_7_start.bind (run row24082Orientation.signs 32 0x425340514321502132402140213042534051432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402130425340514321502132402140213042534051432150213240213042533240432121303210b041214021303210)) = box24082_7_gram0_run0 := by decide +kernel

def box24082_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24082_7_gram0_run0.bind (run row24082Orientation.signs 23 0x42534051432150213240214021304253405143215021324021402130425340514321502132402140213042534051))).map Grid.toRows)
def box24082_7_gram0_run32 : Option (Grid 12) := box24082_7_gram0_run32Rows.map Grid.ofRows
theorem box24082_7_gram0_run32_eq : (box24082_7_gram0_run0.bind (run row24082Orientation.signs 23 0x42534051432150213240214021304253405143215021324021402130425340514321502132402140213042534051)) = box24082_7_gram0_run32 := by decide +kernel

theorem box24082_7_gram0_run : box24082_7_start.bind (run row24082Orientation.signs 55 0x425340514321502132402140213042534051432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402130425340514321502132402140213042534051432150213240213042533240432121303210b041214021303210) = box24082_7_gram0_run32 :=
  run_from_eq row24082Orientation.signs 32 23 0x425340514321502132402140213042534051432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402130425340514321502132402140213042534051432150213240213042533240432121303210b041214021303210 box24082_7_gram0_run0_eq (box24082_7_gram0_run32_eq)

def box24082_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24082Orientation.signs box24082_7_gram0_run32 0 0 0 5 (180261782052866) false).map Grid.toRows)
def box24082_7_gram0_left : Option (Grid 12) := box24082_7_gram0_leftRows.map Grid.ofRows
theorem box24082_7_gram0_left_eq : splitChild? row24082Orientation.signs box24082_7_gram0_run32 0 0 0 5 (180261782052866) false = box24082_7_gram0_left := by decide +kernel

def box24082_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24082Orientation.signs box24082_7_gram0_run32 0 0 0 5 (180261782052866) true).map Grid.toRows)
def box24082_7_gram0_right : Option (Grid 12) := box24082_7_gram0_rightRows.map Grid.ofRows
theorem box24082_7_gram0_right_eq : splitChild? row24082Orientation.signs box24082_7_gram0_run32 0 0 0 5 (180261782052866) true = box24082_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
