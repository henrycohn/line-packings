module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22839 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22839_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22839Pattern row22839Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box22839_13_start : Option (Grid 12) := box22839_13_startRows.map Grid.ofRows
theorem box22839_13_start_eq : (some (angleStart row22839Pattern row22839Cuts (208590549928640, 208959985835573))) = box22839_13_start := by decide +kernel

def box22839_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_start.bind (run row22839Orientation.signs 14 0x8051503150212130321064a9b3a92153857153717351325185312130))).map Grid.toRows)
def box22839_13_gram0_run0 : Option (Grid 12) := box22839_13_gram0_run0Rows.map Grid.ofRows
theorem box22839_13_gram0_run0_eq : (box22839_13_start.bind (run row22839Orientation.signs 14 0x8051503150212130321064a9b3a92153857153717351325185312130)) = box22839_13_gram0_run0 := by decide +kernel

theorem box22839_13_gram0_run : box22839_13_start.bind (run row22839Orientation.signs 14 0x8051503150212130321064a9b3a92153857153717351325185312130) = box22839_13_gram0_run0 :=
  box22839_13_gram0_run0_eq

def box22839_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram0_run0 0 0 4 5 (113133532830165) false).map Grid.toRows)
def box22839_13_gram0_left : Option (Grid 12) := box22839_13_gram0_leftRows.map Grid.ofRows
theorem box22839_13_gram0_left_eq : splitChild? row22839Orientation.signs box22839_13_gram0_run0 0 0 4 5 (113133532830165) false = box22839_13_gram0_left := by decide +kernel

def box22839_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram0_run0 0 0 4 5 (113133532830165) true).map Grid.toRows)
def box22839_13_gram0_right : Option (Grid 12) := box22839_13_gram0_rightRows.map Grid.ofRows
theorem box22839_13_gram0_right_eq : splitChild? row22839Orientation.signs box22839_13_gram0_run0 0 0 4 5 (113133532830165) true = box22839_13_gram0_right := by decide +kernel

def box22839_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram0_left.bind (run row22839Orientation.signs 6 0x213032102153a74343519541))).map Grid.toRows)
def box22839_13_gram1_run0 : Option (Grid 12) := box22839_13_gram1_run0Rows.map Grid.ofRows
theorem box22839_13_gram1_run0_eq : (box22839_13_gram0_left.bind (run row22839Orientation.signs 6 0x213032102153a74343519541)) = box22839_13_gram1_run0 := by decide +kernel

theorem box22839_13_gram1_run : box22839_13_gram0_left.bind (run row22839Orientation.signs 6 0x213032102153a74343519541) = box22839_13_gram1_run0 :=
  box22839_13_gram1_run0_eq

def box22839_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram1_run0 0 0 4 5 (72408647486116) false).map Grid.toRows)
def box22839_13_gram1_left : Option (Grid 12) := box22839_13_gram1_leftRows.map Grid.ofRows
theorem box22839_13_gram1_left_eq : splitChild? row22839Orientation.signs box22839_13_gram1_run0 0 0 4 5 (72408647486116) false = box22839_13_gram1_left := by decide +kernel

def box22839_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram1_run0 0 0 4 5 (72408647486116) true).map Grid.toRows)
def box22839_13_gram1_right : Option (Grid 12) := box22839_13_gram1_rightRows.map Grid.ofRows
theorem box22839_13_gram1_right_eq : splitChild? row22839Orientation.signs box22839_13_gram1_run0 0 0 4 5 (72408647486116) true = box22839_13_gram1_right := by decide +kernel

theorem box22839_13_gram9_run : box22839_13_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_13_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_13_gram1_right

def box22839_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram1_right 0 0 0 5 (176799051424601) false).map Grid.toRows)
def box22839_13_gram9_left : Option (Grid 12) := box22839_13_gram9_leftRows.map Grid.ofRows
theorem box22839_13_gram9_left_eq : splitChild? row22839Orientation.signs box22839_13_gram1_right 0 0 0 5 (176799051424601) false = box22839_13_gram9_left := by decide +kernel

def box22839_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram1_right 0 0 0 5 (176799051424601) true).map Grid.toRows)
def box22839_13_gram9_right : Option (Grid 12) := box22839_13_gram9_rightRows.map Grid.ofRows
theorem box22839_13_gram9_right_eq : splitChild? row22839Orientation.signs box22839_13_gram1_right 0 0 0 5 (176799051424601) true = box22839_13_gram9_right := by decide +kernel

theorem box22839_13_gram13_run : box22839_13_gram9_right.bind (run row22839Orientation.signs 0 0x0) = box22839_13_gram9_right :=
  run_from_zero row22839Orientation.signs 0 box22839_13_gram9_right

def box22839_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram9_right 0 0 4 5 (92771090158140) false).map Grid.toRows)
def box22839_13_gram13_left : Option (Grid 12) := box22839_13_gram13_leftRows.map Grid.ofRows
theorem box22839_13_gram13_left_eq : splitChild? row22839Orientation.signs box22839_13_gram9_right 0 0 4 5 (92771090158140) false = box22839_13_gram13_left := by decide +kernel

def box22839_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram9_right 0 0 4 5 (92771090158140) true).map Grid.toRows)
def box22839_13_gram13_right : Option (Grid 12) := box22839_13_gram13_rightRows.map Grid.ofRows
theorem box22839_13_gram13_right_eq : splitChild? row22839Orientation.signs box22839_13_gram9_right 0 0 4 5 (92771090158140) true = box22839_13_gram13_right := by decide +kernel

def box22839_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram0_right.bind (run row22839Orientation.signs 4 0x4051548784304390))).map Grid.toRows)
def box22839_13_gram50_run0 : Option (Grid 12) := box22839_13_gram50_run0Rows.map Grid.ofRows
theorem box22839_13_gram50_run0_eq : (box22839_13_gram0_right.bind (run row22839Orientation.signs 4 0x4051548784304390)) = box22839_13_gram50_run0 := by decide +kernel

theorem box22839_13_gram50_run : box22839_13_gram0_right.bind (run row22839Orientation.signs 4 0x4051548784304390) = box22839_13_gram50_run0 :=
  box22839_13_gram50_run0_eq

def box22839_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram50_run0 0 0 4 5 (150023637179287) false).map Grid.toRows)
def box22839_13_gram50_left : Option (Grid 12) := box22839_13_gram50_leftRows.map Grid.ofRows
theorem box22839_13_gram50_left_eq : splitChild? row22839Orientation.signs box22839_13_gram50_run0 0 0 4 5 (150023637179287) false = box22839_13_gram50_left := by decide +kernel

def box22839_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram50_run0 0 0 4 5 (150023637179287) true).map Grid.toRows)
def box22839_13_gram50_right : Option (Grid 12) := box22839_13_gram50_rightRows.map Grid.ofRows
theorem box22839_13_gram50_right_eq : splitChild? row22839Orientation.signs box22839_13_gram50_run0 0 0 4 5 (150023637179287) true = box22839_13_gram50_right := by decide +kernel

def box22839_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram50_left.bind (run row22839Orientation.signs 2 0x95416490))).map Grid.toRows)
def box22839_13_gram51_run0 : Option (Grid 12) := box22839_13_gram51_run0Rows.map Grid.ofRows
theorem box22839_13_gram51_run0_eq : (box22839_13_gram50_left.bind (run row22839Orientation.signs 2 0x95416490)) = box22839_13_gram51_run0 := by decide +kernel

theorem box22839_13_gram51_run : box22839_13_gram50_left.bind (run row22839Orientation.signs 2 0x95416490) = box22839_13_gram51_run0 :=
  box22839_13_gram51_run0_eq

def box22839_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram51_run0 0 0 0 5 (176799051424601) false).map Grid.toRows)
def box22839_13_gram51_left : Option (Grid 12) := box22839_13_gram51_leftRows.map Grid.ofRows
theorem box22839_13_gram51_left_eq : splitChild? row22839Orientation.signs box22839_13_gram51_run0 0 0 0 5 (176799051424601) false = box22839_13_gram51_left := by decide +kernel

def box22839_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram51_run0 0 0 0 5 (176799051424601) true).map Grid.toRows)
def box22839_13_gram51_right : Option (Grid 12) := box22839_13_gram51_rightRows.map Grid.ofRows
theorem box22839_13_gram51_right_eq : splitChild? row22839Orientation.signs box22839_13_gram51_run0 0 0 0 5 (176799051424601) true = box22839_13_gram51_right := by decide +kernel

def box22839_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_13_gram51_right.bind (run row22839Orientation.signs 2 0x91404051))).map Grid.toRows)
def box22839_13_gram55_run0 : Option (Grid 12) := box22839_13_gram55_run0Rows.map Grid.ofRows
theorem box22839_13_gram55_run0_eq : (box22839_13_gram51_right.bind (run row22839Orientation.signs 2 0x91404051)) = box22839_13_gram55_run0 := by decide +kernel

theorem box22839_13_gram55_run : box22839_13_gram51_right.bind (run row22839Orientation.signs 2 0x91404051) = box22839_13_gram55_run0 :=
  box22839_13_gram55_run0_eq

def box22839_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram55_run0 0 0 4 5 (131578585004726) false).map Grid.toRows)
def box22839_13_gram55_left : Option (Grid 12) := box22839_13_gram55_leftRows.map Grid.ofRows
theorem box22839_13_gram55_left_eq : splitChild? row22839Orientation.signs box22839_13_gram55_run0 0 0 4 5 (131578585004726) false = box22839_13_gram55_left := by decide +kernel

def box22839_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram55_run0 0 0 4 5 (131578585004726) true).map Grid.toRows)
def box22839_13_gram55_right : Option (Grid 12) := box22839_13_gram55_rightRows.map Grid.ofRows
theorem box22839_13_gram55_right_eq : splitChild? row22839Orientation.signs box22839_13_gram55_run0 0 0 4 5 (131578585004726) true = box22839_13_gram55_right := by decide +kernel

theorem box22839_13_gram56_run : box22839_13_gram55_left.bind (run row22839Orientation.signs 0 0x0) = box22839_13_gram55_left :=
  run_from_zero row22839Orientation.signs 0 box22839_13_gram55_left

def box22839_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram55_left 0 0 0 5 (192879518630087) false).map Grid.toRows)
def box22839_13_gram56_left : Option (Grid 12) := box22839_13_gram56_leftRows.map Grid.ofRows
theorem box22839_13_gram56_left_eq : splitChild? row22839Orientation.signs box22839_13_gram55_left 0 0 0 5 (192879518630087) false = box22839_13_gram56_left := by decide +kernel

def box22839_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_13_gram55_left 0 0 0 5 (192879518630087) true).map Grid.toRows)
def box22839_13_gram56_right : Option (Grid 12) := box22839_13_gram56_rightRows.map Grid.ofRows
theorem box22839_13_gram56_right_eq : splitChild? row22839Orientation.signs box22839_13_gram55_left 0 0 0 5 (192879518630087) true = box22839_13_gram56_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
