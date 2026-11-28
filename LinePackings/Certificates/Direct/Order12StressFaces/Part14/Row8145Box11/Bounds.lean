module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8145_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box8145_11_start : Option (Grid 12) := box8145_11_startRows.map Grid.ofRows
theorem box8145_11_start_eq : (some (angleStart row8145Pattern row8145Cuts (207851678114774, 208221114021707))) = box8145_11_start := by decide +kernel

def box8145_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_start.bind (run row8145Orientation.signs 32 0x85ba75ba86a9b5a985a954a9a9b8a7b897b8a4b8a798b598b46585bab8a9a9b8b598214097ba85bab8a9a9b8a798b5984021214097ba86ba85bab8a9b598a498a98591425142))).map Grid.toRows)
def box8145_11_gram0_run0 : Option (Grid 12) := box8145_11_gram0_run0Rows.map Grid.ofRows
theorem box8145_11_gram0_run0_eq : (box8145_11_start.bind (run row8145Orientation.signs 32 0x85ba75ba86a9b5a985a954a9a9b8a7b897b8a4b8a798b598b46585bab8a9a9b8b598214097ba85bab8a9a9b8a798b5984021214097ba86ba85bab8a9b598a498a98591425142)) = box8145_11_gram0_run0 := by decide +kernel

def box8145_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram0_run0.bind (run row8145Orientation.signs 3 0x85ba75ba86a9))).map Grid.toRows)
def box8145_11_gram0_run32 : Option (Grid 12) := box8145_11_gram0_run32Rows.map Grid.ofRows
theorem box8145_11_gram0_run32_eq : (box8145_11_gram0_run0.bind (run row8145Orientation.signs 3 0x85ba75ba86a9)) = box8145_11_gram0_run32 := by decide +kernel

theorem box8145_11_gram0_run : box8145_11_start.bind (run row8145Orientation.signs 35 0x85ba75ba86a9b5a985a954a9a9b8a7b897b8a4b8a798b598b46585bab8a9a9b8b598214097ba85bab8a9a9b8a798b5984021214097ba86ba85bab8a9b598a498a98591425142) = box8145_11_gram0_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x85ba75ba86a9b5a985a954a9a9b8a7b897b8a4b8a798b598b46585bab8a9a9b8b598214097ba85bab8a9a9b8a798b5984021214097ba86ba85bab8a9b598a498a98591425142 box8145_11_gram0_run0_eq (box8145_11_gram0_run32_eq)

def box8145_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram0_run32 0 0 1 5 (66989040883791) false).map Grid.toRows)
def box8145_11_gram0_left : Option (Grid 12) := box8145_11_gram0_leftRows.map Grid.ofRows
theorem box8145_11_gram0_left_eq : splitChild? row8145Orientation.signs box8145_11_gram0_run32 0 0 1 5 (66989040883791) false = box8145_11_gram0_left := by decide +kernel

def box8145_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram0_run32 0 0 1 5 (66989040883791) true).map Grid.toRows)
def box8145_11_gram0_right : Option (Grid 12) := box8145_11_gram0_rightRows.map Grid.ofRows
theorem box8145_11_gram0_right_eq : splitChild? row8145Orientation.signs box8145_11_gram0_run32 0 0 1 5 (66989040883791) true = box8145_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
