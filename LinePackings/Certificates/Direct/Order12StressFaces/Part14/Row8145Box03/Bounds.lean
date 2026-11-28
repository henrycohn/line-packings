module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8145_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box8145_3_start : Option (Grid 12) := box8145_3_startRows.map Grid.ofRows
theorem box8145_3_start_eq : (some (angleStart row8145Pattern row8145Cuts (204896190859312, 205265626766245))) = box8145_3_start := by decide +kernel

def box8145_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_start.bind (run row8145Orientation.signs 25 0xa9b8b8a9a9b885b9b8a9b5a9a9b8a7b8b8a997ba85baa9b8a798b598214097ba85bab8a9a9b8b598b8975142904240212140))).map Grid.toRows)
def box8145_3_gram0_run0 : Option (Grid 12) := box8145_3_gram0_run0Rows.map Grid.ofRows
theorem box8145_3_gram0_run0_eq : (box8145_3_start.bind (run row8145Orientation.signs 25 0xa9b8b8a9a9b885b9b8a9b5a9a9b8a7b8b8a997ba85baa9b8a798b598214097ba85bab8a9a9b8b598b8975142904240212140)) = box8145_3_gram0_run0 := by decide +kernel

theorem box8145_3_gram0_run : box8145_3_start.bind (run row8145Orientation.signs 25 0xa9b8b8a9a9b885b9b8a9b5a9a9b8a7b8b8a997ba85baa9b8a798b598214097ba85bab8a9a9b8b598b8975142904240212140) = box8145_3_gram0_run0 :=
  box8145_3_gram0_run0_eq

def box8145_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram0_run0 0 0 1 5 (51961886253140) false).map Grid.toRows)
def box8145_3_gram0_left : Option (Grid 12) := box8145_3_gram0_leftRows.map Grid.ofRows
theorem box8145_3_gram0_left_eq : splitChild? row8145Orientation.signs box8145_3_gram0_run0 0 0 1 5 (51961886253140) false = box8145_3_gram0_left := by decide +kernel

def box8145_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram0_run0 0 0 1 5 (51961886253140) true).map Grid.toRows)
def box8145_3_gram0_right : Option (Grid 12) := box8145_3_gram0_rightRows.map Grid.ofRows
theorem box8145_3_gram0_right_eq : splitChild? row8145Orientation.signs box8145_3_gram0_run0 0 0 1 5 (51961886253140) true = box8145_3_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
