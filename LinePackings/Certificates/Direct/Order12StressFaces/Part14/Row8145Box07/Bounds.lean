module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8145_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box8145_7_start : Option (Grid 12) := box8145_7_startRows.map Grid.ofRows
theorem box8145_7_start_eq : (some (angleStart row8145Pattern row8145Cuts (206373934487043, 206743370393976))) = box8145_7_start := by decide +kernel

def box8145_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_start.bind (run row8145Orientation.signs 22 0x97b885a9a9b8a7b885ba75bab8a9b5a9a9b8a798b598b8a9a9b8214097ba85bab8a9b598a985514240212140))).map Grid.toRows)
def box8145_7_gram0_run0 : Option (Grid 12) := box8145_7_gram0_run0Rows.map Grid.ofRows
theorem box8145_7_gram0_run0_eq : (box8145_7_start.bind (run row8145Orientation.signs 22 0x97b885a9a9b8a7b885ba75bab8a9b5a9a9b8a798b598b8a9a9b8214097ba85bab8a9b598a985514240212140)) = box8145_7_gram0_run0 := by decide +kernel

theorem box8145_7_gram0_run : box8145_7_start.bind (run row8145Orientation.signs 22 0x97b885a9a9b8a7b885ba75bab8a9b5a9a9b8a798b598b8a9a9b8214097ba85bab8a9b598a985514240212140) = box8145_7_gram0_run0 :=
  box8145_7_gram0_run0_eq

def box8145_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram0_run0 0 0 1 5 (59242420837233) false).map Grid.toRows)
def box8145_7_gram0_left : Option (Grid 12) := box8145_7_gram0_leftRows.map Grid.ofRows
theorem box8145_7_gram0_left_eq : splitChild? row8145Orientation.signs box8145_7_gram0_run0 0 0 1 5 (59242420837233) false = box8145_7_gram0_left := by decide +kernel

def box8145_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram0_run0 0 0 1 5 (59242420837233) true).map Grid.toRows)
def box8145_7_gram0_right : Option (Grid 12) := box8145_7_gram0_rightRows.map Grid.ofRows
theorem box8145_7_gram0_right_eq : splitChild? row8145Orientation.signs box8145_7_gram0_run0 0 0 1 5 (59242420837233) true = box8145_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
