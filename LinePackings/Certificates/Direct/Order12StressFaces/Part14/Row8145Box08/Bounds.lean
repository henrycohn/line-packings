module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8145_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box8145_8_start : Option (Grid 12) := box8145_8_startRows.map Grid.ofRows
theorem box8145_8_start_eq : (some (angleStart row8145Pattern row8145Cuts (206743370393976, 207112806300908))) = box8145_8_start := by decide +kernel

def box8145_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_start.bind (run row8145Orientation.signs 31 0x85a9a9b897b8a798b59897ba85ba75bab8a986a9a9b8a7b8a798b59897ba85bab8a9a9b8a798b5984021214097ba85bab8a9a9b8a798b897514290424021))).map Grid.toRows)
def box8145_8_gram0_run0 : Option (Grid 12) := box8145_8_gram0_run0Rows.map Grid.ofRows
theorem box8145_8_gram0_run0_eq : (box8145_8_start.bind (run row8145Orientation.signs 31 0x85a9a9b897b8a798b59897ba85ba75bab8a986a9a9b8a7b8a798b59897ba85bab8a9a9b8a798b5984021214097ba85bab8a9a9b8a798b897514290424021)) = box8145_8_gram0_run0 := by decide +kernel

theorem box8145_8_gram0_run : box8145_8_start.bind (run row8145Orientation.signs 31 0x85a9a9b897b8a798b59897ba85ba75bab8a986a9a9b8a7b8a798b59897ba85bab8a9a9b8a798b5984021214097ba85bab8a9a9b8a798b897514290424021) = box8145_8_gram0_run0 :=
  box8145_8_gram0_run0_eq

def box8145_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram0_run0 0 0 1 5 (61134146884544) false).map Grid.toRows)
def box8145_8_gram0_left : Option (Grid 12) := box8145_8_gram0_leftRows.map Grid.ofRows
theorem box8145_8_gram0_left_eq : splitChild? row8145Orientation.signs box8145_8_gram0_run0 0 0 1 5 (61134146884544) false = box8145_8_gram0_left := by decide +kernel

def box8145_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram0_run0 0 0 1 5 (61134146884544) true).map Grid.toRows)
def box8145_8_gram0_right : Option (Grid 12) := box8145_8_gram0_rightRows.map Grid.ofRows
theorem box8145_8_gram0_right_eq : splitChild? row8145Orientation.signs box8145_8_gram0_run0 0 0 1 5 (61134146884544) true = box8145_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
