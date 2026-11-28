module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box8145_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box8145_12_start : Option (Grid 12) := box8145_12_startRows.map Grid.ofRows
theorem box8145_12_start_eq : (some (angleStart row8145Pattern row8145Cuts (208221114021707, 208590549928640))) = box8145_12_start := by decide +kernel

def box8145_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_start.bind (run row8145Orientation.signs 32 0xa798b59897ba85ba75baa798b59897ba85ba65bab8a986a9b5a985a9a9b8b4a8a798b59897ba86ba85bab8a9a9b8a7b897b896b8ba98a798b598a498214098ba85bab8a9a9b8ba98b5984021214098ba85bab8a986a9a9b8ba98b598b8979342514240212140))).map Grid.toRows)
def box8145_12_gram0_run0 : Option (Grid 12) := box8145_12_gram0_run0Rows.map Grid.ofRows
theorem box8145_12_gram0_run0_eq : (box8145_12_start.bind (run row8145Orientation.signs 32 0xa798b59897ba85ba75baa798b59897ba85ba65bab8a986a9b5a985a9a9b8b4a8a798b59897ba86ba85bab8a9a9b8a7b897b896b8ba98a798b598a498214098ba85bab8a9a9b8ba98b5984021214098ba85bab8a986a9a9b8ba98b598b8979342514240212140)) = box8145_12_gram0_run0 := by decide +kernel

def box8145_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram0_run0.bind (run row8145Orientation.signs 19 0xa798b59897ba85ba75baa798b59897ba85ba65bab8a986a9b5a985a9a9b8b4a8a798b59897ba))).map Grid.toRows)
def box8145_12_gram0_run32 : Option (Grid 12) := box8145_12_gram0_run32Rows.map Grid.ofRows
theorem box8145_12_gram0_run32_eq : (box8145_12_gram0_run0.bind (run row8145Orientation.signs 19 0xa798b59897ba85ba75baa798b59897ba85ba65bab8a986a9b5a985a9a9b8b4a8a798b59897ba)) = box8145_12_gram0_run32 := by decide +kernel

theorem box8145_12_gram0_run : box8145_12_start.bind (run row8145Orientation.signs 51 0xa798b59897ba85ba75baa798b59897ba85ba65bab8a986a9b5a985a9a9b8b4a8a798b59897ba86ba85bab8a9a9b8a7b897b896b8ba98a798b598a498214098ba85bab8a9a9b8ba98b5984021214098ba85bab8a986a9a9b8ba98b598b8979342514240212140) = box8145_12_gram0_run32 :=
  run_from_eq row8145Orientation.signs 32 19 0xa798b59897ba85ba75baa798b59897ba85ba65bab8a986a9b5a985a9a9b8b4a8a798b59897ba86ba85bab8a9a9b8a7b897b896b8ba98a798b598a498214098ba85bab8a9a9b8ba98b5984021214098ba85bab8a986a9a9b8ba98b598b8979342514240212140 box8145_12_gram0_run0_eq (box8145_12_gram0_run32_eq)

def box8145_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram0_run32 0 0 1 5 (69002299237205) false).map Grid.toRows)
def box8145_12_gram0_left : Option (Grid 12) := box8145_12_gram0_leftRows.map Grid.ofRows
theorem box8145_12_gram0_left_eq : splitChild? row8145Orientation.signs box8145_12_gram0_run32 0 0 1 5 (69002299237205) false = box8145_12_gram0_left := by decide +kernel

def box8145_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram0_run32 0 0 1 5 (69002299237205) true).map Grid.toRows)
def box8145_12_gram0_right : Option (Grid 12) := box8145_12_gram0_rightRows.map Grid.ofRows
theorem box8145_12_gram0_right_eq : splitChild? row8145Orientation.signs box8145_12_gram0_run32 0 0 1 5 (69002299237205) true = box8145_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
