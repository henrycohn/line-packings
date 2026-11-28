module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27501 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27501_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27501Pattern row27501Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
def box27501_10_start : Option (Grid 12) := box27501_10_startRows.map Grid.ofRows
theorem box27501_10_start_eq : (some (angleStart row27501Pattern row27501Cuts (207482242207841, 208221114021707))) = box27501_10_start := by decide +kernel

def box27501_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_10_start.bind (run row27501Orientation.signs 32 0xb16563946094652196506350435032102165609482b15061b351652160215021965021656094652160219650631054ba71b573956095b3759275b265b1652165a4816051652150212150))).map Grid.toRows)
def box27501_10_gram0_run0 : Option (Grid 12) := box27501_10_gram0_run0Rows.map Grid.ofRows
theorem box27501_10_gram0_run0_eq : (box27501_10_start.bind (run row27501Orientation.signs 32 0xb16563946094652196506350435032102165609482b15061b351652160215021965021656094652160219650631054ba71b573956095b3759275b265b1652165a4816051652150212150)) = box27501_10_gram0_run0 := by decide +kernel

def box27501_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27501_10_gram0_run0.bind (run row27501Orientation.signs 5 0xb1656394609465219650))).map Grid.toRows)
def box27501_10_gram0_run32 : Option (Grid 12) := box27501_10_gram0_run32Rows.map Grid.ofRows
theorem box27501_10_gram0_run32_eq : (box27501_10_gram0_run0.bind (run row27501Orientation.signs 5 0xb1656394609465219650)) = box27501_10_gram0_run32 := by decide +kernel

theorem box27501_10_gram0_run : box27501_10_start.bind (run row27501Orientation.signs 37 0xb16563946094652196506350435032102165609482b15061b351652160215021965021656094652160219650631054ba71b573956095b3759275b265b1652165a4816051652150212150) = box27501_10_gram0_run32 :=
  run_from_eq row27501Orientation.signs 32 5 0xb16563946094652196506350435032102165609482b15061b351652160215021965021656094652160219650631054ba71b573956095b3759275b265b1652165a4816051652150212150 box27501_10_gram0_run0_eq (box27501_10_gram0_run32_eq)

def box27501_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_10_gram0_run32 0 0 1 7 (-128478980926250) false).map Grid.toRows)
def box27501_10_gram0_left : Option (Grid 12) := box27501_10_gram0_leftRows.map Grid.ofRows
theorem box27501_10_gram0_left_eq : splitChild? row27501Orientation.signs box27501_10_gram0_run32 0 0 1 7 (-128478980926250) false = box27501_10_gram0_left := by decide +kernel

def box27501_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27501Orientation.signs box27501_10_gram0_run32 0 0 1 7 (-128478980926250) true).map Grid.toRows)
def box27501_10_gram0_right : Option (Grid 12) := box27501_10_gram0_rightRows.map Grid.ofRows
theorem box27501_10_gram0_right_eq : splitChild? row27501Orientation.signs box27501_10_gram0_run32 0 0 1 7 (-128478980926250) true = box27501_10_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
