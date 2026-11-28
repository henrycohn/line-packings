module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_23_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (208036396068240, 208221114021707)))).map Grid.toRows)
def box27686_23_start : Option (Grid 12) := box27686_23_startRows.map Grid.ofRows
theorem box27686_23_start_eq : (some (angleStart row27686Pattern row27686Cuts (208036396068240, 208221114021707))) = box27686_23_start := by decide +kernel

def box27686_23_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_start.bind (run row27686Orientation.signs 3 0xb76243909140))).map Grid.toRows)
def box27686_23_gram0_run0 : Option (Grid 12) := box27686_23_gram0_run0Rows.map Grid.ofRows
theorem box27686_23_gram0_run0_eq : (box27686_23_start.bind (run row27686Orientation.signs 3 0xb76243909140)) = box27686_23_gram0_run0 := by decide +kernel

theorem box27686_23_gram0_run : box27686_23_start.bind (run row27686Orientation.signs 3 0xb76243909140) = box27686_23_gram0_run0 :=
  box27686_23_gram0_run0_eq

def box27686_23_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram0_run0 0 0 3 7 (18842292551389) false).map Grid.toRows)
def box27686_23_gram0_left : Option (Grid 12) := box27686_23_gram0_leftRows.map Grid.ofRows
theorem box27686_23_gram0_left_eq : splitChild? row27686Orientation.signs box27686_23_gram0_run0 0 0 3 7 (18842292551389) false = box27686_23_gram0_left := by decide +kernel

def box27686_23_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram0_run0 0 0 3 7 (18842292551389) true).map Grid.toRows)
def box27686_23_gram0_right : Option (Grid 12) := box27686_23_gram0_rightRows.map Grid.ofRows
theorem box27686_23_gram0_right_eq : splitChild? row27686Orientation.signs box27686_23_gram0_run0 0 0 3 7 (18842292551389) true = box27686_23_gram0_right := by decide +kernel

theorem box27686_23_gram1_run : box27686_23_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram0_left

def box27686_23_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram0_left 0 0 3 7 (-75847118183770) false).map Grid.toRows)
def box27686_23_gram1_left : Option (Grid 12) := box27686_23_gram1_leftRows.map Grid.ofRows
theorem box27686_23_gram1_left_eq : splitChild? row27686Orientation.signs box27686_23_gram0_left 0 0 3 7 (-75847118183770) false = box27686_23_gram1_left := by decide +kernel

def box27686_23_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram0_left 0 0 3 7 (-75847118183770) true).map Grid.toRows)
def box27686_23_gram1_right : Option (Grid 12) := box27686_23_gram1_rightRows.map Grid.ofRows
theorem box27686_23_gram1_right_eq : splitChild? row27686Orientation.signs box27686_23_gram0_left 0 0 3 7 (-75847118183770) true = box27686_23_gram1_right := by decide +kernel

theorem box27686_23_gram27_run : box27686_23_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1_right

def box27686_23_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1_right 0 0 1 7 (-117131468762085) false).map Grid.toRows)
def box27686_23_gram27_left : Option (Grid 12) := box27686_23_gram27_leftRows.map Grid.ofRows
theorem box27686_23_gram27_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1_right 0 0 1 7 (-117131468762085) false = box27686_23_gram27_left := by decide +kernel

def box27686_23_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1_right 0 0 1 7 (-117131468762085) true).map Grid.toRows)
def box27686_23_gram27_right : Option (Grid 12) := box27686_23_gram27_rightRows.map Grid.ofRows
theorem box27686_23_gram27_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1_right 0 0 1 7 (-117131468762085) true = box27686_23_gram27_right := by decide +kernel

def box27686_23_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram27_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_23_gram28_run0 : Option (Grid 12) := box27686_23_gram28_run0Rows.map Grid.ofRows
theorem box27686_23_gram28_run0_eq : (box27686_23_gram27_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_23_gram28_run0 := by decide +kernel

theorem box27686_23_gram28_run : box27686_23_gram27_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_23_gram28_run0 :=
  box27686_23_gram28_run0_eq

def box27686_23_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram28_run0 0 0 1 10 (117131468762084) false).map Grid.toRows)
def box27686_23_gram28_left : Option (Grid 12) := box27686_23_gram28_leftRows.map Grid.ofRows
theorem box27686_23_gram28_left_eq : splitChild? row27686Orientation.signs box27686_23_gram28_run0 0 0 1 10 (117131468762084) false = box27686_23_gram28_left := by decide +kernel

def box27686_23_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram28_run0 0 0 1 10 (117131468762084) true).map Grid.toRows)
def box27686_23_gram28_right : Option (Grid 12) := box27686_23_gram28_rightRows.map Grid.ofRows
theorem box27686_23_gram28_right_eq : splitChild? row27686Orientation.signs box27686_23_gram28_run0 0 0 1 10 (117131468762084) true = box27686_23_gram28_right := by decide +kernel

theorem box27686_23_gram112_run : box27686_23_gram28_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram28_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram28_right

def box27686_23_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram28_right 0 0 3 7 (-28502412816191) false).map Grid.toRows)
def box27686_23_gram112_left : Option (Grid 12) := box27686_23_gram112_leftRows.map Grid.ofRows
theorem box27686_23_gram112_left_eq : splitChild? row27686Orientation.signs box27686_23_gram28_right 0 0 3 7 (-28502412816191) false = box27686_23_gram112_left := by decide +kernel

def box27686_23_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram28_right 0 0 3 7 (-28502412816191) true).map Grid.toRows)
def box27686_23_gram112_right : Option (Grid 12) := box27686_23_gram112_rightRows.map Grid.ofRows
theorem box27686_23_gram112_right_eq : splitChild? row27686Orientation.signs box27686_23_gram28_right 0 0 3 7 (-28502412816191) true = box27686_23_gram112_right := by decide +kernel

theorem box27686_23_gram152_run : box27686_23_gram112_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram112_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram112_right

def box27686_23_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram112_right 0 0 1 10 (162676291391895) false).map Grid.toRows)
def box27686_23_gram152_left : Option (Grid 12) := box27686_23_gram152_leftRows.map Grid.ofRows
theorem box27686_23_gram152_left_eq : splitChild? row27686Orientation.signs box27686_23_gram112_right 0 0 1 10 (162676291391895) false = box27686_23_gram152_left := by decide +kernel

def box27686_23_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram112_right 0 0 1 10 (162676291391895) true).map Grid.toRows)
def box27686_23_gram152_right : Option (Grid 12) := box27686_23_gram152_rightRows.map Grid.ofRows
theorem box27686_23_gram152_right_eq : splitChild? row27686Orientation.signs box27686_23_gram112_right 0 0 1 10 (162676291391895) true = box27686_23_gram152_right := by decide +kernel

theorem box27686_23_gram153_run : box27686_23_gram152_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram152_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram152_left

def box27686_23_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram152_left 0 0 1 7 (-161982111987531) false).map Grid.toRows)
def box27686_23_gram153_left : Option (Grid 12) := box27686_23_gram153_leftRows.map Grid.ofRows
theorem box27686_23_gram153_left_eq : splitChild? row27686Orientation.signs box27686_23_gram152_left 0 0 1 7 (-161982111987531) false = box27686_23_gram153_left := by decide +kernel

def box27686_23_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram152_left 0 0 1 7 (-161982111987531) true).map Grid.toRows)
def box27686_23_gram153_right : Option (Grid 12) := box27686_23_gram153_rightRows.map Grid.ofRows
theorem box27686_23_gram153_right_eq : splitChild? row27686Orientation.signs box27686_23_gram152_left 0 0 1 7 (-161982111987531) true = box27686_23_gram153_right := by decide +kernel

def box27686_23_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram153_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_23_gram155_run0 : Option (Grid 12) := box27686_23_gram155_run0Rows.map Grid.ofRows
theorem box27686_23_gram155_run0_eq : (box27686_23_gram153_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram155_run0 := by decide +kernel

theorem box27686_23_gram155_run : box27686_23_gram153_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram155_run0 :=
  box27686_23_gram155_run0_eq

def box27686_23_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram155_run0 0 0 3 7 (-4830060132401) false).map Grid.toRows)
def box27686_23_gram155_left : Option (Grid 12) := box27686_23_gram155_leftRows.map Grid.ofRows
theorem box27686_23_gram155_left_eq : splitChild? row27686Orientation.signs box27686_23_gram155_run0 0 0 3 7 (-4830060132401) false = box27686_23_gram155_left := by decide +kernel

def box27686_23_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram155_run0 0 0 3 7 (-4830060132401) true).map Grid.toRows)
def box27686_23_gram155_right : Option (Grid 12) := box27686_23_gram155_rightRows.map Grid.ofRows
theorem box27686_23_gram155_right_eq : splitChild? row27686Orientation.signs box27686_23_gram155_run0 0 0 3 7 (-4830060132401) true = box27686_23_gram155_right := by decide +kernel

theorem box27686_23_gram156_run : box27686_23_gram155_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram155_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram155_left

def box27686_23_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram155_left 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram156_left : Option (Grid 12) := box27686_23_gram156_leftRows.map Grid.ofRows
theorem box27686_23_gram156_left_eq : splitChild? row27686Orientation.signs box27686_23_gram155_left 0 0 1 10 (139903880076989) false = box27686_23_gram156_left := by decide +kernel

def box27686_23_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram155_left 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram156_right : Option (Grid 12) := box27686_23_gram156_rightRows.map Grid.ofRows
theorem box27686_23_gram156_right_eq : splitChild? row27686Orientation.signs box27686_23_gram155_left 0 0 1 10 (139903880076989) true = box27686_23_gram156_right := by decide +kernel

theorem box27686_23_gram277_run : box27686_23_gram27_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram27_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram27_right

def box27686_23_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram27_right 0 0 1 10 (117131468762084) false).map Grid.toRows)
def box27686_23_gram277_left : Option (Grid 12) := box27686_23_gram277_leftRows.map Grid.ofRows
theorem box27686_23_gram277_left_eq : splitChild? row27686Orientation.signs box27686_23_gram27_right 0 0 1 10 (117131468762084) false = box27686_23_gram277_left := by decide +kernel

def box27686_23_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram27_right 0 0 1 10 (117131468762084) true).map Grid.toRows)
def box27686_23_gram277_right : Option (Grid 12) := box27686_23_gram277_rightRows.map Grid.ofRows
theorem box27686_23_gram277_right_eq : splitChild? row27686Orientation.signs box27686_23_gram27_right 0 0 1 10 (117131468762084) true = box27686_23_gram277_right := by decide +kernel

theorem box27686_23_gram278_run : box27686_23_gram277_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram277_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram277_left

def box27686_23_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram277_left 0 0 3 7 (-28502412816191) false).map Grid.toRows)
def box27686_23_gram278_left : Option (Grid 12) := box27686_23_gram278_leftRows.map Grid.ofRows
theorem box27686_23_gram278_left_eq : splitChild? row27686Orientation.signs box27686_23_gram277_left 0 0 3 7 (-28502412816191) false = box27686_23_gram278_left := by decide +kernel

def box27686_23_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram277_left 0 0 3 7 (-28502412816191) true).map Grid.toRows)
def box27686_23_gram278_right : Option (Grid 12) := box27686_23_gram278_rightRows.map Grid.ofRows
theorem box27686_23_gram278_right_eq : splitChild? row27686Orientation.signs box27686_23_gram277_left 0 0 3 7 (-28502412816191) true = box27686_23_gram278_right := by decide +kernel

theorem box27686_23_gram314_run : box27686_23_gram278_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram278_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram278_right

def box27686_23_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram278_right 0 0 1 7 (-71586646132274) false).map Grid.toRows)
def box27686_23_gram314_left : Option (Grid 12) := box27686_23_gram314_leftRows.map Grid.ofRows
theorem box27686_23_gram314_left_eq : splitChild? row27686Orientation.signs box27686_23_gram278_right 0 0 1 7 (-71586646132274) false = box27686_23_gram314_left := by decide +kernel

def box27686_23_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram278_right 0 0 1 7 (-71586646132274) true).map Grid.toRows)
def box27686_23_gram314_right : Option (Grid 12) := box27686_23_gram314_rightRows.map Grid.ofRows
theorem box27686_23_gram314_right_eq : splitChild? row27686Orientation.signs box27686_23_gram278_right 0 0 1 7 (-71586646132274) true = box27686_23_gram314_right := by decide +kernel

theorem box27686_23_gram315_run : box27686_23_gram314_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram314_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram314_left

def box27686_23_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram314_left 0 0 1 10 (71586646132273) false).map Grid.toRows)
def box27686_23_gram315_left : Option (Grid 12) := box27686_23_gram315_leftRows.map Grid.ofRows
theorem box27686_23_gram315_left_eq : splitChild? row27686Orientation.signs box27686_23_gram314_left 0 0 1 10 (71586646132273) false = box27686_23_gram315_left := by decide +kernel

def box27686_23_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram314_left 0 0 1 10 (71586646132273) true).map Grid.toRows)
def box27686_23_gram315_right : Option (Grid 12) := box27686_23_gram315_rightRows.map Grid.ofRows
theorem box27686_23_gram315_right_eq : splitChild? row27686Orientation.signs box27686_23_gram314_left 0 0 1 10 (71586646132273) true = box27686_23_gram315_right := by decide +kernel

theorem box27686_23_gram333_run : box27686_23_gram315_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram315_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram315_right

def box27686_23_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram315_right 0 0 3 7 (-4830060132401) false).map Grid.toRows)
def box27686_23_gram333_left : Option (Grid 12) := box27686_23_gram333_leftRows.map Grid.ofRows
theorem box27686_23_gram333_left_eq : splitChild? row27686Orientation.signs box27686_23_gram315_right 0 0 3 7 (-4830060132401) false = box27686_23_gram333_left := by decide +kernel

def box27686_23_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram315_right 0 0 3 7 (-4830060132401) true).map Grid.toRows)
def box27686_23_gram333_right : Option (Grid 12) := box27686_23_gram333_rightRows.map Grid.ofRows
theorem box27686_23_gram333_right_eq : splitChild? row27686Orientation.signs box27686_23_gram315_right 0 0 3 7 (-4830060132401) true = box27686_23_gram333_right := by decide +kernel

def box27686_23_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram314_right.bind (run row27686Orientation.signs 4 0x2130327070327031))).map Grid.toRows)
def box27686_23_gram378_run0 : Option (Grid 12) := box27686_23_gram378_run0Rows.map Grid.ofRows
theorem box27686_23_gram378_run0_eq : (box27686_23_gram314_right.bind (run row27686Orientation.signs 4 0x2130327070327031)) = box27686_23_gram378_run0 := by decide +kernel

theorem box27686_23_gram378_run : box27686_23_gram314_right.bind (run row27686Orientation.signs 4 0x2130327070327031) = box27686_23_gram378_run0 :=
  box27686_23_gram378_run0_eq

def box27686_23_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram378_run0 0 0 1 10 (71586646132273) false).map Grid.toRows)
def box27686_23_gram378_left : Option (Grid 12) := box27686_23_gram378_leftRows.map Grid.ofRows
theorem box27686_23_gram378_left_eq : splitChild? row27686Orientation.signs box27686_23_gram378_run0 0 0 1 10 (71586646132273) false = box27686_23_gram378_left := by decide +kernel

def box27686_23_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram378_run0 0 0 1 10 (71586646132273) true).map Grid.toRows)
def box27686_23_gram378_right : Option (Grid 12) := box27686_23_gram378_rightRows.map Grid.ofRows
theorem box27686_23_gram378_right_eq : splitChild? row27686Orientation.signs box27686_23_gram378_run0 0 0 1 10 (71586646132273) true = box27686_23_gram378_right := by decide +kernel

theorem box27686_23_gram394_run : box27686_23_gram378_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram378_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram378_right

def box27686_23_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram378_right 0 0 3 7 (-4830060132401) false).map Grid.toRows)
def box27686_23_gram394_left : Option (Grid 12) := box27686_23_gram394_leftRows.map Grid.ofRows
theorem box27686_23_gram394_left_eq : splitChild? row27686Orientation.signs box27686_23_gram378_right 0 0 3 7 (-4830060132401) false = box27686_23_gram394_left := by decide +kernel

def box27686_23_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram378_right 0 0 3 7 (-4830060132401) true).map Grid.toRows)
def box27686_23_gram394_right : Option (Grid 12) := box27686_23_gram394_rightRows.map Grid.ofRows
theorem box27686_23_gram394_right_eq : splitChild? row27686Orientation.signs box27686_23_gram378_right 0 0 3 7 (-4830060132401) true = box27686_23_gram394_right := by decide +kernel

def box27686_23_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram394_right.bind (run row27686Orientation.signs 3 0x217332102173))).map Grid.toRows)
def box27686_23_gram412_run0 : Option (Grid 12) := box27686_23_gram412_run0Rows.map Grid.ofRows
theorem box27686_23_gram412_run0_eq : (box27686_23_gram394_right.bind (run row27686Orientation.signs 3 0x217332102173)) = box27686_23_gram412_run0 := by decide +kernel

theorem box27686_23_gram412_run : box27686_23_gram394_right.bind (run row27686Orientation.signs 3 0x217332102173) = box27686_23_gram412_run0 :=
  box27686_23_gram412_run0_eq

def box27686_23_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram412_run0 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram412_left : Option (Grid 12) := box27686_23_gram412_leftRows.map Grid.ofRows
theorem box27686_23_gram412_left_eq : splitChild? row27686Orientation.signs box27686_23_gram412_run0 0 0 1 7 (-48814234817368) false = box27686_23_gram412_left := by decide +kernel

def box27686_23_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram412_run0 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram412_right : Option (Grid 12) := box27686_23_gram412_rightRows.map Grid.ofRows
theorem box27686_23_gram412_right_eq : splitChild? row27686Orientation.signs box27686_23_gram412_run0 0 0 1 7 (-48814234817368) true = box27686_23_gram412_right := by decide +kernel

def box27686_23_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram412_left.bind (run row27686Orientation.signs 19 0x92302130321021732130321021732130321021732130321021732130321087a3a37170312130))).map Grid.toRows)
def box27686_23_gram413_run0 : Option (Grid 12) := box27686_23_gram413_run0Rows.map Grid.ofRows
theorem box27686_23_gram413_run0_eq : (box27686_23_gram412_left.bind (run row27686Orientation.signs 19 0x92302130321021732130321021732130321021732130321021732130321087a3a37170312130)) = box27686_23_gram413_run0 := by decide +kernel

theorem box27686_23_gram413_run : box27686_23_gram412_left.bind (run row27686Orientation.signs 19 0x92302130321021732130321021732130321021732130321021732130321087a3a37170312130) = box27686_23_gram413_run0 :=
  box27686_23_gram413_run0_eq

def box27686_23_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram413_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
def box27686_23_gram413_left : Option (Grid 12) := box27686_23_gram413_leftRows.map Grid.ofRows
theorem box27686_23_gram413_left_eq : splitChild? row27686Orientation.signs box27686_23_gram413_run0 0 0 1 10 (94359057447178) false = box27686_23_gram413_left := by decide +kernel

def box27686_23_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram413_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
def box27686_23_gram413_right : Option (Grid 12) := box27686_23_gram413_rightRows.map Grid.ofRows
theorem box27686_23_gram413_right_eq : splitChild? row27686Orientation.signs box27686_23_gram413_run0 0 0 1 10 (94359057447178) true = box27686_23_gram413_right := by decide +kernel

theorem box27686_23_gram435_run : box27686_23_gram277_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram277_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram277_right

def box27686_23_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram277_right 0 0 3 7 (-28502412816191) false).map Grid.toRows)
def box27686_23_gram435_left : Option (Grid 12) := box27686_23_gram435_leftRows.map Grid.ofRows
theorem box27686_23_gram435_left_eq : splitChild? row27686Orientation.signs box27686_23_gram277_right 0 0 3 7 (-28502412816191) false = box27686_23_gram435_left := by decide +kernel

def box27686_23_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram277_right 0 0 3 7 (-28502412816191) true).map Grid.toRows)
def box27686_23_gram435_right : Option (Grid 12) := box27686_23_gram435_rightRows.map Grid.ofRows
theorem box27686_23_gram435_right_eq : splitChild? row27686Orientation.signs box27686_23_gram277_right 0 0 3 7 (-28502412816191) true = box27686_23_gram435_right := by decide +kernel

def box27686_23_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram435_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
def box27686_23_gram436_run0 : Option (Grid 12) := box27686_23_gram436_run0Rows.map Grid.ofRows
theorem box27686_23_gram436_run0_eq : (box27686_23_gram435_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_23_gram436_run0 := by decide +kernel

theorem box27686_23_gram436_run : box27686_23_gram435_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_23_gram436_run0 :=
  box27686_23_gram436_run0_eq

def box27686_23_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram436_run0 0 0 1 10 (158752224001472) false).map Grid.toRows)
def box27686_23_gram436_left : Option (Grid 12) := box27686_23_gram436_leftRows.map Grid.ofRows
theorem box27686_23_gram436_left_eq : splitChild? row27686Orientation.signs box27686_23_gram436_run0 0 0 1 10 (158752224001472) false = box27686_23_gram436_left := by decide +kernel

def box27686_23_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram436_run0 0 0 1 10 (158752224001472) true).map Grid.toRows)
def box27686_23_gram436_right : Option (Grid 12) := box27686_23_gram436_rightRows.map Grid.ofRows
theorem box27686_23_gram436_right_eq : splitChild? row27686Orientation.signs box27686_23_gram436_run0 0 0 1 10 (158752224001472) true = box27686_23_gram436_right := by decide +kernel

theorem box27686_23_gram437_run : box27686_23_gram436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram436_left

def box27686_23_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram436_left 0 0 1 7 (-77855027062358) false).map Grid.toRows)
def box27686_23_gram437_left : Option (Grid 12) := box27686_23_gram437_leftRows.map Grid.ofRows
theorem box27686_23_gram437_left_eq : splitChild? row27686Orientation.signs box27686_23_gram436_left 0 0 1 7 (-77855027062358) false = box27686_23_gram437_left := by decide +kernel

def box27686_23_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram436_left 0 0 1 7 (-77855027062358) true).map Grid.toRows)
def box27686_23_gram437_right : Option (Grid 12) := box27686_23_gram437_rightRows.map Grid.ofRows
theorem box27686_23_gram437_right_eq : splitChild? row27686Orientation.signs box27686_23_gram436_left 0 0 1 7 (-77855027062358) true = box27686_23_gram437_right := by decide +kernel

theorem box27686_23_gram475_run : box27686_23_gram435_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram435_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram435_right

def box27686_23_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram435_right 0 0 1 7 (-71586646132274) false).map Grid.toRows)
def box27686_23_gram475_left : Option (Grid 12) := box27686_23_gram475_leftRows.map Grid.ofRows
theorem box27686_23_gram475_left_eq : splitChild? row27686Orientation.signs box27686_23_gram435_right 0 0 1 7 (-71586646132274) false = box27686_23_gram475_left := by decide +kernel

def box27686_23_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram435_right 0 0 1 7 (-71586646132274) true).map Grid.toRows)
def box27686_23_gram475_right : Option (Grid 12) := box27686_23_gram475_rightRows.map Grid.ofRows
theorem box27686_23_gram475_right_eq : splitChild? row27686Orientation.signs box27686_23_gram435_right 0 0 1 7 (-71586646132274) true = box27686_23_gram475_right := by decide +kernel

theorem box27686_23_gram476_run : box27686_23_gram475_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram475_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram475_left

def box27686_23_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram475_left 0 0 1 10 (162676291391895) false).map Grid.toRows)
def box27686_23_gram476_left : Option (Grid 12) := box27686_23_gram476_leftRows.map Grid.ofRows
theorem box27686_23_gram476_left_eq : splitChild? row27686Orientation.signs box27686_23_gram475_left 0 0 1 10 (162676291391895) false = box27686_23_gram476_left := by decide +kernel

def box27686_23_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram475_left 0 0 1 10 (162676291391895) true).map Grid.toRows)
def box27686_23_gram476_right : Option (Grid 12) := box27686_23_gram476_rightRows.map Grid.ofRows
theorem box27686_23_gram476_right_eq : splitChild? row27686Orientation.signs box27686_23_gram475_left 0 0 1 10 (162676291391895) true = box27686_23_gram476_right := by decide +kernel

def box27686_23_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram476_left.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
def box27686_23_gram477_run0 : Option (Grid 12) := box27686_23_gram477_run0Rows.map Grid.ofRows
theorem box27686_23_gram477_run0_eq : (box27686_23_gram476_left.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_23_gram477_run0 := by decide +kernel

theorem box27686_23_gram477_run : box27686_23_gram476_left.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_23_gram477_run0 :=
  box27686_23_gram477_run0_eq

def box27686_23_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram477_run0 0 0 3 7 (-4830060132401) false).map Grid.toRows)
def box27686_23_gram477_left : Option (Grid 12) := box27686_23_gram477_leftRows.map Grid.ofRows
theorem box27686_23_gram477_left_eq : splitChild? row27686Orientation.signs box27686_23_gram477_run0 0 0 3 7 (-4830060132401) false = box27686_23_gram477_left := by decide +kernel

def box27686_23_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram477_run0 0 0 3 7 (-4830060132401) true).map Grid.toRows)
def box27686_23_gram477_right : Option (Grid 12) := box27686_23_gram477_rightRows.map Grid.ofRows
theorem box27686_23_gram477_right_eq : splitChild? row27686Orientation.signs box27686_23_gram477_run0 0 0 3 7 (-4830060132401) true = box27686_23_gram477_right := by decide +kernel

def box27686_23_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram477_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_23_gram478_run0 : Option (Grid 12) := box27686_23_gram478_run0Rows.map Grid.ofRows
theorem box27686_23_gram478_run0_eq : (box27686_23_gram477_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_23_gram478_run0 := by decide +kernel

theorem box27686_23_gram478_run : box27686_23_gram477_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_23_gram478_run0 :=
  box27686_23_gram478_run0_eq

def box27686_23_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram478_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
def box27686_23_gram478_left : Option (Grid 12) := box27686_23_gram478_leftRows.map Grid.ofRows
theorem box27686_23_gram478_left_eq : splitChild? row27686Orientation.signs box27686_23_gram478_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram478_left := by decide +kernel

def box27686_23_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram478_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
def box27686_23_gram478_right : Option (Grid 12) := box27686_23_gram478_rightRows.map Grid.ofRows
theorem box27686_23_gram478_right_eq : splitChild? row27686Orientation.signs box27686_23_gram478_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram478_right := by decide +kernel

def box27686_23_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram478_left.bind (run row27686Orientation.signs 6 0x91409541a931403191434371))).map Grid.toRows)
def box27686_23_gram479_run0 : Option (Grid 12) := box27686_23_gram479_run0Rows.map Grid.ofRows
theorem box27686_23_gram479_run0_eq : (box27686_23_gram478_left.bind (run row27686Orientation.signs 6 0x91409541a931403191434371)) = box27686_23_gram479_run0 := by decide +kernel

theorem box27686_23_gram479_run : box27686_23_gram478_left.bind (run row27686Orientation.signs 6 0x91409541a931403191434371) = box27686_23_gram479_run0 :=
  box27686_23_gram479_run0_eq

def box27686_23_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram479_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram479_left : Option (Grid 12) := box27686_23_gram479_leftRows.map Grid.ofRows
theorem box27686_23_gram479_left_eq : splitChild? row27686Orientation.signs box27686_23_gram479_run0 0 0 1 10 (139903880076989) false = box27686_23_gram479_left := by decide +kernel

def box27686_23_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram479_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram479_right : Option (Grid 12) := box27686_23_gram479_rightRows.map Grid.ofRows
theorem box27686_23_gram479_right_eq : splitChild? row27686Orientation.signs box27686_23_gram479_run0 0 0 1 10 (139903880076989) true = box27686_23_gram479_right := by decide +kernel

theorem box27686_23_gram501_run : box27686_23_gram479_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram479_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram479_right

def box27686_23_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram479_right 0 0 3 7 (-16666236474296) false).map Grid.toRows)
def box27686_23_gram501_left : Option (Grid 12) := box27686_23_gram501_leftRows.map Grid.ofRows
theorem box27686_23_gram501_left_eq : splitChild? row27686Orientation.signs box27686_23_gram479_right 0 0 3 7 (-16666236474296) false = box27686_23_gram501_left := by decide +kernel

def box27686_23_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram479_right 0 0 3 7 (-16666236474296) true).map Grid.toRows)
def box27686_23_gram501_right : Option (Grid 12) := box27686_23_gram501_rightRows.map Grid.ofRows
theorem box27686_23_gram501_right_eq : splitChild? row27686Orientation.signs box27686_23_gram479_right 0 0 3 7 (-16666236474296) true = box27686_23_gram501_right := by decide +kernel

def box27686_23_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram478_right.bind (run row27686Orientation.signs 8 0x9230a9419541327043a7a471a3717031))).map Grid.toRows)
def box27686_23_gram532_run0 : Option (Grid 12) := box27686_23_gram532_run0Rows.map Grid.ofRows
theorem box27686_23_gram532_run0_eq : (box27686_23_gram478_right.bind (run row27686Orientation.signs 8 0x9230a9419541327043a7a471a3717031)) = box27686_23_gram532_run0 := by decide +kernel

theorem box27686_23_gram532_run : box27686_23_gram478_right.bind (run row27686Orientation.signs 8 0x9230a9419541327043a7a471a3717031) = box27686_23_gram532_run0 :=
  box27686_23_gram532_run0_eq

def box27686_23_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram532_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram532_left : Option (Grid 12) := box27686_23_gram532_leftRows.map Grid.ofRows
theorem box27686_23_gram532_left_eq : splitChild? row27686Orientation.signs box27686_23_gram532_run0 0 0 1 10 (139903880076989) false = box27686_23_gram532_left := by decide +kernel

def box27686_23_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram532_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram532_right : Option (Grid 12) := box27686_23_gram532_rightRows.map Grid.ofRows
theorem box27686_23_gram532_right_eq : splitChild? row27686Orientation.signs box27686_23_gram532_run0 0 0 1 10 (139903880076989) true = box27686_23_gram532_right := by decide +kernel

theorem box27686_23_gram533_run : box27686_23_gram532_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram532_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram532_left

def box27686_23_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram532_left 0 0 3 7 (-16666236474296) false).map Grid.toRows)
def box27686_23_gram533_left : Option (Grid 12) := box27686_23_gram533_leftRows.map Grid.ofRows
theorem box27686_23_gram533_left_eq : splitChild? row27686Orientation.signs box27686_23_gram532_left 0 0 3 7 (-16666236474296) false = box27686_23_gram533_left := by decide +kernel

def box27686_23_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram532_left 0 0 3 7 (-16666236474296) true).map Grid.toRows)
def box27686_23_gram533_right : Option (Grid 12) := box27686_23_gram533_rightRows.map Grid.ofRows
theorem box27686_23_gram533_right_eq : splitChild? row27686Orientation.signs box27686_23_gram532_left 0 0 3 7 (-16666236474296) true = box27686_23_gram533_right := by decide +kernel

theorem box27686_23_gram593_run : box27686_23_gram477_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram477_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram477_right

def box27686_23_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram477_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
def box27686_23_gram593_left : Option (Grid 12) := box27686_23_gram593_leftRows.map Grid.ofRows
theorem box27686_23_gram593_left_eq : splitChild? row27686Orientation.signs box27686_23_gram477_right 0 0 1 7 (-94359057447180) false = box27686_23_gram593_left := by decide +kernel

def box27686_23_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram477_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
def box27686_23_gram593_right : Option (Grid 12) := box27686_23_gram593_rightRows.map Grid.ofRows
theorem box27686_23_gram593_right_eq : splitChild? row27686Orientation.signs box27686_23_gram477_right 0 0 1 7 (-94359057447180) true = box27686_23_gram593_right := by decide +kernel

def box27686_23_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram593_left.bind (run row27686Orientation.signs 5 0x91434371954143755471))).map Grid.toRows)
def box27686_23_gram594_run0 : Option (Grid 12) := box27686_23_gram594_run0Rows.map Grid.ofRows
theorem box27686_23_gram594_run0_eq : (box27686_23_gram593_left.bind (run row27686Orientation.signs 5 0x91434371954143755471)) = box27686_23_gram594_run0 := by decide +kernel

theorem box27686_23_gram594_run : box27686_23_gram593_left.bind (run row27686Orientation.signs 5 0x91434371954143755471) = box27686_23_gram594_run0 :=
  box27686_23_gram594_run0_eq

def box27686_23_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram594_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram594_left : Option (Grid 12) := box27686_23_gram594_leftRows.map Grid.ofRows
theorem box27686_23_gram594_left_eq : splitChild? row27686Orientation.signs box27686_23_gram594_run0 0 0 1 10 (139903880076989) false = box27686_23_gram594_left := by decide +kernel

def box27686_23_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram594_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram594_right : Option (Grid 12) := box27686_23_gram594_rightRows.map Grid.ofRows
theorem box27686_23_gram594_right_eq : splitChild? row27686Orientation.signs box27686_23_gram594_run0 0 0 1 10 (139903880076989) true = box27686_23_gram594_right := by decide +kernel

def box27686_23_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram594_right.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
def box27686_23_gram612_run0 : Option (Grid 12) := box27686_23_gram612_run0Rows.map Grid.ofRows
theorem box27686_23_gram612_run0_eq : (box27686_23_gram594_right.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_23_gram612_run0 := by decide +kernel

theorem box27686_23_gram612_run : box27686_23_gram594_right.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_23_gram612_run0 :=
  box27686_23_gram612_run0_eq

def box27686_23_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram612_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
def box27686_23_gram612_left : Option (Grid 12) := box27686_23_gram612_leftRows.map Grid.ofRows
theorem box27686_23_gram612_left_eq : splitChild? row27686Orientation.signs box27686_23_gram612_run0 0 0 3 7 (7006116209494) false = box27686_23_gram612_left := by decide +kernel

def box27686_23_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram612_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
def box27686_23_gram612_right : Option (Grid 12) := box27686_23_gram612_rightRows.map Grid.ofRows
theorem box27686_23_gram612_right_eq : splitChild? row27686Orientation.signs box27686_23_gram612_run0 0 0 3 7 (7006116209494) true = box27686_23_gram612_right := by decide +kernel

def box27686_23_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram593_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471))).map Grid.toRows)
def box27686_23_gram647_run0 : Option (Grid 12) := box27686_23_gram647_run0Rows.map Grid.ofRows
theorem box27686_23_gram647_run0_eq : (box27686_23_gram593_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471)) = box27686_23_gram647_run0 := by decide +kernel

theorem box27686_23_gram647_run : box27686_23_gram593_right.bind (run row27686Orientation.signs 7 0x923095413270437575a1a4715471) = box27686_23_gram647_run0 :=
  box27686_23_gram647_run0_eq

def box27686_23_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram647_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram647_left : Option (Grid 12) := box27686_23_gram647_leftRows.map Grid.ofRows
theorem box27686_23_gram647_left_eq : splitChild? row27686Orientation.signs box27686_23_gram647_run0 0 0 1 10 (139903880076989) false = box27686_23_gram647_left := by decide +kernel

def box27686_23_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram647_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram647_right : Option (Grid 12) := box27686_23_gram647_rightRows.map Grid.ofRows
theorem box27686_23_gram647_right_eq : splitChild? row27686Orientation.signs box27686_23_gram647_run0 0 0 1 10 (139903880076989) true = box27686_23_gram647_right := by decide +kernel

def box27686_23_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram647_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
def box27686_23_gram648_run0 : Option (Grid 12) := box27686_23_gram648_run0Rows.map Grid.ofRows
theorem box27686_23_gram648_run0_eq : (box27686_23_gram647_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_23_gram648_run0 := by decide +kernel

theorem box27686_23_gram648_run : box27686_23_gram647_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_23_gram648_run0 :=
  box27686_23_gram648_run0_eq

def box27686_23_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram648_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
def box27686_23_gram648_left : Option (Grid 12) := box27686_23_gram648_leftRows.map Grid.ofRows
theorem box27686_23_gram648_left_eq : splitChild? row27686Orientation.signs box27686_23_gram648_run0 0 0 3 7 (7006116209494) false = box27686_23_gram648_left := by decide +kernel

def box27686_23_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram648_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
def box27686_23_gram648_right : Option (Grid 12) := box27686_23_gram648_rightRows.map Grid.ofRows
theorem box27686_23_gram648_right_eq : splitChild? row27686Orientation.signs box27686_23_gram648_run0 0 0 3 7 (7006116209494) true = box27686_23_gram648_right := by decide +kernel

def box27686_23_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram647_right.bind (run row27686Orientation.signs 3 0x87a1a471a931))).map Grid.toRows)
def box27686_23_gram675_run0 : Option (Grid 12) := box27686_23_gram675_run0Rows.map Grid.ofRows
theorem box27686_23_gram675_run0_eq : (box27686_23_gram647_right.bind (run row27686Orientation.signs 3 0x87a1a471a931)) = box27686_23_gram675_run0 := by decide +kernel

theorem box27686_23_gram675_run : box27686_23_gram647_right.bind (run row27686Orientation.signs 3 0x87a1a471a931) = box27686_23_gram675_run0 :=
  box27686_23_gram675_run0_eq

def box27686_23_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram675_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
def box27686_23_gram675_left : Option (Grid 12) := box27686_23_gram675_leftRows.map Grid.ofRows
theorem box27686_23_gram675_left_eq : splitChild? row27686Orientation.signs box27686_23_gram675_run0 0 0 3 7 (7006116209494) false = box27686_23_gram675_left := by decide +kernel

def box27686_23_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram675_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
def box27686_23_gram675_right : Option (Grid 12) := box27686_23_gram675_rightRows.map Grid.ofRows
theorem box27686_23_gram675_right_eq : splitChild? row27686Orientation.signs box27686_23_gram675_run0 0 0 3 7 (7006116209494) true = box27686_23_gram675_right := by decide +kernel

def box27686_23_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram475_right.bind (run row27686Orientation.signs 4 0x32707032a1737031))).map Grid.toRows)
def box27686_23_gram715_run0 : Option (Grid 12) := box27686_23_gram715_run0Rows.map Grid.ofRows
theorem box27686_23_gram715_run0_eq : (box27686_23_gram475_right.bind (run row27686Orientation.signs 4 0x32707032a1737031)) = box27686_23_gram715_run0 := by decide +kernel

theorem box27686_23_gram715_run : box27686_23_gram475_right.bind (run row27686Orientation.signs 4 0x32707032a1737031) = box27686_23_gram715_run0 :=
  box27686_23_gram715_run0_eq

def box27686_23_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram715_run0 0 0 1 10 (146739735047999) false).map Grid.toRows)
def box27686_23_gram715_left : Option (Grid 12) := box27686_23_gram715_leftRows.map Grid.ofRows
theorem box27686_23_gram715_left_eq : splitChild? row27686Orientation.signs box27686_23_gram715_run0 0 0 1 10 (146739735047999) false = box27686_23_gram715_left := by decide +kernel

def box27686_23_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram715_run0 0 0 1 10 (146739735047999) true).map Grid.toRows)
def box27686_23_gram715_right : Option (Grid 12) := box27686_23_gram715_rightRows.map Grid.ofRows
theorem box27686_23_gram715_right_eq : splitChild? row27686Orientation.signs box27686_23_gram715_run0 0 0 1 10 (146739735047999) true = box27686_23_gram715_right := by decide +kernel

theorem box27686_23_gram716_run : box27686_23_gram715_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram715_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram715_left

def box27686_23_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram715_left 0 0 3 7 (-4830060132401) false).map Grid.toRows)
def box27686_23_gram716_left : Option (Grid 12) := box27686_23_gram716_leftRows.map Grid.ofRows
theorem box27686_23_gram716_left_eq : splitChild? row27686Orientation.signs box27686_23_gram715_left 0 0 3 7 (-4830060132401) false = box27686_23_gram716_left := by decide +kernel

def box27686_23_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram715_left 0 0 3 7 (-4830060132401) true).map Grid.toRows)
def box27686_23_gram716_right : Option (Grid 12) := box27686_23_gram716_rightRows.map Grid.ofRows
theorem box27686_23_gram716_right_eq : splitChild? row27686Orientation.signs box27686_23_gram715_left 0 0 3 7 (-4830060132401) true = box27686_23_gram716_right := by decide +kernel

def box27686_23_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram716_left.bind (run row27686Orientation.signs 21 0x2173713275a1213063203210a9742173a47121303210217321303210213075a321736072973170313270))).map Grid.toRows)
def box27686_23_gram717_run0 : Option (Grid 12) := box27686_23_gram717_run0Rows.map Grid.ofRows
theorem box27686_23_gram717_run0_eq : (box27686_23_gram716_left.bind (run row27686Orientation.signs 21 0x2173713275a1213063203210a9742173a47121303210217321303210213075a321736072973170313270)) = box27686_23_gram717_run0 := by decide +kernel

theorem box27686_23_gram717_run : box27686_23_gram716_left.bind (run row27686Orientation.signs 21 0x2173713275a1213063203210a9742173a47121303210217321303210213075a321736072973170313270) = box27686_23_gram717_run0 :=
  box27686_23_gram717_run0_eq

def box27686_23_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram717_run0 0 0 1 10 (131935601905041) false).map Grid.toRows)
def box27686_23_gram717_left : Option (Grid 12) := box27686_23_gram717_leftRows.map Grid.ofRows
theorem box27686_23_gram717_left_eq : splitChild? row27686Orientation.signs box27686_23_gram717_run0 0 0 1 10 (131935601905041) false = box27686_23_gram717_left := by decide +kernel

def box27686_23_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram717_run0 0 0 1 10 (131935601905041) true).map Grid.toRows)
def box27686_23_gram717_right : Option (Grid 12) := box27686_23_gram717_rightRows.map Grid.ofRows
theorem box27686_23_gram717_right_eq : splitChild? row27686Orientation.signs box27686_23_gram717_run0 0 0 1 10 (131935601905041) true = box27686_23_gram717_right := by decide +kernel

theorem box27686_23_gram736_run : box27686_23_gram716_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram716_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram716_right

def box27686_23_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram716_right 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram736_left : Option (Grid 12) := box27686_23_gram736_leftRows.map Grid.ofRows
theorem box27686_23_gram736_left_eq : splitChild? row27686Orientation.signs box27686_23_gram716_right 0 0 1 7 (-48814234817368) false = box27686_23_gram736_left := by decide +kernel

def box27686_23_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram716_right 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram736_right : Option (Grid 12) := box27686_23_gram736_rightRows.map Grid.ofRows
theorem box27686_23_gram736_right_eq : splitChild? row27686Orientation.signs box27686_23_gram716_right 0 0 1 7 (-48814234817368) true = box27686_23_gram736_right := by decide +kernel

def box27686_23_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram736_left.bind (run row27686Orientation.signs 26 0x6372213032102173213032102173213032102173a931503192302130321021739143537143712130321043a7217375a1a471a371))).map Grid.toRows)
def box27686_23_gram737_run0 : Option (Grid 12) := box27686_23_gram737_run0Rows.map Grid.ofRows
theorem box27686_23_gram737_run0_eq : (box27686_23_gram736_left.bind (run row27686Orientation.signs 26 0x6372213032102173213032102173213032102173a931503192302130321021739143537143712130321043a7217375a1a471a371)) = box27686_23_gram737_run0 := by decide +kernel

theorem box27686_23_gram737_run : box27686_23_gram736_left.bind (run row27686Orientation.signs 26 0x6372213032102173213032102173213032102173a931503192302130321021739143537143712130321043a7217375a1a471a371) = box27686_23_gram737_run0 :=
  box27686_23_gram737_run0_eq

def box27686_23_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram737_run0 0 0 1 10 (131935601905041) false).map Grid.toRows)
def box27686_23_gram737_left : Option (Grid 12) := box27686_23_gram737_leftRows.map Grid.ofRows
theorem box27686_23_gram737_left_eq : splitChild? row27686Orientation.signs box27686_23_gram737_run0 0 0 1 10 (131935601905041) false = box27686_23_gram737_left := by decide +kernel

def box27686_23_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram737_run0 0 0 1 10 (131935601905041) true).map Grid.toRows)
def box27686_23_gram737_right : Option (Grid 12) := box27686_23_gram737_rightRows.map Grid.ofRows
theorem box27686_23_gram737_right_eq : splitChild? row27686Orientation.signs box27686_23_gram737_run0 0 0 1 10 (131935601905041) true = box27686_23_gram737_right := by decide +kernel

def box27686_23_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram737_left.bind (run row27686Orientation.signs 5 0x63206052527387a175a1))).map Grid.toRows)
def box27686_23_gram738_run0 : Option (Grid 12) := box27686_23_gram738_run0Rows.map Grid.ofRows
theorem box27686_23_gram738_run0_eq : (box27686_23_gram737_left.bind (run row27686Orientation.signs 5 0x63206052527387a175a1)) = box27686_23_gram738_run0 := by decide +kernel

theorem box27686_23_gram738_run : box27686_23_gram737_left.bind (run row27686Orientation.signs 5 0x63206052527387a175a1) = box27686_23_gram738_run0 :=
  box27686_23_gram738_run0_eq

def box27686_23_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram738_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
def box27686_23_gram738_left : Option (Grid 12) := box27686_23_gram738_leftRows.map Grid.ofRows
theorem box27686_23_gram738_left_eq : splitChild? row27686Orientation.signs box27686_23_gram738_run0 0 0 3 7 (7006116209494) false = box27686_23_gram738_left := by decide +kernel

def box27686_23_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram738_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
def box27686_23_gram738_right : Option (Grid 12) := box27686_23_gram738_rightRows.map Grid.ofRows
theorem box27686_23_gram738_right_eq : splitChild? row27686Orientation.signs box27686_23_gram738_run0 0 0 3 7 (7006116209494) true = box27686_23_gram738_right := by decide +kernel

def box27686_23_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram737_right.bind (run row27686Orientation.signs 7 0x64516152527387a175a154a1a471))).map Grid.toRows)
def box27686_23_gram757_run0 : Option (Grid 12) := box27686_23_gram757_run0Rows.map Grid.ofRows
theorem box27686_23_gram757_run0_eq : (box27686_23_gram737_right.bind (run row27686Orientation.signs 7 0x64516152527387a175a154a1a471)) = box27686_23_gram757_run0 := by decide +kernel

theorem box27686_23_gram757_run : box27686_23_gram737_right.bind (run row27686Orientation.signs 7 0x64516152527387a175a154a1a471) = box27686_23_gram757_run0 :=
  box27686_23_gram757_run0_eq

def box27686_23_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram757_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
def box27686_23_gram757_left : Option (Grid 12) := box27686_23_gram757_leftRows.map Grid.ofRows
theorem box27686_23_gram757_left_eq : splitChild? row27686Orientation.signs box27686_23_gram757_run0 0 0 3 7 (7006116209494) false = box27686_23_gram757_left := by decide +kernel

def box27686_23_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram757_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
def box27686_23_gram757_right : Option (Grid 12) := box27686_23_gram757_rightRows.map Grid.ofRows
theorem box27686_23_gram757_right_eq : splitChild? row27686Orientation.signs box27686_23_gram757_run0 0 0 3 7 (7006116209494) true = box27686_23_gram757_right := by decide +kernel

theorem box27686_23_gram786_run : box27686_23_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram0_right

def box27686_23_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram0_right 0 0 3 7 (113531703286548) false).map Grid.toRows)
def box27686_23_gram786_left : Option (Grid 12) := box27686_23_gram786_leftRows.map Grid.ofRows
theorem box27686_23_gram786_left_eq : splitChild? row27686Orientation.signs box27686_23_gram0_right 0 0 3 7 (113531703286548) false = box27686_23_gram786_left := by decide +kernel

def box27686_23_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram0_right 0 0 3 7 (113531703286548) true).map Grid.toRows)
def box27686_23_gram786_right : Option (Grid 12) := box27686_23_gram786_rightRows.map Grid.ofRows
theorem box27686_23_gram786_right_eq : splitChild? row27686Orientation.signs box27686_23_gram0_right 0 0 3 7 (113531703286548) true = box27686_23_gram786_right := by decide +kernel

theorem box27686_23_gram787_run : box27686_23_gram786_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram786_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram786_left

def box27686_23_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram786_left 0 0 1 7 (-117131468762085) false).map Grid.toRows)
def box27686_23_gram787_left : Option (Grid 12) := box27686_23_gram787_leftRows.map Grid.ofRows
theorem box27686_23_gram787_left_eq : splitChild? row27686Orientation.signs box27686_23_gram786_left 0 0 1 7 (-117131468762085) false = box27686_23_gram787_left := by decide +kernel

def box27686_23_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram786_left 0 0 1 7 (-117131468762085) true).map Grid.toRows)
def box27686_23_gram787_right : Option (Grid 12) := box27686_23_gram787_rightRows.map Grid.ofRows
theorem box27686_23_gram787_right_eq : splitChild? row27686Orientation.signs box27686_23_gram786_left 0 0 1 7 (-117131468762085) true = box27686_23_gram787_right := by decide +kernel

def box27686_23_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram787_left.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130917432717531))).map Grid.toRows)
def box27686_23_gram788_run0 : Option (Grid 12) := box27686_23_gram788_run0Rows.map Grid.ofRows
theorem box27686_23_gram788_run0_eq : (box27686_23_gram787_left.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130917432717531)) = box27686_23_gram788_run0 := by decide +kernel

theorem box27686_23_gram788_run : box27686_23_gram787_left.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130917432717531) = box27686_23_gram788_run0 :=
  box27686_23_gram788_run0_eq

def box27686_23_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram788_run0 0 0 1 10 (117131468762084) false).map Grid.toRows)
def box27686_23_gram788_left : Option (Grid 12) := box27686_23_gram788_leftRows.map Grid.ofRows
theorem box27686_23_gram788_left_eq : splitChild? row27686Orientation.signs box27686_23_gram788_run0 0 0 1 10 (117131468762084) false = box27686_23_gram788_left := by decide +kernel

def box27686_23_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram788_run0 0 0 1 10 (117131468762084) true).map Grid.toRows)
def box27686_23_gram788_right : Option (Grid 12) := box27686_23_gram788_rightRows.map Grid.ofRows
theorem box27686_23_gram788_right_eq : splitChild? row27686Orientation.signs box27686_23_gram788_run0 0 0 1 10 (117131468762084) true = box27686_23_gram788_right := by decide +kernel

theorem box27686_23_gram849_run : box27686_23_gram787_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram787_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram787_right

def box27686_23_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram787_right 0 0 1 10 (117131468762084) false).map Grid.toRows)
def box27686_23_gram849_left : Option (Grid 12) := box27686_23_gram849_leftRows.map Grid.ofRows
theorem box27686_23_gram849_left_eq : splitChild? row27686Orientation.signs box27686_23_gram787_right 0 0 1 10 (117131468762084) false = box27686_23_gram849_left := by decide +kernel

def box27686_23_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram787_right 0 0 1 10 (117131468762084) true).map Grid.toRows)
def box27686_23_gram849_right : Option (Grid 12) := box27686_23_gram849_rightRows.map Grid.ofRows
theorem box27686_23_gram849_right_eq : splitChild? row27686Orientation.signs box27686_23_gram787_right 0 0 1 10 (117131468762084) true = box27686_23_gram849_right := by decide +kernel

theorem box27686_23_gram850_run : box27686_23_gram849_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram849_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram849_left

def box27686_23_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram849_left 0 0 3 7 (66186997918968) false).map Grid.toRows)
def box27686_23_gram850_left : Option (Grid 12) := box27686_23_gram850_leftRows.map Grid.ofRows
theorem box27686_23_gram850_left_eq : splitChild? row27686Orientation.signs box27686_23_gram849_left 0 0 3 7 (66186997918968) false = box27686_23_gram850_left := by decide +kernel

def box27686_23_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram849_left 0 0 3 7 (66186997918968) true).map Grid.toRows)
def box27686_23_gram850_right : Option (Grid 12) := box27686_23_gram850_rightRows.map Grid.ofRows
theorem box27686_23_gram850_right_eq : splitChild? row27686Orientation.signs box27686_23_gram849_left 0 0 3 7 (66186997918968) true = box27686_23_gram850_right := by decide +kernel

theorem box27686_23_gram851_run : box27686_23_gram850_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram850_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram850_left

def box27686_23_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram850_left 0 0 1 7 (-71586646132274) false).map Grid.toRows)
def box27686_23_gram851_left : Option (Grid 12) := box27686_23_gram851_leftRows.map Grid.ofRows
theorem box27686_23_gram851_left_eq : splitChild? row27686Orientation.signs box27686_23_gram850_left 0 0 1 7 (-71586646132274) false = box27686_23_gram851_left := by decide +kernel

def box27686_23_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram850_left 0 0 1 7 (-71586646132274) true).map Grid.toRows)
def box27686_23_gram851_right : Option (Grid 12) := box27686_23_gram851_rightRows.map Grid.ofRows
theorem box27686_23_gram851_right_eq : splitChild? row27686Orientation.signs box27686_23_gram850_left 0 0 1 7 (-71586646132274) true = box27686_23_gram851_right := by decide +kernel

theorem box27686_23_gram852_run : box27686_23_gram851_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram851_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram851_left

def box27686_23_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram851_left 0 0 1 10 (71586646132273) false).map Grid.toRows)
def box27686_23_gram852_left : Option (Grid 12) := box27686_23_gram852_leftRows.map Grid.ofRows
theorem box27686_23_gram852_left_eq : splitChild? row27686Orientation.signs box27686_23_gram851_left 0 0 1 10 (71586646132273) false = box27686_23_gram852_left := by decide +kernel

def box27686_23_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram851_left 0 0 1 10 (71586646132273) true).map Grid.toRows)
def box27686_23_gram852_right : Option (Grid 12) := box27686_23_gram852_rightRows.map Grid.ofRows
theorem box27686_23_gram852_right_eq : splitChild? row27686Orientation.signs box27686_23_gram851_left 0 0 1 10 (71586646132273) true = box27686_23_gram852_right := by decide +kernel

theorem box27686_23_gram929_run : box27686_23_gram851_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram851_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram851_right

def box27686_23_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram851_right 0 0 1 10 (71586646132273) false).map Grid.toRows)
def box27686_23_gram929_left : Option (Grid 12) := box27686_23_gram929_leftRows.map Grid.ofRows
theorem box27686_23_gram929_left_eq : splitChild? row27686Orientation.signs box27686_23_gram851_right 0 0 1 10 (71586646132273) false = box27686_23_gram929_left := by decide +kernel

def box27686_23_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram851_right 0 0 1 10 (71586646132273) true).map Grid.toRows)
def box27686_23_gram929_right : Option (Grid 12) := box27686_23_gram929_rightRows.map Grid.ofRows
theorem box27686_23_gram929_right_eq : splitChild? row27686Orientation.signs box27686_23_gram851_right 0 0 1 10 (71586646132273) true = box27686_23_gram929_right := by decide +kernel

theorem box27686_23_gram930_run : box27686_23_gram929_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram929_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram929_left

def box27686_23_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram929_left 0 0 3 7 (42514645235178) false).map Grid.toRows)
def box27686_23_gram930_left : Option (Grid 12) := box27686_23_gram930_leftRows.map Grid.ofRows
theorem box27686_23_gram930_left_eq : splitChild? row27686Orientation.signs box27686_23_gram929_left 0 0 3 7 (42514645235178) false = box27686_23_gram930_left := by decide +kernel

def box27686_23_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram929_left 0 0 3 7 (42514645235178) true).map Grid.toRows)
def box27686_23_gram930_right : Option (Grid 12) := box27686_23_gram930_rightRows.map Grid.ofRows
theorem box27686_23_gram930_right_eq : splitChild? row27686Orientation.signs box27686_23_gram929_left 0 0 3 7 (42514645235178) true = box27686_23_gram930_right := by decide +kernel

theorem box27686_23_gram963_run : box27686_23_gram929_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram929_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram929_right

def box27686_23_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram929_right 0 0 3 7 (42514645235178) false).map Grid.toRows)
def box27686_23_gram963_left : Option (Grid 12) := box27686_23_gram963_leftRows.map Grid.ofRows
theorem box27686_23_gram963_left_eq : splitChild? row27686Orientation.signs box27686_23_gram929_right 0 0 3 7 (42514645235178) false = box27686_23_gram963_left := by decide +kernel

def box27686_23_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram929_right 0 0 3 7 (42514645235178) true).map Grid.toRows)
def box27686_23_gram963_right : Option (Grid 12) := box27686_23_gram963_rightRows.map Grid.ofRows
theorem box27686_23_gram963_right_eq : splitChild? row27686Orientation.signs box27686_23_gram929_right 0 0 3 7 (42514645235178) true = box27686_23_gram963_right := by decide +kernel

theorem box27686_23_gram964_run : box27686_23_gram963_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram963_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram963_left

def box27686_23_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram963_left 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram964_left : Option (Grid 12) := box27686_23_gram964_leftRows.map Grid.ofRows
theorem box27686_23_gram964_left_eq : splitChild? row27686Orientation.signs box27686_23_gram963_left 0 0 1 7 (-48814234817368) false = box27686_23_gram964_left := by decide +kernel

def box27686_23_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram963_left 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram964_right : Option (Grid 12) := box27686_23_gram964_rightRows.map Grid.ofRows
theorem box27686_23_gram964_right_eq : splitChild? row27686Orientation.signs box27686_23_gram963_left 0 0 1 7 (-48814234817368) true = box27686_23_gram964_right := by decide +kernel

def box27686_23_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram964_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_23_gram965_run0 : Option (Grid 12) := box27686_23_gram965_run0Rows.map Grid.ofRows
theorem box27686_23_gram965_run0_eq : (box27686_23_gram964_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram965_run0 := by decide +kernel

theorem box27686_23_gram965_run : box27686_23_gram964_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram965_run0 :=
  box27686_23_gram965_run0_eq

def box27686_23_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram965_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
def box27686_23_gram965_left : Option (Grid 12) := box27686_23_gram965_leftRows.map Grid.ofRows
theorem box27686_23_gram965_left_eq : splitChild? row27686Orientation.signs box27686_23_gram965_run0 0 0 1 10 (94359057447178) false = box27686_23_gram965_left := by decide +kernel

def box27686_23_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram965_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
def box27686_23_gram965_right : Option (Grid 12) := box27686_23_gram965_rightRows.map Grid.ofRows
theorem box27686_23_gram965_right_eq : splitChild? row27686Orientation.signs box27686_23_gram965_run0 0 0 1 10 (94359057447178) true = box27686_23_gram965_right := by decide +kernel

theorem box27686_23_gram1003_run : box27686_23_gram963_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram963_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram963_right

def box27686_23_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram963_right 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1003_left : Option (Grid 12) := box27686_23_gram1003_leftRows.map Grid.ofRows
theorem box27686_23_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_23_gram963_right 0 0 1 7 (-48814234817368) false = box27686_23_gram1003_left := by decide +kernel

def box27686_23_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram963_right 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1003_right : Option (Grid 12) := box27686_23_gram1003_rightRows.map Grid.ofRows
theorem box27686_23_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_23_gram963_right 0 0 1 7 (-48814234817368) true = box27686_23_gram1003_right := by decide +kernel

def box27686_23_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1003_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_23_gram1023_run0 : Option (Grid 12) := box27686_23_gram1023_run0Rows.map Grid.ofRows
theorem box27686_23_gram1023_run0_eq : (box27686_23_gram1003_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_23_gram1023_run0 := by decide +kernel

theorem box27686_23_gram1023_run : box27686_23_gram1003_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_23_gram1023_run0 :=
  box27686_23_gram1023_run0_eq

def box27686_23_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1023_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
def box27686_23_gram1023_left : Option (Grid 12) := box27686_23_gram1023_leftRows.map Grid.ofRows
theorem box27686_23_gram1023_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1023_run0 0 0 1 10 (94359057447178) false = box27686_23_gram1023_left := by decide +kernel

def box27686_23_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1023_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
def box27686_23_gram1023_right : Option (Grid 12) := box27686_23_gram1023_rightRows.map Grid.ofRows
theorem box27686_23_gram1023_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1023_run0 0 0 1 10 (94359057447178) true = box27686_23_gram1023_right := by decide +kernel

def box27686_23_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1023_right.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_23_gram1037_run0 : Option (Grid 12) := box27686_23_gram1037_run0Rows.map Grid.ofRows
theorem box27686_23_gram1037_run0_eq : (box27686_23_gram1023_right.bind (run row27686Orientation.signs 1 0x2130)) = box27686_23_gram1037_run0 := by decide +kernel

theorem box27686_23_gram1037_run : box27686_23_gram1023_right.bind (run row27686Orientation.signs 1 0x2130) = box27686_23_gram1037_run0 :=
  box27686_23_gram1037_run0_eq

def box27686_23_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1037_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
def box27686_23_gram1037_left : Option (Grid 12) := box27686_23_gram1037_leftRows.map Grid.ofRows
theorem box27686_23_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1037_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1037_left := by decide +kernel

def box27686_23_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1037_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
def box27686_23_gram1037_right : Option (Grid 12) := box27686_23_gram1037_rightRows.map Grid.ofRows
theorem box27686_23_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1037_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1037_right := by decide +kernel

theorem box27686_23_gram1058_run : box27686_23_gram850_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram850_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram850_right

def box27686_23_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram850_right 0 0 1 7 (-71586646132274) false).map Grid.toRows)
def box27686_23_gram1058_left : Option (Grid 12) := box27686_23_gram1058_leftRows.map Grid.ofRows
theorem box27686_23_gram1058_left_eq : splitChild? row27686Orientation.signs box27686_23_gram850_right 0 0 1 7 (-71586646132274) false = box27686_23_gram1058_left := by decide +kernel

def box27686_23_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram850_right 0 0 1 7 (-71586646132274) true).map Grid.toRows)
def box27686_23_gram1058_right : Option (Grid 12) := box27686_23_gram1058_rightRows.map Grid.ofRows
theorem box27686_23_gram1058_right_eq : splitChild? row27686Orientation.signs box27686_23_gram850_right 0 0 1 7 (-71586646132274) true = box27686_23_gram1058_right := by decide +kernel

def box27686_23_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1058_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_23_gram1106_run0 : Option (Grid 12) := box27686_23_gram1106_run0Rows.map Grid.ofRows
theorem box27686_23_gram1106_run0_eq : (box27686_23_gram1058_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_23_gram1106_run0 := by decide +kernel

theorem box27686_23_gram1106_run : box27686_23_gram1058_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_23_gram1106_run0 :=
  box27686_23_gram1106_run0_eq

def box27686_23_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1106_run0 0 0 1 10 (71586646132273) false).map Grid.toRows)
def box27686_23_gram1106_left : Option (Grid 12) := box27686_23_gram1106_leftRows.map Grid.ofRows
theorem box27686_23_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1106_run0 0 0 1 10 (71586646132273) false = box27686_23_gram1106_left := by decide +kernel

def box27686_23_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1106_run0 0 0 1 10 (71586646132273) true).map Grid.toRows)
def box27686_23_gram1106_right : Option (Grid 12) := box27686_23_gram1106_rightRows.map Grid.ofRows
theorem box27686_23_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1106_run0 0 0 1 10 (71586646132273) true = box27686_23_gram1106_right := by decide +kernel

theorem box27686_23_gram1107_run : box27686_23_gram1106_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1106_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1106_left

def box27686_23_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1106_left 0 0 3 7 (89859350602758) false).map Grid.toRows)
def box27686_23_gram1107_left : Option (Grid 12) := box27686_23_gram1107_leftRows.map Grid.ofRows
theorem box27686_23_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1106_left 0 0 3 7 (89859350602758) false = box27686_23_gram1107_left := by decide +kernel

def box27686_23_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1106_left 0 0 3 7 (89859350602758) true).map Grid.toRows)
def box27686_23_gram1107_right : Option (Grid 12) := box27686_23_gram1107_rightRows.map Grid.ofRows
theorem box27686_23_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1106_left 0 0 3 7 (89859350602758) true = box27686_23_gram1107_right := by decide +kernel

theorem box27686_23_gram1108_run : box27686_23_gram1107_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1107_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1107_left

def box27686_23_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1107_left 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1108_left : Option (Grid 12) := box27686_23_gram1108_leftRows.map Grid.ofRows
theorem box27686_23_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1107_left 0 0 1 7 (-48814234817368) false = box27686_23_gram1108_left := by decide +kernel

def box27686_23_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1107_left 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1108_right : Option (Grid 12) := box27686_23_gram1108_rightRows.map Grid.ofRows
theorem box27686_23_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1107_left 0 0 1 7 (-48814234817368) true = box27686_23_gram1108_right := by decide +kernel

theorem box27686_23_gram1110_run : box27686_23_gram1108_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1108_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1108_right

def box27686_23_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1108_right 0 0 1 10 (48814234817367) false).map Grid.toRows)
def box27686_23_gram1110_left : Option (Grid 12) := box27686_23_gram1110_leftRows.map Grid.ofRows
theorem box27686_23_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1108_right 0 0 1 10 (48814234817367) false = box27686_23_gram1110_left := by decide +kernel

def box27686_23_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1108_right 0 0 1 10 (48814234817367) true).map Grid.toRows)
def box27686_23_gram1110_right : Option (Grid 12) := box27686_23_gram1110_rightRows.map Grid.ofRows
theorem box27686_23_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1108_right 0 0 1 10 (48814234817367) true = box27686_23_gram1110_right := by decide +kernel

def box27686_23_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1110_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_23_gram1124_run0 : Option (Grid 12) := box27686_23_gram1124_run0Rows.map Grid.ofRows
theorem box27686_23_gram1124_run0_eq : (box27686_23_gram1110_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1124_run0 := by decide +kernel

theorem box27686_23_gram1124_run : box27686_23_gram1110_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1124_run0 :=
  box27686_23_gram1124_run0_eq

def box27686_23_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1124_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
def box27686_23_gram1124_left : Option (Grid 12) := box27686_23_gram1124_leftRows.map Grid.ofRows
theorem box27686_23_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1124_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1124_left := by decide +kernel

def box27686_23_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1124_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
def box27686_23_gram1124_right : Option (Grid 12) := box27686_23_gram1124_rightRows.map Grid.ofRows
theorem box27686_23_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1124_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1124_right := by decide +kernel

theorem box27686_23_gram1143_run : box27686_23_gram1107_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1107_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1107_right

def box27686_23_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1107_right 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1143_left : Option (Grid 12) := box27686_23_gram1143_leftRows.map Grid.ofRows
theorem box27686_23_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1107_right 0 0 1 7 (-48814234817368) false = box27686_23_gram1143_left := by decide +kernel

def box27686_23_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1107_right 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1143_right : Option (Grid 12) := box27686_23_gram1143_rightRows.map Grid.ofRows
theorem box27686_23_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1107_right 0 0 1 7 (-48814234817368) true = box27686_23_gram1143_right := by decide +kernel

theorem box27686_23_gram1145_run : box27686_23_gram1143_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1143_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1143_right

def box27686_23_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1143_right 0 0 1 10 (48814234817367) false).map Grid.toRows)
def box27686_23_gram1145_left : Option (Grid 12) := box27686_23_gram1145_leftRows.map Grid.ofRows
theorem box27686_23_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1143_right 0 0 1 10 (48814234817367) false = box27686_23_gram1145_left := by decide +kernel

def box27686_23_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1143_right 0 0 1 10 (48814234817367) true).map Grid.toRows)
def box27686_23_gram1145_right : Option (Grid 12) := box27686_23_gram1145_rightRows.map Grid.ofRows
theorem box27686_23_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1143_right 0 0 1 10 (48814234817367) true = box27686_23_gram1145_right := by decide +kernel

theorem box27686_23_gram1155_run : box27686_23_gram1145_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1145_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1145_right

def box27686_23_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1145_right 0 0 3 7 (101695526944653) false).map Grid.toRows)
def box27686_23_gram1155_left : Option (Grid 12) := box27686_23_gram1155_leftRows.map Grid.ofRows
theorem box27686_23_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1145_right 0 0 3 7 (101695526944653) false = box27686_23_gram1155_left := by decide +kernel

def box27686_23_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1145_right 0 0 3 7 (101695526944653) true).map Grid.toRows)
def box27686_23_gram1155_right : Option (Grid 12) := box27686_23_gram1155_rightRows.map Grid.ofRows
theorem box27686_23_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1145_right 0 0 3 7 (101695526944653) true = box27686_23_gram1155_right := by decide +kernel

theorem box27686_23_gram1180_run : box27686_23_gram1106_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1106_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1106_right

def box27686_23_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1106_right 0 0 3 7 (89859350602758) false).map Grid.toRows)
def box27686_23_gram1180_left : Option (Grid 12) := box27686_23_gram1180_leftRows.map Grid.ofRows
theorem box27686_23_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1106_right 0 0 3 7 (89859350602758) false = box27686_23_gram1180_left := by decide +kernel

def box27686_23_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1106_right 0 0 3 7 (89859350602758) true).map Grid.toRows)
def box27686_23_gram1180_right : Option (Grid 12) := box27686_23_gram1180_rightRows.map Grid.ofRows
theorem box27686_23_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1106_right 0 0 3 7 (89859350602758) true = box27686_23_gram1180_right := by decide +kernel

theorem box27686_23_gram1181_run : box27686_23_gram1180_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1180_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1180_left

def box27686_23_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1180_left 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1181_left : Option (Grid 12) := box27686_23_gram1181_leftRows.map Grid.ofRows
theorem box27686_23_gram1181_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1180_left 0 0 1 7 (-48814234817368) false = box27686_23_gram1181_left := by decide +kernel

def box27686_23_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1180_left 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1181_right : Option (Grid 12) := box27686_23_gram1181_rightRows.map Grid.ofRows
theorem box27686_23_gram1181_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1180_left 0 0 1 7 (-48814234817368) true = box27686_23_gram1181_right := by decide +kernel

theorem box27686_23_gram1199_run : box27686_23_gram1181_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1181_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1181_right

def box27686_23_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1181_right 0 0 1 10 (94359057447178) false).map Grid.toRows)
def box27686_23_gram1199_left : Option (Grid 12) := box27686_23_gram1199_leftRows.map Grid.ofRows
theorem box27686_23_gram1199_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1181_right 0 0 1 10 (94359057447178) false = box27686_23_gram1199_left := by decide +kernel

def box27686_23_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1181_right 0 0 1 10 (94359057447178) true).map Grid.toRows)
def box27686_23_gram1199_right : Option (Grid 12) := box27686_23_gram1199_rightRows.map Grid.ofRows
theorem box27686_23_gram1199_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1181_right 0 0 1 10 (94359057447178) true = box27686_23_gram1199_right := by decide +kernel

theorem box27686_23_gram1200_run : box27686_23_gram1199_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1199_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1199_left

def box27686_23_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1199_left 0 0 3 7 (78023174260863) false).map Grid.toRows)
def box27686_23_gram1200_left : Option (Grid 12) := box27686_23_gram1200_leftRows.map Grid.ofRows
theorem box27686_23_gram1200_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1199_left 0 0 3 7 (78023174260863) false = box27686_23_gram1200_left := by decide +kernel

def box27686_23_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1199_left 0 0 3 7 (78023174260863) true).map Grid.toRows)
def box27686_23_gram1200_right : Option (Grid 12) := box27686_23_gram1200_rightRows.map Grid.ofRows
theorem box27686_23_gram1200_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1199_left 0 0 3 7 (78023174260863) true = box27686_23_gram1200_right := by decide +kernel

theorem box27686_23_gram1225_run : box27686_23_gram1199_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1199_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1199_right

def box27686_23_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1199_right 0 0 3 7 (78023174260863) false).map Grid.toRows)
def box27686_23_gram1225_left : Option (Grid 12) := box27686_23_gram1225_leftRows.map Grid.ofRows
theorem box27686_23_gram1225_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1199_right 0 0 3 7 (78023174260863) false = box27686_23_gram1225_left := by decide +kernel

def box27686_23_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1199_right 0 0 3 7 (78023174260863) true).map Grid.toRows)
def box27686_23_gram1225_right : Option (Grid 12) := box27686_23_gram1225_rightRows.map Grid.ofRows
theorem box27686_23_gram1225_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1199_right 0 0 3 7 (78023174260863) true = box27686_23_gram1225_right := by decide +kernel

theorem box27686_23_gram1260_run : box27686_23_gram1180_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1180_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1180_right

def box27686_23_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1180_right 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1260_left : Option (Grid 12) := box27686_23_gram1260_leftRows.map Grid.ofRows
theorem box27686_23_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1180_right 0 0 1 7 (-48814234817368) false = box27686_23_gram1260_left := by decide +kernel

def box27686_23_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1180_right 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1260_right : Option (Grid 12) := box27686_23_gram1260_rightRows.map Grid.ofRows
theorem box27686_23_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1180_right 0 0 1 7 (-48814234817368) true = box27686_23_gram1260_right := by decide +kernel

theorem box27686_23_gram1286_run : box27686_23_gram1260_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1260_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1260_right

def box27686_23_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1260_right 0 0 1 10 (94359057447178) false).map Grid.toRows)
def box27686_23_gram1286_left : Option (Grid 12) := box27686_23_gram1286_leftRows.map Grid.ofRows
theorem box27686_23_gram1286_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1260_right 0 0 1 10 (94359057447178) false = box27686_23_gram1286_left := by decide +kernel

def box27686_23_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1260_right 0 0 1 10 (94359057447178) true).map Grid.toRows)
def box27686_23_gram1286_right : Option (Grid 12) := box27686_23_gram1286_rightRows.map Grid.ofRows
theorem box27686_23_gram1286_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1260_right 0 0 1 10 (94359057447178) true = box27686_23_gram1286_right := by decide +kernel

theorem box27686_23_gram1287_run : box27686_23_gram1286_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1286_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1286_left

def box27686_23_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1286_left 0 0 3 7 (101695526944653) false).map Grid.toRows)
def box27686_23_gram1287_left : Option (Grid 12) := box27686_23_gram1287_leftRows.map Grid.ofRows
theorem box27686_23_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1286_left 0 0 3 7 (101695526944653) false = box27686_23_gram1287_left := by decide +kernel

def box27686_23_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1286_left 0 0 3 7 (101695526944653) true).map Grid.toRows)
def box27686_23_gram1287_right : Option (Grid 12) := box27686_23_gram1287_rightRows.map Grid.ofRows
theorem box27686_23_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1286_left 0 0 3 7 (101695526944653) true = box27686_23_gram1287_right := by decide +kernel

def box27686_23_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1287_right.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
def box27686_23_gram1309_run0 : Option (Grid 12) := box27686_23_gram1309_run0Rows.map Grid.ofRows
theorem box27686_23_gram1309_run0_eq : (box27686_23_gram1287_right.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_23_gram1309_run0 := by decide +kernel

theorem box27686_23_gram1309_run : box27686_23_gram1287_right.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_23_gram1309_run0 :=
  box27686_23_gram1309_run0_eq

def box27686_23_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1309_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
def box27686_23_gram1309_left : Option (Grid 12) := box27686_23_gram1309_leftRows.map Grid.ofRows
theorem box27686_23_gram1309_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1309_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1309_left := by decide +kernel

def box27686_23_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1309_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
def box27686_23_gram1309_right : Option (Grid 12) := box27686_23_gram1309_rightRows.map Grid.ofRows
theorem box27686_23_gram1309_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1309_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1309_right := by decide +kernel

theorem box27686_23_gram1330_run : box27686_23_gram1286_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1286_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1286_right

def box27686_23_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1286_right 0 0 3 7 (101695526944653) false).map Grid.toRows)
def box27686_23_gram1330_left : Option (Grid 12) := box27686_23_gram1330_leftRows.map Grid.ofRows
theorem box27686_23_gram1330_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1286_right 0 0 3 7 (101695526944653) false = box27686_23_gram1330_left := by decide +kernel

def box27686_23_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1286_right 0 0 3 7 (101695526944653) true).map Grid.toRows)
def box27686_23_gram1330_right : Option (Grid 12) := box27686_23_gram1330_rightRows.map Grid.ofRows
theorem box27686_23_gram1330_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1286_right 0 0 3 7 (101695526944653) true = box27686_23_gram1330_right := by decide +kernel

def box27686_23_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1330_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_23_gram1331_run0 : Option (Grid 12) := box27686_23_gram1331_run0Rows.map Grid.ofRows
theorem box27686_23_gram1331_run0_eq : (box27686_23_gram1330_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_23_gram1331_run0 := by decide +kernel

theorem box27686_23_gram1331_run : box27686_23_gram1330_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_23_gram1331_run0 :=
  box27686_23_gram1331_run0_eq

def box27686_23_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1331_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
def box27686_23_gram1331_left : Option (Grid 12) := box27686_23_gram1331_leftRows.map Grid.ofRows
theorem box27686_23_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1331_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1331_left := by decide +kernel

def box27686_23_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1331_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
def box27686_23_gram1331_right : Option (Grid 12) := box27686_23_gram1331_rightRows.map Grid.ofRows
theorem box27686_23_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1331_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1331_right := by decide +kernel

def box27686_23_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1330_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
def box27686_23_gram1360_run0 : Option (Grid 12) := box27686_23_gram1360_run0Rows.map Grid.ofRows
theorem box27686_23_gram1360_run0_eq : (box27686_23_gram1330_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_23_gram1360_run0 := by decide +kernel

theorem box27686_23_gram1360_run : box27686_23_gram1330_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_23_gram1360_run0 :=
  box27686_23_gram1360_run0_eq

def box27686_23_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1360_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
def box27686_23_gram1360_left : Option (Grid 12) := box27686_23_gram1360_leftRows.map Grid.ofRows
theorem box27686_23_gram1360_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1360_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1360_left := by decide +kernel

def box27686_23_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1360_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
def box27686_23_gram1360_right : Option (Grid 12) := box27686_23_gram1360_rightRows.map Grid.ofRows
theorem box27686_23_gram1360_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1360_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1360_right := by decide +kernel

theorem box27686_23_gram1385_run : box27686_23_gram849_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram849_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram849_right

def box27686_23_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram849_right 0 0 3 7 (66186997918968) false).map Grid.toRows)
def box27686_23_gram1385_left : Option (Grid 12) := box27686_23_gram1385_leftRows.map Grid.ofRows
theorem box27686_23_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_23_gram849_right 0 0 3 7 (66186997918968) false = box27686_23_gram1385_left := by decide +kernel

def box27686_23_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram849_right 0 0 3 7 (66186997918968) true).map Grid.toRows)
def box27686_23_gram1385_right : Option (Grid 12) := box27686_23_gram1385_rightRows.map Grid.ofRows
theorem box27686_23_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_23_gram849_right 0 0 3 7 (66186997918968) true = box27686_23_gram1385_right := by decide +kernel

theorem box27686_23_gram1386_run : box27686_23_gram1385_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1385_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1385_left

def box27686_23_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1385_left 0 0 1 7 (-71586646132274) false).map Grid.toRows)
def box27686_23_gram1386_left : Option (Grid 12) := box27686_23_gram1386_leftRows.map Grid.ofRows
theorem box27686_23_gram1386_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1385_left 0 0 1 7 (-71586646132274) false = box27686_23_gram1386_left := by decide +kernel

def box27686_23_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1385_left 0 0 1 7 (-71586646132274) true).map Grid.toRows)
def box27686_23_gram1386_right : Option (Grid 12) := box27686_23_gram1386_rightRows.map Grid.ofRows
theorem box27686_23_gram1386_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1385_left 0 0 1 7 (-71586646132274) true = box27686_23_gram1386_right := by decide +kernel

theorem box27686_23_gram1387_run : box27686_23_gram1386_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1386_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1386_left

def box27686_23_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1386_left 0 0 1 10 (162676291391895) false).map Grid.toRows)
def box27686_23_gram1387_left : Option (Grid 12) := box27686_23_gram1387_leftRows.map Grid.ofRows
theorem box27686_23_gram1387_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1386_left 0 0 1 10 (162676291391895) false = box27686_23_gram1387_left := by decide +kernel

def box27686_23_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1386_left 0 0 1 10 (162676291391895) true).map Grid.toRows)
def box27686_23_gram1387_right : Option (Grid 12) := box27686_23_gram1387_rightRows.map Grid.ofRows
theorem box27686_23_gram1387_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1386_left 0 0 1 10 (162676291391895) true = box27686_23_gram1387_right := by decide +kernel

def box27686_23_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1387_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_23_gram1388_run0 : Option (Grid 12) := box27686_23_gram1388_run0Rows.map Grid.ofRows
theorem box27686_23_gram1388_run0_eq : (box27686_23_gram1387_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1388_run0 := by decide +kernel

theorem box27686_23_gram1388_run : box27686_23_gram1387_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1388_run0 :=
  box27686_23_gram1388_run0_eq

def box27686_23_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1388_run0 0 0 3 7 (42514645235178) false).map Grid.toRows)
def box27686_23_gram1388_left : Option (Grid 12) := box27686_23_gram1388_leftRows.map Grid.ofRows
theorem box27686_23_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1388_run0 0 0 3 7 (42514645235178) false = box27686_23_gram1388_left := by decide +kernel

def box27686_23_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1388_run0 0 0 3 7 (42514645235178) true).map Grid.toRows)
def box27686_23_gram1388_right : Option (Grid 12) := box27686_23_gram1388_rightRows.map Grid.ofRows
theorem box27686_23_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1388_run0 0 0 3 7 (42514645235178) true = box27686_23_gram1388_right := by decide +kernel

theorem box27686_23_gram1389_run : box27686_23_gram1388_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1388_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1388_left

def box27686_23_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1388_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
def box27686_23_gram1389_left : Option (Grid 12) := box27686_23_gram1389_leftRows.map Grid.ofRows
theorem box27686_23_gram1389_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1388_left 0 0 1 7 (-94359057447180) false = box27686_23_gram1389_left := by decide +kernel

def box27686_23_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1388_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
def box27686_23_gram1389_right : Option (Grid 12) := box27686_23_gram1389_rightRows.map Grid.ofRows
theorem box27686_23_gram1389_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1388_left 0 0 1 7 (-94359057447180) true = box27686_23_gram1389_right := by decide +kernel

def box27686_23_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1389_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031))).map Grid.toRows)
def box27686_23_gram1390_run0 : Option (Grid 12) := box27686_23_gram1390_run0Rows.map Grid.ofRows
theorem box27686_23_gram1390_run0_eq : (box27686_23_gram1389_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031)) = box27686_23_gram1390_run0 := by decide +kernel

theorem box27686_23_gram1390_run : box27686_23_gram1389_left.bind (run row27686Orientation.signs 6 0x43714351a941a47154717031) = box27686_23_gram1390_run0 :=
  box27686_23_gram1390_run0_eq

def box27686_23_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1390_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram1390_left : Option (Grid 12) := box27686_23_gram1390_leftRows.map Grid.ofRows
theorem box27686_23_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1390_run0 0 0 1 10 (139903880076989) false = box27686_23_gram1390_left := by decide +kernel

def box27686_23_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1390_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram1390_right : Option (Grid 12) := box27686_23_gram1390_rightRows.map Grid.ofRows
theorem box27686_23_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1390_run0 0 0 1 10 (139903880076989) true = box27686_23_gram1390_right := by decide +kernel

def box27686_23_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1389_right.bind (run row27686Orientation.signs 6 0x9230327043a7a471a3717031))).map Grid.toRows)
def box27686_23_gram1421_run0 : Option (Grid 12) := box27686_23_gram1421_run0Rows.map Grid.ofRows
theorem box27686_23_gram1421_run0_eq : (box27686_23_gram1389_right.bind (run row27686Orientation.signs 6 0x9230327043a7a471a3717031)) = box27686_23_gram1421_run0 := by decide +kernel

theorem box27686_23_gram1421_run : box27686_23_gram1389_right.bind (run row27686Orientation.signs 6 0x9230327043a7a471a3717031) = box27686_23_gram1421_run0 :=
  box27686_23_gram1421_run0_eq

def box27686_23_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1421_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram1421_left : Option (Grid 12) := box27686_23_gram1421_leftRows.map Grid.ofRows
theorem box27686_23_gram1421_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1421_run0 0 0 1 10 (139903880076989) false = box27686_23_gram1421_left := by decide +kernel

def box27686_23_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1421_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram1421_right : Option (Grid 12) := box27686_23_gram1421_rightRows.map Grid.ofRows
theorem box27686_23_gram1421_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1421_run0 0 0 1 10 (139903880076989) true = box27686_23_gram1421_right := by decide +kernel

theorem box27686_23_gram1443_run : box27686_23_gram1421_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1421_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1421_right

def box27686_23_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1421_right 0 0 3 7 (30678468893283) false).map Grid.toRows)
def box27686_23_gram1443_left : Option (Grid 12) := box27686_23_gram1443_leftRows.map Grid.ofRows
theorem box27686_23_gram1443_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1421_right 0 0 3 7 (30678468893283) false = box27686_23_gram1443_left := by decide +kernel

def box27686_23_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1421_right 0 0 3 7 (30678468893283) true).map Grid.toRows)
def box27686_23_gram1443_right : Option (Grid 12) := box27686_23_gram1443_rightRows.map Grid.ofRows
theorem box27686_23_gram1443_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1421_right 0 0 3 7 (30678468893283) true = box27686_23_gram1443_right := by decide +kernel

theorem box27686_23_gram1470_run : box27686_23_gram1388_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1388_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1388_right

def box27686_23_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1388_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
def box27686_23_gram1470_left : Option (Grid 12) := box27686_23_gram1470_leftRows.map Grid.ofRows
theorem box27686_23_gram1470_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1388_right 0 0 1 7 (-94359057447180) false = box27686_23_gram1470_left := by decide +kernel

def box27686_23_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1388_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
def box27686_23_gram1470_right : Option (Grid 12) := box27686_23_gram1470_rightRows.map Grid.ofRows
theorem box27686_23_gram1470_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1388_right 0 0 1 7 (-94359057447180) true = box27686_23_gram1470_right := by decide +kernel

def box27686_23_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1470_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031))).map Grid.toRows)
def box27686_23_gram1490_run0 : Option (Grid 12) := box27686_23_gram1490_run0Rows.map Grid.ofRows
theorem box27686_23_gram1490_run0_eq : (box27686_23_gram1470_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031)) = box27686_23_gram1490_run0 := by decide +kernel

theorem box27686_23_gram1490_run : box27686_23_gram1470_right.bind (run row27686Orientation.signs 4 0x43a7a471a3717031) = box27686_23_gram1490_run0 :=
  box27686_23_gram1490_run0_eq

def box27686_23_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1490_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram1490_left : Option (Grid 12) := box27686_23_gram1490_leftRows.map Grid.ofRows
theorem box27686_23_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1490_run0 0 0 1 10 (139903880076989) false = box27686_23_gram1490_left := by decide +kernel

def box27686_23_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1490_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram1490_right : Option (Grid 12) := box27686_23_gram1490_rightRows.map Grid.ofRows
theorem box27686_23_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1490_run0 0 0 1 10 (139903880076989) true = box27686_23_gram1490_right := by decide +kernel

theorem box27686_23_gram1510_run : box27686_23_gram1490_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1490_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1490_right

def box27686_23_gram1510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1490_right 0 0 3 7 (54350821577073) false).map Grid.toRows)
def box27686_23_gram1510_left : Option (Grid 12) := box27686_23_gram1510_leftRows.map Grid.ofRows
theorem box27686_23_gram1510_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1490_right 0 0 3 7 (54350821577073) false = box27686_23_gram1510_left := by decide +kernel

def box27686_23_gram1510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1490_right 0 0 3 7 (54350821577073) true).map Grid.toRows)
def box27686_23_gram1510_right : Option (Grid 12) := box27686_23_gram1510_rightRows.map Grid.ofRows
theorem box27686_23_gram1510_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1490_right 0 0 3 7 (54350821577073) true = box27686_23_gram1510_right := by decide +kernel

def box27686_23_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1387_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
def box27686_23_gram1539_run0 : Option (Grid 12) := box27686_23_gram1539_run0Rows.map Grid.ofRows
theorem box27686_23_gram1539_run0_eq : (box27686_23_gram1387_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_23_gram1539_run0 := by decide +kernel

theorem box27686_23_gram1539_run : box27686_23_gram1387_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_23_gram1539_run0 :=
  box27686_23_gram1539_run0_eq

def box27686_23_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1539_run0 0 0 3 7 (42514645235178) false).map Grid.toRows)
def box27686_23_gram1539_left : Option (Grid 12) := box27686_23_gram1539_leftRows.map Grid.ofRows
theorem box27686_23_gram1539_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1539_run0 0 0 3 7 (42514645235178) false = box27686_23_gram1539_left := by decide +kernel

def box27686_23_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1539_run0 0 0 3 7 (42514645235178) true).map Grid.toRows)
def box27686_23_gram1539_right : Option (Grid 12) := box27686_23_gram1539_rightRows.map Grid.ofRows
theorem box27686_23_gram1539_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1539_run0 0 0 3 7 (42514645235178) true = box27686_23_gram1539_right := by decide +kernel

theorem box27686_23_gram1576_run : box27686_23_gram1386_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1386_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1386_right

def box27686_23_gram1576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1386_right 0 0 1 10 (161518366552411) false).map Grid.toRows)
def box27686_23_gram1576_left : Option (Grid 12) := box27686_23_gram1576_leftRows.map Grid.ofRows
theorem box27686_23_gram1576_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1386_right 0 0 1 10 (161518366552411) false = box27686_23_gram1576_left := by decide +kernel

def box27686_23_gram1576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1386_right 0 0 1 10 (161518366552411) true).map Grid.toRows)
def box27686_23_gram1576_right : Option (Grid 12) := box27686_23_gram1576_rightRows.map Grid.ofRows
theorem box27686_23_gram1576_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1386_right 0 0 1 10 (161518366552411) true = box27686_23_gram1576_right := by decide +kernel

theorem box27686_23_gram1577_run : box27686_23_gram1576_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1576_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1576_left

def box27686_23_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1576_left 0 0 3 7 (42514645235178) false).map Grid.toRows)
def box27686_23_gram1577_left : Option (Grid 12) := box27686_23_gram1577_leftRows.map Grid.ofRows
theorem box27686_23_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1576_left 0 0 3 7 (42514645235178) false = box27686_23_gram1577_left := by decide +kernel

def box27686_23_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1576_left 0 0 3 7 (42514645235178) true).map Grid.toRows)
def box27686_23_gram1577_right : Option (Grid 12) := box27686_23_gram1577_rightRows.map Grid.ofRows
theorem box27686_23_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1576_left 0 0 3 7 (42514645235178) true = box27686_23_gram1577_right := by decide +kernel

def box27686_23_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1577_left.bind (run row27686Orientation.signs 3 0x213032707031))).map Grid.toRows)
def box27686_23_gram1578_run0 : Option (Grid 12) := box27686_23_gram1578_run0Rows.map Grid.ofRows
theorem box27686_23_gram1578_run0_eq : (box27686_23_gram1577_left.bind (run row27686Orientation.signs 3 0x213032707031)) = box27686_23_gram1578_run0 := by decide +kernel

theorem box27686_23_gram1578_run : box27686_23_gram1577_left.bind (run row27686Orientation.signs 3 0x213032707031) = box27686_23_gram1578_run0 :=
  box27686_23_gram1578_run0_eq

def box27686_23_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1578_run0 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1578_left : Option (Grid 12) := box27686_23_gram1578_leftRows.map Grid.ofRows
theorem box27686_23_gram1578_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1578_run0 0 0 1 7 (-48814234817368) false = box27686_23_gram1578_left := by decide +kernel

def box27686_23_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1578_run0 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1578_right : Option (Grid 12) := box27686_23_gram1578_rightRows.map Grid.ofRows
theorem box27686_23_gram1578_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1578_run0 0 0 1 7 (-48814234817368) true = box27686_23_gram1578_right := by decide +kernel

def box27686_23_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1578_left.bind (run row27686Orientation.signs 2 0x9230a371))).map Grid.toRows)
def box27686_23_gram1579_run0 : Option (Grid 12) := box27686_23_gram1579_run0Rows.map Grid.ofRows
theorem box27686_23_gram1579_run0_eq : (box27686_23_gram1578_left.bind (run row27686Orientation.signs 2 0x9230a371)) = box27686_23_gram1579_run0 := by decide +kernel

theorem box27686_23_gram1579_run : box27686_23_gram1578_left.bind (run row27686Orientation.signs 2 0x9230a371) = box27686_23_gram1579_run0 :=
  box27686_23_gram1579_run0_eq

def box27686_23_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1579_run0 0 0 1 10 (139324917657247) false).map Grid.toRows)
def box27686_23_gram1579_left : Option (Grid 12) := box27686_23_gram1579_leftRows.map Grid.ofRows
theorem box27686_23_gram1579_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1579_run0 0 0 1 10 (139324917657247) false = box27686_23_gram1579_left := by decide +kernel

def box27686_23_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1579_run0 0 0 1 10 (139324917657247) true).map Grid.toRows)
def box27686_23_gram1579_right : Option (Grid 12) := box27686_23_gram1579_rightRows.map Grid.ofRows
theorem box27686_23_gram1579_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1579_run0 0 0 1 10 (139324917657247) true = box27686_23_gram1579_right := by decide +kernel

def box27686_23_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1579_left.bind (run row27686Orientation.signs 5 0x954143a775a154a1a471))).map Grid.toRows)
def box27686_23_gram1580_run0 : Option (Grid 12) := box27686_23_gram1580_run0Rows.map Grid.ofRows
theorem box27686_23_gram1580_run0_eq : (box27686_23_gram1579_left.bind (run row27686Orientation.signs 5 0x954143a775a154a1a471)) = box27686_23_gram1580_run0 := by decide +kernel

theorem box27686_23_gram1580_run : box27686_23_gram1579_left.bind (run row27686Orientation.signs 5 0x954143a775a154a1a471) = box27686_23_gram1580_run0 :=
  box27686_23_gram1580_run0_eq

def box27686_23_gram1580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1580_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
def box27686_23_gram1580_left : Option (Grid 12) := box27686_23_gram1580_leftRows.map Grid.ofRows
theorem box27686_23_gram1580_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1580_run0 0 0 3 7 (30678468893283) false = box27686_23_gram1580_left := by decide +kernel

def box27686_23_gram1580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1580_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
def box27686_23_gram1580_right : Option (Grid 12) := box27686_23_gram1580_rightRows.map Grid.ofRows
theorem box27686_23_gram1580_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1580_run0 0 0 3 7 (30678468893283) true = box27686_23_gram1580_right := by decide +kernel

def box27686_23_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1579_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_23_gram1607_run0 : Option (Grid 12) := box27686_23_gram1607_run0Rows.map Grid.ofRows
theorem box27686_23_gram1607_run0_eq : (box27686_23_gram1579_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram1607_run0 := by decide +kernel

theorem box27686_23_gram1607_run : box27686_23_gram1579_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram1607_run0 :=
  box27686_23_gram1607_run0_eq

def box27686_23_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1607_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
def box27686_23_gram1607_left : Option (Grid 12) := box27686_23_gram1607_leftRows.map Grid.ofRows
theorem box27686_23_gram1607_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1607_run0 0 0 3 7 (30678468893283) false = box27686_23_gram1607_left := by decide +kernel

def box27686_23_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1607_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
def box27686_23_gram1607_right : Option (Grid 12) := box27686_23_gram1607_rightRows.map Grid.ofRows
theorem box27686_23_gram1607_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1607_run0 0 0 3 7 (30678468893283) true = box27686_23_gram1607_right := by decide +kernel

def box27686_23_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1578_right.bind (run row27686Orientation.signs 25 0xa65363523210527321732130321075a3217353712130321075a321736372537192302130321075a32173213032102173a371))).map Grid.toRows)
def box27686_23_gram1630_run0 : Option (Grid 12) := box27686_23_gram1630_run0Rows.map Grid.ofRows
theorem box27686_23_gram1630_run0_eq : (box27686_23_gram1578_right.bind (run row27686Orientation.signs 25 0xa65363523210527321732130321075a3217353712130321075a321736372537192302130321075a32173213032102173a371)) = box27686_23_gram1630_run0 := by decide +kernel

theorem box27686_23_gram1630_run : box27686_23_gram1578_right.bind (run row27686Orientation.signs 25 0xa65363523210527321732130321075a3217353712130321075a321736372537192302130321075a32173213032102173a371) = box27686_23_gram1630_run0 :=
  box27686_23_gram1630_run0_eq

def box27686_23_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1630_run0 0 0 1 10 (139324917657247) false).map Grid.toRows)
def box27686_23_gram1630_left : Option (Grid 12) := box27686_23_gram1630_leftRows.map Grid.ofRows
theorem box27686_23_gram1630_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1630_run0 0 0 1 10 (139324917657247) false = box27686_23_gram1630_left := by decide +kernel

def box27686_23_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1630_run0 0 0 1 10 (139324917657247) true).map Grid.toRows)
def box27686_23_gram1630_right : Option (Grid 12) := box27686_23_gram1630_rightRows.map Grid.ofRows
theorem box27686_23_gram1630_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1630_run0 0 0 1 10 (139324917657247) true = box27686_23_gram1630_right := by decide +kernel

def box27686_23_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1630_left.bind (run row27686Orientation.signs 2 0x7653a471))).map Grid.toRows)
def box27686_23_gram1631_run0 : Option (Grid 12) := box27686_23_gram1631_run0Rows.map Grid.ofRows
theorem box27686_23_gram1631_run0_eq : (box27686_23_gram1630_left.bind (run row27686Orientation.signs 2 0x7653a471)) = box27686_23_gram1631_run0 := by decide +kernel

theorem box27686_23_gram1631_run : box27686_23_gram1630_left.bind (run row27686Orientation.signs 2 0x7653a471) = box27686_23_gram1631_run0 :=
  box27686_23_gram1631_run0_eq

def box27686_23_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1631_run0 0 0 3 7 (30678468893283) false).map Grid.toRows)
def box27686_23_gram1631_left : Option (Grid 12) := box27686_23_gram1631_leftRows.map Grid.ofRows
theorem box27686_23_gram1631_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1631_run0 0 0 3 7 (30678468893283) false = box27686_23_gram1631_left := by decide +kernel

def box27686_23_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1631_run0 0 0 3 7 (30678468893283) true).map Grid.toRows)
def box27686_23_gram1631_right : Option (Grid 12) := box27686_23_gram1631_rightRows.map Grid.ofRows
theorem box27686_23_gram1631_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1631_run0 0 0 3 7 (30678468893283) true = box27686_23_gram1631_right := by decide +kernel

theorem box27686_23_gram1673_run : box27686_23_gram1577_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1577_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1577_right

def box27686_23_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1577_right 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1673_left : Option (Grid 12) := box27686_23_gram1673_leftRows.map Grid.ofRows
theorem box27686_23_gram1673_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1577_right 0 0 1 7 (-48814234817368) false = box27686_23_gram1673_left := by decide +kernel

def box27686_23_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1577_right 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1673_right : Option (Grid 12) := box27686_23_gram1673_rightRows.map Grid.ofRows
theorem box27686_23_gram1673_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1577_right 0 0 1 7 (-48814234817368) true = box27686_23_gram1673_right := by decide +kernel

def box27686_23_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1673_left.bind (run row27686Orientation.signs 2 0xa3717031))).map Grid.toRows)
def box27686_23_gram1674_run0 : Option (Grid 12) := box27686_23_gram1674_run0Rows.map Grid.ofRows
theorem box27686_23_gram1674_run0_eq : (box27686_23_gram1673_left.bind (run row27686Orientation.signs 2 0xa3717031)) = box27686_23_gram1674_run0 := by decide +kernel

theorem box27686_23_gram1674_run : box27686_23_gram1673_left.bind (run row27686Orientation.signs 2 0xa3717031) = box27686_23_gram1674_run0 :=
  box27686_23_gram1674_run0_eq

def box27686_23_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1674_run0 0 0 1 10 (139324917657247) false).map Grid.toRows)
def box27686_23_gram1674_left : Option (Grid 12) := box27686_23_gram1674_leftRows.map Grid.ofRows
theorem box27686_23_gram1674_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1674_run0 0 0 1 10 (139324917657247) false = box27686_23_gram1674_left := by decide +kernel

def box27686_23_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1674_run0 0 0 1 10 (139324917657247) true).map Grid.toRows)
def box27686_23_gram1674_right : Option (Grid 12) := box27686_23_gram1674_rightRows.map Grid.ofRows
theorem box27686_23_gram1674_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1674_run0 0 0 1 10 (139324917657247) true = box27686_23_gram1674_right := by decide +kernel

def box27686_23_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1674_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471))).map Grid.toRows)
def box27686_23_gram1675_run0 : Option (Grid 12) := box27686_23_gram1675_run0Rows.map Grid.ofRows
theorem box27686_23_gram1675_run0_eq : (box27686_23_gram1674_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471)) = box27686_23_gram1675_run0 := by decide +kernel

theorem box27686_23_gram1675_run : box27686_23_gram1674_left.bind (run row27686Orientation.signs 4 0x954143a754a1a471) = box27686_23_gram1675_run0 :=
  box27686_23_gram1675_run0_eq

def box27686_23_gram1675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1675_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
def box27686_23_gram1675_left : Option (Grid 12) := box27686_23_gram1675_leftRows.map Grid.ofRows
theorem box27686_23_gram1675_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1675_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1675_left := by decide +kernel

def box27686_23_gram1675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1675_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
def box27686_23_gram1675_right : Option (Grid 12) := box27686_23_gram1675_rightRows.map Grid.ofRows
theorem box27686_23_gram1675_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1675_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1675_right := by decide +kernel

def box27686_23_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1674_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_23_gram1706_run0 : Option (Grid 12) := box27686_23_gram1706_run0Rows.map Grid.ofRows
theorem box27686_23_gram1706_run0_eq : (box27686_23_gram1674_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram1706_run0 := by decide +kernel

theorem box27686_23_gram1706_run : box27686_23_gram1674_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram1706_run0 :=
  box27686_23_gram1706_run0_eq

def box27686_23_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1706_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
def box27686_23_gram1706_left : Option (Grid 12) := box27686_23_gram1706_leftRows.map Grid.ofRows
theorem box27686_23_gram1706_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1706_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1706_left := by decide +kernel

def box27686_23_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1706_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
def box27686_23_gram1706_right : Option (Grid 12) := box27686_23_gram1706_rightRows.map Grid.ofRows
theorem box27686_23_gram1706_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1706_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1706_right := by decide +kernel

def box27686_23_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1673_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_23_gram1735_run0 : Option (Grid 12) := box27686_23_gram1735_run0Rows.map Grid.ofRows
theorem box27686_23_gram1735_run0_eq : (box27686_23_gram1673_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_23_gram1735_run0 := by decide +kernel

theorem box27686_23_gram1735_run : box27686_23_gram1673_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_23_gram1735_run0 :=
  box27686_23_gram1735_run0_eq

def box27686_23_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1735_run0 0 0 1 10 (139324917657247) false).map Grid.toRows)
def box27686_23_gram1735_left : Option (Grid 12) := box27686_23_gram1735_leftRows.map Grid.ofRows
theorem box27686_23_gram1735_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1735_run0 0 0 1 10 (139324917657247) false = box27686_23_gram1735_left := by decide +kernel

def box27686_23_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1735_run0 0 0 1 10 (139324917657247) true).map Grid.toRows)
def box27686_23_gram1735_right : Option (Grid 12) := box27686_23_gram1735_rightRows.map Grid.ofRows
theorem box27686_23_gram1735_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1735_run0 0 0 1 10 (139324917657247) true = box27686_23_gram1735_right := by decide +kernel

def box27686_23_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1735_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
def box27686_23_gram1736_run0 : Option (Grid 12) := box27686_23_gram1736_run0Rows.map Grid.ofRows
theorem box27686_23_gram1736_run0_eq : (box27686_23_gram1735_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_23_gram1736_run0 := by decide +kernel

theorem box27686_23_gram1736_run : box27686_23_gram1735_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_23_gram1736_run0 :=
  box27686_23_gram1736_run0_eq

def box27686_23_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1736_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
def box27686_23_gram1736_left : Option (Grid 12) := box27686_23_gram1736_leftRows.map Grid.ofRows
theorem box27686_23_gram1736_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1736_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1736_left := by decide +kernel

def box27686_23_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1736_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
def box27686_23_gram1736_right : Option (Grid 12) := box27686_23_gram1736_rightRows.map Grid.ofRows
theorem box27686_23_gram1736_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1736_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1736_right := by decide +kernel

def box27686_23_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1735_right.bind (run row27686Orientation.signs 7 0x213032102173a471a93192302130))).map Grid.toRows)
def box27686_23_gram1775_run0 : Option (Grid 12) := box27686_23_gram1775_run0Rows.map Grid.ofRows
theorem box27686_23_gram1775_run0_eq : (box27686_23_gram1735_right.bind (run row27686Orientation.signs 7 0x213032102173a471a93192302130)) = box27686_23_gram1775_run0 := by decide +kernel

theorem box27686_23_gram1775_run : box27686_23_gram1735_right.bind (run row27686Orientation.signs 7 0x213032102173a471a93192302130) = box27686_23_gram1775_run0 :=
  box27686_23_gram1775_run0_eq

def box27686_23_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1775_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
def box27686_23_gram1775_left : Option (Grid 12) := box27686_23_gram1775_leftRows.map Grid.ofRows
theorem box27686_23_gram1775_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1775_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1775_left := by decide +kernel

def box27686_23_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1775_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
def box27686_23_gram1775_right : Option (Grid 12) := box27686_23_gram1775_rightRows.map Grid.ofRows
theorem box27686_23_gram1775_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1775_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1775_right := by decide +kernel

theorem box27686_23_gram1809_run : box27686_23_gram1385_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1385_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1385_right

def box27686_23_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1385_right 0 0 1 7 (-71586646132274) false).map Grid.toRows)
def box27686_23_gram1809_left : Option (Grid 12) := box27686_23_gram1809_leftRows.map Grid.ofRows
theorem box27686_23_gram1809_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1385_right 0 0 1 7 (-71586646132274) false = box27686_23_gram1809_left := by decide +kernel

def box27686_23_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1385_right 0 0 1 7 (-71586646132274) true).map Grid.toRows)
def box27686_23_gram1809_right : Option (Grid 12) := box27686_23_gram1809_rightRows.map Grid.ofRows
theorem box27686_23_gram1809_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1385_right 0 0 1 7 (-71586646132274) true = box27686_23_gram1809_right := by decide +kernel

def box27686_23_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1809_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
def box27686_23_gram1810_run0 : Option (Grid 12) := box27686_23_gram1810_run0Rows.map Grid.ofRows
theorem box27686_23_gram1810_run0_eq : (box27686_23_gram1809_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_23_gram1810_run0 := by decide +kernel

theorem box27686_23_gram1810_run : box27686_23_gram1809_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_23_gram1810_run0 :=
  box27686_23_gram1810_run0_eq

def box27686_23_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1810_run0 0 0 1 10 (162676291391895) false).map Grid.toRows)
def box27686_23_gram1810_left : Option (Grid 12) := box27686_23_gram1810_leftRows.map Grid.ofRows
theorem box27686_23_gram1810_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1810_run0 0 0 1 10 (162676291391895) false = box27686_23_gram1810_left := by decide +kernel

def box27686_23_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1810_run0 0 0 1 10 (162676291391895) true).map Grid.toRows)
def box27686_23_gram1810_right : Option (Grid 12) := box27686_23_gram1810_rightRows.map Grid.ofRows
theorem box27686_23_gram1810_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1810_run0 0 0 1 10 (162676291391895) true = box27686_23_gram1810_right := by decide +kernel

def box27686_23_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1810_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_23_gram1811_run0 : Option (Grid 12) := box27686_23_gram1811_run0Rows.map Grid.ofRows
theorem box27686_23_gram1811_run0_eq : (box27686_23_gram1810_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1811_run0 := by decide +kernel

theorem box27686_23_gram1811_run : box27686_23_gram1810_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1811_run0 :=
  box27686_23_gram1811_run0_eq

def box27686_23_gram1811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1811_run0 0 0 3 7 (89859350602758) false).map Grid.toRows)
def box27686_23_gram1811_left : Option (Grid 12) := box27686_23_gram1811_leftRows.map Grid.ofRows
theorem box27686_23_gram1811_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1811_run0 0 0 3 7 (89859350602758) false = box27686_23_gram1811_left := by decide +kernel

def box27686_23_gram1811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1811_run0 0 0 3 7 (89859350602758) true).map Grid.toRows)
def box27686_23_gram1811_right : Option (Grid 12) := box27686_23_gram1811_rightRows.map Grid.ofRows
theorem box27686_23_gram1811_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1811_run0 0 0 3 7 (89859350602758) true = box27686_23_gram1811_right := by decide +kernel

theorem box27686_23_gram1812_run : box27686_23_gram1811_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1811_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1811_left

def box27686_23_gram1812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1811_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
def box27686_23_gram1812_left : Option (Grid 12) := box27686_23_gram1812_leftRows.map Grid.ofRows
theorem box27686_23_gram1812_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1811_left 0 0 1 7 (-94359057447180) false = box27686_23_gram1812_left := by decide +kernel

def box27686_23_gram1812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1811_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
def box27686_23_gram1812_right : Option (Grid 12) := box27686_23_gram1812_rightRows.map Grid.ofRows
theorem box27686_23_gram1812_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1811_left 0 0 1 7 (-94359057447180) true = box27686_23_gram1812_right := by decide +kernel

def box27686_23_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1812_right.bind (run row27686Orientation.signs 5 0x43517051954175a15471))).map Grid.toRows)
def box27686_23_gram1816_run0 : Option (Grid 12) := box27686_23_gram1816_run0Rows.map Grid.ofRows
theorem box27686_23_gram1816_run0_eq : (box27686_23_gram1812_right.bind (run row27686Orientation.signs 5 0x43517051954175a15471)) = box27686_23_gram1816_run0 := by decide +kernel

theorem box27686_23_gram1816_run : box27686_23_gram1812_right.bind (run row27686Orientation.signs 5 0x43517051954175a15471) = box27686_23_gram1816_run0 :=
  box27686_23_gram1816_run0_eq

def box27686_23_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1816_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram1816_left : Option (Grid 12) := box27686_23_gram1816_leftRows.map Grid.ofRows
theorem box27686_23_gram1816_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1816_run0 0 0 1 10 (139903880076989) false = box27686_23_gram1816_left := by decide +kernel

def box27686_23_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1816_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram1816_right : Option (Grid 12) := box27686_23_gram1816_rightRows.map Grid.ofRows
theorem box27686_23_gram1816_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1816_run0 0 0 1 10 (139903880076989) true = box27686_23_gram1816_right := by decide +kernel

theorem box27686_23_gram1869_run : box27686_23_gram1809_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1809_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1809_right

def box27686_23_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1809_right 0 0 1 10 (162676291391895) false).map Grid.toRows)
def box27686_23_gram1869_left : Option (Grid 12) := box27686_23_gram1869_leftRows.map Grid.ofRows
theorem box27686_23_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1809_right 0 0 1 10 (162676291391895) false = box27686_23_gram1869_left := by decide +kernel

def box27686_23_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1809_right 0 0 1 10 (162676291391895) true).map Grid.toRows)
def box27686_23_gram1869_right : Option (Grid 12) := box27686_23_gram1869_rightRows.map Grid.ofRows
theorem box27686_23_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1809_right 0 0 1 10 (162676291391895) true = box27686_23_gram1869_right := by decide +kernel

theorem box27686_23_gram1870_run : box27686_23_gram1869_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1869_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1869_left

def box27686_23_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1869_left 0 0 3 7 (89859350602758) false).map Grid.toRows)
def box27686_23_gram1870_left : Option (Grid 12) := box27686_23_gram1870_leftRows.map Grid.ofRows
theorem box27686_23_gram1870_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1869_left 0 0 3 7 (89859350602758) false = box27686_23_gram1870_left := by decide +kernel

def box27686_23_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1869_left 0 0 3 7 (89859350602758) true).map Grid.toRows)
def box27686_23_gram1870_right : Option (Grid 12) := box27686_23_gram1870_rightRows.map Grid.ofRows
theorem box27686_23_gram1870_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1869_left 0 0 3 7 (89859350602758) true = box27686_23_gram1870_right := by decide +kernel

theorem box27686_23_gram1871_run : box27686_23_gram1870_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1870_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1870_left

def box27686_23_gram1871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1870_left 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1871_left : Option (Grid 12) := box27686_23_gram1871_leftRows.map Grid.ofRows
theorem box27686_23_gram1871_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1870_left 0 0 1 7 (-48814234817368) false = box27686_23_gram1871_left := by decide +kernel

def box27686_23_gram1871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1870_left 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1871_right : Option (Grid 12) := box27686_23_gram1871_rightRows.map Grid.ofRows
theorem box27686_23_gram1871_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1870_left 0 0 1 7 (-48814234817368) true = box27686_23_gram1871_right := by decide +kernel

theorem box27686_23_gram1872_run : box27686_23_gram1871_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1871_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1871_left

def box27686_23_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1871_left 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram1872_left : Option (Grid 12) := box27686_23_gram1872_leftRows.map Grid.ofRows
theorem box27686_23_gram1872_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1871_left 0 0 1 10 (139903880076989) false = box27686_23_gram1872_left := by decide +kernel

def box27686_23_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1871_left 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram1872_right : Option (Grid 12) := box27686_23_gram1872_rightRows.map Grid.ofRows
theorem box27686_23_gram1872_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1871_left 0 0 1 10 (139903880076989) true = box27686_23_gram1872_right := by decide +kernel

def box27686_23_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1872_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_23_gram1873_run0 : Option (Grid 12) := box27686_23_gram1873_run0Rows.map Grid.ofRows
theorem box27686_23_gram1873_run0_eq : (box27686_23_gram1872_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram1873_run0 := by decide +kernel

theorem box27686_23_gram1873_run : box27686_23_gram1872_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram1873_run0 :=
  box27686_23_gram1873_run0_eq

def box27686_23_gram1873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1873_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
def box27686_23_gram1873_left : Option (Grid 12) := box27686_23_gram1873_leftRows.map Grid.ofRows
theorem box27686_23_gram1873_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1873_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1873_left := by decide +kernel

def box27686_23_gram1873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1873_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
def box27686_23_gram1873_right : Option (Grid 12) := box27686_23_gram1873_rightRows.map Grid.ofRows
theorem box27686_23_gram1873_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1873_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1873_right := by decide +kernel

def box27686_23_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1872_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_23_gram1912_run0 : Option (Grid 12) := box27686_23_gram1912_run0Rows.map Grid.ofRows
theorem box27686_23_gram1912_run0_eq : (box27686_23_gram1872_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram1912_run0 := by decide +kernel

theorem box27686_23_gram1912_run : box27686_23_gram1872_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram1912_run0 :=
  box27686_23_gram1912_run0_eq

def box27686_23_gram1912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1912_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
def box27686_23_gram1912_left : Option (Grid 12) := box27686_23_gram1912_leftRows.map Grid.ofRows
theorem box27686_23_gram1912_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1912_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1912_left := by decide +kernel

def box27686_23_gram1912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1912_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
def box27686_23_gram1912_right : Option (Grid 12) := box27686_23_gram1912_rightRows.map Grid.ofRows
theorem box27686_23_gram1912_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1912_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1912_right := by decide +kernel

def box27686_23_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1871_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_23_gram1939_run0 : Option (Grid 12) := box27686_23_gram1939_run0Rows.map Grid.ofRows
theorem box27686_23_gram1939_run0_eq : (box27686_23_gram1871_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_23_gram1939_run0 := by decide +kernel

theorem box27686_23_gram1939_run : box27686_23_gram1871_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_23_gram1939_run0 :=
  box27686_23_gram1939_run0_eq

def box27686_23_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1939_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram1939_left : Option (Grid 12) := box27686_23_gram1939_leftRows.map Grid.ofRows
theorem box27686_23_gram1939_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1939_run0 0 0 1 10 (139903880076989) false = box27686_23_gram1939_left := by decide +kernel

def box27686_23_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1939_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram1939_right : Option (Grid 12) := box27686_23_gram1939_rightRows.map Grid.ofRows
theorem box27686_23_gram1939_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1939_run0 0 0 1 10 (139903880076989) true = box27686_23_gram1939_right := by decide +kernel

def box27686_23_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1939_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
def box27686_23_gram1940_run0 : Option (Grid 12) := box27686_23_gram1940_run0Rows.map Grid.ofRows
theorem box27686_23_gram1940_run0_eq : (box27686_23_gram1939_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram1940_run0 := by decide +kernel

theorem box27686_23_gram1940_run : box27686_23_gram1939_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram1940_run0 :=
  box27686_23_gram1940_run0_eq

def box27686_23_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1940_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
def box27686_23_gram1940_left : Option (Grid 12) := box27686_23_gram1940_leftRows.map Grid.ofRows
theorem box27686_23_gram1940_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1940_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1940_left := by decide +kernel

def box27686_23_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1940_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
def box27686_23_gram1940_right : Option (Grid 12) := box27686_23_gram1940_rightRows.map Grid.ofRows
theorem box27686_23_gram1940_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1940_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1940_right := by decide +kernel

theorem box27686_23_gram1976_run : box27686_23_gram1870_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1870_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1870_right

def box27686_23_gram1976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1870_right 0 0 1 7 (-48814234817368) false).map Grid.toRows)
def box27686_23_gram1976_left : Option (Grid 12) := box27686_23_gram1976_leftRows.map Grid.ofRows
theorem box27686_23_gram1976_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1870_right 0 0 1 7 (-48814234817368) false = box27686_23_gram1976_left := by decide +kernel

def box27686_23_gram1976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1870_right 0 0 1 7 (-48814234817368) true).map Grid.toRows)
def box27686_23_gram1976_right : Option (Grid 12) := box27686_23_gram1976_rightRows.map Grid.ofRows
theorem box27686_23_gram1976_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1870_right 0 0 1 7 (-48814234817368) true = box27686_23_gram1976_right := by decide +kernel

theorem box27686_23_gram1977_run : box27686_23_gram1976_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1976_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1976_left

def box27686_23_gram1977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1976_left 0 0 1 10 (139903880076989) false).map Grid.toRows)
def box27686_23_gram1977_left : Option (Grid 12) := box27686_23_gram1977_leftRows.map Grid.ofRows
theorem box27686_23_gram1977_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1976_left 0 0 1 10 (139903880076989) false = box27686_23_gram1977_left := by decide +kernel

def box27686_23_gram1977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1976_left 0 0 1 10 (139903880076989) true).map Grid.toRows)
def box27686_23_gram1977_right : Option (Grid 12) := box27686_23_gram1977_rightRows.map Grid.ofRows
theorem box27686_23_gram1977_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1976_left 0 0 1 10 (139903880076989) true = box27686_23_gram1977_right := by decide +kernel

def box27686_23_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1977_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_23_gram1978_run0 : Option (Grid 12) := box27686_23_gram1978_run0Rows.map Grid.ofRows
theorem box27686_23_gram1978_run0_eq : (box27686_23_gram1977_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1978_run0 := by decide +kernel

theorem box27686_23_gram1978_run : box27686_23_gram1977_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1978_run0 :=
  box27686_23_gram1978_run0_eq

def box27686_23_gram1978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1978_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
def box27686_23_gram1978_left : Option (Grid 12) := box27686_23_gram1978_leftRows.map Grid.ofRows
theorem box27686_23_gram1978_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1978_run0 0 0 3 7 (101695526944653) false = box27686_23_gram1978_left := by decide +kernel

def box27686_23_gram1978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1978_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
def box27686_23_gram1978_right : Option (Grid 12) := box27686_23_gram1978_rightRows.map Grid.ofRows
theorem box27686_23_gram1978_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1978_run0 0 0 3 7 (101695526944653) true = box27686_23_gram1978_right := by decide +kernel

def box27686_23_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram786_right.bind (run row27686Orientation.signs 6 0x923032102130321021303210))).map Grid.toRows)
def box27686_23_gram2048_run0 : Option (Grid 12) := box27686_23_gram2048_run0Rows.map Grid.ofRows
theorem box27686_23_gram2048_run0_eq : (box27686_23_gram786_right.bind (run row27686Orientation.signs 6 0x923032102130321021303210)) = box27686_23_gram2048_run0 := by decide +kernel

theorem box27686_23_gram2048_run : box27686_23_gram786_right.bind (run row27686Orientation.signs 6 0x923032102130321021303210) = box27686_23_gram2048_run0 :=
  box27686_23_gram2048_run0_eq

def box27686_23_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2048_run0 0 0 1 10 (117131468762084) false).map Grid.toRows)
def box27686_23_gram2048_left : Option (Grid 12) := box27686_23_gram2048_leftRows.map Grid.ofRows
theorem box27686_23_gram2048_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2048_run0 0 0 1 10 (117131468762084) false = box27686_23_gram2048_left := by decide +kernel

def box27686_23_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2048_run0 0 0 1 10 (117131468762084) true).map Grid.toRows)
def box27686_23_gram2048_right : Option (Grid 12) := box27686_23_gram2048_rightRows.map Grid.ofRows
theorem box27686_23_gram2048_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2048_run0 0 0 1 10 (117131468762084) true = box27686_23_gram2048_right := by decide +kernel

theorem box27686_23_gram2049_run : box27686_23_gram2048_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2048_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2048_left

def box27686_23_gram2049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2048_left 0 0 1 7 (-81991264393301) false).map Grid.toRows)
def box27686_23_gram2049_left : Option (Grid 12) := box27686_23_gram2049_leftRows.map Grid.ofRows
theorem box27686_23_gram2049_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2048_left 0 0 1 7 (-81991264393301) false = box27686_23_gram2049_left := by decide +kernel

def box27686_23_gram2049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2048_left 0 0 1 7 (-81991264393301) true).map Grid.toRows)
def box27686_23_gram2049_right : Option (Grid 12) := box27686_23_gram2049_rightRows.map Grid.ofRows
theorem box27686_23_gram2049_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2048_left 0 0 1 7 (-81991264393301) true = box27686_23_gram2049_right := by decide +kernel

theorem box27686_23_gram2051_run : box27686_23_gram2049_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2049_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2049_right

def box27686_23_gram2051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2049_right 0 0 3 7 (160876408654127) false).map Grid.toRows)
def box27686_23_gram2051_left : Option (Grid 12) := box27686_23_gram2051_leftRows.map Grid.ofRows
theorem box27686_23_gram2051_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2049_right 0 0 3 7 (160876408654127) false = box27686_23_gram2051_left := by decide +kernel

def box27686_23_gram2051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2049_right 0 0 3 7 (160876408654127) true).map Grid.toRows)
def box27686_23_gram2051_right : Option (Grid 12) := box27686_23_gram2051_rightRows.map Grid.ofRows
theorem box27686_23_gram2051_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2049_right 0 0 3 7 (160876408654127) true = box27686_23_gram2051_right := by decide +kernel

theorem box27686_23_gram2052_run : box27686_23_gram2051_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2051_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2051_left

def box27686_23_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2051_left 0 0 1 10 (71586646132273) false).map Grid.toRows)
def box27686_23_gram2052_left : Option (Grid 12) := box27686_23_gram2052_leftRows.map Grid.ofRows
theorem box27686_23_gram2052_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2051_left 0 0 1 10 (71586646132273) false = box27686_23_gram2052_left := by decide +kernel

def box27686_23_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2051_left 0 0 1 10 (71586646132273) true).map Grid.toRows)
def box27686_23_gram2052_right : Option (Grid 12) := box27686_23_gram2052_rightRows.map Grid.ofRows
theorem box27686_23_gram2052_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2051_left 0 0 1 10 (71586646132273) true = box27686_23_gram2052_right := by decide +kernel

def box27686_23_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2052_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_23_gram2064_run0 : Option (Grid 12) := box27686_23_gram2064_run0Rows.map Grid.ofRows
theorem box27686_23_gram2064_run0_eq : (box27686_23_gram2052_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_23_gram2064_run0 := by decide +kernel

theorem box27686_23_gram2064_run : box27686_23_gram2052_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_23_gram2064_run0 :=
  box27686_23_gram2064_run0_eq

def box27686_23_gram2064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2064_run0 0 0 1 7 (-54016543947882) false).map Grid.toRows)
def box27686_23_gram2064_left : Option (Grid 12) := box27686_23_gram2064_leftRows.map Grid.ofRows
theorem box27686_23_gram2064_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2064_run0 0 0 1 7 (-54016543947882) false = box27686_23_gram2064_left := by decide +kernel

def box27686_23_gram2064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2064_run0 0 0 1 7 (-54016543947882) true).map Grid.toRows)
def box27686_23_gram2064_right : Option (Grid 12) := box27686_23_gram2064_rightRows.map Grid.ofRows
theorem box27686_23_gram2064_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2064_run0 0 0 1 7 (-54016543947882) true = box27686_23_gram2064_right := by decide +kernel

theorem box27686_23_gram2070_run : box27686_23_gram2064_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2064_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2064_right

def box27686_23_gram2070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2064_right 0 0 3 7 (137204055970337) false).map Grid.toRows)
def box27686_23_gram2070_left : Option (Grid 12) := box27686_23_gram2070_leftRows.map Grid.ofRows
theorem box27686_23_gram2070_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2064_right 0 0 3 7 (137204055970337) false = box27686_23_gram2070_left := by decide +kernel

def box27686_23_gram2070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2064_right 0 0 3 7 (137204055970337) true).map Grid.toRows)
def box27686_23_gram2070_right : Option (Grid 12) := box27686_23_gram2070_rightRows.map Grid.ofRows
theorem box27686_23_gram2070_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2064_right 0 0 3 7 (137204055970337) true = box27686_23_gram2070_right := by decide +kernel

def box27686_23_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2070_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_23_gram2071_run0 : Option (Grid 12) := box27686_23_gram2071_run0Rows.map Grid.ofRows
theorem box27686_23_gram2071_run0_eq : (box27686_23_gram2070_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram2071_run0 := by decide +kernel

theorem box27686_23_gram2071_run : box27686_23_gram2070_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram2071_run0 :=
  box27686_23_gram2071_run0_eq

def box27686_23_gram2071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2071_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
def box27686_23_gram2071_left : Option (Grid 12) := box27686_23_gram2071_leftRows.map Grid.ofRows
theorem box27686_23_gram2071_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2071_run0 0 0 1 10 (94359057447178) false = box27686_23_gram2071_left := by decide +kernel

def box27686_23_gram2071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2071_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
def box27686_23_gram2071_right : Option (Grid 12) := box27686_23_gram2071_rightRows.map Grid.ofRows
theorem box27686_23_gram2071_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2071_run0 0 0 1 10 (94359057447178) true = box27686_23_gram2071_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
