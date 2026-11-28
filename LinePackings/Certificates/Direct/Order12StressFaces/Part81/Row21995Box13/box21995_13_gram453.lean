module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram333_right.bind (run row21995Orientation.signs 2 0xb39898b1))).map Grid.toRows)
private def box21995_13_gram453_run0 : Option (Grid 12) := box21995_13_gram453_run0Rows.map Grid.ofRows
private theorem box21995_13_gram453_run0_eq : (box21995_13_gram333_right.bind (run row21995Orientation.signs 2 0xb39898b1)) = box21995_13_gram453_run0 := by decide +kernel

private theorem box21995_13_gram453_run : box21995_13_gram333_right.bind (run row21995Orientation.signs 2 0xb39898b1) = box21995_13_gram453_run0 :=
  box21995_13_gram453_run0_eq

private def box21995_13_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram453_run0 0 0 0 5 (187478418084601) false).map Grid.toRows)
private def box21995_13_gram453_left : Option (Grid 12) := box21995_13_gram453_leftRows.map Grid.ofRows
private theorem box21995_13_gram453_left_eq : splitChild? row21995Orientation.signs box21995_13_gram453_run0 0 0 0 5 (187478418084601) false = box21995_13_gram453_left := by decide +kernel

private def box21995_13_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram453_run0 0 0 0 5 (187478418084601) true).map Grid.toRows)
private def box21995_13_gram453_right : Option (Grid 12) := box21995_13_gram453_rightRows.map Grid.ofRows
private theorem box21995_13_gram453_right_eq : splitChild? row21995Orientation.signs box21995_13_gram453_run0 0 0 0 5 (187478418084601) true = box21995_13_gram453_right := by decide +kernel

private theorem box21995_13_gram454_run : box21995_13_gram453_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram453_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram453_left

private def box21995_13_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram453_left 0 0 1 11 (148033142990482) false).map Grid.toRows)
private def box21995_13_gram454_left : Option (Grid 12) := box21995_13_gram454_leftRows.map Grid.ofRows
private theorem box21995_13_gram454_left_eq : splitChild? row21995Orientation.signs box21995_13_gram453_left 0 0 1 11 (148033142990482) false = box21995_13_gram454_left := by decide +kernel

private def box21995_13_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram453_left 0 0 1 11 (148033142990482) true).map Grid.toRows)
private def box21995_13_gram454_right : Option (Grid 12) := box21995_13_gram454_rightRows.map Grid.ofRows
private theorem box21995_13_gram454_right_eq : splitChild? row21995Orientation.signs box21995_13_gram453_left 0 0 1 11 (148033142990482) true = box21995_13_gram454_right := by decide +kernel

private theorem box21995_13_gram455_run : box21995_13_gram454_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram454_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram454_left

private def box21995_13_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram454_left 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box21995_13_gram455_left : Option (Grid 12) := box21995_13_gram455_leftRows.map Grid.ofRows
private theorem box21995_13_gram455_left_eq : splitChild? row21995Orientation.signs box21995_13_gram454_left 0 0 0 5 (176737634209115) false = box21995_13_gram455_left := by decide +kernel

private def box21995_13_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram454_left 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box21995_13_gram455_right : Option (Grid 12) := box21995_13_gram455_rightRows.map Grid.ofRows
private theorem box21995_13_gram455_right_eq : splitChild? row21995Orientation.signs box21995_13_gram454_left 0 0 0 5 (176737634209115) true = box21995_13_gram455_right := by decide +kernel

private def box21995_13_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram455_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051))).map Grid.toRows)
private def box21995_13_gram456_run0 : Option (Grid 12) := box21995_13_gram456_run0Rows.map Grid.ofRows
private theorem box21995_13_gram456_run0_eq : (box21995_13_gram455_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051)) = box21995_13_gram456_run0 := by decide +kernel

private theorem box21995_13_gram456_run : box21995_13_gram455_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051) = box21995_13_gram456_run0 :=
  box21995_13_gram456_run0_eq

def box21995_13_gram456 : Tree 12 := .close 5 0x98b18130809390b1b051
private theorem box21995_13_gram456_checked : box21995_13_gram456.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram455_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram456_run (by decide +kernel)

private theorem box21995_13_gram457_run : box21995_13_gram455_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram455_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram455_right

private def box21995_13_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram455_right 0 0 1 11 (142562649768293) false).map Grid.toRows)
private def box21995_13_gram457_left : Option (Grid 12) := box21995_13_gram457_leftRows.map Grid.ofRows
private theorem box21995_13_gram457_left_eq : splitChild? row21995Orientation.signs box21995_13_gram455_right 0 0 1 11 (142562649768293) false = box21995_13_gram457_left := by decide +kernel

private def box21995_13_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram455_right 0 0 1 11 (142562649768293) true).map Grid.toRows)
private def box21995_13_gram457_right : Option (Grid 12) := box21995_13_gram457_rightRows.map Grid.ofRows
private theorem box21995_13_gram457_right_eq : splitChild? row21995Orientation.signs box21995_13_gram455_right 0 0 1 11 (142562649768293) true = box21995_13_gram457_right := by decide +kernel

private def box21995_13_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram457_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051))).map Grid.toRows)
private def box21995_13_gram458_run0 : Option (Grid 12) := box21995_13_gram458_run0Rows.map Grid.ofRows
private theorem box21995_13_gram458_run0_eq : (box21995_13_gram457_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051)) = box21995_13_gram458_run0 := by decide +kernel

private theorem box21995_13_gram458_run : box21995_13_gram457_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051) = box21995_13_gram458_run0 :=
  box21995_13_gram458_run0_eq

def box21995_13_gram458 : Tree 12 := .close 7 0xb031b39898b18130809390b1b051
private theorem box21995_13_gram458_checked : box21995_13_gram458.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram457_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram458_run (by decide +kernel)

private def box21995_13_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram457_right.bind (run row21995Orientation.signs 4 0x10b8809390b1b051))).map Grid.toRows)
private def box21995_13_gram459_run0 : Option (Grid 12) := box21995_13_gram459_run0Rows.map Grid.ofRows
private theorem box21995_13_gram459_run0_eq : (box21995_13_gram457_right.bind (run row21995Orientation.signs 4 0x10b8809390b1b051)) = box21995_13_gram459_run0 := by decide +kernel

private theorem box21995_13_gram459_run : box21995_13_gram457_right.bind (run row21995Orientation.signs 4 0x10b8809390b1b051) = box21995_13_gram459_run0 :=
  box21995_13_gram459_run0_eq

def box21995_13_gram459 : Tree 12 := .close 4 0x10b8809390b1b051
private theorem box21995_13_gram459_checked : box21995_13_gram459.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram457_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram459_run (by decide +kernel)

def box21995_13_gram457 : Tree 12 := .split 0 0x0 1 11 (142562649768293) box21995_13_gram458 box21995_13_gram459
private theorem box21995_13_gram457_checked : box21995_13_gram457.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram455_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram457_run box21995_13_gram457_left_eq box21995_13_gram457_right_eq box21995_13_gram458_checked box21995_13_gram459_checked

def box21995_13_gram455 : Tree 12 := .split 0 0x0 0 5 (176737634209115) box21995_13_gram456 box21995_13_gram457
private theorem box21995_13_gram455_checked : box21995_13_gram455.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram454_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram455_run box21995_13_gram455_left_eq box21995_13_gram455_right_eq box21995_13_gram456_checked box21995_13_gram457_checked

private def box21995_13_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram454_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_13_gram460_run0 : Option (Grid 12) := box21995_13_gram460_run0Rows.map Grid.ofRows
private theorem box21995_13_gram460_run0_eq : (box21995_13_gram454_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_13_gram460_run0 := by decide +kernel

private theorem box21995_13_gram460_run : box21995_13_gram454_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_13_gram460_run0 :=
  box21995_13_gram460_run0_eq

def box21995_13_gram460 : Tree 12 := .close 1 0x98b1
private theorem box21995_13_gram460_checked : box21995_13_gram460.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram454_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram460_run (by decide +kernel)

def box21995_13_gram454 : Tree 12 := .split 0 0x0 1 11 (148033142990482) box21995_13_gram455 box21995_13_gram460
private theorem box21995_13_gram454_checked : box21995_13_gram454.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram453_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram454_run box21995_13_gram454_left_eq box21995_13_gram454_right_eq box21995_13_gram455_checked box21995_13_gram460_checked

private theorem box21995_13_gram461_run : box21995_13_gram453_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram453_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram453_right

private def box21995_13_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram453_right 0 0 1 11 (148033142990482) false).map Grid.toRows)
private def box21995_13_gram461_left : Option (Grid 12) := box21995_13_gram461_leftRows.map Grid.ofRows
private theorem box21995_13_gram461_left_eq : splitChild? row21995Orientation.signs box21995_13_gram453_right 0 0 1 11 (148033142990482) false = box21995_13_gram461_left := by decide +kernel

private def box21995_13_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram453_right 0 0 1 11 (148033142990482) true).map Grid.toRows)
private def box21995_13_gram461_right : Option (Grid 12) := box21995_13_gram461_rightRows.map Grid.ofRows
private theorem box21995_13_gram461_right_eq : splitChild? row21995Orientation.signs box21995_13_gram453_right 0 0 1 11 (148033142990482) true = box21995_13_gram461_right := by decide +kernel

private def box21995_13_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram461_left.bind (run row21995Orientation.signs 2 0x80b9b051))).map Grid.toRows)
private def box21995_13_gram462_run0 : Option (Grid 12) := box21995_13_gram462_run0Rows.map Grid.ofRows
private theorem box21995_13_gram462_run0_eq : (box21995_13_gram461_left.bind (run row21995Orientation.signs 2 0x80b9b051)) = box21995_13_gram462_run0 := by decide +kernel

private theorem box21995_13_gram462_run : box21995_13_gram461_left.bind (run row21995Orientation.signs 2 0x80b9b051) = box21995_13_gram462_run0 :=
  box21995_13_gram462_run0_eq

private def box21995_13_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram462_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box21995_13_gram462_left : Option (Grid 12) := box21995_13_gram462_leftRows.map Grid.ofRows
private theorem box21995_13_gram462_left_eq : splitChild? row21995Orientation.signs box21995_13_gram462_run0 0 0 0 5 (198219201960087) false = box21995_13_gram462_left := by decide +kernel

private def box21995_13_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram462_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box21995_13_gram462_right : Option (Grid 12) := box21995_13_gram462_rightRows.map Grid.ofRows
private theorem box21995_13_gram462_right_eq : splitChild? row21995Orientation.signs box21995_13_gram462_run0 0 0 0 5 (198219201960087) true = box21995_13_gram462_right := by decide +kernel

private theorem box21995_13_gram463_run : box21995_13_gram462_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram462_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram462_left

private def box21995_13_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram462_left 0 0 1 11 (142562649768293) false).map Grid.toRows)
private def box21995_13_gram463_left : Option (Grid 12) := box21995_13_gram463_leftRows.map Grid.ofRows
private theorem box21995_13_gram463_left_eq : splitChild? row21995Orientation.signs box21995_13_gram462_left 0 0 1 11 (142562649768293) false = box21995_13_gram463_left := by decide +kernel

private def box21995_13_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram462_left 0 0 1 11 (142562649768293) true).map Grid.toRows)
private def box21995_13_gram463_right : Option (Grid 12) := box21995_13_gram463_rightRows.map Grid.ofRows
private theorem box21995_13_gram463_right_eq : splitChild? row21995Orientation.signs box21995_13_gram462_left 0 0 1 11 (142562649768293) true = box21995_13_gram463_right := by decide +kernel

private theorem box21995_13_gram464_run : box21995_13_gram463_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram463_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram463_left

private def box21995_13_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram463_left 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box21995_13_gram464_left : Option (Grid 12) := box21995_13_gram464_leftRows.map Grid.ofRows
private theorem box21995_13_gram464_left_eq : splitChild? row21995Orientation.signs box21995_13_gram463_left 0 0 0 5 (192848810022344) false = box21995_13_gram464_left := by decide +kernel

private def box21995_13_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram463_left 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box21995_13_gram464_right : Option (Grid 12) := box21995_13_gram464_rightRows.map Grid.ofRows
private theorem box21995_13_gram464_right_eq : splitChild? row21995Orientation.signs box21995_13_gram463_left 0 0 0 5 (192848810022344) true = box21995_13_gram464_right := by decide +kernel

private def box21995_13_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram464_left.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310))).map Grid.toRows)
private def box21995_13_gram465_run0 : Option (Grid 12) := box21995_13_gram465_run0Rows.map Grid.ofRows
private theorem box21995_13_gram465_run0_eq : (box21995_13_gram464_left.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310)) = box21995_13_gram465_run0 := by decide +kernel

private theorem box21995_13_gram465_run : box21995_13_gram464_left.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310) = box21995_13_gram465_run0 :=
  box21995_13_gram465_run0_eq

def box21995_13_gram465 : Tree 12 := .close 7 0xb031b39898b3b39898b3b3515310
private theorem box21995_13_gram465_checked : box21995_13_gram465.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram464_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram465_run (by decide +kernel)

private def box21995_13_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram464_right.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310))).map Grid.toRows)
private def box21995_13_gram466_run0 : Option (Grid 12) := box21995_13_gram466_run0Rows.map Grid.ofRows
private theorem box21995_13_gram466_run0_eq : (box21995_13_gram464_right.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310)) = box21995_13_gram466_run0 := by decide +kernel

private theorem box21995_13_gram466_run : box21995_13_gram464_right.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310) = box21995_13_gram466_run0 :=
  box21995_13_gram466_run0_eq

def box21995_13_gram466 : Tree 12 := .close 7 0xb031b39898b3b39898b3b3515310
private theorem box21995_13_gram466_checked : box21995_13_gram466.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram464_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram466_run (by decide +kernel)

def box21995_13_gram464 : Tree 12 := .split 0 0x0 0 5 (192848810022344) box21995_13_gram465 box21995_13_gram466
private theorem box21995_13_gram464_checked : box21995_13_gram464.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram463_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram464_run box21995_13_gram464_left_eq box21995_13_gram464_right_eq box21995_13_gram465_checked box21995_13_gram466_checked

private def box21995_13_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram463_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_13_gram467_run0 : Option (Grid 12) := box21995_13_gram467_run0Rows.map Grid.ofRows
private theorem box21995_13_gram467_run0_eq : (box21995_13_gram463_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_13_gram467_run0 := by decide +kernel

private theorem box21995_13_gram467_run : box21995_13_gram463_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_13_gram467_run0 :=
  box21995_13_gram467_run0_eq

def box21995_13_gram467 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_13_gram467_checked : box21995_13_gram467.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram463_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram467_run (by decide +kernel)

def box21995_13_gram463 : Tree 12 := .split 0 0x0 1 11 (142562649768293) box21995_13_gram464 box21995_13_gram467
private theorem box21995_13_gram463_checked : box21995_13_gram463.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram462_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram463_run box21995_13_gram463_left_eq box21995_13_gram463_right_eq box21995_13_gram464_checked box21995_13_gram467_checked

private def box21995_13_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram462_right.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9b39898b39083b753b2532153a0b260b291b0b690b39898b380b39083b25360b2b6903210a3b980b9b398738598b39083b25321538053b351b051325021505310))).map Grid.toRows)
private def box21995_13_gram468_run0 : Option (Grid 12) := box21995_13_gram468_run0Rows.map Grid.ofRows
private theorem box21995_13_gram468_run0_eq : (box21995_13_gram462_right.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9b39898b39083b753b2532153a0b260b291b0b690b39898b380b39083b25360b2b6903210a3b980b9b398738598b39083b25321538053b351b051325021505310)) = box21995_13_gram468_run0 := by decide +kernel

private def box21995_13_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram468_run0.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9))).map Grid.toRows)
private def box21995_13_gram468_run32 : Option (Grid 12) := box21995_13_gram468_run32Rows.map Grid.ofRows
private theorem box21995_13_gram468_run32_eq : (box21995_13_gram468_run0.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9)) = box21995_13_gram468_run32 := by decide +kernel

private def box21995_13_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram468_run32.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398))).map Grid.toRows)
private def box21995_13_gram468_run64 : Option (Grid 12) := box21995_13_gram468_run64Rows.map Grid.ofRows
private theorem box21995_13_gram468_run64_eq : (box21995_13_gram468_run32.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398)) = box21995_13_gram468_run64 := by decide +kernel

private def box21995_13_gram468_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram468_run64.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b2534091))).map Grid.toRows)
private def box21995_13_gram468_run96 : Option (Grid 12) := box21995_13_gram468_run96Rows.map Grid.ofRows
private theorem box21995_13_gram468_run96_eq : (box21995_13_gram468_run64.bind (run row21995Orientation.signs 32 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b2534091)) = box21995_13_gram468_run96 := by decide +kernel

private def box21995_13_gram468_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram468_run96.bind (run row21995Orientation.signs 15 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398))).map Grid.toRows)
private def box21995_13_gram468_run128 : Option (Grid 12) := box21995_13_gram468_run128Rows.map Grid.ofRows
private theorem box21995_13_gram468_run128_eq : (box21995_13_gram468_run96.bind (run row21995Orientation.signs 15 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398)) = box21995_13_gram468_run128 := by decide +kernel

private theorem box21995_13_gram468_run : box21995_13_gram462_right.bind (run row21995Orientation.signs 143 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9b39898b39083b753b2532153a0b260b291b0b690b39898b380b39083b25360b2b6903210a3b980b9b398738598b39083b25321538053b351b051325021505310) = box21995_13_gram468_run128 :=
  run_from_eq row21995Orientation.signs 32 111 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9b39898b39083b753b2532153a0b260b291b0b690b39898b380b39083b25360b2b6903210a3b980b9b398738598b39083b25321538053b351b051325021505310 box21995_13_gram468_run0_eq (run_from_eq row21995Orientation.signs 32 79 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9 box21995_13_gram468_run32_eq (run_from_eq row21995Orientation.signs 32 47 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398 box21995_13_gram468_run64_eq (run_from_eq row21995Orientation.signs 32 15 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b2534091 box21995_13_gram468_run96_eq (box21995_13_gram468_run128_eq))))

private def box21995_13_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram468_run128 0 0 1 11 (142562649768293) false).map Grid.toRows)
private def box21995_13_gram468_left : Option (Grid 12) := box21995_13_gram468_leftRows.map Grid.ofRows
private theorem box21995_13_gram468_left_eq : splitChild? row21995Orientation.signs box21995_13_gram468_run128 0 0 1 11 (142562649768293) false = box21995_13_gram468_left := by decide +kernel

private def box21995_13_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram468_run128 0 0 1 11 (142562649768293) true).map Grid.toRows)
private def box21995_13_gram468_right : Option (Grid 12) := box21995_13_gram468_rightRows.map Grid.ofRows
private theorem box21995_13_gram468_right_eq : splitChild? row21995Orientation.signs box21995_13_gram468_run128 0 0 1 11 (142562649768293) true = box21995_13_gram468_right := by decide +kernel

private def box21995_13_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram468_left.bind (run row21995Orientation.signs 15 0xa096a975a5b195b1a0b19781a1b091b0a64071a9a09797a5a5b19781b051))).map Grid.toRows)
private def box21995_13_gram469_run0 : Option (Grid 12) := box21995_13_gram469_run0Rows.map Grid.ofRows
private theorem box21995_13_gram469_run0_eq : (box21995_13_gram468_left.bind (run row21995Orientation.signs 15 0xa096a975a5b195b1a0b19781a1b091b0a64071a9a09797a5a5b19781b051)) = box21995_13_gram469_run0 := by decide +kernel

private theorem box21995_13_gram469_run : box21995_13_gram468_left.bind (run row21995Orientation.signs 15 0xa096a975a5b195b1a0b19781a1b091b0a64071a9a09797a5a5b19781b051) = box21995_13_gram469_run0 :=
  box21995_13_gram469_run0_eq

def box21995_13_gram469 : Tree 12 := .close 15 0xa096a975a5b195b1a0b19781a1b091b0a64071a9a09797a5a5b19781b051
private theorem box21995_13_gram469_checked : box21995_13_gram469.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram468_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram469_run (by decide +kernel)

private def box21995_13_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram468_right.bind (run row21995Orientation.signs 24 0x84a7a897a98797a574a5a975a875a8b3a5b395b3a893a9b1a5b195b154b1a3b1b4a1849174919781b35191b0b4609460))).map Grid.toRows)
private def box21995_13_gram470_run0 : Option (Grid 12) := box21995_13_gram470_run0Rows.map Grid.ofRows
private theorem box21995_13_gram470_run0_eq : (box21995_13_gram468_right.bind (run row21995Orientation.signs 24 0x84a7a897a98797a574a5a975a875a8b3a5b395b3a893a9b1a5b195b154b1a3b1b4a1849174919781b35191b0b4609460)) = box21995_13_gram470_run0 := by decide +kernel

private theorem box21995_13_gram470_run : box21995_13_gram468_right.bind (run row21995Orientation.signs 24 0x84a7a897a98797a574a5a975a875a8b3a5b395b3a893a9b1a5b195b154b1a3b1b4a1849174919781b35191b0b4609460) = box21995_13_gram470_run0 :=
  box21995_13_gram470_run0_eq

def box21995_13_gram470 : Tree 12 := .close 24 0x84a7a897a98797a574a5a975a875a8b3a5b395b3a893a9b1a5b195b154b1a3b1b4a1849174919781b35191b0b4609460
private theorem box21995_13_gram470_checked : box21995_13_gram470.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram468_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram470_run (by decide +kernel)

def box21995_13_gram468 : Tree 12 := .split 143 0x74ba71a997b8b398a194a16498b34091a69061909460b72070a997b8b398a097a09460b24091a9b0b6909460b72070a997b8a094a06498b3b753b25360b24091b690a6909460b72060b27032a0b14091b6909460b398a06498b3b25340919460a64071203210b398a09798b3849360b240914351a6b0b690a690946097b8b398a09798b3b753b253215360b254b14091b4a0b690b4609460321097b8b398a097738598b385b3b753b253215360b24091b6909460b7203210a1b997b8b398738598b385b3b253215360b27032a091409191b0b6909460b72095103210a1b9b39898b39083b753b2532153a0b260b291b0b690b39898b380b39083b25360b2b6903210a3b980b9b398738598b39083b25321538053b351b051325021505310 1 11 (142562649768293) box21995_13_gram469 box21995_13_gram470
private theorem box21995_13_gram468_checked : box21995_13_gram468.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram462_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram468_run box21995_13_gram468_left_eq box21995_13_gram468_right_eq box21995_13_gram469_checked box21995_13_gram470_checked

def box21995_13_gram462 : Tree 12 := .split 2 0x80b9b051 0 5 (198219201960087) box21995_13_gram463 box21995_13_gram468
private theorem box21995_13_gram462_checked : box21995_13_gram462.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram461_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram462_run box21995_13_gram462_left_eq box21995_13_gram462_right_eq box21995_13_gram463_checked box21995_13_gram468_checked

private def box21995_13_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram461_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_13_gram471_run0 : Option (Grid 12) := box21995_13_gram471_run0Rows.map Grid.ofRows
private theorem box21995_13_gram471_run0_eq : (box21995_13_gram461_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_13_gram471_run0 := by decide +kernel

private theorem box21995_13_gram471_run : box21995_13_gram461_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_13_gram471_run0 :=
  box21995_13_gram471_run0_eq

def box21995_13_gram471 : Tree 12 := .close 1 0x98b1
private theorem box21995_13_gram471_checked : box21995_13_gram471.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram461_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram471_run (by decide +kernel)

def box21995_13_gram461 : Tree 12 := .split 0 0x0 1 11 (148033142990482) box21995_13_gram462 box21995_13_gram471
private theorem box21995_13_gram461_checked : box21995_13_gram461.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram453_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram461_run box21995_13_gram461_left_eq box21995_13_gram461_right_eq box21995_13_gram462_checked box21995_13_gram471_checked

def box21995_13_gram453 : Tree 12 := .split 2 0xb39898b1 0 5 (187478418084601) box21995_13_gram454 box21995_13_gram461
theorem box21995_13_gram453_checked : box21995_13_gram453.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram333_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram453_run box21995_13_gram453_left_eq box21995_13_gram453_right_eq box21995_13_gram454_checked box21995_13_gram461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
