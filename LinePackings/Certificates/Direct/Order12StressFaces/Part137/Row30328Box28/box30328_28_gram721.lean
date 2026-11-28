module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram721_run : box30328_28_gram671_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram671_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram671_right

private def box30328_28_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram671_right 0 0 0 7 (160161524887090) false).map Grid.toRows)
private def box30328_28_gram721_left : Option (Grid 12) := box30328_28_gram721_leftRows.map Grid.ofRows
private theorem box30328_28_gram721_left_eq : splitChild? row30328Orientation.signs box30328_28_gram671_right 0 0 0 7 (160161524887090) false = box30328_28_gram721_left := by decide +kernel

private def box30328_28_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram671_right 0 0 0 7 (160161524887090) true).map Grid.toRows)
private def box30328_28_gram721_right : Option (Grid 12) := box30328_28_gram721_rightRows.map Grid.ofRows
private theorem box30328_28_gram721_right_eq : splitChild? row30328Orientation.signs box30328_28_gram671_right 0 0 0 7 (160161524887090) true = box30328_28_gram721_right := by decide +kernel

private theorem box30328_28_gram722_run : box30328_28_gram721_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram721_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram721_left

private def box30328_28_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram721_left 0 0 5 7 (-167377988158825) false).map Grid.toRows)
private def box30328_28_gram722_left : Option (Grid 12) := box30328_28_gram722_leftRows.map Grid.ofRows
private theorem box30328_28_gram722_left_eq : splitChild? row30328Orientation.signs box30328_28_gram721_left 0 0 5 7 (-167377988158825) false = box30328_28_gram722_left := by decide +kernel

private def box30328_28_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram721_left 0 0 5 7 (-167377988158825) true).map Grid.toRows)
private def box30328_28_gram722_right : Option (Grid 12) := box30328_28_gram722_rightRows.map Grid.ofRows
private theorem box30328_28_gram722_right_eq : splitChild? row30328Orientation.signs box30328_28_gram721_left 0 0 5 7 (-167377988158825) true = box30328_28_gram722_right := by decide +kernel

private def box30328_28_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram722_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram723_run0 : Option (Grid 12) := box30328_28_gram723_run0Rows.map Grid.ofRows
private theorem box30328_28_gram723_run0_eq : (box30328_28_gram722_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram723_run0 := by decide +kernel

private theorem box30328_28_gram723_run : box30328_28_gram722_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram723_run0 :=
  box30328_28_gram723_run0_eq

def box30328_28_gram723 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram723_checked : box30328_28_gram723.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram722_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram723_run (by decide +kernel)

private theorem box30328_28_gram724_run : box30328_28_gram722_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram722_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram722_right

private def box30328_28_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram722_right 0 0 0 5 (186598911097747) false).map Grid.toRows)
private def box30328_28_gram724_left : Option (Grid 12) := box30328_28_gram724_leftRows.map Grid.ofRows
private theorem box30328_28_gram724_left_eq : splitChild? row30328Orientation.signs box30328_28_gram722_right 0 0 0 5 (186598911097747) false = box30328_28_gram724_left := by decide +kernel

private def box30328_28_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram722_right 0 0 0 5 (186598911097747) true).map Grid.toRows)
private def box30328_28_gram724_right : Option (Grid 12) := box30328_28_gram724_rightRows.map Grid.ofRows
private theorem box30328_28_gram724_right_eq : splitChild? row30328Orientation.signs box30328_28_gram722_right 0 0 0 5 (186598911097747) true = box30328_28_gram724_right := by decide +kernel

private def box30328_28_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram724_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram725_run0 : Option (Grid 12) := box30328_28_gram725_run0Rows.map Grid.ofRows
private theorem box30328_28_gram725_run0_eq : (box30328_28_gram724_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram725_run0 := by decide +kernel

private theorem box30328_28_gram725_run : box30328_28_gram724_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram725_run0 :=
  box30328_28_gram725_run0_eq

private def box30328_28_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram725_run0 0 0 0 7 (139561528955482) false).map Grid.toRows)
private def box30328_28_gram725_left : Option (Grid 12) := box30328_28_gram725_leftRows.map Grid.ofRows
private theorem box30328_28_gram725_left_eq : splitChild? row30328Orientation.signs box30328_28_gram725_run0 0 0 0 7 (139561528955482) false = box30328_28_gram725_left := by decide +kernel

private def box30328_28_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram725_run0 0 0 0 7 (139561528955482) true).map Grid.toRows)
private def box30328_28_gram725_right : Option (Grid 12) := box30328_28_gram725_rightRows.map Grid.ofRows
private theorem box30328_28_gram725_right_eq : splitChild? row30328Orientation.signs box30328_28_gram725_run0 0 0 0 7 (139561528955482) true = box30328_28_gram725_right := by decide +kernel

private def box30328_28_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram725_left.bind (run row30328Orientation.signs 2 0x65723270))).map Grid.toRows)
private def box30328_28_gram726_run0 : Option (Grid 12) := box30328_28_gram726_run0Rows.map Grid.ofRows
private theorem box30328_28_gram726_run0_eq : (box30328_28_gram725_left.bind (run row30328Orientation.signs 2 0x65723270)) = box30328_28_gram726_run0 := by decide +kernel

private theorem box30328_28_gram726_run : box30328_28_gram725_left.bind (run row30328Orientation.signs 2 0x65723270) = box30328_28_gram726_run0 :=
  box30328_28_gram726_run0_eq

private def box30328_28_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram726_run0 0 0 5 7 (-148045336146918) false).map Grid.toRows)
private def box30328_28_gram726_left : Option (Grid 12) := box30328_28_gram726_leftRows.map Grid.ofRows
private theorem box30328_28_gram726_left_eq : splitChild? row30328Orientation.signs box30328_28_gram726_run0 0 0 5 7 (-148045336146918) false = box30328_28_gram726_left := by decide +kernel

private def box30328_28_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram726_run0 0 0 5 7 (-148045336146918) true).map Grid.toRows)
private def box30328_28_gram726_right : Option (Grid 12) := box30328_28_gram726_rightRows.map Grid.ofRows
private theorem box30328_28_gram726_right_eq : splitChild? row30328Orientation.signs box30328_28_gram726_run0 0 0 5 7 (-148045336146918) true = box30328_28_gram726_right := by decide +kernel

private def box30328_28_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram726_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram727_run0 : Option (Grid 12) := box30328_28_gram727_run0Rows.map Grid.ofRows
private theorem box30328_28_gram727_run0_eq : (box30328_28_gram726_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram727_run0 := by decide +kernel

private theorem box30328_28_gram727_run : box30328_28_gram726_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram727_run0 :=
  box30328_28_gram727_run0_eq

def box30328_28_gram727 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram727_checked : box30328_28_gram727.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram726_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram727_run (by decide +kernel)

private def box30328_28_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram726_right.bind (run row30328Orientation.signs 32 0x8052853253a082a032a05380a870a85087308520531082b6a3723172805286b086a082a032a0b0a782b6a2b5a0b571a58073a672a3726052a8b087b0a1b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a6726572a3726052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_28_gram728_run0 : Option (Grid 12) := box30328_28_gram728_run0Rows.map Grid.ofRows
private theorem box30328_28_gram728_run0_eq : (box30328_28_gram726_right.bind (run row30328Orientation.signs 32 0x8052853253a082a032a05380a870a85087308520531082b6a3723172805286b086a082a032a0b0a782b6a2b5a0b571a58073a672a3726052a8b087b0a1b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a6726572a3726052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075)) = box30328_28_gram728_run0 := by decide +kernel

private def box30328_28_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram728_run0.bind (run row30328Orientation.signs 23 0x8052853253a082a032a05380a870a85087308520531082b6a3723172805286b086a082a032a0b0a782b6a2b5a0b5))).map Grid.toRows)
private def box30328_28_gram728_run32 : Option (Grid 12) := box30328_28_gram728_run32Rows.map Grid.ofRows
private theorem box30328_28_gram728_run32_eq : (box30328_28_gram728_run0.bind (run row30328Orientation.signs 23 0x8052853253a082a032a05380a870a85087308520531082b6a3723172805286b086a082a032a0b0a782b6a2b5a0b5)) = box30328_28_gram728_run32 := by decide +kernel

private theorem box30328_28_gram728_run : box30328_28_gram726_right.bind (run row30328Orientation.signs 55 0x8052853253a082a032a05380a870a85087308520531082b6a3723172805286b086a082a032a0b0a782b6a2b5a0b571a58073a672a3726052a8b087b0a1b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a6726572a3726052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075) = box30328_28_gram728_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x8052853253a082a032a05380a870a85087308520531082b6a3723172805286b086a082a032a0b0a782b6a2b5a0b571a58073a672a3726052a8b087b0a1b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a6726572a3726052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075 box30328_28_gram728_run0_eq (box30328_28_gram728_run32_eq)

def box30328_28_gram728 : Tree 12 := .close 55 0x8052853253a082a032a05380a870a85087308520531082b6a3723172805286b086a082a032a0b0a782b6a2b5a0b571a58073a672a3726052a8b087b0a1b086a0b2a072a032a0a8b7b0a7a2b5a0b5b0a58073a6726572a3726052a8b087b0b2a072a065a7b0a7a0b5b0a5ba75b075
private theorem box30328_28_gram728_checked : box30328_28_gram728.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram726_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram728_run (by decide +kernel)

def box30328_28_gram726 : Tree 12 := .split 2 0x65723270 5 7 (-148045336146918) box30328_28_gram727 box30328_28_gram728
private theorem box30328_28_gram726_checked : box30328_28_gram726.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram725_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram726_run box30328_28_gram726_left_eq box30328_28_gram726_right_eq box30328_28_gram727_checked box30328_28_gram728_checked

private def box30328_28_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram725_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram729_run0 : Option (Grid 12) := box30328_28_gram729_run0Rows.map Grid.ofRows
private theorem box30328_28_gram729_run0_eq : (box30328_28_gram725_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram729_run0 := by decide +kernel

private theorem box30328_28_gram729_run : box30328_28_gram725_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram729_run0 :=
  box30328_28_gram729_run0_eq

def box30328_28_gram729 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram729_checked : box30328_28_gram729.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram725_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram729_run (by decide +kernel)

def box30328_28_gram725 : Tree 12 := .split 1 0x2150 0 7 (139561528955482) box30328_28_gram726 box30328_28_gram729
private theorem box30328_28_gram725_checked : box30328_28_gram725.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram724_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram725_run box30328_28_gram725_left_eq box30328_28_gram725_right_eq box30328_28_gram726_checked box30328_28_gram729_checked

private def box30328_28_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram724_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram730_run0 : Option (Grid 12) := box30328_28_gram730_run0Rows.map Grid.ofRows
private theorem box30328_28_gram730_run0_eq : (box30328_28_gram724_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram730_run0 := by decide +kernel

private theorem box30328_28_gram730_run : box30328_28_gram724_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram730_run0 :=
  box30328_28_gram730_run0_eq

def box30328_28_gram730 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram730_checked : box30328_28_gram730.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram724_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram730_run (by decide +kernel)

def box30328_28_gram724 : Tree 12 := .split 0 0x0 0 5 (186598911097747) box30328_28_gram725 box30328_28_gram730
private theorem box30328_28_gram724_checked : box30328_28_gram724.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram722_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram724_run box30328_28_gram724_left_eq box30328_28_gram724_right_eq box30328_28_gram725_checked box30328_28_gram730_checked

def box30328_28_gram722 : Tree 12 := .split 0 0x0 5 7 (-167377988158825) box30328_28_gram723 box30328_28_gram724
private theorem box30328_28_gram722_checked : box30328_28_gram722.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram721_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram722_run box30328_28_gram722_left_eq box30328_28_gram722_right_eq box30328_28_gram723_checked box30328_28_gram724_checked

private def box30328_28_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram721_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram731_run0 : Option (Grid 12) := box30328_28_gram731_run0Rows.map Grid.ofRows
private theorem box30328_28_gram731_run0_eq : (box30328_28_gram721_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram731_run0 := by decide +kernel

private theorem box30328_28_gram731_run : box30328_28_gram721_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram731_run0 :=
  box30328_28_gram731_run0_eq

def box30328_28_gram731 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram731_checked : box30328_28_gram731.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram721_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram731_run (by decide +kernel)

def box30328_28_gram721 : Tree 12 := .split 0 0x0 0 7 (160161524887090) box30328_28_gram722 box30328_28_gram731
theorem box30328_28_gram721_checked : box30328_28_gram721.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram671_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram721_run box30328_28_gram721_left_eq box30328_28_gram721_right_eq box30328_28_gram722_checked box30328_28_gram731_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
