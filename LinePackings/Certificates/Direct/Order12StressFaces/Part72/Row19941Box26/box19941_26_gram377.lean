module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram377_run : box19941_26_gram209_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram209_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram209_right

private def box19941_26_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram209_right 0 0 1 11 (72955536047272) false).map Grid.toRows)
private def box19941_26_gram377_left : Option (Grid 12) := box19941_26_gram377_leftRows.map Grid.ofRows
private theorem box19941_26_gram377_left_eq : splitChild? row19941Orientation.signs box19941_26_gram209_right 0 0 1 11 (72955536047272) false = box19941_26_gram377_left := by decide +kernel

private def box19941_26_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram209_right 0 0 1 11 (72955536047272) true).map Grid.toRows)
private def box19941_26_gram377_right : Option (Grid 12) := box19941_26_gram377_rightRows.map Grid.ofRows
private theorem box19941_26_gram377_right_eq : splitChild? row19941Orientation.signs box19941_26_gram209_right 0 0 1 11 (72955536047272) true = box19941_26_gram377_right := by decide +kernel

private theorem box19941_26_gram378_run : box19941_26_gram377_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram377_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram377_left

private def box19941_26_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram377_left 0 0 3 11 (-72955536047273) false).map Grid.toRows)
private def box19941_26_gram378_left : Option (Grid 12) := box19941_26_gram378_leftRows.map Grid.ofRows
private theorem box19941_26_gram378_left_eq : splitChild? row19941Orientation.signs box19941_26_gram377_left 0 0 3 11 (-72955536047273) false = box19941_26_gram378_left := by decide +kernel

private def box19941_26_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram377_left 0 0 3 11 (-72955536047273) true).map Grid.toRows)
private def box19941_26_gram378_right : Option (Grid 12) := box19941_26_gram378_rightRows.map Grid.ofRows
private theorem box19941_26_gram378_right_eq : splitChild? row19941Orientation.signs box19941_26_gram377_left 0 0 3 11 (-72955536047273) true = box19941_26_gram378_right := by decide +kernel

private theorem box19941_26_gram379_run : box19941_26_gram378_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram378_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram378_left

private def box19941_26_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram378_left 0 0 4 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram379_left : Option (Grid 12) := box19941_26_gram379_leftRows.map Grid.ofRows
private theorem box19941_26_gram379_left_eq : splitChild? row19941Orientation.signs box19941_26_gram378_left 0 0 4 11 (163502023937161) false = box19941_26_gram379_left := by decide +kernel

private def box19941_26_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram378_left 0 0 4 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram379_right : Option (Grid 12) := box19941_26_gram379_rightRows.map Grid.ofRows
private theorem box19941_26_gram379_right_eq : splitChild? row19941Orientation.signs box19941_26_gram378_left 0 0 4 11 (163502023937161) true = box19941_26_gram379_right := by decide +kernel

private theorem box19941_26_gram380_run : box19941_26_gram379_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram379_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram379_left

private def box19941_26_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram379_left 0 0 1 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram380_left : Option (Grid 12) := box19941_26_gram380_leftRows.map Grid.ofRows
private theorem box19941_26_gram380_left_eq : splitChild? row19941Orientation.signs box19941_26_gram379_left 0 0 1 11 (50318914074800) false = box19941_26_gram380_left := by decide +kernel

private def box19941_26_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram379_left 0 0 1 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram380_right : Option (Grid 12) := box19941_26_gram380_rightRows.map Grid.ofRows
private theorem box19941_26_gram380_right_eq : splitChild? row19941Orientation.signs box19941_26_gram379_left 0 0 1 11 (50318914074800) true = box19941_26_gram380_right := by decide +kernel

private def box19941_26_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram380_left.bind (run row19941Orientation.signs 11 0x6052432142b5504143b0b21040b1b03154b1b251b051))).map Grid.toRows)
private def box19941_26_gram381_run0 : Option (Grid 12) := box19941_26_gram381_run0Rows.map Grid.ofRows
private theorem box19941_26_gram381_run0_eq : (box19941_26_gram380_left.bind (run row19941Orientation.signs 11 0x6052432142b5504143b0b21040b1b03154b1b251b051)) = box19941_26_gram381_run0 := by decide +kernel

private theorem box19941_26_gram381_run : box19941_26_gram380_left.bind (run row19941Orientation.signs 11 0x6052432142b5504143b0b21040b1b03154b1b251b051) = box19941_26_gram381_run0 :=
  box19941_26_gram381_run0_eq

private def box19941_26_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram381_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram381_left : Option (Grid 12) := box19941_26_gram381_leftRows.map Grid.ofRows
private theorem box19941_26_gram381_left_eq : splitChild? row19941Orientation.signs box19941_26_gram381_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram381_left := by decide +kernel

private def box19941_26_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram381_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram381_right : Option (Grid 12) := box19941_26_gram381_rightRows.map Grid.ofRows
private theorem box19941_26_gram381_right_eq : splitChild? row19941Orientation.signs box19941_26_gram381_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram381_right := by decide +kernel

private def box19941_26_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram381_left.bind (run row19941Orientation.signs 1 0x6320))).map Grid.toRows)
private def box19941_26_gram382_run0 : Option (Grid 12) := box19941_26_gram382_run0Rows.map Grid.ofRows
private theorem box19941_26_gram382_run0_eq : (box19941_26_gram381_left.bind (run row19941Orientation.signs 1 0x6320)) = box19941_26_gram382_run0 := by decide +kernel

private theorem box19941_26_gram382_run : box19941_26_gram381_left.bind (run row19941Orientation.signs 1 0x6320) = box19941_26_gram382_run0 :=
  box19941_26_gram382_run0_eq

private def box19941_26_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram382_run0 0 0 4 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram382_left : Option (Grid 12) := box19941_26_gram382_leftRows.map Grid.ofRows
private theorem box19941_26_gram382_left_eq : splitChild? row19941Orientation.signs box19941_26_gram382_run0 0 0 4 11 (140865401964689) false = box19941_26_gram382_left := by decide +kernel

private def box19941_26_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram382_run0 0 0 4 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram382_right : Option (Grid 12) := box19941_26_gram382_rightRows.map Grid.ofRows
private theorem box19941_26_gram382_right_eq : splitChild? row19941Orientation.signs box19941_26_gram382_run0 0 0 4 11 (140865401964689) true = box19941_26_gram382_right := by decide +kernel

private def box19941_26_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram382_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram383_run0 : Option (Grid 12) := box19941_26_gram383_run0Rows.map Grid.ofRows
private theorem box19941_26_gram383_run0_eq : (box19941_26_gram382_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram383_run0 := by decide +kernel

private theorem box19941_26_gram383_run : box19941_26_gram382_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram383_run0 :=
  box19941_26_gram383_run0_eq

private def box19941_26_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram383_run0 0 0 1 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram383_left : Option (Grid 12) := box19941_26_gram383_leftRows.map Grid.ofRows
private theorem box19941_26_gram383_left_eq : splitChild? row19941Orientation.signs box19941_26_gram383_run0 0 0 1 11 (39000603088564) false = box19941_26_gram383_left := by decide +kernel

private def box19941_26_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram383_run0 0 0 1 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram383_right : Option (Grid 12) := box19941_26_gram383_rightRows.map Grid.ofRows
private theorem box19941_26_gram383_right_eq : splitChild? row19941Orientation.signs box19941_26_gram383_run0 0 0 1 11 (39000603088564) true = box19941_26_gram383_right := by decide +kernel

private def box19941_26_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram383_left.bind (run row19941Orientation.signs 7 0xb453536265323240425354b143b1))).map Grid.toRows)
private def box19941_26_gram384_run0 : Option (Grid 12) := box19941_26_gram384_run0Rows.map Grid.ofRows
private theorem box19941_26_gram384_run0_eq : (box19941_26_gram383_left.bind (run row19941Orientation.signs 7 0xb453536265323240425354b143b1)) = box19941_26_gram384_run0 := by decide +kernel

private theorem box19941_26_gram384_run : box19941_26_gram383_left.bind (run row19941Orientation.signs 7 0xb453536265323240425354b143b1) = box19941_26_gram384_run0 :=
  box19941_26_gram384_run0_eq

def box19941_26_gram384 : Tree 12 := .close 7 0xb453536265323240425354b143b1
private theorem box19941_26_gram384_checked : box19941_26_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram383_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram384_run (by decide +kernel)

private def box19941_26_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram383_right.bind (run row19941Orientation.signs 6 0x73b0b730b31070b1b7a1b051))).map Grid.toRows)
private def box19941_26_gram385_run0 : Option (Grid 12) := box19941_26_gram385_run0Rows.map Grid.ofRows
private theorem box19941_26_gram385_run0_eq : (box19941_26_gram383_right.bind (run row19941Orientation.signs 6 0x73b0b730b31070b1b7a1b051)) = box19941_26_gram385_run0 := by decide +kernel

private theorem box19941_26_gram385_run : box19941_26_gram383_right.bind (run row19941Orientation.signs 6 0x73b0b730b31070b1b7a1b051) = box19941_26_gram385_run0 :=
  box19941_26_gram385_run0_eq

def box19941_26_gram385 : Tree 12 := .close 6 0x73b0b730b31070b1b7a1b051
private theorem box19941_26_gram385_checked : box19941_26_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram383_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram385_run (by decide +kernel)

def box19941_26_gram383 : Tree 12 := .split 1 0xa1b4 1 11 (39000603088564) box19941_26_gram384 box19941_26_gram385
private theorem box19941_26_gram383_checked : box19941_26_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram382_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram383_run box19941_26_gram383_left_eq box19941_26_gram383_right_eq box19941_26_gram384_checked box19941_26_gram385_checked

private def box19941_26_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram382_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323240431042b554b140b1))).map Grid.toRows)
private def box19941_26_gram386_run0 : Option (Grid 12) := box19941_26_gram386_run0Rows.map Grid.ofRows
private theorem box19941_26_gram386_run0_eq : (box19941_26_gram382_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323240431042b554b140b1)) = box19941_26_gram386_run0 := by decide +kernel

private theorem box19941_26_gram386_run : box19941_26_gram382_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323240431042b554b140b1) = box19941_26_gram386_run0 :=
  box19941_26_gram386_run0_eq

def box19941_26_gram386 : Tree 12 := .close 9 0x52b3b253536265323240431042b554b140b1
private theorem box19941_26_gram386_checked : box19941_26_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram382_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram386_run (by decide +kernel)

def box19941_26_gram382 : Tree 12 := .split 1 0x6320 4 11 (140865401964689) box19941_26_gram383 box19941_26_gram386
private theorem box19941_26_gram382_checked : box19941_26_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram381_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram382_run box19941_26_gram382_left_eq box19941_26_gram382_right_eq box19941_26_gram383_checked box19941_26_gram386_checked

private def box19941_26_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram381_right.bind (run row19941Orientation.signs 3 0x43b554b343b1))).map Grid.toRows)
private def box19941_26_gram387_run0 : Option (Grid 12) := box19941_26_gram387_run0Rows.map Grid.ofRows
private theorem box19941_26_gram387_run0_eq : (box19941_26_gram381_right.bind (run row19941Orientation.signs 3 0x43b554b343b1)) = box19941_26_gram387_run0 := by decide +kernel

private theorem box19941_26_gram387_run : box19941_26_gram381_right.bind (run row19941Orientation.signs 3 0x43b554b343b1) = box19941_26_gram387_run0 :=
  box19941_26_gram387_run0_eq

def box19941_26_gram387 : Tree 12 := .close 3 0x43b554b343b1
private theorem box19941_26_gram387_checked : box19941_26_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram381_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram387_run (by decide +kernel)

def box19941_26_gram381 : Tree 12 := .split 11 0x6052432142b5504143b0b21040b1b03154b1b251b051 3 11 (-95592158019745) box19941_26_gram382 box19941_26_gram387
private theorem box19941_26_gram381_checked : box19941_26_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram380_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram381_run box19941_26_gram381_left_eq box19941_26_gram381_right_eq box19941_26_gram382_checked box19941_26_gram387_checked

private def box19941_26_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram380_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_26_gram388_run0 : Option (Grid 12) := box19941_26_gram388_run0Rows.map Grid.ofRows
private theorem box19941_26_gram388_run0_eq : (box19941_26_gram380_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_26_gram388_run0 := by decide +kernel

private theorem box19941_26_gram388_run : box19941_26_gram380_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_26_gram388_run0 :=
  box19941_26_gram388_run0_eq

private def box19941_26_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram388_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram388_left : Option (Grid 12) := box19941_26_gram388_leftRows.map Grid.ofRows
private theorem box19941_26_gram388_left_eq : splitChild? row19941Orientation.signs box19941_26_gram388_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram388_left := by decide +kernel

private def box19941_26_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram388_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram388_right : Option (Grid 12) := box19941_26_gram388_rightRows.map Grid.ofRows
private theorem box19941_26_gram388_right_eq : splitChild? row19941Orientation.signs box19941_26_gram388_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram388_right := by decide +kernel

private def box19941_26_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram388_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_26_gram389_run0 : Option (Grid 12) := box19941_26_gram389_run0Rows.map Grid.ofRows
private theorem box19941_26_gram389_run0_eq : (box19941_26_gram388_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_26_gram389_run0 := by decide +kernel

private theorem box19941_26_gram389_run : box19941_26_gram388_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_26_gram389_run0 :=
  box19941_26_gram389_run0_eq

private def box19941_26_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram389_run0 0 0 4 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram389_left : Option (Grid 12) := box19941_26_gram389_leftRows.map Grid.ofRows
private theorem box19941_26_gram389_left_eq : splitChild? row19941Orientation.signs box19941_26_gram389_run0 0 0 4 11 (140865401964689) false = box19941_26_gram389_left := by decide +kernel

private def box19941_26_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram389_run0 0 0 4 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram389_right : Option (Grid 12) := box19941_26_gram389_rightRows.map Grid.ofRows
private theorem box19941_26_gram389_right_eq : splitChild? row19941Orientation.signs box19941_26_gram389_run0 0 0 4 11 (140865401964689) true = box19941_26_gram389_right := by decide +kernel

private def box19941_26_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram389_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram390_run0 : Option (Grid 12) := box19941_26_gram390_run0Rows.map Grid.ofRows
private theorem box19941_26_gram390_run0_eq : (box19941_26_gram389_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram390_run0 := by decide +kernel

private theorem box19941_26_gram390_run : box19941_26_gram389_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram390_run0 :=
  box19941_26_gram390_run0_eq

private def box19941_26_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram390_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram390_left : Option (Grid 12) := box19941_26_gram390_leftRows.map Grid.ofRows
private theorem box19941_26_gram390_left_eq : splitChild? row19941Orientation.signs box19941_26_gram390_run0 0 0 1 11 (61637225061036) false = box19941_26_gram390_left := by decide +kernel

private def box19941_26_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram390_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram390_right : Option (Grid 12) := box19941_26_gram390_rightRows.map Grid.ofRows
private theorem box19941_26_gram390_right_eq : splitChild? row19941Orientation.signs box19941_26_gram390_run0 0 0 1 11 (61637225061036) true = box19941_26_gram390_right := by decide +kernel

private def box19941_26_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram390_left.bind (run row19941Orientation.signs 5 0x70b370b1b7a1b051b731))).map Grid.toRows)
private def box19941_26_gram391_run0 : Option (Grid 12) := box19941_26_gram391_run0Rows.map Grid.ofRows
private theorem box19941_26_gram391_run0_eq : (box19941_26_gram390_left.bind (run row19941Orientation.signs 5 0x70b370b1b7a1b051b731)) = box19941_26_gram391_run0 := by decide +kernel

private theorem box19941_26_gram391_run : box19941_26_gram390_left.bind (run row19941Orientation.signs 5 0x70b370b1b7a1b051b731) = box19941_26_gram391_run0 :=
  box19941_26_gram391_run0_eq

def box19941_26_gram391 : Tree 12 := .close 5 0x70b370b1b7a1b051b731
private theorem box19941_26_gram391_checked : box19941_26_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram390_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram391_run (by decide +kernel)

private def box19941_26_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram390_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731))).map Grid.toRows)
private def box19941_26_gram392_run0 : Option (Grid 12) := box19941_26_gram392_run0Rows.map Grid.ofRows
private theorem box19941_26_gram392_run0_eq : (box19941_26_gram390_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731)) = box19941_26_gram392_run0 := by decide +kernel

private theorem box19941_26_gram392_run : box19941_26_gram390_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731) = box19941_26_gram392_run0 :=
  box19941_26_gram392_run0_eq

def box19941_26_gram392 : Tree 12 := .close 6 0xb7a1b74174bab7a474b1b731
private theorem box19941_26_gram392_checked : box19941_26_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram390_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram392_run (by decide +kernel)

def box19941_26_gram390 : Tree 12 := .split 1 0xa1b4 1 11 (61637225061036) box19941_26_gram391 box19941_26_gram392
private theorem box19941_26_gram390_checked : box19941_26_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram389_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram390_run box19941_26_gram390_left_eq box19941_26_gram390_right_eq box19941_26_gram391_checked box19941_26_gram392_checked

private def box19941_26_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram389_right.bind (run row19941Orientation.signs 7 0xb47575b475b3b7a174baa1b454b1))).map Grid.toRows)
private def box19941_26_gram393_run0 : Option (Grid 12) := box19941_26_gram393_run0Rows.map Grid.ofRows
private theorem box19941_26_gram393_run0_eq : (box19941_26_gram389_right.bind (run row19941Orientation.signs 7 0xb47575b475b3b7a174baa1b454b1)) = box19941_26_gram393_run0 := by decide +kernel

private theorem box19941_26_gram393_run : box19941_26_gram389_right.bind (run row19941Orientation.signs 7 0xb47575b475b3b7a174baa1b454b1) = box19941_26_gram393_run0 :=
  box19941_26_gram393_run0_eq

def box19941_26_gram393 : Tree 12 := .close 7 0xb47575b475b3b7a174baa1b454b1
private theorem box19941_26_gram393_checked : box19941_26_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram389_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram393_run (by decide +kernel)

def box19941_26_gram389 : Tree 12 := .split 2 0x74bab731 4 11 (140865401964689) box19941_26_gram390 box19941_26_gram393
private theorem box19941_26_gram389_checked : box19941_26_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram388_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram389_run box19941_26_gram389_left_eq box19941_26_gram389_right_eq box19941_26_gram390_checked box19941_26_gram393_checked

private def box19941_26_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram388_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_26_gram394_run0 : Option (Grid 12) := box19941_26_gram394_run0Rows.map Grid.ofRows
private theorem box19941_26_gram394_run0_eq : (box19941_26_gram388_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_26_gram394_run0 := by decide +kernel

private theorem box19941_26_gram394_run : box19941_26_gram388_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_26_gram394_run0 :=
  box19941_26_gram394_run0_eq

def box19941_26_gram394 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_26_gram394_checked : box19941_26_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram388_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram394_run (by decide +kernel)

def box19941_26_gram388 : Tree 12 := .split 1 0xb051 3 11 (-95592158019745) box19941_26_gram389 box19941_26_gram394
private theorem box19941_26_gram388_checked : box19941_26_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram380_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram388_run box19941_26_gram388_left_eq box19941_26_gram388_right_eq box19941_26_gram389_checked box19941_26_gram394_checked

def box19941_26_gram380 : Tree 12 := .split 0 0x0 1 11 (50318914074800) box19941_26_gram381 box19941_26_gram388
private theorem box19941_26_gram380_checked : box19941_26_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram379_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram380_run box19941_26_gram380_left_eq box19941_26_gram380_right_eq box19941_26_gram381_checked box19941_26_gram388_checked

private def box19941_26_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram379_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_26_gram395_run0 : Option (Grid 12) := box19941_26_gram395_run0Rows.map Grid.ofRows
private theorem box19941_26_gram395_run0_eq : (box19941_26_gram379_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_26_gram395_run0 := by decide +kernel

private theorem box19941_26_gram395_run : box19941_26_gram379_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_26_gram395_run0 :=
  box19941_26_gram395_run0_eq

private def box19941_26_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram395_run0 0 0 4 11 (186138645909633) false).map Grid.toRows)
private def box19941_26_gram395_left : Option (Grid 12) := box19941_26_gram395_leftRows.map Grid.ofRows
private theorem box19941_26_gram395_left_eq : splitChild? row19941Orientation.signs box19941_26_gram395_run0 0 0 4 11 (186138645909633) false = box19941_26_gram395_left := by decide +kernel

private def box19941_26_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram395_run0 0 0 4 11 (186138645909633) true).map Grid.toRows)
private def box19941_26_gram395_right : Option (Grid 12) := box19941_26_gram395_rightRows.map Grid.ofRows
private theorem box19941_26_gram395_right_eq : splitChild? row19941Orientation.signs box19941_26_gram395_run0 0 0 4 11 (186138645909633) true = box19941_26_gram395_right := by decide +kernel

private def box19941_26_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram395_left.bind (run row19941Orientation.signs 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a1b4))).map Grid.toRows)
private def box19941_26_gram396_run0 : Option (Grid 12) := box19941_26_gram396_run0Rows.map Grid.ofRows
private theorem box19941_26_gram396_run0_eq : (box19941_26_gram395_left.bind (run row19941Orientation.signs 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a1b4)) = box19941_26_gram396_run0 := by decide +kernel

private theorem box19941_26_gram396_run : box19941_26_gram395_left.bind (run row19941Orientation.signs 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a1b4) = box19941_26_gram396_run0 :=
  box19941_26_gram396_run0_eq

private def box19941_26_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram396_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram396_left : Option (Grid 12) := box19941_26_gram396_leftRows.map Grid.ofRows
private theorem box19941_26_gram396_left_eq : splitChild? row19941Orientation.signs box19941_26_gram396_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram396_left := by decide +kernel

private def box19941_26_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram396_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram396_right : Option (Grid 12) := box19941_26_gram396_rightRows.map Grid.ofRows
private theorem box19941_26_gram396_right_eq : splitChild? row19941Orientation.signs box19941_26_gram396_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram396_right := by decide +kernel

private def box19941_26_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram396_left.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_26_gram397_run0 : Option (Grid 12) := box19941_26_gram397_run0Rows.map Grid.ofRows
private theorem box19941_26_gram397_run0_eq : (box19941_26_gram396_left.bind (run row19941Orientation.signs 1 0xb084)) = box19941_26_gram397_run0 := by decide +kernel

private theorem box19941_26_gram397_run : box19941_26_gram396_left.bind (run row19941Orientation.signs 1 0xb084) = box19941_26_gram397_run0 :=
  box19941_26_gram397_run0_eq

private def box19941_26_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram397_run0 0 0 1 11 (53065843879794) false).map Grid.toRows)
private def box19941_26_gram397_left : Option (Grid 12) := box19941_26_gram397_leftRows.map Grid.ofRows
private theorem box19941_26_gram397_left_eq : splitChild? row19941Orientation.signs box19941_26_gram397_run0 0 0 1 11 (53065843879794) false = box19941_26_gram397_left := by decide +kernel

private def box19941_26_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram397_run0 0 0 1 11 (53065843879794) true).map Grid.toRows)
private def box19941_26_gram397_right : Option (Grid 12) := box19941_26_gram397_rightRows.map Grid.ofRows
private theorem box19941_26_gram397_right_eq : splitChild? row19941Orientation.signs box19941_26_gram397_run0 0 0 1 11 (53065843879794) true = box19941_26_gram397_right := by decide +kernel

private def box19941_26_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram397_left.bind (run row19941Orientation.signs 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031))).map Grid.toRows)
private def box19941_26_gram398_run0 : Option (Grid 12) := box19941_26_gram398_run0Rows.map Grid.ofRows
private theorem box19941_26_gram398_run0_eq : (box19941_26_gram397_left.bind (run row19941Orientation.signs 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031)) = box19941_26_gram398_run0 := by decide +kernel

private theorem box19941_26_gram398_run : box19941_26_gram397_left.bind (run row19941Orientation.signs 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031) = box19941_26_gram398_run0 :=
  box19941_26_gram398_run0_eq

def box19941_26_gram398 : Tree 12 := .close 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031
private theorem box19941_26_gram398_checked : box19941_26_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram397_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram398_run (by decide +kernel)

private def box19941_26_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram397_right.bind (run row19941Orientation.signs 8 0xb47575b475b3b7a174baa1b454b1b731))).map Grid.toRows)
private def box19941_26_gram399_run0 : Option (Grid 12) := box19941_26_gram399_run0Rows.map Grid.ofRows
private theorem box19941_26_gram399_run0_eq : (box19941_26_gram397_right.bind (run row19941Orientation.signs 8 0xb47575b475b3b7a174baa1b454b1b731)) = box19941_26_gram399_run0 := by decide +kernel

private theorem box19941_26_gram399_run : box19941_26_gram397_right.bind (run row19941Orientation.signs 8 0xb47575b475b3b7a174baa1b454b1b731) = box19941_26_gram399_run0 :=
  box19941_26_gram399_run0_eq

def box19941_26_gram399 : Tree 12 := .close 8 0xb47575b475b3b7a174baa1b454b1b731
private theorem box19941_26_gram399_checked : box19941_26_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram397_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram399_run (by decide +kernel)

def box19941_26_gram397 : Tree 12 := .split 1 0xb084 1 11 (53065843879794) box19941_26_gram398 box19941_26_gram399
private theorem box19941_26_gram397_checked : box19941_26_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram396_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram397_run box19941_26_gram397_left_eq box19941_26_gram397_right_eq box19941_26_gram398_checked box19941_26_gram399_checked

private def box19941_26_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram396_right.bind (run row19941Orientation.signs 4 0x10b3b031b084b083))).map Grid.toRows)
private def box19941_26_gram400_run0 : Option (Grid 12) := box19941_26_gram400_run0Rows.map Grid.ofRows
private theorem box19941_26_gram400_run0_eq : (box19941_26_gram396_right.bind (run row19941Orientation.signs 4 0x10b3b031b084b083)) = box19941_26_gram400_run0 := by decide +kernel

private theorem box19941_26_gram400_run : box19941_26_gram396_right.bind (run row19941Orientation.signs 4 0x10b3b031b084b083) = box19941_26_gram400_run0 :=
  box19941_26_gram400_run0_eq

def box19941_26_gram400 : Tree 12 := .close 4 0x10b3b031b084b083
private theorem box19941_26_gram400_checked : box19941_26_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram396_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram400_run (by decide +kernel)

def box19941_26_gram396 : Tree 12 := .split 16 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a1b4 3 11 (-95592158019745) box19941_26_gram397 box19941_26_gram400
private theorem box19941_26_gram396_checked : box19941_26_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram395_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram396_run box19941_26_gram396_left_eq box19941_26_gram396_right_eq box19941_26_gram397_checked box19941_26_gram400_checked

private def box19941_26_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram395_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_26_gram401_run0 : Option (Grid 12) := box19941_26_gram401_run0Rows.map Grid.ofRows
private theorem box19941_26_gram401_run0_eq : (box19941_26_gram395_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_26_gram401_run0 := by decide +kernel

private theorem box19941_26_gram401_run : box19941_26_gram395_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_26_gram401_run0 :=
  box19941_26_gram401_run0_eq

def box19941_26_gram401 : Tree 12 := .close 1 0xb084
private theorem box19941_26_gram401_checked : box19941_26_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram395_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram401_run (by decide +kernel)

def box19941_26_gram395 : Tree 12 := .split 1 0xb1a4 4 11 (186138645909633) box19941_26_gram396 box19941_26_gram401
private theorem box19941_26_gram395_checked : box19941_26_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram379_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram395_run box19941_26_gram395_left_eq box19941_26_gram395_right_eq box19941_26_gram396_checked box19941_26_gram401_checked

def box19941_26_gram379 : Tree 12 := .split 0 0x0 4 11 (163502023937161) box19941_26_gram380 box19941_26_gram395
private theorem box19941_26_gram379_checked : box19941_26_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram378_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram379_run box19941_26_gram379_left_eq box19941_26_gram379_right_eq box19941_26_gram380_checked box19941_26_gram395_checked

private def box19941_26_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram378_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_26_gram402_run0 : Option (Grid 12) := box19941_26_gram402_run0Rows.map Grid.ofRows
private theorem box19941_26_gram402_run0_eq : (box19941_26_gram378_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_26_gram402_run0 := by decide +kernel

private theorem box19941_26_gram402_run : box19941_26_gram378_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_26_gram402_run0 :=
  box19941_26_gram402_run0_eq

def box19941_26_gram402 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_26_gram402_checked : box19941_26_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram378_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram402_run (by decide +kernel)

def box19941_26_gram378 : Tree 12 := .split 0 0x0 3 11 (-72955536047273) box19941_26_gram379 box19941_26_gram402
private theorem box19941_26_gram378_checked : box19941_26_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram377_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram378_run box19941_26_gram378_left_eq box19941_26_gram378_right_eq box19941_26_gram379_checked box19941_26_gram402_checked

private def box19941_26_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram377_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_26_gram403_run0 : Option (Grid 12) := box19941_26_gram403_run0Rows.map Grid.ofRows
private theorem box19941_26_gram403_run0_eq : (box19941_26_gram377_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_26_gram403_run0 := by decide +kernel

private theorem box19941_26_gram403_run : box19941_26_gram377_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_26_gram403_run0 :=
  box19941_26_gram403_run0_eq

private def box19941_26_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram403_run0 0 0 3 11 (-72955536047273) false).map Grid.toRows)
private def box19941_26_gram403_left : Option (Grid 12) := box19941_26_gram403_leftRows.map Grid.ofRows
private theorem box19941_26_gram403_left_eq : splitChild? row19941Orientation.signs box19941_26_gram403_run0 0 0 3 11 (-72955536047273) false = box19941_26_gram403_left := by decide +kernel

private def box19941_26_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram403_run0 0 0 3 11 (-72955536047273) true).map Grid.toRows)
private def box19941_26_gram403_right : Option (Grid 12) := box19941_26_gram403_rightRows.map Grid.ofRows
private theorem box19941_26_gram403_right_eq : splitChild? row19941Orientation.signs box19941_26_gram403_run0 0 0 3 11 (-72955536047273) true = box19941_26_gram403_right := by decide +kernel

private theorem box19941_26_gram404_run : box19941_26_gram403_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram403_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram403_left

private def box19941_26_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram403_left 0 0 4 11 (163502023937161) false).map Grid.toRows)
private def box19941_26_gram404_left : Option (Grid 12) := box19941_26_gram404_leftRows.map Grid.ofRows
private theorem box19941_26_gram404_left_eq : splitChild? row19941Orientation.signs box19941_26_gram403_left 0 0 4 11 (163502023937161) false = box19941_26_gram404_left := by decide +kernel

private def box19941_26_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram403_left 0 0 4 11 (163502023937161) true).map Grid.toRows)
private def box19941_26_gram404_right : Option (Grid 12) := box19941_26_gram404_rightRows.map Grid.ofRows
private theorem box19941_26_gram404_right_eq : splitChild? row19941Orientation.signs box19941_26_gram403_left 0 0 4 11 (163502023937161) true = box19941_26_gram404_right := by decide +kernel

private theorem box19941_26_gram405_run : box19941_26_gram404_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram404_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram404_left

private def box19941_26_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram404_left 0 0 1 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram405_left : Option (Grid 12) := box19941_26_gram405_leftRows.map Grid.ofRows
private theorem box19941_26_gram405_left_eq : splitChild? row19941Orientation.signs box19941_26_gram404_left 0 0 1 11 (95592158019744) false = box19941_26_gram405_left := by decide +kernel

private def box19941_26_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram404_left 0 0 1 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram405_right : Option (Grid 12) := box19941_26_gram405_rightRows.map Grid.ofRows
private theorem box19941_26_gram405_right_eq : splitChild? row19941Orientation.signs box19941_26_gram404_left 0 0 1 11 (95592158019744) true = box19941_26_gram405_right := by decide +kernel

private def box19941_26_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram405_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_26_gram406_run0 : Option (Grid 12) := box19941_26_gram406_run0Rows.map Grid.ofRows
private theorem box19941_26_gram406_run0_eq : (box19941_26_gram405_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_26_gram406_run0 := by decide +kernel

private theorem box19941_26_gram406_run : box19941_26_gram405_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_26_gram406_run0 :=
  box19941_26_gram406_run0_eq

private def box19941_26_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram406_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram406_left : Option (Grid 12) := box19941_26_gram406_leftRows.map Grid.ofRows
private theorem box19941_26_gram406_left_eq : splitChild? row19941Orientation.signs box19941_26_gram406_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram406_left := by decide +kernel

private def box19941_26_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram406_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram406_right : Option (Grid 12) := box19941_26_gram406_rightRows.map Grid.ofRows
private theorem box19941_26_gram406_right_eq : splitChild? row19941Orientation.signs box19941_26_gram406_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram406_right := by decide +kernel

private def box19941_26_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram406_left.bind (run row19941Orientation.signs 8 0x74b1b471b74174ba71bab74174bab731))).map Grid.toRows)
private def box19941_26_gram407_run0 : Option (Grid 12) := box19941_26_gram407_run0Rows.map Grid.ofRows
private theorem box19941_26_gram407_run0_eq : (box19941_26_gram406_left.bind (run row19941Orientation.signs 8 0x74b1b471b74174ba71bab74174bab731)) = box19941_26_gram407_run0 := by decide +kernel

private theorem box19941_26_gram407_run : box19941_26_gram406_left.bind (run row19941Orientation.signs 8 0x74b1b471b74174ba71bab74174bab731) = box19941_26_gram407_run0 :=
  box19941_26_gram407_run0_eq

def box19941_26_gram407 : Tree 12 := .close 8 0x74b1b471b74174ba71bab74174bab731
private theorem box19941_26_gram407_checked : box19941_26_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram406_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram407_run (by decide +kernel)

private def box19941_26_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram406_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_26_gram408_run0 : Option (Grid 12) := box19941_26_gram408_run0Rows.map Grid.ofRows
private theorem box19941_26_gram408_run0_eq : (box19941_26_gram406_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_26_gram408_run0 := by decide +kernel

private theorem box19941_26_gram408_run : box19941_26_gram406_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_26_gram408_run0 :=
  box19941_26_gram408_run0_eq

private def box19941_26_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram408_run0 0 0 4 11 (140865401964689) false).map Grid.toRows)
private def box19941_26_gram408_left : Option (Grid 12) := box19941_26_gram408_leftRows.map Grid.ofRows
private theorem box19941_26_gram408_left_eq : splitChild? row19941Orientation.signs box19941_26_gram408_run0 0 0 4 11 (140865401964689) false = box19941_26_gram408_left := by decide +kernel

private def box19941_26_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram408_run0 0 0 4 11 (140865401964689) true).map Grid.toRows)
private def box19941_26_gram408_right : Option (Grid 12) := box19941_26_gram408_rightRows.map Grid.ofRows
private theorem box19941_26_gram408_right_eq : splitChild? row19941Orientation.signs box19941_26_gram408_run0 0 0 4 11 (140865401964689) true = box19941_26_gram408_right := by decide +kernel

private theorem box19941_26_gram409_run : box19941_26_gram408_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram408_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram408_left

private def box19941_26_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram408_left 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram409_left : Option (Grid 12) := box19941_26_gram409_leftRows.map Grid.ofRows
private theorem box19941_26_gram409_left_eq : splitChild? row19941Orientation.signs box19941_26_gram408_left 0 0 1 11 (84273847033508) false = box19941_26_gram409_left := by decide +kernel

private def box19941_26_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram408_left 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram409_right : Option (Grid 12) := box19941_26_gram409_rightRows.map Grid.ofRows
private theorem box19941_26_gram409_right_eq : splitChild? row19941Orientation.signs box19941_26_gram408_left 0 0 1 11 (84273847033508) true = box19941_26_gram409_right := by decide +kernel

private def box19941_26_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram409_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_26_gram410_run0 : Option (Grid 12) := box19941_26_gram410_run0Rows.map Grid.ofRows
private theorem box19941_26_gram410_run0_eq : (box19941_26_gram409_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_26_gram410_run0 := by decide +kernel

private theorem box19941_26_gram410_run : box19941_26_gram409_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_26_gram410_run0 :=
  box19941_26_gram410_run0_eq

def box19941_26_gram410 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_26_gram410_checked : box19941_26_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram409_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram410_run (by decide +kernel)

private def box19941_26_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram409_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251))).map Grid.toRows)
private def box19941_26_gram411_run0 : Option (Grid 12) := box19941_26_gram411_run0Rows.map Grid.ofRows
private theorem box19941_26_gram411_run0_eq : (box19941_26_gram409_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251)) = box19941_26_gram411_run0 := by decide +kernel

private theorem box19941_26_gram411_run : box19941_26_gram409_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251) = box19941_26_gram411_run0 :=
  box19941_26_gram411_run0_eq

def box19941_26_gram411 : Tree 12 := .close 7 0xb23121303210b253215353b1b251
private theorem box19941_26_gram411_checked : box19941_26_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram409_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram411_run (by decide +kernel)

def box19941_26_gram409 : Tree 12 := .split 0 0x0 1 11 (84273847033508) box19941_26_gram410 box19941_26_gram411
private theorem box19941_26_gram409_checked : box19941_26_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram408_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram409_run box19941_26_gram409_left_eq box19941_26_gram409_right_eq box19941_26_gram410_checked box19941_26_gram411_checked

private theorem box19941_26_gram412_run : box19941_26_gram408_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram408_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram408_right

private def box19941_26_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram408_right 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram412_left : Option (Grid 12) := box19941_26_gram412_leftRows.map Grid.ofRows
private theorem box19941_26_gram412_left_eq : splitChild? row19941Orientation.signs box19941_26_gram408_right 0 0 1 11 (84273847033508) false = box19941_26_gram412_left := by decide +kernel

private def box19941_26_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram408_right 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram412_right : Option (Grid 12) := box19941_26_gram412_rightRows.map Grid.ofRows
private theorem box19941_26_gram412_right_eq : splitChild? row19941Orientation.signs box19941_26_gram408_right 0 0 1 11 (84273847033508) true = box19941_26_gram412_right := by decide +kernel

private def box19941_26_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram412_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_26_gram413_run0 : Option (Grid 12) := box19941_26_gram413_run0Rows.map Grid.ofRows
private theorem box19941_26_gram413_run0_eq : (box19941_26_gram412_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_26_gram413_run0 := by decide +kernel

private theorem box19941_26_gram413_run : box19941_26_gram412_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_26_gram413_run0 :=
  box19941_26_gram413_run0_eq

def box19941_26_gram413 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_26_gram413_checked : box19941_26_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram412_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram413_run (by decide +kernel)

private def box19941_26_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram412_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251))).map Grid.toRows)
private def box19941_26_gram414_run0 : Option (Grid 12) := box19941_26_gram414_run0Rows.map Grid.ofRows
private theorem box19941_26_gram414_run0_eq : (box19941_26_gram412_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251)) = box19941_26_gram414_run0 := by decide +kernel

private theorem box19941_26_gram414_run : box19941_26_gram412_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251) = box19941_26_gram414_run0 :=
  box19941_26_gram414_run0_eq

def box19941_26_gram414 : Tree 12 := .close 7 0xb23121303210b253215353b1b251
private theorem box19941_26_gram414_checked : box19941_26_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram412_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram414_run (by decide +kernel)

def box19941_26_gram412 : Tree 12 := .split 0 0x0 1 11 (84273847033508) box19941_26_gram413 box19941_26_gram414
private theorem box19941_26_gram412_checked : box19941_26_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram408_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram412_run box19941_26_gram412_left_eq box19941_26_gram412_right_eq box19941_26_gram413_checked box19941_26_gram414_checked

def box19941_26_gram408 : Tree 12 := .split 1 0xb083 4 11 (140865401964689) box19941_26_gram409 box19941_26_gram412
private theorem box19941_26_gram408_checked : box19941_26_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram406_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram408_run box19941_26_gram408_left_eq box19941_26_gram408_right_eq box19941_26_gram409_checked box19941_26_gram412_checked

def box19941_26_gram406 : Tree 12 := .split 2 0xa1b4b051 3 11 (-95592158019745) box19941_26_gram407 box19941_26_gram408
private theorem box19941_26_gram406_checked : box19941_26_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram405_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram406_run box19941_26_gram406_left_eq box19941_26_gram406_right_eq box19941_26_gram407_checked box19941_26_gram408_checked

private def box19941_26_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram405_right.bind (run row19941Orientation.signs 32 0x219021309120321021969174907490626152605265326391608197619261403150212130321081b961b9b6a7219661b4a674917480736152653264b192b1b691869163914391708186718741973181b9b6a787946194a674917443ba84b993b864a797b4b974b74174bab74174bab74174bab251b731))).map Grid.toRows)
private def box19941_26_gram415_run0 : Option (Grid 12) := box19941_26_gram415_run0Rows.map Grid.ofRows
private theorem box19941_26_gram415_run0_eq : (box19941_26_gram405_right.bind (run row19941Orientation.signs 32 0x219021309120321021969174907490626152605265326391608197619261403150212130321081b961b9b6a7219661b4a674917480736152653264b192b1b691869163914391708186718741973181b9b6a787946194a674917443ba84b993b864a797b4b974b74174bab74174bab74174bab251b731)) = box19941_26_gram415_run0 := by decide +kernel

private def box19941_26_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram415_run0.bind (run row19941Orientation.signs 27 0x219021309120321021969174907490626152605265326391608197619261403150212130321081b961b9b6a7219661b4a67491748073))).map Grid.toRows)
private def box19941_26_gram415_run32 : Option (Grid 12) := box19941_26_gram415_run32Rows.map Grid.ofRows
private theorem box19941_26_gram415_run32_eq : (box19941_26_gram415_run0.bind (run row19941Orientation.signs 27 0x219021309120321021969174907490626152605265326391608197619261403150212130321081b961b9b6a7219661b4a67491748073)) = box19941_26_gram415_run32 := by decide +kernel

private theorem box19941_26_gram415_run : box19941_26_gram405_right.bind (run row19941Orientation.signs 59 0x219021309120321021969174907490626152605265326391608197619261403150212130321081b961b9b6a7219661b4a674917480736152653264b192b1b691869163914391708186718741973181b9b6a787946194a674917443ba84b993b864a797b4b974b74174bab74174bab74174bab251b731) = box19941_26_gram415_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x219021309120321021969174907490626152605265326391608197619261403150212130321081b961b9b6a7219661b4a674917480736152653264b192b1b691869163914391708186718741973181b9b6a787946194a674917443ba84b993b864a797b4b974b74174bab74174bab74174bab251b731 box19941_26_gram415_run0_eq (box19941_26_gram415_run32_eq)

def box19941_26_gram415 : Tree 12 := .close 59 0x219021309120321021969174907490626152605265326391608197619261403150212130321081b961b9b6a7219661b4a674917480736152653264b192b1b691869163914391708186718741973181b9b6a787946194a674917443ba84b993b864a797b4b974b74174bab74174bab74174bab251b731
private theorem box19941_26_gram415_checked : box19941_26_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram405_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram415_run (by decide +kernel)

def box19941_26_gram405 : Tree 12 := .split 0 0x0 1 11 (95592158019744) box19941_26_gram406 box19941_26_gram415
private theorem box19941_26_gram405_checked : box19941_26_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram404_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram405_run box19941_26_gram405_left_eq box19941_26_gram405_right_eq box19941_26_gram406_checked box19941_26_gram415_checked

private theorem box19941_26_gram416_run : box19941_26_gram404_right.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram404_right :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram404_right

private def box19941_26_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram404_right 0 0 1 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram416_left : Option (Grid 12) := box19941_26_gram416_leftRows.map Grid.ofRows
private theorem box19941_26_gram416_left_eq : splitChild? row19941Orientation.signs box19941_26_gram404_right 0 0 1 11 (95592158019744) false = box19941_26_gram416_left := by decide +kernel

private def box19941_26_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram404_right 0 0 1 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram416_right : Option (Grid 12) := box19941_26_gram416_rightRows.map Grid.ofRows
private theorem box19941_26_gram416_right_eq : splitChild? row19941Orientation.signs box19941_26_gram404_right 0 0 1 11 (95592158019744) true = box19941_26_gram416_right := by decide +kernel

private def box19941_26_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram416_left.bind (run row19941Orientation.signs 4 0x91b4b480a9b4b051))).map Grid.toRows)
private def box19941_26_gram417_run0 : Option (Grid 12) := box19941_26_gram417_run0Rows.map Grid.ofRows
private theorem box19941_26_gram417_run0_eq : (box19941_26_gram416_left.bind (run row19941Orientation.signs 4 0x91b4b480a9b4b051)) = box19941_26_gram417_run0 := by decide +kernel

private theorem box19941_26_gram417_run : box19941_26_gram416_left.bind (run row19941Orientation.signs 4 0x91b4b480a9b4b051) = box19941_26_gram417_run0 :=
  box19941_26_gram417_run0_eq

private def box19941_26_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram417_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram417_left : Option (Grid 12) := box19941_26_gram417_leftRows.map Grid.ofRows
private theorem box19941_26_gram417_left_eq : splitChild? row19941Orientation.signs box19941_26_gram417_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram417_left := by decide +kernel

private def box19941_26_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram417_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram417_right : Option (Grid 12) := box19941_26_gram417_rightRows.map Grid.ofRows
private theorem box19941_26_gram417_right_eq : splitChild? row19941Orientation.signs box19941_26_gram417_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram417_right := by decide +kernel

private def box19941_26_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram417_left.bind (run row19941Orientation.signs 8 0xb1a7b794a194a974974174ba74b9b731))).map Grid.toRows)
private def box19941_26_gram418_run0 : Option (Grid 12) := box19941_26_gram418_run0Rows.map Grid.ofRows
private theorem box19941_26_gram418_run0_eq : (box19941_26_gram417_left.bind (run row19941Orientation.signs 8 0xb1a7b794a194a974974174ba74b9b731)) = box19941_26_gram418_run0 := by decide +kernel

private theorem box19941_26_gram418_run : box19941_26_gram417_left.bind (run row19941Orientation.signs 8 0xb1a7b794a194a974974174ba74b9b731) = box19941_26_gram418_run0 :=
  box19941_26_gram418_run0_eq

def box19941_26_gram418 : Tree 12 := .close 8 0xb1a7b794a194a974974174ba74b9b731
private theorem box19941_26_gram418_checked : box19941_26_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram417_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram418_run (by decide +kernel)

private def box19941_26_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram417_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_26_gram419_run0 : Option (Grid 12) := box19941_26_gram419_run0Rows.map Grid.ofRows
private theorem box19941_26_gram419_run0_eq : (box19941_26_gram417_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_26_gram419_run0 := by decide +kernel

private theorem box19941_26_gram419_run : box19941_26_gram417_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_26_gram419_run0 :=
  box19941_26_gram419_run0_eq

private def box19941_26_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram419_run0 0 0 4 11 (185389206405672) false).map Grid.toRows)
private def box19941_26_gram419_left : Option (Grid 12) := box19941_26_gram419_leftRows.map Grid.ofRows
private theorem box19941_26_gram419_left_eq : splitChild? row19941Orientation.signs box19941_26_gram419_run0 0 0 4 11 (185389206405672) false = box19941_26_gram419_left := by decide +kernel

private def box19941_26_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram419_run0 0 0 4 11 (185389206405672) true).map Grid.toRows)
private def box19941_26_gram419_right : Option (Grid 12) := box19941_26_gram419_rightRows.map Grid.ofRows
private theorem box19941_26_gram419_right_eq : splitChild? row19941Orientation.signs box19941_26_gram419_run0 0 0 4 11 (185389206405672) true = box19941_26_gram419_right := by decide +kernel

private theorem box19941_26_gram420_run : box19941_26_gram419_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram419_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram419_left

private def box19941_26_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram419_left 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram420_left : Option (Grid 12) := box19941_26_gram420_leftRows.map Grid.ofRows
private theorem box19941_26_gram420_left_eq : splitChild? row19941Orientation.signs box19941_26_gram419_left 0 0 1 11 (84273847033508) false = box19941_26_gram420_left := by decide +kernel

private def box19941_26_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram419_left 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram420_right : Option (Grid 12) := box19941_26_gram420_rightRows.map Grid.ofRows
private theorem box19941_26_gram420_right_eq : splitChild? row19941Orientation.signs box19941_26_gram419_left 0 0 1 11 (84273847033508) true = box19941_26_gram420_right := by decide +kernel

private def box19941_26_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram420_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_26_gram421_run0 : Option (Grid 12) := box19941_26_gram421_run0Rows.map Grid.ofRows
private theorem box19941_26_gram421_run0_eq : (box19941_26_gram420_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_26_gram421_run0 := by decide +kernel

private theorem box19941_26_gram421_run : box19941_26_gram420_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_26_gram421_run0 :=
  box19941_26_gram421_run0_eq

def box19941_26_gram421 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_26_gram421_checked : box19941_26_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram420_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram421_run (by decide +kernel)

private def box19941_26_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram420_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251))).map Grid.toRows)
private def box19941_26_gram422_run0 : Option (Grid 12) := box19941_26_gram422_run0Rows.map Grid.ofRows
private theorem box19941_26_gram422_run0_eq : (box19941_26_gram420_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251)) = box19941_26_gram422_run0 := by decide +kernel

private theorem box19941_26_gram422_run : box19941_26_gram420_right.bind (run row19941Orientation.signs 7 0xb23121303210b253215353b1b251) = box19941_26_gram422_run0 :=
  box19941_26_gram422_run0_eq

def box19941_26_gram422 : Tree 12 := .close 7 0xb23121303210b253215353b1b251
private theorem box19941_26_gram422_checked : box19941_26_gram422.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram420_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram422_run (by decide +kernel)

def box19941_26_gram420 : Tree 12 := .split 0 0x0 1 11 (84273847033508) box19941_26_gram421 box19941_26_gram422
private theorem box19941_26_gram420_checked : box19941_26_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram419_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram420_run box19941_26_gram420_left_eq box19941_26_gram420_right_eq box19941_26_gram421_checked box19941_26_gram422_checked

private def box19941_26_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram419_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_26_gram423_run0 : Option (Grid 12) := box19941_26_gram423_run0Rows.map Grid.ofRows
private theorem box19941_26_gram423_run0_eq : (box19941_26_gram419_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_26_gram423_run0 := by decide +kernel

private theorem box19941_26_gram423_run : box19941_26_gram419_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_26_gram423_run0 :=
  box19941_26_gram423_run0_eq

def box19941_26_gram423 : Tree 12 := .close 1 0xb084
private theorem box19941_26_gram423_checked : box19941_26_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram419_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram423_run (by decide +kernel)

def box19941_26_gram419 : Tree 12 := .split 1 0xb083 4 11 (185389206405672) box19941_26_gram420 box19941_26_gram423
private theorem box19941_26_gram419_checked : box19941_26_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram417_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram419_run box19941_26_gram419_left_eq box19941_26_gram419_right_eq box19941_26_gram420_checked box19941_26_gram423_checked

def box19941_26_gram417 : Tree 12 := .split 4 0x91b4b480a9b4b051 3 11 (-95592158019745) box19941_26_gram418 box19941_26_gram419
private theorem box19941_26_gram417_checked : box19941_26_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram416_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram417_run box19941_26_gram417_left_eq box19941_26_gram417_right_eq box19941_26_gram418_checked box19941_26_gram419_checked

private def box19941_26_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram416_right.bind (run row19941Orientation.signs 14 0xb974b741974174ba74b9b741b48074ba91b44051b48054b1b051b731))).map Grid.toRows)
private def box19941_26_gram424_run0 : Option (Grid 12) := box19941_26_gram424_run0Rows.map Grid.ofRows
private theorem box19941_26_gram424_run0_eq : (box19941_26_gram416_right.bind (run row19941Orientation.signs 14 0xb974b741974174ba74b9b741b48074ba91b44051b48054b1b051b731)) = box19941_26_gram424_run0 := by decide +kernel

private theorem box19941_26_gram424_run : box19941_26_gram416_right.bind (run row19941Orientation.signs 14 0xb974b741974174ba74b9b741b48074ba91b44051b48054b1b051b731) = box19941_26_gram424_run0 :=
  box19941_26_gram424_run0_eq

def box19941_26_gram424 : Tree 12 := .close 14 0xb974b741974174ba74b9b741b48074ba91b44051b48054b1b051b731
private theorem box19941_26_gram424_checked : box19941_26_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram416_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram424_run (by decide +kernel)

def box19941_26_gram416 : Tree 12 := .split 0 0x0 1 11 (95592158019744) box19941_26_gram417 box19941_26_gram424
private theorem box19941_26_gram416_checked : box19941_26_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram404_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram416_run box19941_26_gram416_left_eq box19941_26_gram416_right_eq box19941_26_gram417_checked box19941_26_gram424_checked

def box19941_26_gram404 : Tree 12 := .split 0 0x0 4 11 (163502023937161) box19941_26_gram405 box19941_26_gram416
private theorem box19941_26_gram404_checked : box19941_26_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram403_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram404_run box19941_26_gram404_left_eq box19941_26_gram404_right_eq box19941_26_gram405_checked box19941_26_gram416_checked

private def box19941_26_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram403_right.bind (run row19941Orientation.signs 10 0xb251b2312130321021b3b3212130321021b5b253))).map Grid.toRows)
private def box19941_26_gram425_run0 : Option (Grid 12) := box19941_26_gram425_run0Rows.map Grid.ofRows
private theorem box19941_26_gram425_run0_eq : (box19941_26_gram403_right.bind (run row19941Orientation.signs 10 0xb251b2312130321021b3b3212130321021b5b253)) = box19941_26_gram425_run0 := by decide +kernel

private theorem box19941_26_gram425_run : box19941_26_gram403_right.bind (run row19941Orientation.signs 10 0xb251b2312130321021b3b3212130321021b5b253) = box19941_26_gram425_run0 :=
  box19941_26_gram425_run0_eq

def box19941_26_gram425 : Tree 12 := .close 10 0xb251b2312130321021b3b3212130321021b5b253
private theorem box19941_26_gram425_checked : box19941_26_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram403_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram425_run (by decide +kernel)

def box19941_26_gram403 : Tree 12 := .split 1 0xb251 3 11 (-72955536047273) box19941_26_gram404 box19941_26_gram425
private theorem box19941_26_gram403_checked : box19941_26_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram377_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram403_run box19941_26_gram403_left_eq box19941_26_gram403_right_eq box19941_26_gram404_checked box19941_26_gram425_checked

def box19941_26_gram377 : Tree 12 := .split 0 0x0 1 11 (72955536047272) box19941_26_gram378 box19941_26_gram403
theorem box19941_26_gram377_checked : box19941_26_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram209_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram377_run box19941_26_gram377_left_eq box19941_26_gram377_right_eq box19941_26_gram378_checked box19941_26_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
