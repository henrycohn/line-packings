module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram371_run : box27686_0_gram370_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram370_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram370_left

private def box27686_0_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram370_left 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram371_left : Option (Grid 12) := box27686_0_gram371_leftRows.map Grid.ofRows
private theorem box27686_0_gram371_left_eq : splitChild? row27686Orientation.signs box27686_0_gram370_left 0 0 1 10 (61200558828427) false = box27686_0_gram371_left := by decide +kernel

private def box27686_0_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram370_left 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram371_right : Option (Grid 12) := box27686_0_gram371_rightRows.map Grid.ofRows
private theorem box27686_0_gram371_right_eq : splitChild? row27686Orientation.signs box27686_0_gram370_left 0 0 1 10 (61200558828427) true = box27686_0_gram371_right := by decide +kernel

private theorem box27686_0_gram372_run : box27686_0_gram371_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram371_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram371_left

private def box27686_0_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram371_left 0 0 3 7 (82405307794004) false).map Grid.toRows)
private def box27686_0_gram372_left : Option (Grid 12) := box27686_0_gram372_leftRows.map Grid.ofRows
private theorem box27686_0_gram372_left_eq : splitChild? row27686Orientation.signs box27686_0_gram371_left 0 0 3 7 (82405307794004) false = box27686_0_gram372_left := by decide +kernel

private def box27686_0_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram371_left 0 0 3 7 (82405307794004) true).map Grid.toRows)
private def box27686_0_gram372_right : Option (Grid 12) := box27686_0_gram372_rightRows.map Grid.ofRows
private theorem box27686_0_gram372_right_eq : splitChild? row27686Orientation.signs box27686_0_gram371_left 0 0 3 7 (82405307794004) true = box27686_0_gram372_right := by decide +kernel

private theorem box27686_0_gram373_run : box27686_0_gram372_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram372_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram372_left

private def box27686_0_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram372_left 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram373_left : Option (Grid 12) := box27686_0_gram373_leftRows.map Grid.ofRows
private theorem box27686_0_gram373_left_eq : splitChild? row27686Orientation.signs box27686_0_gram372_left 0 0 1 7 (-84995899205687) false = box27686_0_gram373_left := by decide +kernel

private def box27686_0_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram372_left 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram373_right : Option (Grid 12) := box27686_0_gram373_rightRows.map Grid.ofRows
private theorem box27686_0_gram373_right_eq : splitChild? row27686Orientation.signs box27686_0_gram372_left 0 0 1 7 (-84995899205687) true = box27686_0_gram373_right := by decide +kernel

private def box27686_0_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram373_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_0_gram374_run0 : Option (Grid 12) := box27686_0_gram374_run0Rows.map Grid.ofRows
private theorem box27686_0_gram374_run0_eq : (box27686_0_gram373_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_0_gram374_run0 := by decide +kernel

private theorem box27686_0_gram374_run : box27686_0_gram373_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_0_gram374_run0 :=
  box27686_0_gram374_run0_eq

private def box27686_0_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram374_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram374_left : Option (Grid 12) := box27686_0_gram374_leftRows.map Grid.ofRows
private theorem box27686_0_gram374_left_eq : splitChild? row27686Orientation.signs box27686_0_gram374_run0 0 0 1 10 (37405218451168) false = box27686_0_gram374_left := by decide +kernel

private def box27686_0_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram374_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram374_right : Option (Grid 12) := box27686_0_gram374_rightRows.map Grid.ofRows
private theorem box27686_0_gram374_right_eq : splitChild? row27686Orientation.signs box27686_0_gram374_run0 0 0 1 10 (37405218451168) true = box27686_0_gram374_right := by decide +kernel

private def box27686_0_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram374_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_0_gram375_run0 : Option (Grid 12) := box27686_0_gram375_run0Rows.map Grid.ofRows
private theorem box27686_0_gram375_run0_eq : (box27686_0_gram374_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_0_gram375_run0 := by decide +kernel

private theorem box27686_0_gram375_run : box27686_0_gram374_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_0_gram375_run0 :=
  box27686_0_gram375_run0_eq

def box27686_0_gram375 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_0_gram375_checked : box27686_0_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram374_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram375_run (by decide +kernel)

private def box27686_0_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram374_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_0_gram376_run0 : Option (Grid 12) := box27686_0_gram376_run0Rows.map Grid.ofRows
private theorem box27686_0_gram376_run0_eq : (box27686_0_gram374_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_0_gram376_run0 := by decide +kernel

private theorem box27686_0_gram376_run : box27686_0_gram374_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_0_gram376_run0 :=
  box27686_0_gram376_run0_eq

def box27686_0_gram376 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_0_gram376_checked : box27686_0_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram374_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram376_run (by decide +kernel)

def box27686_0_gram374 : Tree 12 := .split 1 0x7031 1 10 (37405218451168) box27686_0_gram375 box27686_0_gram376
private theorem box27686_0_gram374_checked : box27686_0_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram373_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram374_run box27686_0_gram374_left_eq box27686_0_gram374_right_eq box27686_0_gram375_checked box27686_0_gram376_checked

private def box27686_0_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram373_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_0_gram377_run0 : Option (Grid 12) := box27686_0_gram377_run0Rows.map Grid.ofRows
private theorem box27686_0_gram377_run0_eq : (box27686_0_gram373_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_0_gram377_run0 := by decide +kernel

private theorem box27686_0_gram377_run : box27686_0_gram373_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_0_gram377_run0 :=
  box27686_0_gram377_run0_eq

def box27686_0_gram377 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_0_gram377_checked : box27686_0_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram373_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram377_run (by decide +kernel)

def box27686_0_gram373 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram374 box27686_0_gram377
private theorem box27686_0_gram373_checked : box27686_0_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram372_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram373_run box27686_0_gram373_left_eq box27686_0_gram373_right_eq box27686_0_gram374_checked box27686_0_gram377_checked

private def box27686_0_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram372_right.bind (run row27686Orientation.signs 3 0x217332102173))).map Grid.toRows)
private def box27686_0_gram378_run0 : Option (Grid 12) := box27686_0_gram378_run0Rows.map Grid.ofRows
private theorem box27686_0_gram378_run0_eq : (box27686_0_gram372_right.bind (run row27686Orientation.signs 3 0x217332102173)) = box27686_0_gram378_run0 := by decide +kernel

private theorem box27686_0_gram378_run : box27686_0_gram372_right.bind (run row27686Orientation.signs 3 0x217332102173) = box27686_0_gram378_run0 :=
  box27686_0_gram378_run0_eq

private def box27686_0_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram378_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram378_left : Option (Grid 12) := box27686_0_gram378_leftRows.map Grid.ofRows
private theorem box27686_0_gram378_left_eq : splitChild? row27686Orientation.signs box27686_0_gram378_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram378_left := by decide +kernel

private def box27686_0_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram378_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram378_right : Option (Grid 12) := box27686_0_gram378_rightRows.map Grid.ofRows
private theorem box27686_0_gram378_right_eq : splitChild? row27686Orientation.signs box27686_0_gram378_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram378_right := by decide +kernel

private def box27686_0_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram378_left.bind (run row27686Orientation.signs 16 0x873287a182a1a2718271327187312130321071a881a782732173327187313210))).map Grid.toRows)
private def box27686_0_gram379_run0 : Option (Grid 12) := box27686_0_gram379_run0Rows.map Grid.ofRows
private theorem box27686_0_gram379_run0_eq : (box27686_0_gram378_left.bind (run row27686Orientation.signs 16 0x873287a182a1a2718271327187312130321071a881a782732173327187313210)) = box27686_0_gram379_run0 := by decide +kernel

private theorem box27686_0_gram379_run : box27686_0_gram378_left.bind (run row27686Orientation.signs 16 0x873287a182a1a2718271327187312130321071a881a782732173327187313210) = box27686_0_gram379_run0 :=
  box27686_0_gram379_run0_eq

def box27686_0_gram379 : Tree 12 := .close 16 0x873287a182a1a2718271327187312130321071a881a782732173327187313210
private theorem box27686_0_gram379_checked : box27686_0_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram379_run (by decide +kernel)

private def box27686_0_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram378_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a1a4718471))).map Grid.toRows)
private def box27686_0_gram380_run0 : Option (Grid 12) := box27686_0_gram380_run0Rows.map Grid.ofRows
private theorem box27686_0_gram380_run0_eq : (box27686_0_gram378_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a1a4718471)) = box27686_0_gram380_run0 := by decide +kernel

private theorem box27686_0_gram380_run : box27686_0_gram378_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a1a4718471) = box27686_0_gram380_run0 :=
  box27686_0_gram380_run0_eq

def box27686_0_gram380 : Tree 12 := .close 8 0x87418490984084a7807387a1a4718471
private theorem box27686_0_gram380_checked : box27686_0_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram380_run (by decide +kernel)

def box27686_0_gram378 : Tree 12 := .split 3 0x217332102173 1 7 (-84995899205687) box27686_0_gram379 box27686_0_gram380
private theorem box27686_0_gram378_checked : box27686_0_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram372_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram378_run box27686_0_gram378_left_eq box27686_0_gram378_right_eq box27686_0_gram379_checked box27686_0_gram380_checked

def box27686_0_gram372 : Tree 12 := .split 0 0x0 3 7 (82405307794004) box27686_0_gram373 box27686_0_gram378
private theorem box27686_0_gram372_checked : box27686_0_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram372_run box27686_0_gram372_left_eq box27686_0_gram372_right_eq box27686_0_gram373_checked box27686_0_gram378_checked

private theorem box27686_0_gram381_run : box27686_0_gram371_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram371_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram371_right

private def box27686_0_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram371_right 0 0 3 7 (82405307794004) false).map Grid.toRows)
private def box27686_0_gram381_left : Option (Grid 12) := box27686_0_gram381_leftRows.map Grid.ofRows
private theorem box27686_0_gram381_left_eq : splitChild? row27686Orientation.signs box27686_0_gram371_right 0 0 3 7 (82405307794004) false = box27686_0_gram381_left := by decide +kernel

private def box27686_0_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram371_right 0 0 3 7 (82405307794004) true).map Grid.toRows)
private def box27686_0_gram381_right : Option (Grid 12) := box27686_0_gram381_rightRows.map Grid.ofRows
private theorem box27686_0_gram381_right_eq : splitChild? row27686Orientation.signs box27686_0_gram371_right 0 0 3 7 (82405307794004) true = box27686_0_gram381_right := by decide +kernel

private theorem box27686_0_gram382_run : box27686_0_gram381_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram381_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram381_left

private def box27686_0_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram381_left 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram382_left : Option (Grid 12) := box27686_0_gram382_leftRows.map Grid.ofRows
private theorem box27686_0_gram382_left_eq : splitChild? row27686Orientation.signs box27686_0_gram381_left 0 0 1 10 (84995899205686) false = box27686_0_gram382_left := by decide +kernel

private def box27686_0_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram381_left 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram382_right : Option (Grid 12) := box27686_0_gram382_rightRows.map Grid.ofRows
private theorem box27686_0_gram382_right_eq : splitChild? row27686Orientation.signs box27686_0_gram381_left 0 0 1 10 (84995899205686) true = box27686_0_gram382_right := by decide +kernel

private theorem box27686_0_gram383_run : box27686_0_gram382_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram382_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram382_left

private def box27686_0_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram382_left 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram383_left : Option (Grid 12) := box27686_0_gram383_leftRows.map Grid.ofRows
private theorem box27686_0_gram383_left_eq : splitChild? row27686Orientation.signs box27686_0_gram382_left 0 0 1 7 (-84995899205687) false = box27686_0_gram383_left := by decide +kernel

private def box27686_0_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram382_left 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram383_right : Option (Grid 12) := box27686_0_gram383_rightRows.map Grid.ofRows
private theorem box27686_0_gram383_right_eq : splitChild? row27686Orientation.signs box27686_0_gram382_left 0 0 1 7 (-84995899205687) true = box27686_0_gram383_right := by decide +kernel

private def box27686_0_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram383_left.bind (run row27686Orientation.signs 22 0x90a8a983807387a19871a940974087a3a073a341403143714351a051a94197419173507375a154a1a4717031))).map Grid.toRows)
private def box27686_0_gram384_run0 : Option (Grid 12) := box27686_0_gram384_run0Rows.map Grid.ofRows
private theorem box27686_0_gram384_run0_eq : (box27686_0_gram383_left.bind (run row27686Orientation.signs 22 0x90a8a983807387a19871a940974087a3a073a341403143714351a051a94197419173507375a154a1a4717031)) = box27686_0_gram384_run0 := by decide +kernel

private theorem box27686_0_gram384_run : box27686_0_gram383_left.bind (run row27686Orientation.signs 22 0x90a8a983807387a19871a940974087a3a073a341403143714351a051a94197419173507375a154a1a4717031) = box27686_0_gram384_run0 :=
  box27686_0_gram384_run0_eq

def box27686_0_gram384 : Tree 12 := .close 22 0x90a8a983807387a19871a940974087a3a073a341403143714351a051a94197419173507375a154a1a4717031
private theorem box27686_0_gram384_checked : box27686_0_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram383_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram384_run (by decide +kernel)

private def box27686_0_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram383_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_0_gram385_run0 : Option (Grid 12) := box27686_0_gram385_run0Rows.map Grid.ofRows
private theorem box27686_0_gram385_run0_eq : (box27686_0_gram383_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_0_gram385_run0 := by decide +kernel

private theorem box27686_0_gram385_run : box27686_0_gram383_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_0_gram385_run0 :=
  box27686_0_gram385_run0_eq

def box27686_0_gram385 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_0_gram385_checked : box27686_0_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram383_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram385_run (by decide +kernel)

def box27686_0_gram383 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram384 box27686_0_gram385
private theorem box27686_0_gram383_checked : box27686_0_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram383_run box27686_0_gram383_left_eq box27686_0_gram383_right_eq box27686_0_gram384_checked box27686_0_gram385_checked

private def box27686_0_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram382_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_0_gram386_run0 : Option (Grid 12) := box27686_0_gram386_run0Rows.map Grid.ofRows
private theorem box27686_0_gram386_run0_eq : (box27686_0_gram382_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_0_gram386_run0 := by decide +kernel

private theorem box27686_0_gram386_run : box27686_0_gram382_right.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_0_gram386_run0 :=
  box27686_0_gram386_run0_eq

private def box27686_0_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram386_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram386_left : Option (Grid 12) := box27686_0_gram386_leftRows.map Grid.ofRows
private theorem box27686_0_gram386_left_eq : splitChild? row27686Orientation.signs box27686_0_gram386_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram386_left := by decide +kernel

private def box27686_0_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram386_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram386_right : Option (Grid 12) := box27686_0_gram386_rightRows.map Grid.ofRows
private theorem box27686_0_gram386_right_eq : splitChild? row27686Orientation.signs box27686_0_gram386_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram386_right := by decide +kernel

private def box27686_0_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram386_left.bind (run row27686Orientation.signs 29 0xa09880a4a0948493a98398a0984084a58493a983857380739871a940974087a3a073a05170519741a34140319173507375a154a1a47143717031))).map Grid.toRows)
private def box27686_0_gram387_run0 : Option (Grid 12) := box27686_0_gram387_run0Rows.map Grid.ofRows
private theorem box27686_0_gram387_run0_eq : (box27686_0_gram386_left.bind (run row27686Orientation.signs 29 0xa09880a4a0948493a98398a0984084a58493a983857380739871a940974087a3a073a05170519741a34140319173507375a154a1a47143717031)) = box27686_0_gram387_run0 := by decide +kernel

private theorem box27686_0_gram387_run : box27686_0_gram386_left.bind (run row27686Orientation.signs 29 0xa09880a4a0948493a98398a0984084a58493a983857380739871a940974087a3a073a05170519741a34140319173507375a154a1a47143717031) = box27686_0_gram387_run0 :=
  box27686_0_gram387_run0_eq

def box27686_0_gram387 : Tree 12 := .close 29 0xa09880a4a0948493a98398a0984084a58493a983857380739871a940974087a3a073a05170519741a34140319173507375a154a1a47143717031
private theorem box27686_0_gram387_checked : box27686_0_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram386_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram387_run (by decide +kernel)

private def box27686_0_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram386_right.bind (run row27686Orientation.signs 17 0x8174874184a0849098308473807387a187a3a051a341504140318471a37143717031))).map Grid.toRows)
private def box27686_0_gram388_run0 : Option (Grid 12) := box27686_0_gram388_run0Rows.map Grid.ofRows
private theorem box27686_0_gram388_run0_eq : (box27686_0_gram386_right.bind (run row27686Orientation.signs 17 0x8174874184a0849098308473807387a187a3a051a341504140318471a37143717031)) = box27686_0_gram388_run0 := by decide +kernel

private theorem box27686_0_gram388_run : box27686_0_gram386_right.bind (run row27686Orientation.signs 17 0x8174874184a0849098308473807387a187a3a051a341504140318471a37143717031) = box27686_0_gram388_run0 :=
  box27686_0_gram388_run0_eq

def box27686_0_gram388 : Tree 12 := .close 17 0x8174874184a0849098308473807387a187a3a051a341504140318471a37143717031
private theorem box27686_0_gram388_checked : box27686_0_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram386_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram388_run (by decide +kernel)

def box27686_0_gram386 : Tree 12 := .split 4 0x4351a94154a1a471 1 7 (-84995899205687) box27686_0_gram387 box27686_0_gram388
private theorem box27686_0_gram386_checked : box27686_0_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram382_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram386_run box27686_0_gram386_left_eq box27686_0_gram386_right_eq box27686_0_gram387_checked box27686_0_gram388_checked

def box27686_0_gram382 : Tree 12 := .split 0 0x0 1 10 (84995899205686) box27686_0_gram383 box27686_0_gram386
private theorem box27686_0_gram382_checked : box27686_0_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram382_run box27686_0_gram382_left_eq box27686_0_gram382_right_eq box27686_0_gram383_checked box27686_0_gram386_checked

private def box27686_0_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram381_right.bind (run row27686Orientation.signs 2 0x91737031))).map Grid.toRows)
private def box27686_0_gram389_run0 : Option (Grid 12) := box27686_0_gram389_run0Rows.map Grid.ofRows
private theorem box27686_0_gram389_run0_eq : (box27686_0_gram381_right.bind (run row27686Orientation.signs 2 0x91737031)) = box27686_0_gram389_run0 := by decide +kernel

private theorem box27686_0_gram389_run : box27686_0_gram381_right.bind (run row27686Orientation.signs 2 0x91737031) = box27686_0_gram389_run0 :=
  box27686_0_gram389_run0_eq

private def box27686_0_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram389_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram389_left : Option (Grid 12) := box27686_0_gram389_leftRows.map Grid.ofRows
private theorem box27686_0_gram389_left_eq : splitChild? row27686Orientation.signs box27686_0_gram389_run0 0 0 1 10 (84995899205686) false = box27686_0_gram389_left := by decide +kernel

private def box27686_0_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram389_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram389_right : Option (Grid 12) := box27686_0_gram389_rightRows.map Grid.ofRows
private theorem box27686_0_gram389_right_eq : splitChild? row27686Orientation.signs box27686_0_gram389_run0 0 0 1 10 (84995899205686) true = box27686_0_gram389_right := by decide +kernel

private theorem box27686_0_gram390_run : box27686_0_gram389_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram389_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram389_left

private def box27686_0_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram389_left 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram390_left : Option (Grid 12) := box27686_0_gram390_leftRows.map Grid.ofRows
private theorem box27686_0_gram390_left_eq : splitChild? row27686Orientation.signs box27686_0_gram389_left 0 0 1 7 (-84995899205687) false = box27686_0_gram390_left := by decide +kernel

private def box27686_0_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram389_left 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram390_right : Option (Grid 12) := box27686_0_gram390_rightRows.map Grid.ofRows
private theorem box27686_0_gram390_right_eq : splitChild? row27686Orientation.signs box27686_0_gram389_left 0 0 1 7 (-84995899205687) true = box27686_0_gram390_right := by decide +kernel

private def box27686_0_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram390_left.bind (run row27686Orientation.signs 22 0xa0848473a07387a1a081a47143714351a051a3418731703171a884a781a78073507375a154a1a47187317031))).map Grid.toRows)
private def box27686_0_gram391_run0 : Option (Grid 12) := box27686_0_gram391_run0Rows.map Grid.ofRows
private theorem box27686_0_gram391_run0_eq : (box27686_0_gram390_left.bind (run row27686Orientation.signs 22 0xa0848473a07387a1a081a47143714351a051a3418731703171a884a781a78073507375a154a1a47187317031)) = box27686_0_gram391_run0 := by decide +kernel

private theorem box27686_0_gram391_run : box27686_0_gram390_left.bind (run row27686Orientation.signs 22 0xa0848473a07387a1a081a47143714351a051a3418731703171a884a781a78073507375a154a1a47187317031) = box27686_0_gram391_run0 :=
  box27686_0_gram391_run0_eq

def box27686_0_gram391 : Tree 12 := .close 22 0xa0848473a07387a1a081a47143714351a051a3418731703171a884a781a78073507375a154a1a47187317031
private theorem box27686_0_gram391_checked : box27686_0_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram390_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram391_run (by decide +kernel)

private def box27686_0_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram390_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a1a4718471))).map Grid.toRows)
private def box27686_0_gram392_run0 : Option (Grid 12) := box27686_0_gram392_run0Rows.map Grid.ofRows
private theorem box27686_0_gram392_run0_eq : (box27686_0_gram390_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a1a4718471)) = box27686_0_gram392_run0 := by decide +kernel

private theorem box27686_0_gram392_run : box27686_0_gram390_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a1a4718471) = box27686_0_gram392_run0 :=
  box27686_0_gram392_run0_eq

def box27686_0_gram392 : Tree 12 := .close 8 0x87418490984084a7807387a1a4718471
private theorem box27686_0_gram392_checked : box27686_0_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram392_run (by decide +kernel)

def box27686_0_gram390 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram391 box27686_0_gram392
private theorem box27686_0_gram390_checked : box27686_0_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram389_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram390_run box27686_0_gram390_left_eq box27686_0_gram390_right_eq box27686_0_gram391_checked box27686_0_gram392_checked

private def box27686_0_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram389_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_0_gram393_run0 : Option (Grid 12) := box27686_0_gram393_run0Rows.map Grid.ofRows
private theorem box27686_0_gram393_run0_eq : (box27686_0_gram389_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_0_gram393_run0 := by decide +kernel

private theorem box27686_0_gram393_run : box27686_0_gram389_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_0_gram393_run0 :=
  box27686_0_gram393_run0_eq

private def box27686_0_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram393_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram393_left : Option (Grid 12) := box27686_0_gram393_leftRows.map Grid.ofRows
private theorem box27686_0_gram393_left_eq : splitChild? row27686Orientation.signs box27686_0_gram393_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram393_left := by decide +kernel

private def box27686_0_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram393_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram393_right : Option (Grid 12) := box27686_0_gram393_rightRows.map Grid.ofRows
private theorem box27686_0_gram393_right_eq : splitChild? row27686Orientation.signs box27686_0_gram393_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram393_right := by decide +kernel

private def box27686_0_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram393_left.bind (run row27686Orientation.signs 18 0x81748493817387a1435187a084a0984084a7a0738073a47184715471a371437187317031))).map Grid.toRows)
private def box27686_0_gram394_run0 : Option (Grid 12) := box27686_0_gram394_run0Rows.map Grid.ofRows
private theorem box27686_0_gram394_run0_eq : (box27686_0_gram393_left.bind (run row27686Orientation.signs 18 0x81748493817387a1435187a084a0984084a7a0738073a47184715471a371437187317031)) = box27686_0_gram394_run0 := by decide +kernel

private theorem box27686_0_gram394_run : box27686_0_gram393_left.bind (run row27686Orientation.signs 18 0x81748493817387a1435187a084a0984084a7a0738073a47184715471a371437187317031) = box27686_0_gram394_run0 :=
  box27686_0_gram394_run0_eq

def box27686_0_gram394 : Tree 12 := .close 18 0x81748493817387a1435187a084a0984084a7a0738073a47184715471a371437187317031
private theorem box27686_0_gram394_checked : box27686_0_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram393_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram394_run (by decide +kernel)

private def box27686_0_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram393_right.bind (run row27686Orientation.signs 11 0xa0514031984084a784938073507375a1a47143718731))).map Grid.toRows)
private def box27686_0_gram395_run0 : Option (Grid 12) := box27686_0_gram395_run0Rows.map Grid.ofRows
private theorem box27686_0_gram395_run0_eq : (box27686_0_gram393_right.bind (run row27686Orientation.signs 11 0xa0514031984084a784938073507375a1a47143718731)) = box27686_0_gram395_run0 := by decide +kernel

private theorem box27686_0_gram395_run : box27686_0_gram393_right.bind (run row27686Orientation.signs 11 0xa0514031984084a784938073507375a1a47143718731) = box27686_0_gram395_run0 :=
  box27686_0_gram395_run0_eq

private def box27686_0_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram395_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram395_left : Option (Grid 12) := box27686_0_gram395_leftRows.map Grid.ofRows
private theorem box27686_0_gram395_left_eq : splitChild? row27686Orientation.signs box27686_0_gram395_run0 0 0 3 7 (94562037123801) false = box27686_0_gram395_left := by decide +kernel

private def box27686_0_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram395_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram395_right : Option (Grid 12) := box27686_0_gram395_rightRows.map Grid.ofRows
private theorem box27686_0_gram395_right_eq : splitChild? row27686Orientation.signs box27686_0_gram395_run0 0 0 3 7 (94562037123801) true = box27686_0_gram395_right := by decide +kernel

private def box27686_0_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram395_left.bind (run row27686Orientation.signs 19 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a37143717031))).map Grid.toRows)
private def box27686_0_gram396_run0 : Option (Grid 12) := box27686_0_gram396_run0Rows.map Grid.ofRows
private theorem box27686_0_gram396_run0_eq : (box27686_0_gram395_left.bind (run row27686Orientation.signs 19 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a37143717031)) = box27686_0_gram396_run0 := by decide +kernel

private theorem box27686_0_gram396_run : box27686_0_gram395_left.bind (run row27686Orientation.signs 19 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a37143717031) = box27686_0_gram396_run0 :=
  box27686_0_gram396_run0_eq

def box27686_0_gram396 : Tree 12 := .close 19 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a37143717031
private theorem box27686_0_gram396_checked : box27686_0_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram395_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram396_run (by decide +kernel)

private def box27686_0_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram395_right.bind (run row27686Orientation.signs 20 0x9174978391838173984387a198a087a084a08490a94098408493a9839173a0738073a37143717031))).map Grid.toRows)
private def box27686_0_gram397_run0 : Option (Grid 12) := box27686_0_gram397_run0Rows.map Grid.ofRows
private theorem box27686_0_gram397_run0_eq : (box27686_0_gram395_right.bind (run row27686Orientation.signs 20 0x9174978391838173984387a198a087a084a08490a94098408493a9839173a0738073a37143717031)) = box27686_0_gram397_run0 := by decide +kernel

private theorem box27686_0_gram397_run : box27686_0_gram395_right.bind (run row27686Orientation.signs 20 0x9174978391838173984387a198a087a084a08490a94098408493a9839173a0738073a37143717031) = box27686_0_gram397_run0 :=
  box27686_0_gram397_run0_eq

def box27686_0_gram397 : Tree 12 := .close 20 0x9174978391838173984387a198a087a084a08490a94098408493a9839173a0738073a37143717031
private theorem box27686_0_gram397_checked : box27686_0_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram395_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram397_run (by decide +kernel)

def box27686_0_gram395 : Tree 12 := .split 11 0xa0514031984084a784938073507375a1a47143718731 3 7 (94562037123801) box27686_0_gram396 box27686_0_gram397
private theorem box27686_0_gram395_checked : box27686_0_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram393_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram395_run box27686_0_gram395_left_eq box27686_0_gram395_right_eq box27686_0_gram396_checked box27686_0_gram397_checked

def box27686_0_gram393 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 1 7 (-84995899205687) box27686_0_gram394 box27686_0_gram395
private theorem box27686_0_gram393_checked : box27686_0_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram389_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram393_run box27686_0_gram393_left_eq box27686_0_gram393_right_eq box27686_0_gram394_checked box27686_0_gram395_checked

def box27686_0_gram389 : Tree 12 := .split 2 0x91737031 1 10 (84995899205686) box27686_0_gram390 box27686_0_gram393
private theorem box27686_0_gram389_checked : box27686_0_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram389_run box27686_0_gram389_left_eq box27686_0_gram389_right_eq box27686_0_gram390_checked box27686_0_gram393_checked

def box27686_0_gram381 : Tree 12 := .split 0 0x0 3 7 (82405307794004) box27686_0_gram382 box27686_0_gram389
private theorem box27686_0_gram381_checked : box27686_0_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram381_run box27686_0_gram381_left_eq box27686_0_gram381_right_eq box27686_0_gram382_checked box27686_0_gram389_checked

def box27686_0_gram371 : Tree 12 := .split 0 0x0 1 10 (61200558828427) box27686_0_gram372 box27686_0_gram381
theorem box27686_0_gram371_checked : box27686_0_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram371_run box27686_0_gram371_left_eq box27686_0_gram371_right_eq box27686_0_gram372_checked box27686_0_gram381_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
