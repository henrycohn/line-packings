module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram371_run : box27686_1_gram370_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram370_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram370_left

private def box27686_1_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram370_left 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram371_left : Option (Grid 12) := box27686_1_gram371_leftRows.map Grid.ofRows
private theorem box27686_1_gram371_left_eq : splitChild? row27686Orientation.signs box27686_1_gram370_left 0 0 1 10 (61648127543458) false = box27686_1_gram371_left := by decide +kernel

private def box27686_1_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram370_left 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram371_right : Option (Grid 12) := box27686_1_gram371_rightRows.map Grid.ofRows
private theorem box27686_1_gram371_right_eq : splitChild? row27686Orientation.signs box27686_1_gram370_left 0 0 1 10 (61648127543458) true = box27686_1_gram371_right := by decide +kernel

private theorem box27686_1_gram372_run : box27686_1_gram371_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram371_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram371_left

private def box27686_1_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram371_left 0 0 3 7 (82722108124927) false).map Grid.toRows)
private def box27686_1_gram372_left : Option (Grid 12) := box27686_1_gram372_leftRows.map Grid.ofRows
private theorem box27686_1_gram372_left_eq : splitChild? row27686Orientation.signs box27686_1_gram371_left 0 0 3 7 (82722108124927) false = box27686_1_gram372_left := by decide +kernel

private def box27686_1_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram371_left 0 0 3 7 (82722108124927) true).map Grid.toRows)
private def box27686_1_gram372_right : Option (Grid 12) := box27686_1_gram372_rightRows.map Grid.ofRows
private theorem box27686_1_gram372_right_eq : splitChild? row27686Orientation.signs box27686_1_gram371_left 0 0 3 7 (82722108124927) true = box27686_1_gram372_right := by decide +kernel

private theorem box27686_1_gram373_run : box27686_1_gram372_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram372_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram372_left

private def box27686_1_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram372_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram373_left : Option (Grid 12) := box27686_1_gram373_leftRows.map Grid.ofRows
private theorem box27686_1_gram373_left_eq : splitChild? row27686Orientation.signs box27686_1_gram372_left 0 0 1 7 (-85399659460456) false = box27686_1_gram373_left := by decide +kernel

private def box27686_1_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram372_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram373_right : Option (Grid 12) := box27686_1_gram373_rightRows.map Grid.ofRows
private theorem box27686_1_gram373_right_eq : splitChild? row27686Orientation.signs box27686_1_gram372_left 0 0 1 7 (-85399659460456) true = box27686_1_gram373_right := by decide +kernel

private def box27686_1_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram373_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_1_gram374_run0 : Option (Grid 12) := box27686_1_gram374_run0Rows.map Grid.ofRows
private theorem box27686_1_gram374_run0_eq : (box27686_1_gram373_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_1_gram374_run0 := by decide +kernel

private theorem box27686_1_gram374_run : box27686_1_gram373_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_1_gram374_run0 :=
  box27686_1_gram374_run0_eq

private def box27686_1_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram374_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram374_left : Option (Grid 12) := box27686_1_gram374_leftRows.map Grid.ofRows
private theorem box27686_1_gram374_left_eq : splitChild? row27686Orientation.signs box27686_1_gram374_run0 0 0 1 10 (37896595626460) false = box27686_1_gram374_left := by decide +kernel

private def box27686_1_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram374_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram374_right : Option (Grid 12) := box27686_1_gram374_rightRows.map Grid.ofRows
private theorem box27686_1_gram374_right_eq : splitChild? row27686Orientation.signs box27686_1_gram374_run0 0 0 1 10 (37896595626460) true = box27686_1_gram374_right := by decide +kernel

private def box27686_1_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram374_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram375_run0 : Option (Grid 12) := box27686_1_gram375_run0Rows.map Grid.ofRows
private theorem box27686_1_gram375_run0_eq : (box27686_1_gram374_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_1_gram375_run0 := by decide +kernel

private theorem box27686_1_gram375_run : box27686_1_gram374_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_1_gram375_run0 :=
  box27686_1_gram375_run0_eq

def box27686_1_gram375 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_1_gram375_checked : box27686_1_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram374_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram375_run (by decide +kernel)

private def box27686_1_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram374_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram376_run0 : Option (Grid 12) := box27686_1_gram376_run0Rows.map Grid.ofRows
private theorem box27686_1_gram376_run0_eq : (box27686_1_gram374_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_1_gram376_run0 := by decide +kernel

private theorem box27686_1_gram376_run : box27686_1_gram374_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_1_gram376_run0 :=
  box27686_1_gram376_run0_eq

def box27686_1_gram376 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_1_gram376_checked : box27686_1_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram374_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram376_run (by decide +kernel)

def box27686_1_gram374 : Tree 12 := .split 1 0x7031 1 10 (37896595626460) box27686_1_gram375 box27686_1_gram376
private theorem box27686_1_gram374_checked : box27686_1_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram373_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram374_run box27686_1_gram374_left_eq box27686_1_gram374_right_eq box27686_1_gram375_checked box27686_1_gram376_checked

private def box27686_1_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram373_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_1_gram377_run0 : Option (Grid 12) := box27686_1_gram377_run0Rows.map Grid.ofRows
private theorem box27686_1_gram377_run0_eq : (box27686_1_gram373_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_1_gram377_run0 := by decide +kernel

private theorem box27686_1_gram377_run : box27686_1_gram373_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_1_gram377_run0 :=
  box27686_1_gram377_run0_eq

def box27686_1_gram377 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_1_gram377_checked : box27686_1_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram373_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram377_run (by decide +kernel)

def box27686_1_gram373 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram374 box27686_1_gram377
private theorem box27686_1_gram373_checked : box27686_1_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram372_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram373_run box27686_1_gram373_left_eq box27686_1_gram373_right_eq box27686_1_gram374_checked box27686_1_gram377_checked

private def box27686_1_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram372_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_1_gram378_run0 : Option (Grid 12) := box27686_1_gram378_run0Rows.map Grid.ofRows
private theorem box27686_1_gram378_run0_eq : (box27686_1_gram372_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_1_gram378_run0 := by decide +kernel

private theorem box27686_1_gram378_run : box27686_1_gram372_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_1_gram378_run0 :=
  box27686_1_gram378_run0_eq

private def box27686_1_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram378_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram378_left : Option (Grid 12) := box27686_1_gram378_leftRows.map Grid.ofRows
private theorem box27686_1_gram378_left_eq : splitChild? row27686Orientation.signs box27686_1_gram378_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram378_left := by decide +kernel

private def box27686_1_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram378_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram378_right : Option (Grid 12) := box27686_1_gram378_rightRows.map Grid.ofRows
private theorem box27686_1_gram378_right_eq : splitChild? row27686Orientation.signs box27686_1_gram378_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram378_right := by decide +kernel

private def box27686_1_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram378_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a271827132712130321071a881a782732173327187313210))).map Grid.toRows)
private def box27686_1_gram379_run0 : Option (Grid 12) := box27686_1_gram379_run0Rows.map Grid.ofRows
private theorem box27686_1_gram379_run0_eq : (box27686_1_gram378_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a271827132712130321071a881a782732173327187313210)) = box27686_1_gram379_run0 := by decide +kernel

private theorem box27686_1_gram379_run : box27686_1_gram378_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a271827132712130321071a881a782732173327187313210) = box27686_1_gram379_run0 :=
  box27686_1_gram379_run0_eq

def box27686_1_gram379 : Tree 12 := .close 16 0x873287a182a1a281a271827132712130321071a881a782732173327187313210
private theorem box27686_1_gram379_checked : box27686_1_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram379_run (by decide +kernel)

private def box27686_1_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram378_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_1_gram380_run0 : Option (Grid 12) := box27686_1_gram380_run0Rows.map Grid.ofRows
private theorem box27686_1_gram380_run0_eq : (box27686_1_gram378_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_1_gram380_run0 := by decide +kernel

private theorem box27686_1_gram380_run : box27686_1_gram378_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_1_gram380_run0 :=
  box27686_1_gram380_run0_eq

def box27686_1_gram380 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_1_gram380_checked : box27686_1_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram380_run (by decide +kernel)

def box27686_1_gram378 : Tree 12 := .split 1 0x2173 1 7 (-85399659460456) box27686_1_gram379 box27686_1_gram380
private theorem box27686_1_gram378_checked : box27686_1_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram372_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram378_run box27686_1_gram378_left_eq box27686_1_gram378_right_eq box27686_1_gram379_checked box27686_1_gram380_checked

def box27686_1_gram372 : Tree 12 := .split 0 0x0 3 7 (82722108124927) box27686_1_gram373 box27686_1_gram378
private theorem box27686_1_gram372_checked : box27686_1_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram372_run box27686_1_gram372_left_eq box27686_1_gram372_right_eq box27686_1_gram373_checked box27686_1_gram378_checked

private def box27686_1_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram371_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_1_gram381_run0 : Option (Grid 12) := box27686_1_gram381_run0Rows.map Grid.ofRows
private theorem box27686_1_gram381_run0_eq : (box27686_1_gram371_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_1_gram381_run0 := by decide +kernel

private theorem box27686_1_gram381_run : box27686_1_gram371_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_1_gram381_run0 :=
  box27686_1_gram381_run0_eq

private def box27686_1_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram381_run0 0 0 3 7 (82722108124927) false).map Grid.toRows)
private def box27686_1_gram381_left : Option (Grid 12) := box27686_1_gram381_leftRows.map Grid.ofRows
private theorem box27686_1_gram381_left_eq : splitChild? row27686Orientation.signs box27686_1_gram381_run0 0 0 3 7 (82722108124927) false = box27686_1_gram381_left := by decide +kernel

private def box27686_1_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram381_run0 0 0 3 7 (82722108124927) true).map Grid.toRows)
private def box27686_1_gram381_right : Option (Grid 12) := box27686_1_gram381_rightRows.map Grid.ofRows
private theorem box27686_1_gram381_right_eq : splitChild? row27686Orientation.signs box27686_1_gram381_run0 0 0 3 7 (82722108124927) true = box27686_1_gram381_right := by decide +kernel

private theorem box27686_1_gram382_run : box27686_1_gram381_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram381_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram381_left

private def box27686_1_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram381_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram382_left : Option (Grid 12) := box27686_1_gram382_leftRows.map Grid.ofRows
private theorem box27686_1_gram382_left_eq : splitChild? row27686Orientation.signs box27686_1_gram381_left 0 0 1 7 (-85399659460456) false = box27686_1_gram382_left := by decide +kernel

private def box27686_1_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram381_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram382_right : Option (Grid 12) := box27686_1_gram382_rightRows.map Grid.ofRows
private theorem box27686_1_gram382_right_eq : splitChild? row27686Orientation.signs box27686_1_gram381_left 0 0 1 7 (-85399659460456) true = box27686_1_gram382_right := by decide +kernel

private def box27686_1_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram382_left.bind (run row27686Orientation.signs 10 0x97404031437143515471a941917375a197317031))).map Grid.toRows)
private def box27686_1_gram383_run0 : Option (Grid 12) := box27686_1_gram383_run0Rows.map Grid.ofRows
private theorem box27686_1_gram383_run0_eq : (box27686_1_gram382_left.bind (run row27686Orientation.signs 10 0x97404031437143515471a941917375a197317031)) = box27686_1_gram383_run0 := by decide +kernel

private theorem box27686_1_gram383_run : box27686_1_gram382_left.bind (run row27686Orientation.signs 10 0x97404031437143515471a941917375a197317031) = box27686_1_gram383_run0 :=
  box27686_1_gram383_run0_eq

private def box27686_1_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram383_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram383_left : Option (Grid 12) := box27686_1_gram383_leftRows.map Grid.ofRows
private theorem box27686_1_gram383_left_eq : splitChild? row27686Orientation.signs box27686_1_gram383_run0 0 0 1 10 (85399659460456) false = box27686_1_gram383_left := by decide +kernel

private def box27686_1_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram383_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram383_right : Option (Grid 12) := box27686_1_gram383_rightRows.map Grid.ofRows
private theorem box27686_1_gram383_right_eq : splitChild? row27686Orientation.signs box27686_1_gram383_run0 0 0 1 10 (85399659460456) true = box27686_1_gram383_right := by decide +kernel

private def box27686_1_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram383_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19871a94087a3a073a051a3415073a471))).map Grid.toRows)
private def box27686_1_gram384_run0 : Option (Grid 12) := box27686_1_gram384_run0Rows.map Grid.ofRows
private theorem box27686_1_gram384_run0_eq : (box27686_1_gram383_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19871a94087a3a073a051a3415073a471)) = box27686_1_gram384_run0 := by decide +kernel

private theorem box27686_1_gram384_run : box27686_1_gram383_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19871a94087a3a073a051a3415073a471) = box27686_1_gram384_run0 :=
  box27686_1_gram384_run0_eq

def box27686_1_gram384 : Tree 12 := .close 12 0x90a8a983807387a19871a94087a3a073a051a3415073a471
private theorem box27686_1_gram384_checked : box27686_1_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram383_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram384_run (by decide +kernel)

private def box27686_1_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram383_right.bind (run row27686Orientation.signs 7 0x9830807387a3a051a3415073a471))).map Grid.toRows)
private def box27686_1_gram385_run0 : Option (Grid 12) := box27686_1_gram385_run0Rows.map Grid.ofRows
private theorem box27686_1_gram385_run0_eq : (box27686_1_gram383_right.bind (run row27686Orientation.signs 7 0x9830807387a3a051a3415073a471)) = box27686_1_gram385_run0 := by decide +kernel

private theorem box27686_1_gram385_run : box27686_1_gram383_right.bind (run row27686Orientation.signs 7 0x9830807387a3a051a3415073a471) = box27686_1_gram385_run0 :=
  box27686_1_gram385_run0_eq

private def box27686_1_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram385_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram385_left : Option (Grid 12) := box27686_1_gram385_leftRows.map Grid.ofRows
private theorem box27686_1_gram385_left_eq : splitChild? row27686Orientation.signs box27686_1_gram385_run0 0 0 3 7 (70578587032875) false = box27686_1_gram385_left := by decide +kernel

private def box27686_1_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram385_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram385_right : Option (Grid 12) := box27686_1_gram385_rightRows.map Grid.ofRows
private theorem box27686_1_gram385_right_eq : splitChild? row27686Orientation.signs box27686_1_gram385_run0 0 0 3 7 (70578587032875) true = box27686_1_gram385_right := by decide +kernel

private def box27686_1_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram385_left.bind (run row27686Orientation.signs 14 0x9074978387a198a0a940984084a787a38493a983a0738073a3717031))).map Grid.toRows)
private def box27686_1_gram386_run0 : Option (Grid 12) := box27686_1_gram386_run0Rows.map Grid.ofRows
private theorem box27686_1_gram386_run0_eq : (box27686_1_gram385_left.bind (run row27686Orientation.signs 14 0x9074978387a198a0a940984084a787a38493a983a0738073a3717031)) = box27686_1_gram386_run0 := by decide +kernel

private theorem box27686_1_gram386_run : box27686_1_gram385_left.bind (run row27686Orientation.signs 14 0x9074978387a198a0a940984084a787a38493a983a0738073a3717031) = box27686_1_gram386_run0 :=
  box27686_1_gram386_run0_eq

def box27686_1_gram386 : Tree 12 := .close 14 0x9074978387a198a0a940984084a787a38493a983a0738073a3717031
private theorem box27686_1_gram386_checked : box27686_1_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram385_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram386_run (by decide +kernel)

private def box27686_1_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram385_right.bind (run row27686Orientation.signs 14 0x9074978387a1984187a084a0983084a78493a0738073437187317031))).map Grid.toRows)
private def box27686_1_gram387_run0 : Option (Grid 12) := box27686_1_gram387_run0Rows.map Grid.ofRows
private theorem box27686_1_gram387_run0_eq : (box27686_1_gram385_right.bind (run row27686Orientation.signs 14 0x9074978387a1984187a084a0983084a78493a0738073437187317031)) = box27686_1_gram387_run0 := by decide +kernel

private theorem box27686_1_gram387_run : box27686_1_gram385_right.bind (run row27686Orientation.signs 14 0x9074978387a1984187a084a0983084a78493a0738073437187317031) = box27686_1_gram387_run0 :=
  box27686_1_gram387_run0_eq

def box27686_1_gram387 : Tree 12 := .close 14 0x9074978387a1984187a084a0983084a78493a0738073437187317031
private theorem box27686_1_gram387_checked : box27686_1_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram385_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram387_run (by decide +kernel)

def box27686_1_gram385 : Tree 12 := .split 7 0x9830807387a3a051a3415073a471 3 7 (70578587032875) box27686_1_gram386 box27686_1_gram387
private theorem box27686_1_gram385_checked : box27686_1_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram383_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram385_run box27686_1_gram385_left_eq box27686_1_gram385_right_eq box27686_1_gram386_checked box27686_1_gram387_checked

def box27686_1_gram383 : Tree 12 := .split 10 0x97404031437143515471a941917375a197317031 1 10 (85399659460456) box27686_1_gram384 box27686_1_gram385
private theorem box27686_1_gram383_checked : box27686_1_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram383_run box27686_1_gram383_left_eq box27686_1_gram383_right_eq box27686_1_gram384_checked box27686_1_gram385_checked

private def box27686_1_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram382_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_1_gram388_run0 : Option (Grid 12) := box27686_1_gram388_run0Rows.map Grid.ofRows
private theorem box27686_1_gram388_run0_eq : (box27686_1_gram382_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_1_gram388_run0 := by decide +kernel

private theorem box27686_1_gram388_run : box27686_1_gram382_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_1_gram388_run0 :=
  box27686_1_gram388_run0_eq

private def box27686_1_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram388_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram388_left : Option (Grid 12) := box27686_1_gram388_leftRows.map Grid.ofRows
private theorem box27686_1_gram388_left_eq : splitChild? row27686Orientation.signs box27686_1_gram388_run0 0 0 1 10 (85399659460456) false = box27686_1_gram388_left := by decide +kernel

private def box27686_1_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram388_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram388_right : Option (Grid 12) := box27686_1_gram388_rightRows.map Grid.ofRows
private theorem box27686_1_gram388_right_eq : splitChild? row27686Orientation.signs box27686_1_gram388_run0 0 0 1 10 (85399659460456) true = box27686_1_gram388_right := by decide +kernel

private def box27686_1_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram388_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram389_run0 : Option (Grid 12) := box27686_1_gram389_run0Rows.map Grid.ofRows
private theorem box27686_1_gram389_run0_eq : (box27686_1_gram388_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_1_gram389_run0 := by decide +kernel

private theorem box27686_1_gram389_run : box27686_1_gram388_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_1_gram389_run0 :=
  box27686_1_gram389_run0_eq

def box27686_1_gram389 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_1_gram389_checked : box27686_1_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram389_run (by decide +kernel)

private def box27686_1_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram388_right.bind (run row27686Orientation.signs 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471))).map Grid.toRows)
private def box27686_1_gram390_run0 : Option (Grid 12) := box27686_1_gram390_run0Rows.map Grid.ofRows
private theorem box27686_1_gram390_run0_eq : (box27686_1_gram388_right.bind (run row27686Orientation.signs 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471)) = box27686_1_gram390_run0 := by decide +kernel

private theorem box27686_1_gram390_run : box27686_1_gram388_right.bind (run row27686Orientation.signs 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471) = box27686_1_gram390_run0 :=
  box27686_1_gram390_run0_eq

def box27686_1_gram390 : Tree 12 := .close 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471
private theorem box27686_1_gram390_checked : box27686_1_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram388_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram390_run (by decide +kernel)

def box27686_1_gram388 : Tree 12 := .split 2 0x84717031 1 10 (85399659460456) box27686_1_gram389 box27686_1_gram390
private theorem box27686_1_gram388_checked : box27686_1_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram382_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram388_run box27686_1_gram388_left_eq box27686_1_gram388_right_eq box27686_1_gram389_checked box27686_1_gram390_checked

def box27686_1_gram382 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram383 box27686_1_gram388
private theorem box27686_1_gram382_checked : box27686_1_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram382_run box27686_1_gram382_left_eq box27686_1_gram382_right_eq box27686_1_gram383_checked box27686_1_gram388_checked

private def box27686_1_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram381_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_1_gram391_run0 : Option (Grid 12) := box27686_1_gram391_run0Rows.map Grid.ofRows
private theorem box27686_1_gram391_run0_eq : (box27686_1_gram381_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_1_gram391_run0 := by decide +kernel

private theorem box27686_1_gram391_run : box27686_1_gram381_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_1_gram391_run0 :=
  box27686_1_gram391_run0_eq

private def box27686_1_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram391_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram391_left : Option (Grid 12) := box27686_1_gram391_leftRows.map Grid.ofRows
private theorem box27686_1_gram391_left_eq : splitChild? row27686Orientation.signs box27686_1_gram391_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram391_left := by decide +kernel

private def box27686_1_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram391_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram391_right : Option (Grid 12) := box27686_1_gram391_rightRows.map Grid.ofRows
private theorem box27686_1_gram391_right_eq : splitChild? row27686Orientation.signs box27686_1_gram391_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram391_right := by decide +kernel

private def box27686_1_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram391_left.bind (run row27686Orientation.signs 32 0x874184a0a49084a7a983a32198a0a4908490a94098403210a9838273a0737032a2714031a321984021303210a2714351403121303210849354714351a05198302130321084a7a27321738073507375a1a4715471a3714371327187317031))).map Grid.toRows)
private def box27686_1_gram392_run0 : Option (Grid 12) := box27686_1_gram392_run0Rows.map Grid.ofRows
private theorem box27686_1_gram392_run0_eq : (box27686_1_gram391_left.bind (run row27686Orientation.signs 32 0x874184a0a49084a7a983a32198a0a4908490a94098403210a9838273a0737032a2714031a321984021303210a2714351403121303210849354714351a05198302130321084a7a27321738073507375a1a4715471a3714371327187317031)) = box27686_1_gram392_run0 := by decide +kernel

private def box27686_1_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram392_run0.bind (run row27686Orientation.signs 15 0x874184a0a49084a7a983a32198a0a4908490a94098403210a9838273a073))).map Grid.toRows)
private def box27686_1_gram392_run32 : Option (Grid 12) := box27686_1_gram392_run32Rows.map Grid.ofRows
private theorem box27686_1_gram392_run32_eq : (box27686_1_gram392_run0.bind (run row27686Orientation.signs 15 0x874184a0a49084a7a983a32198a0a4908490a94098403210a9838273a073)) = box27686_1_gram392_run32 := by decide +kernel

private theorem box27686_1_gram392_run : box27686_1_gram391_left.bind (run row27686Orientation.signs 47 0x874184a0a49084a7a983a32198a0a4908490a94098403210a9838273a0737032a2714031a321984021303210a2714351403121303210849354714351a05198302130321084a7a27321738073507375a1a4715471a3714371327187317031) = box27686_1_gram392_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x874184a0a49084a7a983a32198a0a4908490a94098403210a9838273a0737032a2714031a321984021303210a2714351403121303210849354714351a05198302130321084a7a27321738073507375a1a4715471a3714371327187317031 box27686_1_gram392_run0_eq (box27686_1_gram392_run32_eq)

private def box27686_1_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram392_run32 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram392_left : Option (Grid 12) := box27686_1_gram392_leftRows.map Grid.ofRows
private theorem box27686_1_gram392_left_eq : splitChild? row27686Orientation.signs box27686_1_gram392_run32 0 0 1 10 (85399659460456) false = box27686_1_gram392_left := by decide +kernel

private def box27686_1_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram392_run32 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram392_right : Option (Grid 12) := box27686_1_gram392_rightRows.map Grid.ofRows
private theorem box27686_1_gram392_right_eq : splitChild? row27686Orientation.signs box27686_1_gram392_run32 0 0 1 10 (85399659460456) true = box27686_1_gram392_right := by decide +kernel

private def box27686_1_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram392_left.bind (run row27686Orientation.signs 3 0x873287a182a1))).map Grid.toRows)
private def box27686_1_gram393_run0 : Option (Grid 12) := box27686_1_gram393_run0Rows.map Grid.ofRows
private theorem box27686_1_gram393_run0_eq : (box27686_1_gram392_left.bind (run row27686Orientation.signs 3 0x873287a182a1)) = box27686_1_gram393_run0 := by decide +kernel

private theorem box27686_1_gram393_run : box27686_1_gram392_left.bind (run row27686Orientation.signs 3 0x873287a182a1) = box27686_1_gram393_run0 :=
  box27686_1_gram393_run0_eq

def box27686_1_gram393 : Tree 12 := .close 3 0x873287a182a1
private theorem box27686_1_gram393_checked : box27686_1_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram392_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram393_run (by decide +kernel)

private def box27686_1_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram392_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a341))).map Grid.toRows)
private def box27686_1_gram394_run0 : Option (Grid 12) := box27686_1_gram394_run0Rows.map Grid.ofRows
private theorem box27686_1_gram394_run0_eq : (box27686_1_gram392_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a341)) = box27686_1_gram394_run0 := by decide +kernel

private theorem box27686_1_gram394_run : box27686_1_gram392_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a341) = box27686_1_gram394_run0 :=
  box27686_1_gram394_run0_eq

def box27686_1_gram394 : Tree 12 := .close 9 0x40a8a073807387a282a1a471a271a051a341
private theorem box27686_1_gram394_checked : box27686_1_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram392_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram394_run (by decide +kernel)

def box27686_1_gram392 : Tree 12 := .split 47 0x874184a0a49084a7a983a32198a0a4908490a94098403210a9838273a0737032a2714031a321984021303210a2714351403121303210849354714351a05198302130321084a7a27321738073507375a1a4715471a3714371327187317031 1 10 (85399659460456) box27686_1_gram393 box27686_1_gram394
private theorem box27686_1_gram392_checked : box27686_1_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram391_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram392_run box27686_1_gram392_left_eq box27686_1_gram392_right_eq box27686_1_gram393_checked box27686_1_gram394_checked

private def box27686_1_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram391_right.bind (run row27686Orientation.signs 3 0x807387317031))).map Grid.toRows)
private def box27686_1_gram395_run0 : Option (Grid 12) := box27686_1_gram395_run0Rows.map Grid.ofRows
private theorem box27686_1_gram395_run0_eq : (box27686_1_gram391_right.bind (run row27686Orientation.signs 3 0x807387317031)) = box27686_1_gram395_run0 := by decide +kernel

private theorem box27686_1_gram395_run : box27686_1_gram391_right.bind (run row27686Orientation.signs 3 0x807387317031) = box27686_1_gram395_run0 :=
  box27686_1_gram395_run0_eq

private def box27686_1_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram395_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram395_left : Option (Grid 12) := box27686_1_gram395_leftRows.map Grid.ofRows
private theorem box27686_1_gram395_left_eq : splitChild? row27686Orientation.signs box27686_1_gram395_run0 0 0 1 10 (85399659460456) false = box27686_1_gram395_left := by decide +kernel

private def box27686_1_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram395_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram395_right : Option (Grid 12) := box27686_1_gram395_rightRows.map Grid.ofRows
private theorem box27686_1_gram395_right_eq : splitChild? row27686Orientation.signs box27686_1_gram395_run0 0 0 1 10 (85399659460456) true = box27686_1_gram395_right := by decide +kernel

private def box27686_1_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram395_left.bind (run row27686Orientation.signs 7 0x87418490983084a78493807387a1))).map Grid.toRows)
private def box27686_1_gram396_run0 : Option (Grid 12) := box27686_1_gram396_run0Rows.map Grid.ofRows
private theorem box27686_1_gram396_run0_eq : (box27686_1_gram395_left.bind (run row27686Orientation.signs 7 0x87418490983084a78493807387a1)) = box27686_1_gram396_run0 := by decide +kernel

private theorem box27686_1_gram396_run : box27686_1_gram395_left.bind (run row27686Orientation.signs 7 0x87418490983084a78493807387a1) = box27686_1_gram396_run0 :=
  box27686_1_gram396_run0_eq

def box27686_1_gram396 : Tree 12 := .close 7 0x87418490983084a78493807387a1
private theorem box27686_1_gram396_checked : box27686_1_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram395_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram396_run (by decide +kernel)

private def box27686_1_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram395_right.bind (run row27686Orientation.signs 11 0x9840a0514031849350734371435184a775a154a1a471))).map Grid.toRows)
private def box27686_1_gram397_run0 : Option (Grid 12) := box27686_1_gram397_run0Rows.map Grid.ofRows
private theorem box27686_1_gram397_run0_eq : (box27686_1_gram395_right.bind (run row27686Orientation.signs 11 0x9840a0514031849350734371435184a775a154a1a471)) = box27686_1_gram397_run0 := by decide +kernel

private theorem box27686_1_gram397_run : box27686_1_gram395_right.bind (run row27686Orientation.signs 11 0x9840a0514031849350734371435184a775a154a1a471) = box27686_1_gram397_run0 :=
  box27686_1_gram397_run0_eq

private def box27686_1_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram397_run0 0 0 3 7 (94865629216979) false).map Grid.toRows)
private def box27686_1_gram397_left : Option (Grid 12) := box27686_1_gram397_leftRows.map Grid.ofRows
private theorem box27686_1_gram397_left_eq : splitChild? row27686Orientation.signs box27686_1_gram397_run0 0 0 3 7 (94865629216979) false = box27686_1_gram397_left := by decide +kernel

private def box27686_1_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram397_run0 0 0 3 7 (94865629216979) true).map Grid.toRows)
private def box27686_1_gram397_right : Option (Grid 12) := box27686_1_gram397_rightRows.map Grid.ofRows
private theorem box27686_1_gram397_right_eq : splitChild? row27686Orientation.signs box27686_1_gram397_run0 0 0 3 7 (94865629216979) true = box27686_1_gram397_right := by decide +kernel

private def box27686_1_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram397_left.bind (run row27686Orientation.signs 18 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a3717031))).map Grid.toRows)
private def box27686_1_gram398_run0 : Option (Grid 12) := box27686_1_gram398_run0Rows.map Grid.ofRows
private theorem box27686_1_gram398_run0_eq : (box27686_1_gram397_left.bind (run row27686Orientation.signs 18 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a3717031)) = box27686_1_gram398_run0 := by decide +kernel

private theorem box27686_1_gram398_run : box27686_1_gram397_left.bind (run row27686Orientation.signs 18 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a3717031) = box27686_1_gram398_run0 :=
  box27686_1_gram398_run0_eq

def box27686_1_gram398 : Tree 12 := .close 18 0x31949174978387a1874198a084a08490a940984084a787a38493a983a0738073a3717031
private theorem box27686_1_gram398_checked : box27686_1_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram397_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram398_run (by decide +kernel)

private def box27686_1_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram397_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_1_gram399_run0 : Option (Grid 12) := box27686_1_gram399_run0Rows.map Grid.ofRows
private theorem box27686_1_gram399_run0_eq : (box27686_1_gram397_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031)) = box27686_1_gram399_run0 := by decide +kernel

private theorem box27686_1_gram399_run : box27686_1_gram397_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031) = box27686_1_gram399_run0 :=
  box27686_1_gram399_run0_eq

def box27686_1_gram399 : Tree 12 := .close 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031
private theorem box27686_1_gram399_checked : box27686_1_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram397_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram399_run (by decide +kernel)

def box27686_1_gram397 : Tree 12 := .split 11 0x9840a0514031849350734371435184a775a154a1a471 3 7 (94865629216979) box27686_1_gram398 box27686_1_gram399
private theorem box27686_1_gram397_checked : box27686_1_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram395_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram397_run box27686_1_gram397_left_eq box27686_1_gram397_right_eq box27686_1_gram398_checked box27686_1_gram399_checked

def box27686_1_gram395 : Tree 12 := .split 3 0x807387317031 1 10 (85399659460456) box27686_1_gram396 box27686_1_gram397
private theorem box27686_1_gram395_checked : box27686_1_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram391_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram395_run box27686_1_gram395_left_eq box27686_1_gram395_right_eq box27686_1_gram396_checked box27686_1_gram397_checked

def box27686_1_gram391 : Tree 12 := .split 1 0xa941 1 7 (-85399659460456) box27686_1_gram392 box27686_1_gram395
private theorem box27686_1_gram391_checked : box27686_1_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram391_run box27686_1_gram391_left_eq box27686_1_gram391_right_eq box27686_1_gram392_checked box27686_1_gram395_checked

def box27686_1_gram381 : Tree 12 := .split 2 0x75a1a471 3 7 (82722108124927) box27686_1_gram382 box27686_1_gram391
private theorem box27686_1_gram381_checked : box27686_1_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram381_run box27686_1_gram381_left_eq box27686_1_gram381_right_eq box27686_1_gram382_checked box27686_1_gram391_checked

def box27686_1_gram371 : Tree 12 := .split 0 0x0 1 10 (61648127543458) box27686_1_gram372 box27686_1_gram381
theorem box27686_1_gram371_checked : box27686_1_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram371_run box27686_1_gram371_left_eq box27686_1_gram371_right_eq box27686_1_gram372_checked box27686_1_gram381_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
