module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram65_right.bind (run row30328Orientation.signs 32 0xa372321031b7b3a0a372321031b7a0726072b3a071202170721072b571a5a372a072b052b271b071a0513270a12071207210b0a772b571a5a172a072b271a051712072b5b271721071a5a120a072721071a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram97_run0 : Option (Grid 12) := box30328_30_gram97_run0Rows.map Grid.ofRows
private theorem box30328_30_gram97_run0_eq : (box30328_30_gram65_right.bind (run row30328Orientation.signs 32 0xa372321031b7b3a0a372321031b7a0726072b3a071202170721072b571a5a372a072b052b271b071a0513270a12071207210b0a772b571a5a172a072b271a051712072b5b271721071a5a120a072721071a5a051712072b5a1b5b2a5ba75)) = box30328_30_gram97_run0 := by decide +kernel

private def box30328_30_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram97_run0.bind (run row30328Orientation.signs 15 0xa372321031b7b3a0a372321031b7a0726072b3a071202170721072b571a5))).map Grid.toRows)
private def box30328_30_gram97_run32 : Option (Grid 12) := box30328_30_gram97_run32Rows.map Grid.ofRows
private theorem box30328_30_gram97_run32_eq : (box30328_30_gram97_run0.bind (run row30328Orientation.signs 15 0xa372321031b7b3a0a372321031b7a0726072b3a071202170721072b571a5)) = box30328_30_gram97_run32 := by decide +kernel

private theorem box30328_30_gram97_run : box30328_30_gram65_right.bind (run row30328Orientation.signs 47 0xa372321031b7b3a0a372321031b7a0726072b3a071202170721072b571a5a372a072b052b271b071a0513270a12071207210b0a772b571a5a172a072b271a051712072b5b271721071a5a120a072721071a5a051712072b5a1b5b2a5ba75) = box30328_30_gram97_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa372321031b7b3a0a372321031b7a0726072b3a071202170721072b571a5a372a072b052b271b071a0513270a12071207210b0a772b571a5a172a072b271a051712072b5b271721071a5a120a072721071a5a051712072b5a1b5b2a5ba75 box30328_30_gram97_run0_eq (box30328_30_gram97_run32_eq)

private def box30328_30_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram97_run32 0 0 0 5 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram97_left : Option (Grid 12) := box30328_30_gram97_leftRows.map Grid.ofRows
private theorem box30328_30_gram97_left_eq : splitChild? row30328Orientation.signs box30328_30_gram97_run32 0 0 0 5 (108467895340888) false = box30328_30_gram97_left := by decide +kernel

private def box30328_30_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram97_run32 0 0 0 5 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram97_right : Option (Grid 12) := box30328_30_gram97_rightRows.map Grid.ofRows
private theorem box30328_30_gram97_right_eq : splitChild? row30328Orientation.signs box30328_30_gram97_run32 0 0 0 5 (108467895340888) true = box30328_30_gram97_right := by decide +kernel

private def box30328_30_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram97_left.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_30_gram98_run0 : Option (Grid 12) := box30328_30_gram98_run0Rows.map Grid.ofRows
private theorem box30328_30_gram98_run0_eq : (box30328_30_gram97_left.bind (run row30328Orientation.signs 1 0xa075)) = box30328_30_gram98_run0 := by decide +kernel

private theorem box30328_30_gram98_run : box30328_30_gram97_left.bind (run row30328Orientation.signs 1 0xa075) = box30328_30_gram98_run0 :=
  box30328_30_gram98_run0_eq

def box30328_30_gram98 : Tree 12 := .close 1 0xa075
private theorem box30328_30_gram98_checked : box30328_30_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram98_run (by decide +kernel)

private def box30328_30_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram97_right.bind (run row30328Orientation.signs 32 0x65707650658776856075605287327632653263b865878276876586728732653263b882b6865382538673827363725320b310321053b78765657265b0b3a0317071203120721031b7b052b3a02150))).map Grid.toRows)
private def box30328_30_gram99_run0 : Option (Grid 12) := box30328_30_gram99_run0Rows.map Grid.ofRows
private theorem box30328_30_gram99_run0_eq : (box30328_30_gram97_right.bind (run row30328Orientation.signs 32 0x65707650658776856075605287327632653263b865878276876586728732653263b882b6865382538673827363725320b310321053b78765657265b0b3a0317071203120721031b7b052b3a02150)) = box30328_30_gram99_run0 := by decide +kernel

private def box30328_30_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram99_run0.bind (run row30328Orientation.signs 7 0x6570765065877685607560528732))).map Grid.toRows)
private def box30328_30_gram99_run32 : Option (Grid 12) := box30328_30_gram99_run32Rows.map Grid.ofRows
private theorem box30328_30_gram99_run32_eq : (box30328_30_gram99_run0.bind (run row30328Orientation.signs 7 0x6570765065877685607560528732)) = box30328_30_gram99_run32 := by decide +kernel

private theorem box30328_30_gram99_run : box30328_30_gram97_right.bind (run row30328Orientation.signs 39 0x65707650658776856075605287327632653263b865878276876586728732653263b882b6865382538673827363725320b310321053b78765657265b0b3a0317071203120721031b7b052b3a02150) = box30328_30_gram99_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x65707650658776856075605287327632653263b865878276876586728732653263b882b6865382538673827363725320b310321053b78765657265b0b3a0317071203120721031b7b052b3a02150 box30328_30_gram99_run0_eq (box30328_30_gram99_run32_eq)

def box30328_30_gram99 : Tree 12 := .close 39 0x65707650658776856075605287327632653263b865878276876586728732653263b882b6865382538673827363725320b310321053b78765657265b0b3a0317071203120721031b7b052b3a02150
private theorem box30328_30_gram99_checked : box30328_30_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram99_run (by decide +kernel)

def box30328_30_gram97 : Tree 12 := .split 47 0xa372321031b7b3a0a372321031b7a0726072b3a071202170721072b571a5a372a072b052b271b071a0513270a12071207210b0a772b571a5a172a072b271a051712072b5b271721071a5a120a072721071a5a051712072b5a1b5b2a5ba75 0 5 (108467895340888) box30328_30_gram98 box30328_30_gram99
theorem box30328_30_gram97_checked : box30328_30_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram65_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram97_run box30328_30_gram97_left_eq box30328_30_gram97_right_eq box30328_30_gram98_checked box30328_30_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
