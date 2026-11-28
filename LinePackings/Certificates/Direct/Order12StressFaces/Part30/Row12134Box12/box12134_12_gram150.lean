module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_12_gram150_run : box12134_12_gram149_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram149_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram149_left

private def box12134_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram149_left 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram150_left : Option (Grid 12) := box12134_12_gram150_leftRows.map Grid.ofRows
private theorem box12134_12_gram150_left_eq : splitChild? row12134Orientation.signs box12134_12_gram149_left 0 0 3 10 (-72088758595504) false = box12134_12_gram150_left := by decide +kernel

private def box12134_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram149_left 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram150_right : Option (Grid 12) := box12134_12_gram150_rightRows.map Grid.ofRows
private theorem box12134_12_gram150_right_eq : splitChild? row12134Orientation.signs box12134_12_gram149_left 0 0 3 10 (-72088758595504) true = box12134_12_gram150_right := by decide +kernel

private theorem box12134_12_gram151_run : box12134_12_gram150_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram150_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram150_left

private def box12134_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram150_left 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram151_left : Option (Grid 12) := box12134_12_gram151_leftRows.map Grid.ofRows
private theorem box12134_12_gram151_left_eq : splitChild? row12134Orientation.signs box12134_12_gram150_left 0 0 9 10 (72088758595503) false = box12134_12_gram151_left := by decide +kernel

private def box12134_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram150_left 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram151_right : Option (Grid 12) := box12134_12_gram151_rightRows.map Grid.ofRows
private theorem box12134_12_gram151_right_eq : splitChild? row12134Orientation.signs box12134_12_gram150_left 0 0 9 10 (72088758595503) true = box12134_12_gram151_right := by decide +kernel

private def box12134_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram151_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram152_run0 : Option (Grid 12) := box12134_12_gram152_run0Rows.map Grid.ofRows
private theorem box12134_12_gram152_run0_eq : (box12134_12_gram151_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram152_run0 := by decide +kernel

private theorem box12134_12_gram152_run : box12134_12_gram151_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram152_run0 :=
  box12134_12_gram152_run0_eq

def box12134_12_gram152 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram152_checked : box12134_12_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram152_run (by decide +kernel)

private theorem box12134_12_gram153_run : box12134_12_gram151_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram151_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram151_right

private def box12134_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram151_right 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram153_left : Option (Grid 12) := box12134_12_gram153_leftRows.map Grid.ofRows
private theorem box12134_12_gram153_left_eq : splitChild? row12134Orientation.signs box12134_12_gram151_right 0 0 9 10 (94839057151026) false = box12134_12_gram153_left := by decide +kernel

private def box12134_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram151_right 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram153_right : Option (Grid 12) := box12134_12_gram153_rightRows.map Grid.ofRows
private theorem box12134_12_gram153_right_eq : splitChild? row12134Orientation.signs box12134_12_gram151_right 0 0 9 10 (94839057151026) true = box12134_12_gram153_right := by decide +kernel

private def box12134_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram153_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_12_gram154_run0 : Option (Grid 12) := box12134_12_gram154_run0Rows.map Grid.ofRows
private theorem box12134_12_gram154_run0_eq : (box12134_12_gram153_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_12_gram154_run0 := by decide +kernel

private theorem box12134_12_gram154_run : box12134_12_gram153_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_12_gram154_run0 :=
  box12134_12_gram154_run0_eq

private def box12134_12_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram154_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram154_left : Option (Grid 12) := box12134_12_gram154_leftRows.map Grid.ofRows
private theorem box12134_12_gram154_left_eq : splitChild? row12134Orientation.signs box12134_12_gram154_run0 0 0 3 9 (140339654262071) false = box12134_12_gram154_left := by decide +kernel

private def box12134_12_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram154_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram154_right : Option (Grid 12) := box12134_12_gram154_rightRows.map Grid.ofRows
private theorem box12134_12_gram154_right_eq : splitChild? row12134Orientation.signs box12134_12_gram154_run0 0 0 3 9 (140339654262071) true = box12134_12_gram154_right := by decide +kernel

private def box12134_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram154_left.bind (run row12134Orientation.signs 2 0xb39443a9))).map Grid.toRows)
private def box12134_12_gram155_run0 : Option (Grid 12) := box12134_12_gram155_run0Rows.map Grid.ofRows
private theorem box12134_12_gram155_run0_eq : (box12134_12_gram154_left.bind (run row12134Orientation.signs 2 0xb39443a9)) = box12134_12_gram155_run0 := by decide +kernel

private theorem box12134_12_gram155_run : box12134_12_gram154_left.bind (run row12134Orientation.signs 2 0xb39443a9) = box12134_12_gram155_run0 :=
  box12134_12_gram155_run0_eq

private def box12134_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram155_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram155_left : Option (Grid 12) := box12134_12_gram155_leftRows.map Grid.ofRows
private theorem box12134_12_gram155_left_eq : splitChild? row12134Orientation.signs box12134_12_gram155_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram155_left := by decide +kernel

private def box12134_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram155_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram155_right : Option (Grid 12) := box12134_12_gram155_rightRows.map Grid.ofRows
private theorem box12134_12_gram155_right_eq : splitChild? row12134Orientation.signs box12134_12_gram155_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram155_right := by decide +kernel

private def box12134_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram155_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b39497a3978343a987a3a893))).map Grid.toRows)
private def box12134_12_gram156_run0 : Option (Grid 12) := box12134_12_gram156_run0Rows.map Grid.ofRows
private theorem box12134_12_gram156_run0_eq : (box12134_12_gram155_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b39497a3978343a987a3a893)) = box12134_12_gram156_run0 := by decide +kernel

private theorem box12134_12_gram156_run : box12134_12_gram155_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b39497a3978343a987a3a893) = box12134_12_gram156_run0 :=
  box12134_12_gram156_run0_eq

def box12134_12_gram156 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b39497a3978343a987a3a893
private theorem box12134_12_gram156_checked : box12134_12_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram155_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram156_run (by decide +kernel)

private def box12134_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram155_right.bind (run row12134Orientation.signs 32 0xb062b23132404310421060a9a6b7b276b1a4b09442a390a3a193a043a0419041b0314031431043b9b7a9b3a7a19772b6b276b1a4b0a4b794a194917497a39783a043403143bab3a9b3a787a3a893a173a073))).map Grid.toRows)
private def box12134_12_gram157_run0 : Option (Grid 12) := box12134_12_gram157_run0Rows.map Grid.ofRows
private theorem box12134_12_gram157_run0_eq : (box12134_12_gram155_right.bind (run row12134Orientation.signs 32 0xb062b23132404310421060a9a6b7b276b1a4b09442a390a3a193a043a0419041b0314031431043b9b7a9b3a7a19772b6b276b1a4b0a4b794a194917497a39783a043403143bab3a9b3a787a3a893a173a073)) = box12134_12_gram157_run0 := by decide +kernel

private def box12134_12_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram157_run0.bind (run row12134Orientation.signs 9 0xb062b23132404310421060a9a6b7b276b1a4))).map Grid.toRows)
private def box12134_12_gram157_run32 : Option (Grid 12) := box12134_12_gram157_run32Rows.map Grid.ofRows
private theorem box12134_12_gram157_run32_eq : (box12134_12_gram157_run0.bind (run row12134Orientation.signs 9 0xb062b23132404310421060a9a6b7b276b1a4)) = box12134_12_gram157_run32 := by decide +kernel

private theorem box12134_12_gram157_run : box12134_12_gram155_right.bind (run row12134Orientation.signs 41 0xb062b23132404310421060a9a6b7b276b1a4b09442a390a3a193a043a0419041b0314031431043b9b7a9b3a7a19772b6b276b1a4b0a4b794a194917497a39783a043403143bab3a9b3a787a3a893a173a073) = box12134_12_gram157_run32 :=
  run_from_eq row12134Orientation.signs 32 9 0xb062b23132404310421060a9a6b7b276b1a4b09442a390a3a193a043a0419041b0314031431043b9b7a9b3a7a19772b6b276b1a4b0a4b794a194917497a39783a043403143bab3a9b3a787a3a893a173a073 box12134_12_gram157_run0_eq (box12134_12_gram157_run32_eq)

def box12134_12_gram157 : Tree 12 := .close 41 0xb062b23132404310421060a9a6b7b276b1a4b09442a390a3a193a043a0419041b0314031431043b9b7a9b3a7a19772b6b276b1a4b0a4b794a194917497a39783a043403143bab3a9b3a787a3a893a173a073
private theorem box12134_12_gram157_checked : box12134_12_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram155_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram157_run (by decide +kernel)

def box12134_12_gram155 : Tree 12 := .split 2 0xb39443a9 3 10 (-94839057151027) box12134_12_gram156 box12134_12_gram157
private theorem box12134_12_gram155_checked : box12134_12_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram154_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram155_run box12134_12_gram155_left_eq box12134_12_gram155_right_eq box12134_12_gram156_checked box12134_12_gram157_checked

private def box12134_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram154_right.bind (run row12134Orientation.signs 2 0x43a98193))).map Grid.toRows)
private def box12134_12_gram158_run0 : Option (Grid 12) := box12134_12_gram158_run0Rows.map Grid.ofRows
private theorem box12134_12_gram158_run0_eq : (box12134_12_gram154_right.bind (run row12134Orientation.signs 2 0x43a98193)) = box12134_12_gram158_run0 := by decide +kernel

private theorem box12134_12_gram158_run : box12134_12_gram154_right.bind (run row12134Orientation.signs 2 0x43a98193) = box12134_12_gram158_run0 :=
  box12134_12_gram158_run0_eq

private def box12134_12_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram158_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram158_left : Option (Grid 12) := box12134_12_gram158_leftRows.map Grid.ofRows
private theorem box12134_12_gram158_left_eq : splitChild? row12134Orientation.signs box12134_12_gram158_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram158_left := by decide +kernel

private def box12134_12_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram158_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram158_right : Option (Grid 12) := box12134_12_gram158_rightRows.map Grid.ofRows
private theorem box12134_12_gram158_right_eq : splitChild? row12134Orientation.signs box12134_12_gram158_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram158_right := by decide +kernel

private def box12134_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram158_left.bind (run row12134Orientation.signs 17 0x91a7a197a194917497a397838791917497839741874184939183817343a987a3a893))).map Grid.toRows)
private def box12134_12_gram159_run0 : Option (Grid 12) := box12134_12_gram159_run0Rows.map Grid.ofRows
private theorem box12134_12_gram159_run0_eq : (box12134_12_gram158_left.bind (run row12134Orientation.signs 17 0x91a7a197a194917497a397838791917497839741874184939183817343a987a3a893)) = box12134_12_gram159_run0 := by decide +kernel

private theorem box12134_12_gram159_run : box12134_12_gram158_left.bind (run row12134Orientation.signs 17 0x91a7a197a194917497a397838791917497839741874184939183817343a987a3a893) = box12134_12_gram159_run0 :=
  box12134_12_gram159_run0_eq

def box12134_12_gram159 : Tree 12 := .close 17 0x91a7a197a194917497a397838791917497839741874184939183817343a987a3a893
private theorem box12134_12_gram159_checked : box12134_12_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram158_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram159_run (by decide +kernel)

private def box12134_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram158_right.bind (run row12134Orientation.signs 28 0x30a7a09490a370a3a093a0739041403143107093439190414031431043bab3a9b3a7b794b394917497a397834031431043a987a3a8934031))).map Grid.toRows)
private def box12134_12_gram160_run0 : Option (Grid 12) := box12134_12_gram160_run0Rows.map Grid.ofRows
private theorem box12134_12_gram160_run0_eq : (box12134_12_gram158_right.bind (run row12134Orientation.signs 28 0x30a7a09490a370a3a093a0739041403143107093439190414031431043bab3a9b3a7b794b394917497a397834031431043a987a3a8934031)) = box12134_12_gram160_run0 := by decide +kernel

private theorem box12134_12_gram160_run : box12134_12_gram158_right.bind (run row12134Orientation.signs 28 0x30a7a09490a370a3a093a0739041403143107093439190414031431043bab3a9b3a7b794b394917497a397834031431043a987a3a8934031) = box12134_12_gram160_run0 :=
  box12134_12_gram160_run0_eq

def box12134_12_gram160 : Tree 12 := .close 28 0x30a7a09490a370a3a093a0739041403143107093439190414031431043bab3a9b3a7b794b394917497a397834031431043a987a3a8934031
private theorem box12134_12_gram160_checked : box12134_12_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram158_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram160_run (by decide +kernel)

def box12134_12_gram158 : Tree 12 := .split 2 0x43a98193 3 10 (-94839057151027) box12134_12_gram159 box12134_12_gram160
private theorem box12134_12_gram158_checked : box12134_12_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram154_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram158_run box12134_12_gram158_left_eq box12134_12_gram158_right_eq box12134_12_gram159_checked box12134_12_gram160_checked

def box12134_12_gram154 : Tree 12 := .split 2 0xb4a997a4 3 9 (140339654262071) box12134_12_gram155 box12134_12_gram158
private theorem box12134_12_gram154_checked : box12134_12_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram153_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram154_run box12134_12_gram154_left_eq box12134_12_gram154_right_eq box12134_12_gram155_checked box12134_12_gram158_checked

private def box12134_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram153_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_12_gram161_run0 : Option (Grid 12) := box12134_12_gram161_run0Rows.map Grid.ofRows
private theorem box12134_12_gram161_run0_eq : (box12134_12_gram153_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_12_gram161_run0 := by decide +kernel

private theorem box12134_12_gram161_run : box12134_12_gram153_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_12_gram161_run0 :=
  box12134_12_gram161_run0_eq

private def box12134_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram161_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram161_left : Option (Grid 12) := box12134_12_gram161_leftRows.map Grid.ofRows
private theorem box12134_12_gram161_left_eq : splitChild? row12134Orientation.signs box12134_12_gram161_run0 0 0 3 9 (140339654262071) false = box12134_12_gram161_left := by decide +kernel

private def box12134_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram161_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram161_right : Option (Grid 12) := box12134_12_gram161_rightRows.map Grid.ofRows
private theorem box12134_12_gram161_right_eq : splitChild? row12134Orientation.signs box12134_12_gram161_run0 0 0 3 9 (140339654262071) true = box12134_12_gram161_right := by decide +kernel

private def box12134_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram161_left.bind (run row12134Orientation.signs 3 0x403143a98193))).map Grid.toRows)
private def box12134_12_gram162_run0 : Option (Grid 12) := box12134_12_gram162_run0Rows.map Grid.ofRows
private theorem box12134_12_gram162_run0_eq : (box12134_12_gram161_left.bind (run row12134Orientation.signs 3 0x403143a98193)) = box12134_12_gram162_run0 := by decide +kernel

private theorem box12134_12_gram162_run : box12134_12_gram161_left.bind (run row12134Orientation.signs 3 0x403143a98193) = box12134_12_gram162_run0 :=
  box12134_12_gram162_run0_eq

private def box12134_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram162_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram162_left : Option (Grid 12) := box12134_12_gram162_leftRows.map Grid.ofRows
private theorem box12134_12_gram162_left_eq : splitChild? row12134Orientation.signs box12134_12_gram162_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram162_left := by decide +kernel

private def box12134_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram162_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram162_right : Option (Grid 12) := box12134_12_gram162_rightRows.map Grid.ofRows
private theorem box12134_12_gram162_right_eq : splitChild? row12134Orientation.signs box12134_12_gram162_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram162_right := by decide +kernel

private def box12134_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram162_left.bind (run row12134Orientation.signs 27 0x31988197917487a39741a89097ba90a4b79490a3a0939783a073874197ba90a48493918370838173a073403143a9708487a3a8938493))).map Grid.toRows)
private def box12134_12_gram163_run0 : Option (Grid 12) := box12134_12_gram163_run0Rows.map Grid.ofRows
private theorem box12134_12_gram163_run0_eq : (box12134_12_gram162_left.bind (run row12134Orientation.signs 27 0x31988197917487a39741a89097ba90a4b79490a3a0939783a073874197ba90a48493918370838173a073403143a9708487a3a8938493)) = box12134_12_gram163_run0 := by decide +kernel

private theorem box12134_12_gram163_run : box12134_12_gram162_left.bind (run row12134Orientation.signs 27 0x31988197917487a39741a89097ba90a4b79490a3a0939783a073874197ba90a48493918370838173a073403143a9708487a3a8938493) = box12134_12_gram163_run0 :=
  box12134_12_gram163_run0_eq

def box12134_12_gram163 : Tree 12 := .close 27 0x31988197917487a39741a89097ba90a4b79490a3a0939783a073874197ba90a48493918370838173a073403143a9708487a3a8938493
private theorem box12134_12_gram163_checked : box12134_12_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram162_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram163_run (by decide +kernel)

private def box12134_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram162_right.bind (run row12134Orientation.signs 21 0xa09490a3a07390314031431043bab3a7b7947084849397839143403143bab3a9b3a7b39487a3a8934310))).map Grid.toRows)
private def box12134_12_gram164_run0 : Option (Grid 12) := box12134_12_gram164_run0Rows.map Grid.ofRows
private theorem box12134_12_gram164_run0_eq : (box12134_12_gram162_right.bind (run row12134Orientation.signs 21 0xa09490a3a07390314031431043bab3a7b7947084849397839143403143bab3a9b3a7b39487a3a8934310)) = box12134_12_gram164_run0 := by decide +kernel

private theorem box12134_12_gram164_run : box12134_12_gram162_right.bind (run row12134Orientation.signs 21 0xa09490a3a07390314031431043bab3a7b7947084849397839143403143bab3a9b3a7b39487a3a8934310) = box12134_12_gram164_run0 :=
  box12134_12_gram164_run0_eq

def box12134_12_gram164 : Tree 12 := .close 21 0xa09490a3a07390314031431043bab3a7b7947084849397839143403143bab3a9b3a7b39487a3a8934310
private theorem box12134_12_gram164_checked : box12134_12_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram162_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram164_run (by decide +kernel)

def box12134_12_gram162 : Tree 12 := .split 3 0x403143a98193 3 10 (-94839057151027) box12134_12_gram163 box12134_12_gram164
private theorem box12134_12_gram162_checked : box12134_12_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram162_run box12134_12_gram162_left_eq box12134_12_gram162_right_eq box12134_12_gram163_checked box12134_12_gram164_checked

private def box12134_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram161_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_12_gram165_run0 : Option (Grid 12) := box12134_12_gram165_run0Rows.map Grid.ofRows
private theorem box12134_12_gram165_run0_eq : (box12134_12_gram161_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_12_gram165_run0 := by decide +kernel

private theorem box12134_12_gram165_run : box12134_12_gram161_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_12_gram165_run0 :=
  box12134_12_gram165_run0_eq

private def box12134_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram165_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram165_left : Option (Grid 12) := box12134_12_gram165_leftRows.map Grid.ofRows
private theorem box12134_12_gram165_left_eq : splitChild? row12134Orientation.signs box12134_12_gram165_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram165_left := by decide +kernel

private def box12134_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram165_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram165_right : Option (Grid 12) := box12134_12_gram165_rightRows.map Grid.ofRows
private theorem box12134_12_gram165_right_eq : splitChild? row12134Orientation.signs box12134_12_gram165_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram165_right := by decide +kernel

private def box12134_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram165_left.bind (run row12134Orientation.signs 23 0x817487a38493847181a0a890439890a4a194a09490a3a09391838173a073708184719031403143a987a391a3a893))).map Grid.toRows)
private def box12134_12_gram166_run0 : Option (Grid 12) := box12134_12_gram166_run0Rows.map Grid.ofRows
private theorem box12134_12_gram166_run0_eq : (box12134_12_gram165_left.bind (run row12134Orientation.signs 23 0x817487a38493847181a0a890439890a4a194a09490a3a09391838173a073708184719031403143a987a391a3a893)) = box12134_12_gram166_run0 := by decide +kernel

private theorem box12134_12_gram166_run : box12134_12_gram165_left.bind (run row12134Orientation.signs 23 0x817487a38493847181a0a890439890a4a194a09490a3a09391838173a073708184719031403143a987a391a3a893) = box12134_12_gram166_run0 :=
  box12134_12_gram166_run0_eq

def box12134_12_gram166 : Tree 12 := .close 23 0x817487a38493847181a0a890439890a4a194a09490a3a09391838173a073708184719031403143a987a391a3a893
private theorem box12134_12_gram166_checked : box12134_12_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram165_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram166_run (by decide +kernel)

private def box12134_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram165_right.bind (run row12134Orientation.signs 18 0xa09490a3a073403143bab3a990a4b39470848493a07343107081403143a9b3a787a3a893))).map Grid.toRows)
private def box12134_12_gram167_run0 : Option (Grid 12) := box12134_12_gram167_run0Rows.map Grid.ofRows
private theorem box12134_12_gram167_run0_eq : (box12134_12_gram165_right.bind (run row12134Orientation.signs 18 0xa09490a3a073403143bab3a990a4b39470848493a07343107081403143a9b3a787a3a893)) = box12134_12_gram167_run0 := by decide +kernel

private theorem box12134_12_gram167_run : box12134_12_gram165_right.bind (run row12134Orientation.signs 18 0xa09490a3a073403143bab3a990a4b39470848493a07343107081403143a9b3a787a3a893) = box12134_12_gram167_run0 :=
  box12134_12_gram167_run0_eq

def box12134_12_gram167 : Tree 12 := .close 18 0xa09490a3a073403143bab3a990a4b39470848493a07343107081403143a9b3a787a3a893
private theorem box12134_12_gram167_checked : box12134_12_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram165_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram167_run (by decide +kernel)

def box12134_12_gram165 : Tree 12 := .split 1 0x8193 3 10 (-94839057151027) box12134_12_gram166 box12134_12_gram167
private theorem box12134_12_gram165_checked : box12134_12_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram165_run box12134_12_gram165_left_eq box12134_12_gram165_right_eq box12134_12_gram166_checked box12134_12_gram167_checked

def box12134_12_gram161 : Tree 12 := .split 1 0xb4a9 3 9 (140339654262071) box12134_12_gram162 box12134_12_gram165
private theorem box12134_12_gram161_checked : box12134_12_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram153_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram161_run box12134_12_gram161_left_eq box12134_12_gram161_right_eq box12134_12_gram162_checked box12134_12_gram165_checked

def box12134_12_gram153 : Tree 12 := .split 0 0x0 9 10 (94839057151026) box12134_12_gram154 box12134_12_gram161
private theorem box12134_12_gram153_checked : box12134_12_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram151_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram153_run box12134_12_gram153_left_eq box12134_12_gram153_right_eq box12134_12_gram154_checked box12134_12_gram161_checked

def box12134_12_gram151 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram152 box12134_12_gram153
private theorem box12134_12_gram151_checked : box12134_12_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram150_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram151_run box12134_12_gram151_left_eq box12134_12_gram151_right_eq box12134_12_gram152_checked box12134_12_gram153_checked

private theorem box12134_12_gram168_run : box12134_12_gram150_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram150_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram150_right

private def box12134_12_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram150_right 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram168_left : Option (Grid 12) := box12134_12_gram168_leftRows.map Grid.ofRows
private theorem box12134_12_gram168_left_eq : splitChild? row12134Orientation.signs box12134_12_gram150_right 0 0 9 10 (72088758595503) false = box12134_12_gram168_left := by decide +kernel

private def box12134_12_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram150_right 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram168_right : Option (Grid 12) := box12134_12_gram168_rightRows.map Grid.ofRows
private theorem box12134_12_gram168_right_eq : splitChild? row12134Orientation.signs box12134_12_gram150_right 0 0 9 10 (72088758595503) true = box12134_12_gram168_right := by decide +kernel

private def box12134_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram168_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram169_run0 : Option (Grid 12) := box12134_12_gram169_run0Rows.map Grid.ofRows
private theorem box12134_12_gram169_run0_eq : (box12134_12_gram168_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram169_run0 := by decide +kernel

private theorem box12134_12_gram169_run : box12134_12_gram168_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram169_run0 :=
  box12134_12_gram169_run0_eq

def box12134_12_gram169 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram169_checked : box12134_12_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram168_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram169_run (by decide +kernel)

private theorem box12134_12_gram170_run : box12134_12_gram168_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram168_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram168_right

private def box12134_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram168_right 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram170_left : Option (Grid 12) := box12134_12_gram170_leftRows.map Grid.ofRows
private theorem box12134_12_gram170_left_eq : splitChild? row12134Orientation.signs box12134_12_gram168_right 0 0 3 10 (-49338460039981) false = box12134_12_gram170_left := by decide +kernel

private def box12134_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram168_right 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram170_right : Option (Grid 12) := box12134_12_gram170_rightRows.map Grid.ofRows
private theorem box12134_12_gram170_right_eq : splitChild? row12134Orientation.signs box12134_12_gram168_right 0 0 3 10 (-49338460039981) true = box12134_12_gram170_right := by decide +kernel

private def box12134_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram170_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_12_gram171_run0 : Option (Grid 12) := box12134_12_gram171_run0Rows.map Grid.ofRows
private theorem box12134_12_gram171_run0_eq : (box12134_12_gram170_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_12_gram171_run0 := by decide +kernel

private theorem box12134_12_gram171_run : box12134_12_gram170_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_12_gram171_run0 :=
  box12134_12_gram171_run0_eq

private def box12134_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram171_run0 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram171_left : Option (Grid 12) := box12134_12_gram171_leftRows.map Grid.ofRows
private theorem box12134_12_gram171_left_eq : splitChild? row12134Orientation.signs box12134_12_gram171_run0 0 0 9 10 (94839057151026) false = box12134_12_gram171_left := by decide +kernel

private def box12134_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram171_run0 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram171_right : Option (Grid 12) := box12134_12_gram171_rightRows.map Grid.ofRows
private theorem box12134_12_gram171_right_eq : splitChild? row12134Orientation.signs box12134_12_gram171_run0 0 0 9 10 (94839057151026) true = box12134_12_gram171_right := by decide +kernel

private def box12134_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram171_left.bind (run row12134Orientation.signs 32 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493914380434031431043bab3a7b76575a38493403153404310a04350434031431043bab3a7b76575a340315340431043bab3a9b394403143104031b4a943a997a4))).map Grid.toRows)
private def box12134_12_gram172_run0 : Option (Grid 12) := box12134_12_gram172_run0Rows.map Grid.ofRows
private theorem box12134_12_gram172_run0_eq : (box12134_12_gram171_left.bind (run row12134Orientation.signs 32 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493914380434031431043bab3a7b76575a38493403153404310a04350434031431043bab3a7b76575a340315340431043bab3a9b394403143104031b4a943a997a4)) = box12134_12_gram172_run0 := by decide +kernel

private def box12134_12_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram172_run0.bind (run row12134Orientation.signs 32 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493))).map Grid.toRows)
private def box12134_12_gram172_run32 : Option (Grid 12) := box12134_12_gram172_run32Rows.map Grid.ofRows
private theorem box12134_12_gram172_run32_eq : (box12134_12_gram172_run0.bind (run row12134Orientation.signs 32 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493)) = box12134_12_gram172_run32 := by decide +kernel

private def box12134_12_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram172_run32.bind (run row12134Orientation.signs 20 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043ba))).map Grid.toRows)
private def box12134_12_gram172_run64 : Option (Grid 12) := box12134_12_gram172_run64Rows.map Grid.ofRows
private theorem box12134_12_gram172_run64_eq : (box12134_12_gram172_run32.bind (run row12134Orientation.signs 20 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043ba)) = box12134_12_gram172_run64 := by decide +kernel

private theorem box12134_12_gram172_run : box12134_12_gram171_left.bind (run row12134Orientation.signs 84 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493914380434031431043bab3a7b76575a38493403153404310a04350434031431043bab3a7b76575a340315340431043bab3a9b394403143104031b4a943a997a4) = box12134_12_gram172_run64 :=
  run_from_eq row12134Orientation.signs 32 52 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493914380434031431043bab3a7b76575a38493403153404310a04350434031431043bab3a7b76575a340315340431043bab3a9b394403143104031b4a943a997a4 box12134_12_gram172_run0_eq (run_from_eq row12134Orientation.signs 32 20 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493 box12134_12_gram172_run32_eq (box12134_12_gram172_run64_eq))

private def box12134_12_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram172_run64 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram172_left : Option (Grid 12) := box12134_12_gram172_leftRows.map Grid.ofRows
private theorem box12134_12_gram172_left_eq : splitChild? row12134Orientation.signs box12134_12_gram172_run64 0 0 3 9 (140339654262071) false = box12134_12_gram172_left := by decide +kernel

private def box12134_12_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram172_run64 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram172_right : Option (Grid 12) := box12134_12_gram172_rightRows.map Grid.ofRows
private theorem box12134_12_gram172_right_eq : splitChild? row12134Orientation.signs box12134_12_gram172_run64 0 0 3 9 (140339654262071) true = box12134_12_gram172_right := by decide +kernel

private def box12134_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram172_left.bind (run row12134Orientation.signs 21 0x907497a390a39783a0737043903140318740431043bab3a7b3a4b794b394a39484939783403187404310))).map Grid.toRows)
private def box12134_12_gram173_run0 : Option (Grid 12) := box12134_12_gram173_run0Rows.map Grid.ofRows
private theorem box12134_12_gram173_run0_eq : (box12134_12_gram172_left.bind (run row12134Orientation.signs 21 0x907497a390a39783a0737043903140318740431043bab3a7b3a4b794b394a39484939783403187404310)) = box12134_12_gram173_run0 := by decide +kernel

private theorem box12134_12_gram173_run : box12134_12_gram172_left.bind (run row12134Orientation.signs 21 0x907497a390a39783a0737043903140318740431043bab3a7b3a4b794b394a39484939783403187404310) = box12134_12_gram173_run0 :=
  box12134_12_gram173_run0_eq

def box12134_12_gram173 : Tree 12 := .close 21 0x907497a390a39783a0737043903140318740431043bab3a7b3a4b794b394a39484939783403187404310
private theorem box12134_12_gram173_checked : box12134_12_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram172_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram173_run (by decide +kernel)

private def box12134_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram172_right.bind (run row12134Orientation.signs 8 0xa0737043403143a993a4a09490439031))).map Grid.toRows)
private def box12134_12_gram174_run0 : Option (Grid 12) := box12134_12_gram174_run0Rows.map Grid.ofRows
private theorem box12134_12_gram174_run0_eq : (box12134_12_gram172_right.bind (run row12134Orientation.signs 8 0xa0737043403143a993a4a09490439031)) = box12134_12_gram174_run0 := by decide +kernel

private theorem box12134_12_gram174_run : box12134_12_gram172_right.bind (run row12134Orientation.signs 8 0xa0737043403143a993a4a09490439031) = box12134_12_gram174_run0 :=
  box12134_12_gram174_run0_eq

def box12134_12_gram174 : Tree 12 := .close 8 0xa0737043403143a993a4a09490439031
private theorem box12134_12_gram174_checked : box12134_12_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram172_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram174_run (by decide +kernel)

def box12134_12_gram172 : Tree 12 := .split 84 0x43bab3a7b794b3949783804340318740431043bab3a7b794849397838043708140318740431043bab3a7b7948493819397838043708140318740431043bab3a7b7949174849381939783804340318740431043bab3a7b79491748493978380434031874043108493914380434031431043bab3a7b76575a38493403153404310a04350434031431043bab3a7b76575a340315340431043bab3a9b394403143104031b4a943a997a4 3 9 (140339654262071) box12134_12_gram173 box12134_12_gram174
private theorem box12134_12_gram172_checked : box12134_12_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram171_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram172_run box12134_12_gram172_left_eq box12134_12_gram172_right_eq box12134_12_gram173_checked box12134_12_gram174_checked

private def box12134_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram171_right.bind (run row12134Orientation.signs 18 0xa073704340314310a094a04390434031431043bab3a9b3944031431090414031b4a943a9))).map Grid.toRows)
private def box12134_12_gram175_run0 : Option (Grid 12) := box12134_12_gram175_run0Rows.map Grid.ofRows
private theorem box12134_12_gram175_run0_eq : (box12134_12_gram171_right.bind (run row12134Orientation.signs 18 0xa073704340314310a094a04390434031431043bab3a9b3944031431090414031b4a943a9)) = box12134_12_gram175_run0 := by decide +kernel

private theorem box12134_12_gram175_run : box12134_12_gram171_right.bind (run row12134Orientation.signs 18 0xa073704340314310a094a04390434031431043bab3a9b3944031431090414031b4a943a9) = box12134_12_gram175_run0 :=
  box12134_12_gram175_run0_eq

def box12134_12_gram175 : Tree 12 := .close 18 0xa073704340314310a094a04390434031431043bab3a9b3944031431090414031b4a943a9
private theorem box12134_12_gram175_checked : box12134_12_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram171_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram175_run (by decide +kernel)

def box12134_12_gram171 : Tree 12 := .split 1 0xb3a7 9 10 (94839057151026) box12134_12_gram172 box12134_12_gram175
private theorem box12134_12_gram171_checked : box12134_12_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram171_run box12134_12_gram171_left_eq box12134_12_gram171_right_eq box12134_12_gram172_checked box12134_12_gram175_checked

private theorem box12134_12_gram176_run : box12134_12_gram170_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram170_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram170_right

private def box12134_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram170_right 0 0 9 10 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram176_left : Option (Grid 12) := box12134_12_gram176_leftRows.map Grid.ofRows
private theorem box12134_12_gram176_left_eq : splitChild? row12134Orientation.signs box12134_12_gram170_right 0 0 9 10 (94839057151026) false = box12134_12_gram176_left := by decide +kernel

private def box12134_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram170_right 0 0 9 10 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram176_right : Option (Grid 12) := box12134_12_gram176_rightRows.map Grid.ofRows
private theorem box12134_12_gram176_right_eq : splitChild? row12134Orientation.signs box12134_12_gram170_right 0 0 9 10 (94839057151026) true = box12134_12_gram176_right := by decide +kernel

private theorem box12134_12_gram177_run : box12134_12_gram176_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram176_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram176_left

private def box12134_12_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram176_left 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram177_left : Option (Grid 12) := box12134_12_gram177_leftRows.map Grid.ofRows
private theorem box12134_12_gram177_left_eq : splitChild? row12134Orientation.signs box12134_12_gram176_left 0 0 3 9 (140339654262071) false = box12134_12_gram177_left := by decide +kernel

private def box12134_12_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram176_left 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram177_right : Option (Grid 12) := box12134_12_gram177_rightRows.map Grid.ofRows
private theorem box12134_12_gram177_right_eq : splitChild? row12134Orientation.signs box12134_12_gram176_left 0 0 3 9 (140339654262071) true = box12134_12_gram177_right := by decide +kernel

private def box12134_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram177_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9))).map Grid.toRows)
private def box12134_12_gram178_run0 : Option (Grid 12) := box12134_12_gram178_run0Rows.map Grid.ofRows
private theorem box12134_12_gram178_run0_eq : (box12134_12_gram177_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9)) = box12134_12_gram178_run0 := by decide +kernel

private theorem box12134_12_gram178_run : box12134_12_gram177_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9) = box12134_12_gram178_run0 :=
  box12134_12_gram178_run0_eq

def box12134_12_gram178 : Tree 12 := .close 6 0x304143a993a44310403143a9
private theorem box12134_12_gram178_checked : box12134_12_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram177_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram178_run (by decide +kernel)

private def box12134_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram177_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_12_gram179_run0 : Option (Grid 12) := box12134_12_gram179_run0Rows.map Grid.ofRows
private theorem box12134_12_gram179_run0_eq : (box12134_12_gram177_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_12_gram179_run0 := by decide +kernel

private theorem box12134_12_gram179_run : box12134_12_gram177_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_12_gram179_run0 :=
  box12134_12_gram179_run0_eq

def box12134_12_gram179 : Tree 12 := .close 2 0x304143a9
private theorem box12134_12_gram179_checked : box12134_12_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram177_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram179_run (by decide +kernel)

def box12134_12_gram177 : Tree 12 := .split 0 0x0 3 9 (140339654262071) box12134_12_gram178 box12134_12_gram179
private theorem box12134_12_gram177_checked : box12134_12_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram176_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram177_run box12134_12_gram177_left_eq box12134_12_gram177_right_eq box12134_12_gram178_checked box12134_12_gram179_checked

private def box12134_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram176_right.bind (run row12134Orientation.signs 8 0x431043a993a4a39440314310403143a9))).map Grid.toRows)
private def box12134_12_gram180_run0 : Option (Grid 12) := box12134_12_gram180_run0Rows.map Grid.ofRows
private theorem box12134_12_gram180_run0_eq : (box12134_12_gram176_right.bind (run row12134Orientation.signs 8 0x431043a993a4a39440314310403143a9)) = box12134_12_gram180_run0 := by decide +kernel

private theorem box12134_12_gram180_run : box12134_12_gram176_right.bind (run row12134Orientation.signs 8 0x431043a993a4a39440314310403143a9) = box12134_12_gram180_run0 :=
  box12134_12_gram180_run0_eq

def box12134_12_gram180 : Tree 12 := .close 8 0x431043a993a4a39440314310403143a9
private theorem box12134_12_gram180_checked : box12134_12_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram176_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram180_run (by decide +kernel)

def box12134_12_gram176 : Tree 12 := .split 0 0x0 9 10 (94839057151026) box12134_12_gram177 box12134_12_gram180
private theorem box12134_12_gram176_checked : box12134_12_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram170_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram176_run box12134_12_gram176_left_eq box12134_12_gram176_right_eq box12134_12_gram177_checked box12134_12_gram180_checked

def box12134_12_gram170 : Tree 12 := .split 0 0x0 3 10 (-49338460039981) box12134_12_gram171 box12134_12_gram176
private theorem box12134_12_gram170_checked : box12134_12_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram168_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram170_run box12134_12_gram170_left_eq box12134_12_gram170_right_eq box12134_12_gram171_checked box12134_12_gram176_checked

def box12134_12_gram168 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram169 box12134_12_gram170
private theorem box12134_12_gram168_checked : box12134_12_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram150_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram168_run box12134_12_gram168_left_eq box12134_12_gram168_right_eq box12134_12_gram169_checked box12134_12_gram170_checked

def box12134_12_gram150 : Tree 12 := .split 0 0x0 3 10 (-72088758595504) box12134_12_gram151 box12134_12_gram168
theorem box12134_12_gram150_checked : box12134_12_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram149_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram150_run box12134_12_gram150_left_eq box12134_12_gram150_right_eq box12134_12_gram151_checked box12134_12_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
