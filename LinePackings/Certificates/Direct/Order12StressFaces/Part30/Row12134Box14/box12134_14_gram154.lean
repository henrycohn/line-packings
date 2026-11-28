module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_14_gram154_run : box12134_14_gram153_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram153_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram153_left

private def box12134_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram153_left 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram154_left : Option (Grid 12) := box12134_14_gram154_leftRows.map Grid.ofRows
private theorem box12134_14_gram154_left_eq : splitChild? row12134Orientation.signs box12134_14_gram153_left 0 0 3 10 (-73916127129659) false = box12134_14_gram154_left := by decide +kernel

private def box12134_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram153_left 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram154_right : Option (Grid 12) := box12134_14_gram154_rightRows.map Grid.ofRows
private theorem box12134_14_gram154_right_eq : splitChild? row12134Orientation.signs box12134_14_gram153_left 0 0 3 10 (-73916127129659) true = box12134_14_gram154_right := by decide +kernel

private theorem box12134_14_gram155_run : box12134_14_gram154_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram154_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram154_left

private def box12134_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram154_left 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram155_left : Option (Grid 12) := box12134_14_gram155_leftRows.map Grid.ofRows
private theorem box12134_14_gram155_left_eq : splitChild? row12134Orientation.signs box12134_14_gram154_left 0 0 9 10 (73916127129659) false = box12134_14_gram155_left := by decide +kernel

private def box12134_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram154_left 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram155_right : Option (Grid 12) := box12134_14_gram155_rightRows.map Grid.ofRows
private theorem box12134_14_gram155_right_eq : splitChild? row12134Orientation.signs box12134_14_gram154_left 0 0 9 10 (73916127129659) true = box12134_14_gram155_right := by decide +kernel

private def box12134_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram155_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram156_run0 : Option (Grid 12) := box12134_14_gram156_run0Rows.map Grid.ofRows
private theorem box12134_14_gram156_run0_eq : (box12134_14_gram155_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram156_run0 := by decide +kernel

private theorem box12134_14_gram156_run : box12134_14_gram155_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram156_run0 :=
  box12134_14_gram156_run0_eq

def box12134_14_gram156 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram156_checked : box12134_14_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram156_run (by decide +kernel)

private theorem box12134_14_gram157_run : box12134_14_gram155_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram155_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram155_right

private def box12134_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram155_right 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram157_left : Option (Grid 12) := box12134_14_gram157_leftRows.map Grid.ofRows
private theorem box12134_14_gram157_left_eq : splitChild? row12134Orientation.signs box12134_14_gram155_right 0 0 3 9 (141622774436082) false = box12134_14_gram157_left := by decide +kernel

private def box12134_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram155_right 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram157_right : Option (Grid 12) := box12134_14_gram157_rightRows.map Grid.ofRows
private theorem box12134_14_gram157_right_eq : splitChild? row12134Orientation.signs box12134_14_gram155_right 0 0 3 9 (141622774436082) true = box12134_14_gram157_right := by decide +kernel

private theorem box12134_14_gram158_run : box12134_14_gram157_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram157_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram157_left

private def box12134_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram157_left 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram158_left : Option (Grid 12) := box12134_14_gram158_leftRows.map Grid.ofRows
private theorem box12134_14_gram158_left_eq : splitChild? row12134Orientation.signs box12134_14_gram157_left 0 0 3 10 (-96485009565134) false = box12134_14_gram158_left := by decide +kernel

private def box12134_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram157_left 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram158_right : Option (Grid 12) := box12134_14_gram158_rightRows.map Grid.ofRows
private theorem box12134_14_gram158_right_eq : splitChild? row12134Orientation.signs box12134_14_gram157_left 0 0 3 10 (-96485009565134) true = box12134_14_gram158_right := by decide +kernel

private def box12134_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram158_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_14_gram159_run0 : Option (Grid 12) := box12134_14_gram159_run0Rows.map Grid.ofRows
private theorem box12134_14_gram159_run0_eq : (box12134_14_gram158_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_14_gram159_run0 := by decide +kernel

private theorem box12134_14_gram159_run : box12134_14_gram158_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_14_gram159_run0 :=
  box12134_14_gram159_run0_eq

private def box12134_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram159_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram159_left : Option (Grid 12) := box12134_14_gram159_leftRows.map Grid.ofRows
private theorem box12134_14_gram159_left_eq : splitChild? row12134Orientation.signs box12134_14_gram159_run0 0 0 9 10 (96485009565133) false = box12134_14_gram159_left := by decide +kernel

private def box12134_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram159_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram159_right : Option (Grid 12) := box12134_14_gram159_rightRows.map Grid.ofRows
private theorem box12134_14_gram159_right_eq : splitChild? row12134Orientation.signs box12134_14_gram159_run0 0 0 9 10 (96485009565133) true = box12134_14_gram159_right := by decide +kernel

private def box12134_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram159_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9a397b39497ba43b9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_14_gram160_run0 : Option (Grid 12) := box12134_14_gram160_run0Rows.map Grid.ofRows
private theorem box12134_14_gram160_run0_eq : (box12134_14_gram159_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9a397b39497ba43b9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_14_gram160_run0 := by decide +kernel

private theorem box12134_14_gram160_run : box12134_14_gram159_left.bind (run row12134Orientation.signs 15 0xa3b9b3a9a397b39497ba43b9b3a7b794b39497a39783b4a943a987a3a893) = box12134_14_gram160_run0 :=
  box12134_14_gram160_run0_eq

def box12134_14_gram160 : Tree 12 := .close 15 0xa3b9b3a9a397b39497ba43b9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_14_gram160_checked : box12134_14_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram160_run (by decide +kernel)

private def box12134_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram159_right.bind (run row12134Orientation.signs 14 0x90a3a0739031b394a19470848493918381734031b4a943a987a3a893))).map Grid.toRows)
private def box12134_14_gram161_run0 : Option (Grid 12) := box12134_14_gram161_run0Rows.map Grid.ofRows
private theorem box12134_14_gram161_run0_eq : (box12134_14_gram159_right.bind (run row12134Orientation.signs 14 0x90a3a0739031b394a19470848493918381734031b4a943a987a3a893)) = box12134_14_gram161_run0 := by decide +kernel

private theorem box12134_14_gram161_run : box12134_14_gram159_right.bind (run row12134Orientation.signs 14 0x90a3a0739031b394a19470848493918381734031b4a943a987a3a893) = box12134_14_gram161_run0 :=
  box12134_14_gram161_run0_eq

private def box12134_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram161_run0 0 0 9 10 (107769450782870) false).map Grid.toRows)
private def box12134_14_gram161_left : Option (Grid 12) := box12134_14_gram161_leftRows.map Grid.ofRows
private theorem box12134_14_gram161_left_eq : splitChild? row12134Orientation.signs box12134_14_gram161_run0 0 0 9 10 (107769450782870) false = box12134_14_gram161_left := by decide +kernel

private def box12134_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram161_run0 0 0 9 10 (107769450782870) true).map Grid.toRows)
private def box12134_14_gram161_right : Option (Grid 12) := box12134_14_gram161_rightRows.map Grid.ofRows
private theorem box12134_14_gram161_right_eq : splitChild? row12134Orientation.signs box12134_14_gram161_run0 0 0 9 10 (107769450782870) true = box12134_14_gram161_right := by decide +kernel

private def box12134_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram161_left.bind (run row12134Orientation.signs 15 0x978397a197418740a130913097ba90a4a09484939043403143bab4a9b3a9))).map Grid.toRows)
private def box12134_14_gram162_run0 : Option (Grid 12) := box12134_14_gram162_run0Rows.map Grid.ofRows
private theorem box12134_14_gram162_run0_eq : (box12134_14_gram161_left.bind (run row12134Orientation.signs 15 0x978397a197418740a130913097ba90a4a09484939043403143bab4a9b3a9)) = box12134_14_gram162_run0 := by decide +kernel

private theorem box12134_14_gram162_run : box12134_14_gram161_left.bind (run row12134Orientation.signs 15 0x978397a197418740a130913097ba90a4a09484939043403143bab4a9b3a9) = box12134_14_gram162_run0 :=
  box12134_14_gram162_run0_eq

def box12134_14_gram162 : Tree 12 := .close 15 0x978397a197418740a130913097ba90a4a09484939043403143bab4a9b3a9
private theorem box12134_14_gram162_checked : box12134_14_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram161_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram162_run (by decide +kernel)

private def box12134_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram161_right.bind (run row12134Orientation.signs 17 0x4031431043bab3a940a990a4b394a09490a3a0734031b4a943a990a4708487a3a893))).map Grid.toRows)
private def box12134_14_gram163_run0 : Option (Grid 12) := box12134_14_gram163_run0Rows.map Grid.ofRows
private theorem box12134_14_gram163_run0_eq : (box12134_14_gram161_right.bind (run row12134Orientation.signs 17 0x4031431043bab3a940a990a4b394a09490a3a0734031b4a943a990a4708487a3a893)) = box12134_14_gram163_run0 := by decide +kernel

private theorem box12134_14_gram163_run : box12134_14_gram161_right.bind (run row12134Orientation.signs 17 0x4031431043bab3a940a990a4b394a09490a3a0734031b4a943a990a4708487a3a893) = box12134_14_gram163_run0 :=
  box12134_14_gram163_run0_eq

def box12134_14_gram163 : Tree 12 := .close 17 0x4031431043bab3a940a990a4b394a09490a3a0734031b4a943a990a4708487a3a893
private theorem box12134_14_gram163_checked : box12134_14_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram161_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram163_run (by decide +kernel)

def box12134_14_gram161 : Tree 12 := .split 14 0x90a3a0739031b394a19470848493918381734031b4a943a987a3a893 9 10 (107769450782870) box12134_14_gram162 box12134_14_gram163
private theorem box12134_14_gram161_checked : box12134_14_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram159_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram161_run box12134_14_gram161_left_eq box12134_14_gram161_right_eq box12134_14_gram162_checked box12134_14_gram163_checked

def box12134_14_gram159 : Tree 12 := .split 1 0xb3a7 9 10 (96485009565133) box12134_14_gram160 box12134_14_gram161
private theorem box12134_14_gram159_checked : box12134_14_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram159_run box12134_14_gram159_left_eq box12134_14_gram159_right_eq box12134_14_gram160_checked box12134_14_gram161_checked

private def box12134_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram158_right.bind (run row12134Orientation.signs 4 0xa073708387a3a893))).map Grid.toRows)
private def box12134_14_gram164_run0 : Option (Grid 12) := box12134_14_gram164_run0Rows.map Grid.ofRows
private theorem box12134_14_gram164_run0_eq : (box12134_14_gram158_right.bind (run row12134Orientation.signs 4 0xa073708387a3a893)) = box12134_14_gram164_run0 := by decide +kernel

private theorem box12134_14_gram164_run : box12134_14_gram158_right.bind (run row12134Orientation.signs 4 0xa073708387a3a893) = box12134_14_gram164_run0 :=
  box12134_14_gram164_run0_eq

private def box12134_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram164_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram164_left : Option (Grid 12) := box12134_14_gram164_leftRows.map Grid.ofRows
private theorem box12134_14_gram164_left_eq : splitChild? row12134Orientation.signs box12134_14_gram164_run0 0 0 9 10 (96485009565133) false = box12134_14_gram164_left := by decide +kernel

private def box12134_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram164_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram164_right : Option (Grid 12) := box12134_14_gram164_rightRows.map Grid.ofRows
private theorem box12134_14_gram164_right_eq : splitChild? row12134Orientation.signs box12134_14_gram164_run0 0 0 9 10 (96485009565133) true = box12134_14_gram164_right := by decide +kernel

private def box12134_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram164_left.bind (run row12134Orientation.signs 32 0xb062b2312130321060a9b1a4b09421b3b1a390a3a193a093a07390414031324043104210a6b7b276b194a194b08470849174b8a3b7a342a391739143403143b9b3a9b3a772b6b276b0a4b794b39497a384939783a0434031b4a943a997a487a3a893))).map Grid.toRows)
private def box12134_14_gram165_run0 : Option (Grid 12) := box12134_14_gram165_run0Rows.map Grid.ofRows
private theorem box12134_14_gram165_run0_eq : (box12134_14_gram164_left.bind (run row12134Orientation.signs 32 0xb062b2312130321060a9b1a4b09421b3b1a390a3a193a093a07390414031324043104210a6b7b276b194a194b08470849174b8a3b7a342a391739143403143b9b3a9b3a772b6b276b0a4b794b39497a384939783a0434031b4a943a997a487a3a893)) = box12134_14_gram165_run0 := by decide +kernel

private def box12134_14_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram165_run0.bind (run row12134Orientation.signs 17 0xb062b2312130321060a9b1a4b09421b3b1a390a3a193a093a0739041403132404310))).map Grid.toRows)
private def box12134_14_gram165_run32 : Option (Grid 12) := box12134_14_gram165_run32Rows.map Grid.ofRows
private theorem box12134_14_gram165_run32_eq : (box12134_14_gram165_run0.bind (run row12134Orientation.signs 17 0xb062b2312130321060a9b1a4b09421b3b1a390a3a193a093a0739041403132404310)) = box12134_14_gram165_run32 := by decide +kernel

private theorem box12134_14_gram165_run : box12134_14_gram164_left.bind (run row12134Orientation.signs 49 0xb062b2312130321060a9b1a4b09421b3b1a390a3a193a093a07390414031324043104210a6b7b276b194a194b08470849174b8a3b7a342a391739143403143b9b3a9b3a772b6b276b0a4b794b39497a384939783a0434031b4a943a997a487a3a893) = box12134_14_gram165_run32 :=
  run_from_eq row12134Orientation.signs 32 17 0xb062b2312130321060a9b1a4b09421b3b1a390a3a193a093a07390414031324043104210a6b7b276b194a194b08470849174b8a3b7a342a391739143403143b9b3a9b3a772b6b276b0a4b794b39497a384939783a0434031b4a943a997a487a3a893 box12134_14_gram165_run0_eq (box12134_14_gram165_run32_eq)

def box12134_14_gram165 : Tree 12 := .close 49 0xb062b2312130321060a9b1a4b09421b3b1a390a3a193a093a07390414031324043104210a6b7b276b194a194b08470849174b8a3b7a342a391739143403143b9b3a9b3a772b6b276b0a4b794b39497a384939783a0434031b4a943a997a487a3a893
private theorem box12134_14_gram165_checked : box12134_14_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram164_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram165_run (by decide +kernel)

private def box12134_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram164_right.bind (run row12134Orientation.signs 27 0x30a7a09490a370a3a07340314310a094708490a38493a073a043403143bab3a9b3a790a4b794b394978370834031b4a943a987a3a893))).map Grid.toRows)
private def box12134_14_gram166_run0 : Option (Grid 12) := box12134_14_gram166_run0Rows.map Grid.ofRows
private theorem box12134_14_gram166_run0_eq : (box12134_14_gram164_right.bind (run row12134Orientation.signs 27 0x30a7a09490a370a3a07340314310a094708490a38493a073a043403143bab3a9b3a790a4b794b394978370834031b4a943a987a3a893)) = box12134_14_gram166_run0 := by decide +kernel

private theorem box12134_14_gram166_run : box12134_14_gram164_right.bind (run row12134Orientation.signs 27 0x30a7a09490a370a3a07340314310a094708490a38493a073a043403143bab3a9b3a790a4b794b394978370834031b4a943a987a3a893) = box12134_14_gram166_run0 :=
  box12134_14_gram166_run0_eq

def box12134_14_gram166 : Tree 12 := .close 27 0x30a7a09490a370a3a07340314310a094708490a38493a073a043403143bab3a9b3a790a4b794b394978370834031b4a943a987a3a893
private theorem box12134_14_gram166_checked : box12134_14_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram164_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram166_run (by decide +kernel)

def box12134_14_gram164 : Tree 12 := .split 4 0xa073708387a3a893 9 10 (96485009565133) box12134_14_gram165 box12134_14_gram166
private theorem box12134_14_gram164_checked : box12134_14_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram158_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram164_run box12134_14_gram164_left_eq box12134_14_gram164_right_eq box12134_14_gram165_checked box12134_14_gram166_checked

def box12134_14_gram158 : Tree 12 := .split 0 0x0 3 10 (-96485009565134) box12134_14_gram159 box12134_14_gram164
private theorem box12134_14_gram158_checked : box12134_14_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram157_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram158_run box12134_14_gram158_left_eq box12134_14_gram158_right_eq box12134_14_gram159_checked box12134_14_gram164_checked

private def box12134_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram157_right.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_14_gram167_run0 : Option (Grid 12) := box12134_14_gram167_run0Rows.map Grid.ofRows
private theorem box12134_14_gram167_run0_eq : (box12134_14_gram157_right.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_14_gram167_run0 := by decide +kernel

private theorem box12134_14_gram167_run : box12134_14_gram157_right.bind (run row12134Orientation.signs 2 0x81939031) = box12134_14_gram167_run0 :=
  box12134_14_gram167_run0_eq

private def box12134_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram167_run0 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram167_left : Option (Grid 12) := box12134_14_gram167_leftRows.map Grid.ofRows
private theorem box12134_14_gram167_left_eq : splitChild? row12134Orientation.signs box12134_14_gram167_run0 0 0 3 10 (-96485009565134) false = box12134_14_gram167_left := by decide +kernel

private def box12134_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram167_run0 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram167_right : Option (Grid 12) := box12134_14_gram167_rightRows.map Grid.ofRows
private theorem box12134_14_gram167_right_eq : splitChild? row12134Orientation.signs box12134_14_gram167_run0 0 0 3 10 (-96485009565134) true = box12134_14_gram167_right := by decide +kernel

private def box12134_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram167_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893))).map Grid.toRows)
private def box12134_14_gram168_run0 : Option (Grid 12) := box12134_14_gram168_run0Rows.map Grid.ofRows
private theorem box12134_14_gram168_run0_eq : (box12134_14_gram167_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893)) = box12134_14_gram168_run0 := by decide +kernel

private theorem box12134_14_gram168_run : box12134_14_gram167_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893) = box12134_14_gram168_run0 :=
  box12134_14_gram168_run0_eq

private def box12134_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram168_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram168_left : Option (Grid 12) := box12134_14_gram168_leftRows.map Grid.ofRows
private theorem box12134_14_gram168_left_eq : splitChild? row12134Orientation.signs box12134_14_gram168_run0 0 0 9 10 (96485009565133) false = box12134_14_gram168_left := by decide +kernel

private def box12134_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram168_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram168_right : Option (Grid 12) := box12134_14_gram168_rightRows.map Grid.ofRows
private theorem box12134_14_gram168_right_eq : splitChild? row12134Orientation.signs box12134_14_gram168_run0 0 0 9 10 (96485009565133) true = box12134_14_gram168_right := by decide +kernel

private def box12134_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram168_left.bind (run row12134Orientation.signs 2 0x974197a4))).map Grid.toRows)
private def box12134_14_gram169_run0 : Option (Grid 12) := box12134_14_gram169_run0Rows.map Grid.ofRows
private theorem box12134_14_gram169_run0_eq : (box12134_14_gram168_left.bind (run row12134Orientation.signs 2 0x974197a4)) = box12134_14_gram169_run0 := by decide +kernel

private theorem box12134_14_gram169_run : box12134_14_gram168_left.bind (run row12134Orientation.signs 2 0x974197a4) = box12134_14_gram169_run0 :=
  box12134_14_gram169_run0_eq

private def box12134_14_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram169_run0 0 0 3 9 (152907215653819) false).map Grid.toRows)
private def box12134_14_gram169_left : Option (Grid 12) := box12134_14_gram169_leftRows.map Grid.ofRows
private theorem box12134_14_gram169_left_eq : splitChild? row12134Orientation.signs box12134_14_gram169_run0 0 0 3 9 (152907215653819) false = box12134_14_gram169_left := by decide +kernel

private def box12134_14_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram169_run0 0 0 3 9 (152907215653819) true).map Grid.toRows)
private def box12134_14_gram169_right : Option (Grid 12) := box12134_14_gram169_rightRows.map Grid.ofRows
private theorem box12134_14_gram169_right_eq : splitChild? row12134Orientation.signs box12134_14_gram169_run0 0 0 3 9 (152907215653819) true = box12134_14_gram169_right := by decide +kernel

private def box12134_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram169_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_14_gram170_run0 : Option (Grid 12) := box12134_14_gram170_run0Rows.map Grid.ofRows
private theorem box12134_14_gram170_run0_eq : (box12134_14_gram169_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893)) = box12134_14_gram170_run0 := by decide +kernel

private theorem box12134_14_gram170_run : box12134_14_gram169_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893) = box12134_14_gram170_run0 :=
  box12134_14_gram170_run0_eq

def box12134_14_gram170 : Tree 12 := .close 7 0x917497a397839183817387a3a893
private theorem box12134_14_gram170_checked : box12134_14_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram169_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram170_run (by decide +kernel)

private def box12134_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram169_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_14_gram171_run0 : Option (Grid 12) := box12134_14_gram171_run0Rows.map Grid.ofRows
private theorem box12134_14_gram171_run0_eq : (box12134_14_gram169_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893)) = box12134_14_gram171_run0 := by decide +kernel

private theorem box12134_14_gram171_run : box12134_14_gram169_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893) = box12134_14_gram171_run0 :=
  box12134_14_gram171_run0_eq

def box12134_14_gram171 : Tree 12 := .close 7 0x917497a397839183817387a3a893
private theorem box12134_14_gram171_checked : box12134_14_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram169_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram171_run (by decide +kernel)

def box12134_14_gram169 : Tree 12 := .split 2 0x974197a4 3 9 (152907215653819) box12134_14_gram170 box12134_14_gram171
private theorem box12134_14_gram169_checked : box12134_14_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram168_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram169_run box12134_14_gram169_left_eq box12134_14_gram169_right_eq box12134_14_gram170_checked box12134_14_gram171_checked

private def box12134_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram168_right.bind (run row12134Orientation.signs 16 0x431040a9439890a440818471874190a384938173a073708143a987a3a893a093))).map Grid.toRows)
private def box12134_14_gram172_run0 : Option (Grid 12) := box12134_14_gram172_run0Rows.map Grid.ofRows
private theorem box12134_14_gram172_run0_eq : (box12134_14_gram168_right.bind (run row12134Orientation.signs 16 0x431040a9439890a440818471874190a384938173a073708143a987a3a893a093)) = box12134_14_gram172_run0 := by decide +kernel

private theorem box12134_14_gram172_run : box12134_14_gram168_right.bind (run row12134Orientation.signs 16 0x431040a9439890a440818471874190a384938173a073708143a987a3a893a093) = box12134_14_gram172_run0 :=
  box12134_14_gram172_run0_eq

def box12134_14_gram172 : Tree 12 := .close 16 0x431040a9439890a440818471874190a384938173a073708143a987a3a893a093
private theorem box12134_14_gram172_checked : box12134_14_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram168_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram172_run (by decide +kernel)

def box12134_14_gram168 : Tree 12 := .split 4 0x9183817387a3a893 9 10 (96485009565133) box12134_14_gram169 box12134_14_gram172
private theorem box12134_14_gram168_checked : box12134_14_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram167_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram168_run box12134_14_gram168_left_eq box12134_14_gram168_right_eq box12134_14_gram169_checked box12134_14_gram172_checked

private theorem box12134_14_gram173_run : box12134_14_gram167_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram167_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram167_right

private def box12134_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram167_right 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram173_left : Option (Grid 12) := box12134_14_gram173_leftRows.map Grid.ofRows
private theorem box12134_14_gram173_left_eq : splitChild? row12134Orientation.signs box12134_14_gram167_right 0 0 9 10 (96485009565133) false = box12134_14_gram173_left := by decide +kernel

private def box12134_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram167_right 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram173_right : Option (Grid 12) := box12134_14_gram173_rightRows.map Grid.ofRows
private theorem box12134_14_gram173_right_eq : splitChild? row12134Orientation.signs box12134_14_gram167_right 0 0 9 10 (96485009565133) true = box12134_14_gram173_right := by decide +kernel

private def box12134_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram173_left.bind (run row12134Orientation.signs 32 0xb062603232b1b23121303210b276b194b094b1a39183817321a07230a130a0949174b7a387a390a370a3a0734031a89097ba43ba70a9b3a772b6b0a490a4b794a09497a390a39783a0734031874043107084849340314310b3a990a4b394a04340314310a07370814031b4a943a987a3a893))).map Grid.toRows)
private def box12134_14_gram174_run0 : Option (Grid 12) := box12134_14_gram174_run0Rows.map Grid.ofRows
private theorem box12134_14_gram174_run0_eq : (box12134_14_gram173_left.bind (run row12134Orientation.signs 32 0xb062603232b1b23121303210b276b194b094b1a39183817321a07230a130a0949174b7a387a390a370a3a0734031a89097ba43ba70a9b3a772b6b0a490a4b794a09497a390a39783a0734031874043107084849340314310b3a990a4b394a04340314310a07370814031b4a943a987a3a893)) = box12134_14_gram174_run0 := by decide +kernel

private def box12134_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram174_run0.bind (run row12134Orientation.signs 25 0xb062603232b1b23121303210b276b194b094b1a39183817321a07230a130a0949174b7a387a390a370a3a0734031a89097ba))).map Grid.toRows)
private def box12134_14_gram174_run32 : Option (Grid 12) := box12134_14_gram174_run32Rows.map Grid.ofRows
private theorem box12134_14_gram174_run32_eq : (box12134_14_gram174_run0.bind (run row12134Orientation.signs 25 0xb062603232b1b23121303210b276b194b094b1a39183817321a07230a130a0949174b7a387a390a370a3a0734031a89097ba)) = box12134_14_gram174_run32 := by decide +kernel

private theorem box12134_14_gram174_run : box12134_14_gram173_left.bind (run row12134Orientation.signs 57 0xb062603232b1b23121303210b276b194b094b1a39183817321a07230a130a0949174b7a387a390a370a3a0734031a89097ba43ba70a9b3a772b6b0a490a4b794a09497a390a39783a0734031874043107084849340314310b3a990a4b394a04340314310a07370814031b4a943a987a3a893) = box12134_14_gram174_run32 :=
  run_from_eq row12134Orientation.signs 32 25 0xb062603232b1b23121303210b276b194b094b1a39183817321a07230a130a0949174b7a387a390a370a3a0734031a89097ba43ba70a9b3a772b6b0a490a4b794a09497a390a39783a0734031874043107084849340314310b3a990a4b394a04340314310a07370814031b4a943a987a3a893 box12134_14_gram174_run0_eq (box12134_14_gram174_run32_eq)

def box12134_14_gram174 : Tree 12 := .close 57 0xb062603232b1b23121303210b276b194b094b1a39183817321a07230a130a0949174b7a387a390a370a3a0734031a89097ba43ba70a9b3a772b6b0a490a4b794a09497a390a39783a0734031874043107084849340314310b3a990a4b394a04340314310a07370814031b4a943a987a3a893
private theorem box12134_14_gram174_checked : box12134_14_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram173_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram174_run (by decide +kernel)

private def box12134_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram173_right.bind (run row12134Orientation.signs 32 0x431043bab3a940a9b3a790a4b794a09490a39783a0734031b3a087404310b0a4a094708487a384934031a890431090a490a3a07370814031b4a943a987a3a893a093))).map Grid.toRows)
private def box12134_14_gram175_run0 : Option (Grid 12) := box12134_14_gram175_run0Rows.map Grid.ofRows
private theorem box12134_14_gram175_run0_eq : (box12134_14_gram173_right.bind (run row12134Orientation.signs 32 0x431043bab3a940a9b3a790a4b794a09490a39783a0734031b3a087404310b0a4a094708487a384934031a890431090a490a3a07370814031b4a943a987a3a893a093)) = box12134_14_gram175_run0 := by decide +kernel

private def box12134_14_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram175_run0.bind (run row12134Orientation.signs 1 0x4310))).map Grid.toRows)
private def box12134_14_gram175_run32 : Option (Grid 12) := box12134_14_gram175_run32Rows.map Grid.ofRows
private theorem box12134_14_gram175_run32_eq : (box12134_14_gram175_run0.bind (run row12134Orientation.signs 1 0x4310)) = box12134_14_gram175_run32 := by decide +kernel

private theorem box12134_14_gram175_run : box12134_14_gram173_right.bind (run row12134Orientation.signs 33 0x431043bab3a940a9b3a790a4b794a09490a39783a0734031b3a087404310b0a4a094708487a384934031a890431090a490a3a07370814031b4a943a987a3a893a093) = box12134_14_gram175_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0x431043bab3a940a9b3a790a4b794a09490a39783a0734031b3a087404310b0a4a094708487a384934031a890431090a490a3a07370814031b4a943a987a3a893a093 box12134_14_gram175_run0_eq (box12134_14_gram175_run32_eq)

def box12134_14_gram175 : Tree 12 := .close 33 0x431043bab3a940a9b3a790a4b794a09490a39783a0734031b3a087404310b0a4a094708487a384934031a890431090a490a3a07370814031b4a943a987a3a893a093
private theorem box12134_14_gram175_checked : box12134_14_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram173_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram175_run (by decide +kernel)

def box12134_14_gram173 : Tree 12 := .split 0 0x0 9 10 (96485009565133) box12134_14_gram174 box12134_14_gram175
private theorem box12134_14_gram173_checked : box12134_14_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram167_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram173_run box12134_14_gram173_left_eq box12134_14_gram173_right_eq box12134_14_gram174_checked box12134_14_gram175_checked

def box12134_14_gram167 : Tree 12 := .split 2 0x81939031 3 10 (-96485009565134) box12134_14_gram168 box12134_14_gram173
private theorem box12134_14_gram167_checked : box12134_14_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram157_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram167_run box12134_14_gram167_left_eq box12134_14_gram167_right_eq box12134_14_gram168_checked box12134_14_gram173_checked

def box12134_14_gram157 : Tree 12 := .split 0 0x0 3 9 (141622774436082) box12134_14_gram158 box12134_14_gram167
private theorem box12134_14_gram157_checked : box12134_14_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram155_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram157_run box12134_14_gram157_left_eq box12134_14_gram157_right_eq box12134_14_gram158_checked box12134_14_gram167_checked

def box12134_14_gram155 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram156 box12134_14_gram157
private theorem box12134_14_gram155_checked : box12134_14_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram154_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram155_run box12134_14_gram155_left_eq box12134_14_gram155_right_eq box12134_14_gram156_checked box12134_14_gram157_checked

private theorem box12134_14_gram176_run : box12134_14_gram154_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram154_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram154_right

private def box12134_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram154_right 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram176_left : Option (Grid 12) := box12134_14_gram176_leftRows.map Grid.ofRows
private theorem box12134_14_gram176_left_eq : splitChild? row12134Orientation.signs box12134_14_gram154_right 0 0 9 10 (73916127129659) false = box12134_14_gram176_left := by decide +kernel

private def box12134_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram154_right 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram176_right : Option (Grid 12) := box12134_14_gram176_rightRows.map Grid.ofRows
private theorem box12134_14_gram176_right_eq : splitChild? row12134Orientation.signs box12134_14_gram154_right 0 0 9 10 (73916127129659) true = box12134_14_gram176_right := by decide +kernel

private def box12134_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram176_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram177_run0 : Option (Grid 12) := box12134_14_gram177_run0Rows.map Grid.ofRows
private theorem box12134_14_gram177_run0_eq : (box12134_14_gram176_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram177_run0 := by decide +kernel

private theorem box12134_14_gram177_run : box12134_14_gram176_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram177_run0 :=
  box12134_14_gram177_run0_eq

def box12134_14_gram177 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram177_checked : box12134_14_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram176_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram177_run (by decide +kernel)

private def box12134_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram176_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_14_gram178_run0 : Option (Grid 12) := box12134_14_gram178_run0Rows.map Grid.ofRows
private theorem box12134_14_gram178_run0_eq : (box12134_14_gram176_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_14_gram178_run0 := by decide +kernel

private theorem box12134_14_gram178_run : box12134_14_gram176_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_14_gram178_run0 :=
  box12134_14_gram178_run0_eq

private def box12134_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram178_run0 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram178_left : Option (Grid 12) := box12134_14_gram178_leftRows.map Grid.ofRows
private theorem box12134_14_gram178_left_eq : splitChild? row12134Orientation.signs box12134_14_gram178_run0 0 0 3 9 (141622774436082) false = box12134_14_gram178_left := by decide +kernel

private def box12134_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram178_run0 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram178_right : Option (Grid 12) := box12134_14_gram178_rightRows.map Grid.ofRows
private theorem box12134_14_gram178_right_eq : splitChild? row12134Orientation.signs box12134_14_gram178_run0 0 0 3 9 (141622774436082) true = box12134_14_gram178_right := by decide +kernel

private theorem box12134_14_gram179_run : box12134_14_gram178_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram178_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram178_left

private def box12134_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram178_left 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram179_left : Option (Grid 12) := box12134_14_gram179_leftRows.map Grid.ofRows
private theorem box12134_14_gram179_left_eq : splitChild? row12134Orientation.signs box12134_14_gram178_left 0 0 3 10 (-51347244694185) false = box12134_14_gram179_left := by decide +kernel

private def box12134_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram178_left 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram179_right : Option (Grid 12) := box12134_14_gram179_rightRows.map Grid.ofRows
private theorem box12134_14_gram179_right_eq : splitChild? row12134Orientation.signs box12134_14_gram178_left 0 0 3 10 (-51347244694185) true = box12134_14_gram179_right := by decide +kernel

private def box12134_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram179_left.bind (run row12134Orientation.signs 32 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a34031431043bab3a95398b39440314310403143ba95b8b394b8a3431043bab3944031431043bab39440314310b3a7b76575a340314310539840314310403143a987a3a893))).map Grid.toRows)
private def box12134_14_gram180_run0 : Option (Grid 12) := box12134_14_gram180_run0Rows.map Grid.ofRows
private theorem box12134_14_gram180_run0_eq : (box12134_14_gram179_left.bind (run row12134Orientation.signs 32 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a34031431043bab3a95398b39440314310403143ba95b8b394b8a3431043bab3944031431043bab39440314310b3a7b76575a340314310539840314310403143a987a3a893)) = box12134_14_gram180_run0 := by decide +kernel

private def box12134_14_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram180_run0.bind (run row12134Orientation.signs 32 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a340314310))).map Grid.toRows)
private def box12134_14_gram180_run32 : Option (Grid 12) := box12134_14_gram180_run32Rows.map Grid.ofRows
private theorem box12134_14_gram180_run32_eq : (box12134_14_gram180_run0.bind (run row12134Orientation.signs 32 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a340314310)) = box12134_14_gram180_run32 := by decide +kernel

private def box12134_14_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram180_run32.bind (run row12134Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box12134_14_gram180_run64 : Option (Grid 12) := box12134_14_gram180_run64Rows.map Grid.ofRows
private theorem box12134_14_gram180_run64_eq : (box12134_14_gram180_run32.bind (run row12134Orientation.signs 1 0x43ba)) = box12134_14_gram180_run64 := by decide +kernel

private theorem box12134_14_gram180_run : box12134_14_gram179_left.bind (run row12134Orientation.signs 65 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a34031431043bab3a95398b39440314310403143ba95b8b394b8a3431043bab3944031431043bab39440314310b3a7b76575a340314310539840314310403143a987a3a893) = box12134_14_gram180_run64 :=
  run_from_eq row12134Orientation.signs 32 33 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a34031431043bab3a95398b39440314310403143ba95b8b394b8a3431043bab3944031431043bab39440314310b3a7b76575a340314310539840314310403143a987a3a893 box12134_14_gram180_run0_eq (run_from_eq row12134Orientation.signs 32 1 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a340314310 box12134_14_gram180_run32_eq (box12134_14_gram180_run64_eq))

private def box12134_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram180_run64 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram180_left : Option (Grid 12) := box12134_14_gram180_leftRows.map Grid.ofRows
private theorem box12134_14_gram180_left_eq : splitChild? row12134Orientation.signs box12134_14_gram180_run64 0 0 9 10 (96485009565133) false = box12134_14_gram180_left := by decide +kernel

private def box12134_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram180_run64 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram180_right : Option (Grid 12) := box12134_14_gram180_rightRows.map Grid.ofRows
private theorem box12134_14_gram180_right_eq : splitChild? row12134Orientation.signs box12134_14_gram180_run64 0 0 9 10 (96485009565133) true = box12134_14_gram180_right := by decide +kernel

private def box12134_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram180_left.bind (run row12134Orientation.signs 32 0xa07370434031431043bab3a7b3a4b794a094709497a397837483403184908740431043bab3a790a4b79490a384939783a0738043708140318740431043bab4a9b3a9b3a7b79470848493819397838043403187404310))).map Grid.toRows)
private def box12134_14_gram181_run0 : Option (Grid 12) := box12134_14_gram181_run0Rows.map Grid.ofRows
private theorem box12134_14_gram181_run0_eq : (box12134_14_gram180_left.bind (run row12134Orientation.signs 32 0xa07370434031431043bab3a7b3a4b794a094709497a397837483403184908740431043bab3a790a4b79490a384939783a0738043708140318740431043bab4a9b3a9b3a7b79470848493819397838043403187404310)) = box12134_14_gram181_run0 := by decide +kernel

private def box12134_14_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram181_run0.bind (run row12134Orientation.signs 11 0xa07370434031431043bab3a7b3a4b794a094709497a3))).map Grid.toRows)
private def box12134_14_gram181_run32 : Option (Grid 12) := box12134_14_gram181_run32Rows.map Grid.ofRows
private theorem box12134_14_gram181_run32_eq : (box12134_14_gram181_run0.bind (run row12134Orientation.signs 11 0xa07370434031431043bab3a7b3a4b794a094709497a3)) = box12134_14_gram181_run32 := by decide +kernel

private theorem box12134_14_gram181_run : box12134_14_gram180_left.bind (run row12134Orientation.signs 43 0xa07370434031431043bab3a7b3a4b794a094709497a397837483403184908740431043bab3a790a4b79490a384939783a0738043708140318740431043bab4a9b3a9b3a7b79470848493819397838043403187404310) = box12134_14_gram181_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0xa07370434031431043bab3a7b3a4b794a094709497a397837483403184908740431043bab3a790a4b79490a384939783a0738043708140318740431043bab4a9b3a9b3a7b79470848493819397838043403187404310 box12134_14_gram181_run0_eq (box12134_14_gram181_run32_eq)

def box12134_14_gram181 : Tree 12 := .close 43 0xa07370434031431043bab3a7b3a4b794a094709497a397837483403184908740431043bab3a790a4b79490a384939783a0738043708140318740431043bab4a9b3a9b3a7b79470848493819397838043403187404310
private theorem box12134_14_gram181_checked : box12134_14_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram180_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram181_run (by decide +kernel)

private def box12134_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram180_right.bind (run row12134Orientation.signs 16 0xa3b9b3a793a4b79497a397838740431043bab4a9b3a9a39487a3a89340314310))).map Grid.toRows)
private def box12134_14_gram182_run0 : Option (Grid 12) := box12134_14_gram182_run0Rows.map Grid.ofRows
private theorem box12134_14_gram182_run0_eq : (box12134_14_gram180_right.bind (run row12134Orientation.signs 16 0xa3b9b3a793a4b79497a397838740431043bab4a9b3a9a39487a3a89340314310)) = box12134_14_gram182_run0 := by decide +kernel

private theorem box12134_14_gram182_run : box12134_14_gram180_right.bind (run row12134Orientation.signs 16 0xa3b9b3a793a4b79497a397838740431043bab4a9b3a9a39487a3a89340314310) = box12134_14_gram182_run0 :=
  box12134_14_gram182_run0_eq

def box12134_14_gram182 : Tree 12 := .close 16 0xa3b9b3a793a4b79497a397838740431043bab4a9b3a9a39487a3a89340314310
private theorem box12134_14_gram182_checked : box12134_14_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram180_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram182_run (by decide +kernel)

def box12134_14_gram180 : Tree 12 := .split 65 0x43bab3a7b7657084917475a3849397839143403187405340431097ba43ba5398b3a7b765708475a38493a04340315340431043ba95b8b3a7b765b8a375a34031431043bab3a95398b39440314310403143ba95b8b394b8a3431043bab3944031431043bab39440314310b3a7b76575a340314310539840314310403143a987a3a893 9 10 (96485009565133) box12134_14_gram181 box12134_14_gram182
private theorem box12134_14_gram180_checked : box12134_14_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram179_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram180_run box12134_14_gram180_left_eq box12134_14_gram180_right_eq box12134_14_gram181_checked box12134_14_gram182_checked

private def box12134_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram179_right.bind (run row12134Orientation.signs 10 0x93a44310403143104031431040314310403143a9))).map Grid.toRows)
private def box12134_14_gram183_run0 : Option (Grid 12) := box12134_14_gram183_run0Rows.map Grid.ofRows
private theorem box12134_14_gram183_run0_eq : (box12134_14_gram179_right.bind (run row12134Orientation.signs 10 0x93a44310403143104031431040314310403143a9)) = box12134_14_gram183_run0 := by decide +kernel

private theorem box12134_14_gram183_run : box12134_14_gram179_right.bind (run row12134Orientation.signs 10 0x93a44310403143104031431040314310403143a9) = box12134_14_gram183_run0 :=
  box12134_14_gram183_run0_eq

def box12134_14_gram183 : Tree 12 := .close 10 0x93a44310403143104031431040314310403143a9
private theorem box12134_14_gram183_checked : box12134_14_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram179_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram183_run (by decide +kernel)

def box12134_14_gram179 : Tree 12 := .split 0 0x0 3 10 (-51347244694185) box12134_14_gram180 box12134_14_gram183
private theorem box12134_14_gram179_checked : box12134_14_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram178_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram179_run box12134_14_gram179_left_eq box12134_14_gram179_right_eq box12134_14_gram180_checked box12134_14_gram183_checked

private def box12134_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram178_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_14_gram184_run0 : Option (Grid 12) := box12134_14_gram184_run0Rows.map Grid.ofRows
private theorem box12134_14_gram184_run0_eq : (box12134_14_gram178_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_14_gram184_run0 := by decide +kernel

private theorem box12134_14_gram184_run : box12134_14_gram178_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_14_gram184_run0 :=
  box12134_14_gram184_run0_eq

private def box12134_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram184_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram184_left : Option (Grid 12) := box12134_14_gram184_leftRows.map Grid.ofRows
private theorem box12134_14_gram184_left_eq : splitChild? row12134Orientation.signs box12134_14_gram184_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram184_left := by decide +kernel

private def box12134_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram184_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram184_right : Option (Grid 12) := box12134_14_gram184_rightRows.map Grid.ofRows
private theorem box12134_14_gram184_right_eq : splitChild? row12134Orientation.signs box12134_14_gram184_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram184_right := by decide +kernel

private theorem box12134_14_gram185_run : box12134_14_gram184_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram184_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram184_left

private def box12134_14_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram184_left 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram185_left : Option (Grid 12) := box12134_14_gram185_leftRows.map Grid.ofRows
private theorem box12134_14_gram185_left_eq : splitChild? row12134Orientation.signs box12134_14_gram184_left 0 0 9 10 (96485009565133) false = box12134_14_gram185_left := by decide +kernel

private def box12134_14_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram184_left 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram185_right : Option (Grid 12) := box12134_14_gram185_rightRows.map Grid.ofRows
private theorem box12134_14_gram185_right_eq : splitChild? row12134Orientation.signs box12134_14_gram184_left 0 0 9 10 (96485009565133) true = box12134_14_gram185_right := by decide +kernel

private def box12134_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram185_left.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4b794a09490a3849397837483a07340318740324021304310421090a470848493a073804340318740324043104210708484934031431042a3a0434031b4a943a9))).map Grid.toRows)
private def box12134_14_gram186_run0 : Option (Grid 12) := box12134_14_gram186_run0Rows.map Grid.ofRows
private theorem box12134_14_gram186_run0_eq : (box12134_14_gram185_left.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4b794a09490a3849397837483a07340318740324021304310421090a470848493a073804340318740324043104210708484934031431042a3a0434031b4a943a9)) = box12134_14_gram186_run0 := by decide +kernel

private def box12134_14_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram186_run0.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4))).map Grid.toRows)
private def box12134_14_gram186_run32 : Option (Grid 12) := box12134_14_gram186_run32Rows.map Grid.ofRows
private theorem box12134_14_gram186_run32_eq : (box12134_14_gram186_run0.bind (run row12134Orientation.signs 32 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4)) = box12134_14_gram186_run32 := by decide +kernel

private def box12134_14_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram186_run32.bind (run row12134Orientation.signs 1 0xb062))).map Grid.toRows)
private def box12134_14_gram186_run64 : Option (Grid 12) := box12134_14_gram186_run64Rows.map Grid.ofRows
private theorem box12134_14_gram186_run64_eq : (box12134_14_gram186_run32.bind (run row12134Orientation.signs 1 0xb062)) = box12134_14_gram186_run64 := by decide +kernel

private theorem box12134_14_gram186_run : box12134_14_gram185_left.bind (run row12134Orientation.signs 65 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4b794a09490a3849397837483a07340318740324021304310421090a470848493a073804340318740324043104210708484934031431042a3a0434031b4a943a9) = box12134_14_gram186_run64 :=
  run_from_eq row12134Orientation.signs 32 33 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4b794a09490a3849397837483a07340318740324021304310421090a470848493a073804340318740324043104210708484934031431042a3a0434031b4a943a9 box12134_14_gram186_run0_eq (run_from_eq row12134Orientation.signs 32 1 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4 box12134_14_gram186_run32_eq (box12134_14_gram186_run64_eq))

def box12134_14_gram186 : Tree 12 := .close 65 0xb0626032b2313240213043103210b3a7b1a4b0a4b794b394a194a094b2a390a37483a07391434231403142a021a0849087403240a13021304310421070a9b3a790a4b794a09490a3849397837483a07340318740324021304310421090a470848493a073804340318740324043104210708484934031431042a3a0434031b4a943a9
private theorem box12134_14_gram186_checked : box12134_14_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram185_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram186_run (by decide +kernel)

private def box12134_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram185_right.bind (run row12134Orientation.signs 23 0xa3203210a09490a3a073403121a0a1304310a09470848493a0434031431090a490a3a0737081403143a987a3a893))).map Grid.toRows)
private def box12134_14_gram187_run0 : Option (Grid 12) := box12134_14_gram187_run0Rows.map Grid.ofRows
private theorem box12134_14_gram187_run0_eq : (box12134_14_gram185_right.bind (run row12134Orientation.signs 23 0xa3203210a09490a3a073403121a0a1304310a09470848493a0434031431090a490a3a0737081403143a987a3a893)) = box12134_14_gram187_run0 := by decide +kernel

private theorem box12134_14_gram187_run : box12134_14_gram185_right.bind (run row12134Orientation.signs 23 0xa3203210a09490a3a073403121a0a1304310a09470848493a0434031431090a490a3a0737081403143a987a3a893) = box12134_14_gram187_run0 :=
  box12134_14_gram187_run0_eq

def box12134_14_gram187 : Tree 12 := .close 23 0xa3203210a09490a3a073403121a0a1304310a09470848493a0434031431090a490a3a0737081403143a987a3a893
private theorem box12134_14_gram187_checked : box12134_14_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram185_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram187_run (by decide +kernel)

def box12134_14_gram185 : Tree 12 := .split 0 0x0 9 10 (96485009565133) box12134_14_gram186 box12134_14_gram187
private theorem box12134_14_gram185_checked : box12134_14_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram184_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram185_run box12134_14_gram185_left_eq box12134_14_gram185_right_eq box12134_14_gram186_checked box12134_14_gram187_checked

private theorem box12134_14_gram188_run : box12134_14_gram184_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram184_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram184_right

private def box12134_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram184_right 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram188_left : Option (Grid 12) := box12134_14_gram188_leftRows.map Grid.ofRows
private theorem box12134_14_gram188_left_eq : splitChild? row12134Orientation.signs box12134_14_gram184_right 0 0 9 10 (96485009565133) false = box12134_14_gram188_left := by decide +kernel

private def box12134_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram184_right 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram188_right : Option (Grid 12) := box12134_14_gram188_rightRows.map Grid.ofRows
private theorem box12134_14_gram188_right_eq : splitChild? row12134Orientation.signs box12134_14_gram184_right 0 0 9 10 (96485009565133) true = box12134_14_gram188_right := by decide +kernel

private def box12134_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram188_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9))).map Grid.toRows)
private def box12134_14_gram189_run0 : Option (Grid 12) := box12134_14_gram189_run0Rows.map Grid.ofRows
private theorem box12134_14_gram189_run0_eq : (box12134_14_gram188_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9)) = box12134_14_gram189_run0 := by decide +kernel

private theorem box12134_14_gram189_run : box12134_14_gram188_left.bind (run row12134Orientation.signs 6 0x304143a993a44310403143a9) = box12134_14_gram189_run0 :=
  box12134_14_gram189_run0_eq

def box12134_14_gram189 : Tree 12 := .close 6 0x304143a993a44310403143a9
private theorem box12134_14_gram189_checked : box12134_14_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram188_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram189_run (by decide +kernel)

private def box12134_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram188_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_14_gram190_run0 : Option (Grid 12) := box12134_14_gram190_run0Rows.map Grid.ofRows
private theorem box12134_14_gram190_run0_eq : (box12134_14_gram188_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_14_gram190_run0 := by decide +kernel

private theorem box12134_14_gram190_run : box12134_14_gram188_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_14_gram190_run0 :=
  box12134_14_gram190_run0_eq

def box12134_14_gram190 : Tree 12 := .close 2 0x304143a9
private theorem box12134_14_gram190_checked : box12134_14_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram188_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram190_run (by decide +kernel)

def box12134_14_gram188 : Tree 12 := .split 0 0x0 9 10 (96485009565133) box12134_14_gram189 box12134_14_gram190
private theorem box12134_14_gram188_checked : box12134_14_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram184_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram188_run box12134_14_gram188_left_eq box12134_14_gram188_right_eq box12134_14_gram189_checked box12134_14_gram190_checked

def box12134_14_gram184 : Tree 12 := .split 1 0x8193 3 10 (-51347244694185) box12134_14_gram185 box12134_14_gram188
private theorem box12134_14_gram184_checked : box12134_14_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram184_run box12134_14_gram184_left_eq box12134_14_gram184_right_eq box12134_14_gram185_checked box12134_14_gram188_checked

def box12134_14_gram178 : Tree 12 := .split 1 0xb4a9 3 9 (141622774436082) box12134_14_gram179 box12134_14_gram184
private theorem box12134_14_gram178_checked : box12134_14_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram176_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram178_run box12134_14_gram178_left_eq box12134_14_gram178_right_eq box12134_14_gram179_checked box12134_14_gram184_checked

def box12134_14_gram176 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram177 box12134_14_gram178
private theorem box12134_14_gram176_checked : box12134_14_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram154_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram176_run box12134_14_gram176_left_eq box12134_14_gram176_right_eq box12134_14_gram177_checked box12134_14_gram178_checked

def box12134_14_gram154 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12134_14_gram155 box12134_14_gram176
theorem box12134_14_gram154_checked : box12134_14_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram153_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram154_run box12134_14_gram154_left_eq box12134_14_gram154_right_eq box12134_14_gram155_checked box12134_14_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
