module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_13_gram142_run : box12134_13_gram141_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram141_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram141_left

private def box12134_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram141_left 0 0 3 10 (-73001715535640) false).map Grid.toRows)
private def box12134_13_gram142_left : Option (Grid 12) := box12134_13_gram142_leftRows.map Grid.ofRows
private theorem box12134_13_gram142_left_eq : splitChild? row12134Orientation.signs box12134_13_gram141_left 0 0 3 10 (-73001715535640) false = box12134_13_gram142_left := by decide +kernel

private def box12134_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram141_left 0 0 3 10 (-73001715535640) true).map Grid.toRows)
private def box12134_13_gram142_right : Option (Grid 12) := box12134_13_gram142_rightRows.map Grid.ofRows
private theorem box12134_13_gram142_right_eq : splitChild? row12134Orientation.signs box12134_13_gram141_left 0 0 3 10 (-73001715535640) true = box12134_13_gram142_right := by decide +kernel

private theorem box12134_13_gram143_run : box12134_13_gram142_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram142_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram142_left

private def box12134_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram142_left 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram143_left : Option (Grid 12) := box12134_13_gram143_leftRows.map Grid.ofRows
private theorem box12134_13_gram143_left_eq : splitChild? row12134Orientation.signs box12134_13_gram142_left 0 0 9 10 (73001715535639) false = box12134_13_gram143_left := by decide +kernel

private def box12134_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram142_left 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram143_right : Option (Grid 12) := box12134_13_gram143_rightRows.map Grid.ofRows
private theorem box12134_13_gram143_right_eq : splitChild? row12134Orientation.signs box12134_13_gram142_left 0 0 9 10 (73001715535639) true = box12134_13_gram143_right := by decide +kernel

private def box12134_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram143_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram144_run0 : Option (Grid 12) := box12134_13_gram144_run0Rows.map Grid.ofRows
private theorem box12134_13_gram144_run0_eq : (box12134_13_gram143_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram144_run0 := by decide +kernel

private theorem box12134_13_gram144_run : box12134_13_gram143_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram144_run0 :=
  box12134_13_gram144_run0_eq

def box12134_13_gram144 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram144_checked : box12134_13_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram143_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram144_run (by decide +kernel)

private theorem box12134_13_gram145_run : box12134_13_gram143_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram143_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram143_right

private def box12134_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram143_right 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram145_left : Option (Grid 12) := box12134_13_gram145_leftRows.map Grid.ofRows
private theorem box12134_13_gram145_left_eq : splitChild? row12134Orientation.signs box12134_13_gram143_right 0 0 3 9 (140980850685605) false = box12134_13_gram145_left := by decide +kernel

private def box12134_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram143_right 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram145_right : Option (Grid 12) := box12134_13_gram145_rightRows.map Grid.ofRows
private theorem box12134_13_gram145_right_eq : splitChild? row12134Orientation.signs box12134_13_gram143_right 0 0 3 9 (140980850685605) true = box12134_13_gram145_right := by decide +kernel

private def box12134_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram145_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_13_gram146_run0 : Option (Grid 12) := box12134_13_gram146_run0Rows.map Grid.ofRows
private theorem box12134_13_gram146_run0_eq : (box12134_13_gram145_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_13_gram146_run0 := by decide +kernel

private theorem box12134_13_gram146_run : box12134_13_gram145_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_13_gram146_run0 :=
  box12134_13_gram146_run0_eq

private def box12134_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram146_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram146_left : Option (Grid 12) := box12134_13_gram146_leftRows.map Grid.ofRows
private theorem box12134_13_gram146_left_eq : splitChild? row12134Orientation.signs box12134_13_gram146_run0 0 0 3 10 (-95661427252296) false = box12134_13_gram146_left := by decide +kernel

private def box12134_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram146_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram146_right : Option (Grid 12) := box12134_13_gram146_rightRows.map Grid.ofRows
private theorem box12134_13_gram146_right_eq : splitChild? row12134Orientation.signs box12134_13_gram146_run0 0 0 3 10 (-95661427252296) true = box12134_13_gram146_right := by decide +kernel

private def box12134_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram146_left.bind (run row12134Orientation.signs 6 0xa07391837083817387a3a893))).map Grid.toRows)
private def box12134_13_gram147_run0 : Option (Grid 12) := box12134_13_gram147_run0Rows.map Grid.ofRows
private theorem box12134_13_gram147_run0_eq : (box12134_13_gram146_left.bind (run row12134Orientation.signs 6 0xa07391837083817387a3a893)) = box12134_13_gram147_run0 := by decide +kernel

private theorem box12134_13_gram147_run : box12134_13_gram146_left.bind (run row12134Orientation.signs 6 0xa07391837083817387a3a893) = box12134_13_gram147_run0 :=
  box12134_13_gram147_run0_eq

private def box12134_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram147_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram147_left : Option (Grid 12) := box12134_13_gram147_leftRows.map Grid.ofRows
private theorem box12134_13_gram147_left_eq : splitChild? row12134Orientation.signs box12134_13_gram147_run0 0 0 9 10 (95661427252294) false = box12134_13_gram147_left := by decide +kernel

private def box12134_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram147_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram147_right : Option (Grid 12) := box12134_13_gram147_rightRows.map Grid.ofRows
private theorem box12134_13_gram147_right_eq : splitChild? row12134Orientation.signs box12134_13_gram147_run0 0 0 9 10 (95661427252294) true = box12134_13_gram147_right := by decide +kernel

private def box12134_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram147_left.bind (run row12134Orientation.signs 19 0xa073a043a391439170919031403143b9b3a7b794a194917497a39783b4a943a997a487a3a893))).map Grid.toRows)
private def box12134_13_gram148_run0 : Option (Grid 12) := box12134_13_gram148_run0Rows.map Grid.ofRows
private theorem box12134_13_gram148_run0_eq : (box12134_13_gram147_left.bind (run row12134Orientation.signs 19 0xa073a043a391439170919031403143b9b3a7b794a194917497a39783b4a943a997a487a3a893)) = box12134_13_gram148_run0 := by decide +kernel

private theorem box12134_13_gram148_run : box12134_13_gram147_left.bind (run row12134Orientation.signs 19 0xa073a043a391439170919031403143b9b3a7b794a194917497a39783b4a943a997a487a3a893) = box12134_13_gram148_run0 :=
  box12134_13_gram148_run0_eq

def box12134_13_gram148 : Tree 12 := .close 19 0xa073a043a391439170919031403143b9b3a7b794a194917497a39783b4a943a997a487a3a893
private theorem box12134_13_gram148_checked : box12134_13_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram148_run (by decide +kernel)

private def box12134_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram147_right.bind (run row12134Orientation.signs 31 0x91879174879397838173974197bab79487a397838741a89097ba91838173a073708487a3a89090a490a3a093a07390a4708484934031b4a943a987a3a893))).map Grid.toRows)
private def box12134_13_gram149_run0 : Option (Grid 12) := box12134_13_gram149_run0Rows.map Grid.ofRows
private theorem box12134_13_gram149_run0_eq : (box12134_13_gram147_right.bind (run row12134Orientation.signs 31 0x91879174879397838173974197bab79487a397838741a89097ba91838173a073708487a3a89090a490a3a093a07390a4708484934031b4a943a987a3a893)) = box12134_13_gram149_run0 := by decide +kernel

private theorem box12134_13_gram149_run : box12134_13_gram147_right.bind (run row12134Orientation.signs 31 0x91879174879397838173974197bab79487a397838741a89097ba91838173a073708487a3a89090a490a3a093a07390a4708484934031b4a943a987a3a893) = box12134_13_gram149_run0 :=
  box12134_13_gram149_run0_eq

def box12134_13_gram149 : Tree 12 := .close 31 0x91879174879397838173974197bab79487a397838741a89097ba91838173a073708487a3a89090a490a3a093a07390a4708484934031b4a943a987a3a893
private theorem box12134_13_gram149_checked : box12134_13_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram149_run (by decide +kernel)

def box12134_13_gram147 : Tree 12 := .split 6 0xa07391837083817387a3a893 9 10 (95661427252294) box12134_13_gram148 box12134_13_gram149
private theorem box12134_13_gram147_checked : box12134_13_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram147_run box12134_13_gram147_left_eq box12134_13_gram147_right_eq box12134_13_gram148_checked box12134_13_gram149_checked

private theorem box12134_13_gram150_run : box12134_13_gram146_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram146_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram146_right

private def box12134_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram146_right 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram150_left : Option (Grid 12) := box12134_13_gram150_leftRows.map Grid.ofRows
private theorem box12134_13_gram150_left_eq : splitChild? row12134Orientation.signs box12134_13_gram146_right 0 0 9 10 (95661427252294) false = box12134_13_gram150_left := by decide +kernel

private def box12134_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram146_right 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram150_right : Option (Grid 12) := box12134_13_gram150_rightRows.map Grid.ofRows
private theorem box12134_13_gram150_right_eq : splitChild? row12134Orientation.signs box12134_13_gram146_right 0 0 9 10 (95661427252294) true = box12134_13_gram150_right := by decide +kernel

private def box12134_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram150_left.bind (run row12134Orientation.signs 32 0x10b3b062b23121a032404310421060a9a6b7a197b276b1a491a4b7a342a390a3a193b093a093a04190414031431097ba43b9b3a9b3a772b6b794b394a194917497a397834031b4a943a997a487a3a893))).map Grid.toRows)
private def box12134_13_gram151_run0 : Option (Grid 12) := box12134_13_gram151_run0Rows.map Grid.ofRows
private theorem box12134_13_gram151_run0_eq : (box12134_13_gram150_left.bind (run row12134Orientation.signs 32 0x10b3b062b23121a032404310421060a9a6b7a197b276b1a491a4b7a342a390a3a193b093a093a04190414031431097ba43b9b3a9b3a772b6b794b394a194917497a397834031b4a943a997a487a3a893)) = box12134_13_gram151_run0 := by decide +kernel

private def box12134_13_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram151_run0.bind (run row12134Orientation.signs 8 0x10b3b062b23121a032404310421060a9))).map Grid.toRows)
private def box12134_13_gram151_run32 : Option (Grid 12) := box12134_13_gram151_run32Rows.map Grid.ofRows
private theorem box12134_13_gram151_run32_eq : (box12134_13_gram151_run0.bind (run row12134Orientation.signs 8 0x10b3b062b23121a032404310421060a9)) = box12134_13_gram151_run32 := by decide +kernel

private theorem box12134_13_gram151_run : box12134_13_gram150_left.bind (run row12134Orientation.signs 40 0x10b3b062b23121a032404310421060a9a6b7a197b276b1a491a4b7a342a390a3a193b093a093a04190414031431097ba43b9b3a9b3a772b6b794b394a194917497a397834031b4a943a997a487a3a893) = box12134_13_gram151_run32 :=
  run_from_eq row12134Orientation.signs 32 8 0x10b3b062b23121a032404310421060a9a6b7a197b276b1a491a4b7a342a390a3a193b093a093a04190414031431097ba43b9b3a9b3a772b6b794b394a194917497a397834031b4a943a997a487a3a893 box12134_13_gram151_run0_eq (box12134_13_gram151_run32_eq)

def box12134_13_gram151 : Tree 12 := .close 40 0x10b3b062b23121a032404310421060a9a6b7a197b276b1a491a4b7a342a390a3a193b093a093a04190414031431097ba43b9b3a9b3a772b6b794b394a194917497a397834031b4a943a997a487a3a893
private theorem box12134_13_gram151_checked : box12134_13_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram150_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram151_run (by decide +kernel)

private def box12134_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram150_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_13_gram152_run0 : Option (Grid 12) := box12134_13_gram152_run0Rows.map Grid.ofRows
private theorem box12134_13_gram152_run0_eq : (box12134_13_gram150_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_13_gram152_run0 := by decide +kernel

private theorem box12134_13_gram152_run : box12134_13_gram150_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893) = box12134_13_gram152_run0 :=
  box12134_13_gram152_run0_eq

def box12134_13_gram152 : Tree 12 := .close 20 0xa09490a3a0734031431090a470848493a043403143bab3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_13_gram152_checked : box12134_13_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram150_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram152_run (by decide +kernel)

def box12134_13_gram150 : Tree 12 := .split 0 0x0 9 10 (95661427252294) box12134_13_gram151 box12134_13_gram152
private theorem box12134_13_gram150_checked : box12134_13_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram146_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram150_run box12134_13_gram150_left_eq box12134_13_gram150_right_eq box12134_13_gram151_checked box12134_13_gram152_checked

def box12134_13_gram146 : Tree 12 := .split 1 0x8193 3 10 (-95661427252296) box12134_13_gram147 box12134_13_gram150
private theorem box12134_13_gram146_checked : box12134_13_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram145_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram146_run box12134_13_gram146_left_eq box12134_13_gram146_right_eq box12134_13_gram147_checked box12134_13_gram150_checked

private def box12134_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram145_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_13_gram153_run0 : Option (Grid 12) := box12134_13_gram153_run0Rows.map Grid.ofRows
private theorem box12134_13_gram153_run0_eq : (box12134_13_gram145_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_13_gram153_run0 := by decide +kernel

private theorem box12134_13_gram153_run : box12134_13_gram145_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_13_gram153_run0 :=
  box12134_13_gram153_run0_eq

private def box12134_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram153_run0 0 0 3 10 (-95661427252296) false).map Grid.toRows)
private def box12134_13_gram153_left : Option (Grid 12) := box12134_13_gram153_leftRows.map Grid.ofRows
private theorem box12134_13_gram153_left_eq : splitChild? row12134Orientation.signs box12134_13_gram153_run0 0 0 3 10 (-95661427252296) false = box12134_13_gram153_left := by decide +kernel

private def box12134_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram153_run0 0 0 3 10 (-95661427252296) true).map Grid.toRows)
private def box12134_13_gram153_right : Option (Grid 12) := box12134_13_gram153_rightRows.map Grid.ofRows
private theorem box12134_13_gram153_right_eq : splitChild? row12134Orientation.signs box12134_13_gram153_run0 0 0 3 10 (-95661427252296) true = box12134_13_gram153_right := by decide +kernel

private def box12134_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram153_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893))).map Grid.toRows)
private def box12134_13_gram154_run0 : Option (Grid 12) := box12134_13_gram154_run0Rows.map Grid.ofRows
private theorem box12134_13_gram154_run0_eq : (box12134_13_gram153_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893)) = box12134_13_gram154_run0 := by decide +kernel

private theorem box12134_13_gram154_run : box12134_13_gram153_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893) = box12134_13_gram154_run0 :=
  box12134_13_gram154_run0_eq

private def box12134_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram154_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram154_left : Option (Grid 12) := box12134_13_gram154_leftRows.map Grid.ofRows
private theorem box12134_13_gram154_left_eq : splitChild? row12134Orientation.signs box12134_13_gram154_run0 0 0 9 10 (95661427252294) false = box12134_13_gram154_left := by decide +kernel

private def box12134_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram154_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram154_right : Option (Grid 12) := box12134_13_gram154_rightRows.map Grid.ofRows
private theorem box12134_13_gram154_right_eq : splitChild? row12134Orientation.signs box12134_13_gram154_run0 0 0 9 10 (95661427252294) true = box12134_13_gram154_right := by decide +kernel

private def box12134_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram154_left.bind (run row12134Orientation.signs 5 0x87418493974143a997a4))).map Grid.toRows)
private def box12134_13_gram155_run0 : Option (Grid 12) := box12134_13_gram155_run0Rows.map Grid.ofRows
private theorem box12134_13_gram155_run0_eq : (box12134_13_gram154_left.bind (run row12134Orientation.signs 5 0x87418493974143a997a4)) = box12134_13_gram155_run0 := by decide +kernel

private theorem box12134_13_gram155_run : box12134_13_gram154_left.bind (run row12134Orientation.signs 5 0x87418493974143a997a4) = box12134_13_gram155_run0 :=
  box12134_13_gram155_run0_eq

private def box12134_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram155_run0 0 0 3 9 (152310706543933) false).map Grid.toRows)
private def box12134_13_gram155_left : Option (Grid 12) := box12134_13_gram155_leftRows.map Grid.ofRows
private theorem box12134_13_gram155_left_eq : splitChild? row12134Orientation.signs box12134_13_gram155_run0 0 0 3 9 (152310706543933) false = box12134_13_gram155_left := by decide +kernel

private def box12134_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram155_run0 0 0 3 9 (152310706543933) true).map Grid.toRows)
private def box12134_13_gram155_right : Option (Grid 12) := box12134_13_gram155_rightRows.map Grid.ofRows
private theorem box12134_13_gram155_right_eq : splitChild? row12134Orientation.signs box12134_13_gram155_run0 0 0 3 9 (152310706543933) true = box12134_13_gram155_right := by decide +kernel

private def box12134_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram155_left.bind (run row12134Orientation.signs 6 0x8197917497a387a3a8939783))).map Grid.toRows)
private def box12134_13_gram156_run0 : Option (Grid 12) := box12134_13_gram156_run0Rows.map Grid.ofRows
private theorem box12134_13_gram156_run0_eq : (box12134_13_gram155_left.bind (run row12134Orientation.signs 6 0x8197917497a387a3a8939783)) = box12134_13_gram156_run0 := by decide +kernel

private theorem box12134_13_gram156_run : box12134_13_gram155_left.bind (run row12134Orientation.signs 6 0x8197917497a387a3a8939783) = box12134_13_gram156_run0 :=
  box12134_13_gram156_run0_eq

def box12134_13_gram156 : Tree 12 := .close 6 0x8197917497a387a3a8939783
private theorem box12134_13_gram156_checked : box12134_13_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram155_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram156_run (by decide +kernel)

private def box12134_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram155_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_13_gram157_run0 : Option (Grid 12) := box12134_13_gram157_run0Rows.map Grid.ofRows
private theorem box12134_13_gram157_run0_eq : (box12134_13_gram155_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893)) = box12134_13_gram157_run0 := by decide +kernel

private theorem box12134_13_gram157_run : box12134_13_gram155_right.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893) = box12134_13_gram157_run0 :=
  box12134_13_gram157_run0_eq

def box12134_13_gram157 : Tree 12 := .close 7 0x917497a397839183817387a3a893
private theorem box12134_13_gram157_checked : box12134_13_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram155_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram157_run (by decide +kernel)

def box12134_13_gram155 : Tree 12 := .split 5 0x87418493974143a997a4 3 9 (152310706543933) box12134_13_gram156 box12134_13_gram157
private theorem box12134_13_gram155_checked : box12134_13_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram154_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram155_run box12134_13_gram155_left_eq box12134_13_gram155_right_eq box12134_13_gram156_checked box12134_13_gram157_checked

private def box12134_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram154_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_13_gram158_run0 : Option (Grid 12) := box12134_13_gram158_run0Rows.map Grid.ofRows
private theorem box12134_13_gram158_run0_eq : (box12134_13_gram154_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_13_gram158_run0 := by decide +kernel

private theorem box12134_13_gram158_run : box12134_13_gram154_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_13_gram158_run0 :=
  box12134_13_gram158_run0_eq

def box12134_13_gram158 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_13_gram158_checked : box12134_13_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram154_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram158_run (by decide +kernel)

def box12134_13_gram154 : Tree 12 := .split 4 0x9183817387a3a893 9 10 (95661427252294) box12134_13_gram155 box12134_13_gram158
private theorem box12134_13_gram154_checked : box12134_13_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram153_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram154_run box12134_13_gram154_left_eq box12134_13_gram154_right_eq box12134_13_gram155_checked box12134_13_gram158_checked

private def box12134_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram153_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_13_gram159_run0 : Option (Grid 12) := box12134_13_gram159_run0Rows.map Grid.ofRows
private theorem box12134_13_gram159_run0_eq : (box12134_13_gram153_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_13_gram159_run0 := by decide +kernel

private theorem box12134_13_gram159_run : box12134_13_gram153_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_13_gram159_run0 :=
  box12134_13_gram159_run0_eq

private def box12134_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram159_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram159_left : Option (Grid 12) := box12134_13_gram159_leftRows.map Grid.ofRows
private theorem box12134_13_gram159_left_eq : splitChild? row12134Orientation.signs box12134_13_gram159_run0 0 0 9 10 (95661427252294) false = box12134_13_gram159_left := by decide +kernel

private def box12134_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram159_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram159_right : Option (Grid 12) := box12134_13_gram159_rightRows.map Grid.ofRows
private theorem box12134_13_gram159_right_eq : splitChild? row12134Orientation.signs box12134_13_gram159_run0 0 0 9 10 (95661427252294) true = box12134_13_gram159_right := by decide +kernel

private def box12134_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram159_left.bind (run row12134Orientation.signs 32 0xb32121303210b276b1a421b3b7a3a193b3a0a19072302130321072b6b276b0a490a4b194a0949174b7a3b0a390a370a39173a073403121a0a130431097ba43bab3a772b6b794a094709497a390a39783a073a04340318740431043bab3a990a4b3947084849340314310b3a7b7949783a07370814031b4a943a987a3a893))).map Grid.toRows)
private def box12134_13_gram160_run0 : Option (Grid 12) := box12134_13_gram160_run0Rows.map Grid.ofRows
private theorem box12134_13_gram160_run0_eq : (box12134_13_gram159_left.bind (run row12134Orientation.signs 32 0xb32121303210b276b1a421b3b7a3a193b3a0a19072302130321072b6b276b0a490a4b194a0949174b7a3b0a390a370a39173a073403121a0a130431097ba43bab3a772b6b794a094709497a390a39783a073a04340318740431043bab3a990a4b3947084849340314310b3a7b7949783a07370814031b4a943a987a3a893)) = box12134_13_gram160_run0 := by decide +kernel

private def box12134_13_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram160_run0.bind (run row12134Orientation.signs 31 0xb32121303210b276b1a421b3b7a3a193b3a0a19072302130321072b6b276b0a490a4b194a0949174b7a3b0a390a370a39173a073403121a0a130431097ba))).map Grid.toRows)
private def box12134_13_gram160_run32 : Option (Grid 12) := box12134_13_gram160_run32Rows.map Grid.ofRows
private theorem box12134_13_gram160_run32_eq : (box12134_13_gram160_run0.bind (run row12134Orientation.signs 31 0xb32121303210b276b1a421b3b7a3a193b3a0a19072302130321072b6b276b0a490a4b194a0949174b7a3b0a390a370a39173a073403121a0a130431097ba)) = box12134_13_gram160_run32 := by decide +kernel

private theorem box12134_13_gram160_run : box12134_13_gram159_left.bind (run row12134Orientation.signs 63 0xb32121303210b276b1a421b3b7a3a193b3a0a19072302130321072b6b276b0a490a4b194a0949174b7a3b0a390a370a39173a073403121a0a130431097ba43bab3a772b6b794a094709497a390a39783a073a04340318740431043bab3a990a4b3947084849340314310b3a7b7949783a07370814031b4a943a987a3a893) = box12134_13_gram160_run32 :=
  run_from_eq row12134Orientation.signs 32 31 0xb32121303210b276b1a421b3b7a3a193b3a0a19072302130321072b6b276b0a490a4b194a0949174b7a3b0a390a370a39173a073403121a0a130431097ba43bab3a772b6b794a094709497a390a39783a073a04340318740431043bab3a990a4b3947084849340314310b3a7b7949783a07370814031b4a943a987a3a893 box12134_13_gram160_run0_eq (box12134_13_gram160_run32_eq)

def box12134_13_gram160 : Tree 12 := .close 63 0xb32121303210b276b1a421b3b7a3a193b3a0a19072302130321072b6b276b0a490a4b194a0949174b7a3b0a390a370a39173a073403121a0a130431097ba43bab3a772b6b794a094709497a390a39783a073a04340318740431043bab3a990a4b3947084849340314310b3a7b7949783a07370814031b4a943a987a3a893
private theorem box12134_13_gram160_checked : box12134_13_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram159_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram160_run (by decide +kernel)

private def box12134_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram159_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031431043bab3a990a4b39470848493a0737081403143104031b4a943a987a3a893))).map Grid.toRows)
private def box12134_13_gram161_run0 : Option (Grid 12) := box12134_13_gram161_run0Rows.map Grid.ofRows
private theorem box12134_13_gram161_run0_eq : (box12134_13_gram159_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031431043bab3a990a4b39470848493a0737081403143104031b4a943a987a3a893)) = box12134_13_gram161_run0 := by decide +kernel

private theorem box12134_13_gram161_run : box12134_13_gram159_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031431043bab3a990a4b39470848493a0737081403143104031b4a943a987a3a893) = box12134_13_gram161_run0 :=
  box12134_13_gram161_run0_eq

def box12134_13_gram161 : Tree 12 := .close 20 0xa09490a3a0734031431043bab3a990a4b39470848493a0737081403143104031b4a943a987a3a893
private theorem box12134_13_gram161_checked : box12134_13_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram159_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram161_run (by decide +kernel)

def box12134_13_gram159 : Tree 12 := .split 1 0xb3a7 9 10 (95661427252294) box12134_13_gram160 box12134_13_gram161
private theorem box12134_13_gram159_checked : box12134_13_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram153_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram159_run box12134_13_gram159_left_eq box12134_13_gram159_right_eq box12134_13_gram160_checked box12134_13_gram161_checked

def box12134_13_gram153 : Tree 12 := .split 1 0x8193 3 10 (-95661427252296) box12134_13_gram154 box12134_13_gram159
private theorem box12134_13_gram153_checked : box12134_13_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram145_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram153_run box12134_13_gram153_left_eq box12134_13_gram153_right_eq box12134_13_gram154_checked box12134_13_gram159_checked

def box12134_13_gram145 : Tree 12 := .split 0 0x0 3 9 (140980850685605) box12134_13_gram146 box12134_13_gram153
private theorem box12134_13_gram145_checked : box12134_13_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram143_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram145_run box12134_13_gram145_left_eq box12134_13_gram145_right_eq box12134_13_gram146_checked box12134_13_gram153_checked

def box12134_13_gram143 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram144 box12134_13_gram145
private theorem box12134_13_gram143_checked : box12134_13_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram142_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram143_run box12134_13_gram143_left_eq box12134_13_gram143_right_eq box12134_13_gram144_checked box12134_13_gram145_checked

private theorem box12134_13_gram162_run : box12134_13_gram142_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram142_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram142_right

private def box12134_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram142_right 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram162_left : Option (Grid 12) := box12134_13_gram162_leftRows.map Grid.ofRows
private theorem box12134_13_gram162_left_eq : splitChild? row12134Orientation.signs box12134_13_gram142_right 0 0 9 10 (73001715535639) false = box12134_13_gram162_left := by decide +kernel

private def box12134_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram142_right 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram162_right : Option (Grid 12) := box12134_13_gram162_rightRows.map Grid.ofRows
private theorem box12134_13_gram162_right_eq : splitChild? row12134Orientation.signs box12134_13_gram142_right 0 0 9 10 (73001715535639) true = box12134_13_gram162_right := by decide +kernel

private def box12134_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram162_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram163_run0 : Option (Grid 12) := box12134_13_gram163_run0Rows.map Grid.ofRows
private theorem box12134_13_gram163_run0_eq : (box12134_13_gram162_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram163_run0 := by decide +kernel

private theorem box12134_13_gram163_run : box12134_13_gram162_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram163_run0 :=
  box12134_13_gram163_run0_eq

def box12134_13_gram163 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram163_checked : box12134_13_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram162_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram163_run (by decide +kernel)

private def box12134_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram162_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_13_gram164_run0 : Option (Grid 12) := box12134_13_gram164_run0Rows.map Grid.ofRows
private theorem box12134_13_gram164_run0_eq : (box12134_13_gram162_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_13_gram164_run0 := by decide +kernel

private theorem box12134_13_gram164_run : box12134_13_gram162_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_13_gram164_run0 :=
  box12134_13_gram164_run0_eq

private def box12134_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram164_run0 0 0 3 10 (-50342003818984) false).map Grid.toRows)
private def box12134_13_gram164_left : Option (Grid 12) := box12134_13_gram164_leftRows.map Grid.ofRows
private theorem box12134_13_gram164_left_eq : splitChild? row12134Orientation.signs box12134_13_gram164_run0 0 0 3 10 (-50342003818984) false = box12134_13_gram164_left := by decide +kernel

private def box12134_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram164_run0 0 0 3 10 (-50342003818984) true).map Grid.toRows)
private def box12134_13_gram164_right : Option (Grid 12) := box12134_13_gram164_rightRows.map Grid.ofRows
private theorem box12134_13_gram164_right_eq : splitChild? row12134Orientation.signs box12134_13_gram164_run0 0 0 3 10 (-50342003818984) true = box12134_13_gram164_right := by decide +kernel

private theorem box12134_13_gram165_run : box12134_13_gram164_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram164_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram164_left

private def box12134_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram164_left 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram165_left : Option (Grid 12) := box12134_13_gram165_leftRows.map Grid.ofRows
private theorem box12134_13_gram165_left_eq : splitChild? row12134Orientation.signs box12134_13_gram164_left 0 0 3 9 (140980850685605) false = box12134_13_gram165_left := by decide +kernel

private def box12134_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram164_left 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram165_right : Option (Grid 12) := box12134_13_gram165_rightRows.map Grid.ofRows
private theorem box12134_13_gram165_right_eq : splitChild? row12134Orientation.signs box12134_13_gram164_left 0 0 3 9 (140980850685605) true = box12134_13_gram165_right := by decide +kernel

private def box12134_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram165_left.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b7657084917475a384939143a04340315340431097ba4031431043bab3a9b3944031431043bab3a7b765b394403143104031431075a39783403143a9539887a3a893))).map Grid.toRows)
private def box12134_13_gram166_run0 : Option (Grid 12) := box12134_13_gram166_run0Rows.map Grid.ofRows
private theorem box12134_13_gram166_run0_eq : (box12134_13_gram165_left.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b7657084917475a384939143a04340315340431097ba4031431043bab3a9b3944031431043bab3a7b765b394403143104031431075a39783403143a9539887a3a893)) = box12134_13_gram166_run0 := by decide +kernel

private def box12134_13_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram166_run0.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b765))).map Grid.toRows)
private def box12134_13_gram166_run32 : Option (Grid 12) := box12134_13_gram166_run32Rows.map Grid.ofRows
private theorem box12134_13_gram166_run32_eq : (box12134_13_gram166_run0.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b765)) = box12134_13_gram166_run32 := by decide +kernel

private def box12134_13_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram166_run32.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b39484938193))).map Grid.toRows)
private def box12134_13_gram166_run64 : Option (Grid 12) := box12134_13_gram166_run64Rows.map Grid.ofRows
private theorem box12134_13_gram166_run64_eq : (box12134_13_gram166_run32.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b39484938193)) = box12134_13_gram166_run64 := by decide +kernel

private def box12134_13_gram166_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram166_run64.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a0))).map Grid.toRows)
private def box12134_13_gram166_run96 : Option (Grid 12) := box12134_13_gram166_run96Rows.map Grid.ofRows
private theorem box12134_13_gram166_run96_eq : (box12134_13_gram166_run64.bind (run row12134Orientation.signs 32 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a0)) = box12134_13_gram166_run96 := by decide +kernel

private def box12134_13_gram166_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram166_run96.bind (run row12134Orientation.signs 7 0x60a9a6b7b3a7b276b7a472a4b0a4))).map Grid.toRows)
private def box12134_13_gram166_run128 : Option (Grid 12) := box12134_13_gram166_run128Rows.map Grid.ofRows
private theorem box12134_13_gram166_run128_eq : (box12134_13_gram166_run96.bind (run row12134Orientation.signs 7 0x60a9a6b7b3a7b276b7a472a4b0a4)) = box12134_13_gram166_run128 := by decide +kernel

private theorem box12134_13_gram166_run : box12134_13_gram165_left.bind (run row12134Orientation.signs 135 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b7657084917475a384939143a04340315340431097ba4031431043bab3a9b3944031431043bab3a7b765b394403143104031431075a39783403143a9539887a3a893) = box12134_13_gram166_run128 :=
  run_from_eq row12134Orientation.signs 32 103 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b7657084917475a384939143a04340315340431097ba4031431043bab3a9b3944031431043bab3a7b765b394403143104031431075a39783403143a9539887a3a893 box12134_13_gram166_run0_eq (run_from_eq row12134Orientation.signs 32 71 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b765 box12134_13_gram166_run32_eq (run_from_eq row12134Orientation.signs 32 39 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b39484938193 box12134_13_gram166_run64_eq (run_from_eq row12134Orientation.signs 32 7 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a0 box12134_13_gram166_run96_eq (box12134_13_gram166_run128_eq))))

private def box12134_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram166_run128 0 0 9 10 (89817216075960) false).map Grid.toRows)
private def box12134_13_gram166_left : Option (Grid 12) := box12134_13_gram166_leftRows.map Grid.ofRows
private theorem box12134_13_gram166_left_eq : splitChild? row12134Orientation.signs box12134_13_gram166_run128 0 0 9 10 (89817216075960) false = box12134_13_gram166_left := by decide +kernel

private def box12134_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram166_run128 0 0 9 10 (89817216075960) true).map Grid.toRows)
private def box12134_13_gram166_right : Option (Grid 12) := box12134_13_gram166_rightRows.map Grid.ofRows
private theorem box12134_13_gram166_right_eq : splitChild? row12134Orientation.signs box12134_13_gram166_run128 0 0 9 10 (89817216075960) true = box12134_13_gram166_right := by decide +kernel

private def box12134_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram166_left.bind (run row12134Orientation.signs 4 0xb062b23132402130))).map Grid.toRows)
private def box12134_13_gram167_run0 : Option (Grid 12) := box12134_13_gram167_run0Rows.map Grid.ofRows
private theorem box12134_13_gram167_run0_eq : (box12134_13_gram166_left.bind (run row12134Orientation.signs 4 0xb062b23132402130)) = box12134_13_gram167_run0 := by decide +kernel

private theorem box12134_13_gram167_run : box12134_13_gram166_left.bind (run row12134Orientation.signs 4 0xb062b23132402130) = box12134_13_gram167_run0 :=
  box12134_13_gram167_run0_eq

def box12134_13_gram167 : Tree 12 := .close 4 0xb062b23132402130
private theorem box12134_13_gram167_checked : box12134_13_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram166_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram167_run (by decide +kernel)

private def box12134_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram166_right.bind (run row12134Orientation.signs 4 0xb062b23132402130))).map Grid.toRows)
private def box12134_13_gram168_run0 : Option (Grid 12) := box12134_13_gram168_run0Rows.map Grid.ofRows
private theorem box12134_13_gram168_run0_eq : (box12134_13_gram166_right.bind (run row12134Orientation.signs 4 0xb062b23132402130)) = box12134_13_gram168_run0 := by decide +kernel

private theorem box12134_13_gram168_run : box12134_13_gram166_right.bind (run row12134Orientation.signs 4 0xb062b23132402130) = box12134_13_gram168_run0 :=
  box12134_13_gram168_run0_eq

def box12134_13_gram168 : Tree 12 := .close 4 0xb062b23132402130
private theorem box12134_13_gram168_checked : box12134_13_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram166_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram168_run (by decide +kernel)

def box12134_13_gram166 : Tree 12 := .split 135 0x60a9a6b7b3a7b276b7a472a4b0a490a4b794b194a09460848674917497a384937483a9439143a0436452423187403240213043104210b4a996b597a493a4849397837483a94390438043403142a084909580874032402130431043ba64b9b3a796b590a4b794b394849397837483a0738043708140318490874032404310421043bab3a790a4b794b394849381939783a0739143804370814031849095808740431043bab3a790a4b794b394a0947084917442a390a3849381939783a0738043903140318740431043bab3a7b7657084917475a384939143a04340315340431097ba4031431043bab3a9b3944031431043bab3a7b765b394403143104031431075a39783403143a9539887a3a893 9 10 (89817216075960) box12134_13_gram167 box12134_13_gram168
private theorem box12134_13_gram166_checked : box12134_13_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram165_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram166_run box12134_13_gram166_left_eq box12134_13_gram166_right_eq box12134_13_gram167_checked box12134_13_gram168_checked

private def box12134_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram165_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_13_gram169_run0 : Option (Grid 12) := box12134_13_gram169_run0Rows.map Grid.ofRows
private theorem box12134_13_gram169_run0_eq : (box12134_13_gram165_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_13_gram169_run0 := by decide +kernel

private theorem box12134_13_gram169_run : box12134_13_gram165_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_13_gram169_run0 :=
  box12134_13_gram169_run0_eq

private def box12134_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram169_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram169_left : Option (Grid 12) := box12134_13_gram169_leftRows.map Grid.ofRows
private theorem box12134_13_gram169_left_eq : splitChild? row12134Orientation.signs box12134_13_gram169_run0 0 0 9 10 (95661427252294) false = box12134_13_gram169_left := by decide +kernel

private def box12134_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram169_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram169_right : Option (Grid 12) := box12134_13_gram169_rightRows.map Grid.ofRows
private theorem box12134_13_gram169_right_eq : splitChild? row12134Orientation.signs box12134_13_gram169_run0 0 0 9 10 (95661427252294) true = box12134_13_gram169_right := by decide +kernel

private def box12134_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram169_left.bind (run row12134Orientation.signs 8 0x93a443104031431040314310403143a9))).map Grid.toRows)
private def box12134_13_gram170_run0 : Option (Grid 12) := box12134_13_gram170_run0Rows.map Grid.ofRows
private theorem box12134_13_gram170_run0_eq : (box12134_13_gram169_left.bind (run row12134Orientation.signs 8 0x93a443104031431040314310403143a9)) = box12134_13_gram170_run0 := by decide +kernel

private theorem box12134_13_gram170_run : box12134_13_gram169_left.bind (run row12134Orientation.signs 8 0x93a443104031431040314310403143a9) = box12134_13_gram170_run0 :=
  box12134_13_gram170_run0_eq

def box12134_13_gram170 : Tree 12 := .close 8 0x93a443104031431040314310403143a9
private theorem box12134_13_gram170_checked : box12134_13_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram169_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram170_run (by decide +kernel)

private def box12134_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram169_right.bind (run row12134Orientation.signs 19 0xa09490a3a07390434031431090a4708484934031431043bab3a9b3944031b4a943a987a3a893))).map Grid.toRows)
private def box12134_13_gram171_run0 : Option (Grid 12) := box12134_13_gram171_run0Rows.map Grid.ofRows
private theorem box12134_13_gram171_run0_eq : (box12134_13_gram169_right.bind (run row12134Orientation.signs 19 0xa09490a3a07390434031431090a4708484934031431043bab3a9b3944031b4a943a987a3a893)) = box12134_13_gram171_run0 := by decide +kernel

private theorem box12134_13_gram171_run : box12134_13_gram169_right.bind (run row12134Orientation.signs 19 0xa09490a3a07390434031431090a4708484934031431043bab3a9b3944031b4a943a987a3a893) = box12134_13_gram171_run0 :=
  box12134_13_gram171_run0_eq

def box12134_13_gram171 : Tree 12 := .close 19 0xa09490a3a07390434031431090a4708484934031431043bab3a9b3944031b4a943a987a3a893
private theorem box12134_13_gram171_checked : box12134_13_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram169_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram171_run (by decide +kernel)

def box12134_13_gram169 : Tree 12 := .split 1 0xb3a7 9 10 (95661427252294) box12134_13_gram170 box12134_13_gram171
private theorem box12134_13_gram169_checked : box12134_13_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram165_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram169_run box12134_13_gram169_left_eq box12134_13_gram169_right_eq box12134_13_gram170_checked box12134_13_gram171_checked

def box12134_13_gram165 : Tree 12 := .split 0 0x0 3 9 (140980850685605) box12134_13_gram166 box12134_13_gram169
private theorem box12134_13_gram165_checked : box12134_13_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram165_run box12134_13_gram165_left_eq box12134_13_gram165_right_eq box12134_13_gram166_checked box12134_13_gram169_checked

private theorem box12134_13_gram172_run : box12134_13_gram164_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram164_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram164_right

private def box12134_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram164_right 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram172_left : Option (Grid 12) := box12134_13_gram172_leftRows.map Grid.ofRows
private theorem box12134_13_gram172_left_eq : splitChild? row12134Orientation.signs box12134_13_gram164_right 0 0 3 9 (140980850685605) false = box12134_13_gram172_left := by decide +kernel

private def box12134_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram164_right 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram172_right : Option (Grid 12) := box12134_13_gram172_rightRows.map Grid.ofRows
private theorem box12134_13_gram172_right_eq : splitChild? row12134Orientation.signs box12134_13_gram164_right 0 0 3 9 (140980850685605) true = box12134_13_gram172_right := by decide +kernel

private def box12134_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram172_left.bind (run row12134Orientation.signs 8 0x93a443104031431040314310403143a9))).map Grid.toRows)
private def box12134_13_gram173_run0 : Option (Grid 12) := box12134_13_gram173_run0Rows.map Grid.ofRows
private theorem box12134_13_gram173_run0_eq : (box12134_13_gram172_left.bind (run row12134Orientation.signs 8 0x93a443104031431040314310403143a9)) = box12134_13_gram173_run0 := by decide +kernel

private theorem box12134_13_gram173_run : box12134_13_gram172_left.bind (run row12134Orientation.signs 8 0x93a443104031431040314310403143a9) = box12134_13_gram173_run0 :=
  box12134_13_gram173_run0_eq

def box12134_13_gram173 : Tree 12 := .close 8 0x93a443104031431040314310403143a9
private theorem box12134_13_gram173_checked : box12134_13_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram172_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram173_run (by decide +kernel)

private theorem box12134_13_gram174_run : box12134_13_gram172_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram172_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram172_right

private def box12134_13_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram172_right 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram174_left : Option (Grid 12) := box12134_13_gram174_leftRows.map Grid.ofRows
private theorem box12134_13_gram174_left_eq : splitChild? row12134Orientation.signs box12134_13_gram172_right 0 0 9 10 (95661427252294) false = box12134_13_gram174_left := by decide +kernel

private def box12134_13_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram172_right 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram174_right : Option (Grid 12) := box12134_13_gram174_rightRows.map Grid.ofRows
private theorem box12134_13_gram174_right_eq : splitChild? row12134Orientation.signs box12134_13_gram172_right 0 0 9 10 (95661427252294) true = box12134_13_gram174_right := by decide +kernel

private def box12134_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram174_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_13_gram175_run0 : Option (Grid 12) := box12134_13_gram175_run0Rows.map Grid.ofRows
private theorem box12134_13_gram175_run0_eq : (box12134_13_gram174_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_13_gram175_run0 := by decide +kernel

private theorem box12134_13_gram175_run : box12134_13_gram174_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_13_gram175_run0 :=
  box12134_13_gram175_run0_eq

def box12134_13_gram175 : Tree 12 := .close 2 0x304143a9
private theorem box12134_13_gram175_checked : box12134_13_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram174_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram175_run (by decide +kernel)

private def box12134_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram174_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_13_gram176_run0 : Option (Grid 12) := box12134_13_gram176_run0Rows.map Grid.ofRows
private theorem box12134_13_gram176_run0_eq : (box12134_13_gram174_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_13_gram176_run0 := by decide +kernel

private theorem box12134_13_gram176_run : box12134_13_gram174_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_13_gram176_run0 :=
  box12134_13_gram176_run0_eq

def box12134_13_gram176 : Tree 12 := .close 2 0x304143a9
private theorem box12134_13_gram176_checked : box12134_13_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram174_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram176_run (by decide +kernel)

def box12134_13_gram174 : Tree 12 := .split 0 0x0 9 10 (95661427252294) box12134_13_gram175 box12134_13_gram176
private theorem box12134_13_gram174_checked : box12134_13_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram172_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram174_run box12134_13_gram174_left_eq box12134_13_gram174_right_eq box12134_13_gram175_checked box12134_13_gram176_checked

def box12134_13_gram172 : Tree 12 := .split 0 0x0 3 9 (140980850685605) box12134_13_gram173 box12134_13_gram174
private theorem box12134_13_gram172_checked : box12134_13_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram172_run box12134_13_gram172_left_eq box12134_13_gram172_right_eq box12134_13_gram173_checked box12134_13_gram174_checked

def box12134_13_gram164 : Tree 12 := .split 1 0xb4a9 3 10 (-50342003818984) box12134_13_gram165 box12134_13_gram172
private theorem box12134_13_gram164_checked : box12134_13_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram162_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram164_run box12134_13_gram164_left_eq box12134_13_gram164_right_eq box12134_13_gram165_checked box12134_13_gram172_checked

def box12134_13_gram162 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram163 box12134_13_gram164
private theorem box12134_13_gram162_checked : box12134_13_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram162_run box12134_13_gram162_left_eq box12134_13_gram162_right_eq box12134_13_gram163_checked box12134_13_gram164_checked

def box12134_13_gram142 : Tree 12 := .split 0 0x0 3 10 (-73001715535640) box12134_13_gram143 box12134_13_gram162
theorem box12134_13_gram142_checked : box12134_13_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram142_run box12134_13_gram142_left_eq box12134_13_gram142_right_eq box12134_13_gram143_checked box12134_13_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
