module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.Bounds

/-! # Gram checks for row 21998 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram43_left.bind (run row21998Orientation.signs 8 0xb0939783918390837382918081308410))).map Grid.toRows)
private def box21998_14_gram44_run0 : Option (Grid 12) := box21998_14_gram44_run0Rows.map Grid.ofRows
private theorem box21998_14_gram44_run0_eq : (box21998_14_gram43_left.bind (run row21998Orientation.signs 8 0xb0939783918390837382918081308410)) = box21998_14_gram44_run0 := by decide +kernel

private theorem box21998_14_gram44_run : box21998_14_gram43_left.bind (run row21998Orientation.signs 8 0xb0939783918390837382918081308410) = box21998_14_gram44_run0 :=
  box21998_14_gram44_run0_eq

private def box21998_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram44_run0 0 0 2 8 (95747882748493) false).map Grid.toRows)
private def box21998_14_gram44_left : Option (Grid 12) := box21998_14_gram44_leftRows.map Grid.ofRows
private theorem box21998_14_gram44_left_eq : splitChild? row21998Orientation.signs box21998_14_gram44_run0 0 0 2 8 (95747882748493) false = box21998_14_gram44_left := by decide +kernel

private def box21998_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram44_run0 0 0 2 8 (95747882748493) true).map Grid.toRows)
private def box21998_14_gram44_right : Option (Grid 12) := box21998_14_gram44_rightRows.map Grid.ofRows
private theorem box21998_14_gram44_right_eq : splitChild? row21998Orientation.signs box21998_14_gram44_run0 0 0 2 8 (95747882748493) true = box21998_14_gram44_right := by decide +kernel

private def box21998_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram44_left.bind (run row21998Orientation.signs 3 0x719076827082))).map Grid.toRows)
private def box21998_14_gram45_run0 : Option (Grid 12) := box21998_14_gram45_run0Rows.map Grid.ofRows
private theorem box21998_14_gram45_run0_eq : (box21998_14_gram44_left.bind (run row21998Orientation.signs 3 0x719076827082)) = box21998_14_gram45_run0 := by decide +kernel

private theorem box21998_14_gram45_run : box21998_14_gram44_left.bind (run row21998Orientation.signs 3 0x719076827082) = box21998_14_gram45_run0 :=
  box21998_14_gram45_run0_eq

private def box21998_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram45_run0 0 0 0 8 (176214689946537) false).map Grid.toRows)
private def box21998_14_gram45_left : Option (Grid 12) := box21998_14_gram45_leftRows.map Grid.ofRows
private theorem box21998_14_gram45_left_eq : splitChild? row21998Orientation.signs box21998_14_gram45_run0 0 0 0 8 (176214689946537) false = box21998_14_gram45_left := by decide +kernel

private def box21998_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram45_run0 0 0 0 8 (176214689946537) true).map Grid.toRows)
private def box21998_14_gram45_right : Option (Grid 12) := box21998_14_gram45_rightRows.map Grid.ofRows
private theorem box21998_14_gram45_right_eq : splitChild? row21998Orientation.signs box21998_14_gram45_run0 0 0 0 8 (176214689946537) true = box21998_14_gram45_right := by decide +kernel

private def box21998_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram45_left.bind (run row21998Orientation.signs 32 0x80748471749074ba71947094849140919781b49074907190946074ba6072b7324091b4909460b25376824091b051532186909460b198607221537682869076906082b832409197818690719094609130b0939083b253738271827082328021808130))).map Grid.toRows)
private def box21998_14_gram46_run0 : Option (Grid 12) := box21998_14_gram46_run0Rows.map Grid.ofRows
private theorem box21998_14_gram46_run0_eq : (box21998_14_gram45_left.bind (run row21998Orientation.signs 32 0x80748471749074ba71947094849140919781b49074907190946074ba6072b7324091b4909460b25376824091b051532186909460b198607221537682869076906082b832409197818690719094609130b0939083b253738271827082328021808130)) = box21998_14_gram46_run0 := by decide +kernel

private def box21998_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram46_run0.bind (run row21998Orientation.signs 17 0x80748471749074ba71947094849140919781b49074907190946074ba6072b7324091))).map Grid.toRows)
private def box21998_14_gram46_run32 : Option (Grid 12) := box21998_14_gram46_run32Rows.map Grid.ofRows
private theorem box21998_14_gram46_run32_eq : (box21998_14_gram46_run0.bind (run row21998Orientation.signs 17 0x80748471749074ba71947094849140919781b49074907190946074ba6072b7324091)) = box21998_14_gram46_run32 := by decide +kernel

private theorem box21998_14_gram46_run : box21998_14_gram45_left.bind (run row21998Orientation.signs 49 0x80748471749074ba71947094849140919781b49074907190946074ba6072b7324091b4909460b25376824091b051532186909460b198607221537682869076906082b832409197818690719094609130b0939083b253738271827082328021808130) = box21998_14_gram46_run32 :=
  run_from_eq row21998Orientation.signs 32 17 0x80748471749074ba71947094849140919781b49074907190946074ba6072b7324091b4909460b25376824091b051532186909460b198607221537682869076906082b832409197818690719094609130b0939083b253738271827082328021808130 box21998_14_gram46_run0_eq (box21998_14_gram46_run32_eq)

def box21998_14_gram46 : Tree 12 := .close 49 0x80748471749074ba71947094849140919781b49074907190946074ba6072b7324091b4909460b25376824091b051532186909460b198607221537682869076906082b832409197818690719094609130b0939083b253738271827082328021808130
private theorem box21998_14_gram46_checked : box21998_14_gram46.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box21998_14_gram46_run (by decide +kernel)

private def box21998_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram45_right.bind (run row21998Orientation.signs 15 0x869161909460607276919781719061909781719091309083708297818130))).map Grid.toRows)
private def box21998_14_gram47_run0 : Option (Grid 12) := box21998_14_gram47_run0Rows.map Grid.ofRows
private theorem box21998_14_gram47_run0_eq : (box21998_14_gram45_right.bind (run row21998Orientation.signs 15 0x869161909460607276919781719061909781719091309083708297818130)) = box21998_14_gram47_run0 := by decide +kernel

private theorem box21998_14_gram47_run : box21998_14_gram45_right.bind (run row21998Orientation.signs 15 0x869161909460607276919781719061909781719091309083708297818130) = box21998_14_gram47_run0 :=
  box21998_14_gram47_run0_eq

private def box21998_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram47_run0 0 0 2 8 (85649820395910) false).map Grid.toRows)
private def box21998_14_gram47_left : Option (Grid 12) := box21998_14_gram47_leftRows.map Grid.ofRows
private theorem box21998_14_gram47_left_eq : splitChild? row21998Orientation.signs box21998_14_gram47_run0 0 0 2 8 (85649820395910) false = box21998_14_gram47_left := by decide +kernel

private def box21998_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram47_run0 0 0 2 8 (85649820395910) true).map Grid.toRows)
private def box21998_14_gram47_right : Option (Grid 12) := box21998_14_gram47_rightRows.map Grid.ofRows
private theorem box21998_14_gram47_right_eq : splitChild? row21998Orientation.signs box21998_14_gram47_run0 0 0 2 8 (85649820395910) true = box21998_14_gram47_right := by decide +kernel

private def box21998_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram47_left.bind (run row21998Orientation.signs 32 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490a8609460a940a640a087b253b09276826072409197815371869071909460a897a097b25376826072409197815371869071909460928376827382708260823280))).map Grid.toRows)
private def box21998_14_gram48_run0 : Option (Grid 12) := box21998_14_gram48_run0Rows.map Grid.ofRows
private theorem box21998_14_gram48_run0_eq : (box21998_14_gram47_left.bind (run row21998Orientation.signs 32 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490a8609460a940a640a087b253b09276826072409197815371869071909460a897a097b25376826072409197815371869071909460928376827382708260823280)) = box21998_14_gram48_run0 := by decide +kernel

private def box21998_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram48_run0.bind (run row21998Orientation.signs 32 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490))).map Grid.toRows)
private def box21998_14_gram48_run32 : Option (Grid 12) := box21998_14_gram48_run32Rows.map Grid.ofRows
private theorem box21998_14_gram48_run32_eq : (box21998_14_gram48_run0.bind (run row21998Orientation.signs 32 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490)) = box21998_14_gram48_run32 := by decide +kernel

private def box21998_14_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram48_run32.bind (run row21998Orientation.signs 32 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a940))).map Grid.toRows)
private def box21998_14_gram48_run64 : Option (Grid 12) := box21998_14_gram48_run64Rows.map Grid.ofRows
private theorem box21998_14_gram48_run64_eq : (box21998_14_gram48_run32.bind (run row21998Orientation.signs 32 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a940)) = box21998_14_gram48_run64 := by decide +kernel

private def box21998_14_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram48_run64.bind (run row21998Orientation.signs 13 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b732))).map Grid.toRows)
private def box21998_14_gram48_run96 : Option (Grid 12) := box21998_14_gram48_run96Rows.map Grid.ofRows
private theorem box21998_14_gram48_run96_eq : (box21998_14_gram48_run64.bind (run row21998Orientation.signs 13 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b732)) = box21998_14_gram48_run96 := by decide +kernel

private theorem box21998_14_gram48_run : box21998_14_gram47_left.bind (run row21998Orientation.signs 109 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490a8609460a940a640a087b253b09276826072409197815371869071909460a897a097b25376826072409197815371869071909460928376827382708260823280) = box21998_14_gram48_run96 :=
  run_from_eq row21998Orientation.signs 32 77 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490a8609460a940a640a087b253b09276826072409197815371869071909460a897a097b25376826072409197815371869071909460928376827382708260823280 box21998_14_gram48_run0_eq (run_from_eq row21998Orientation.signs 32 45 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490 box21998_14_gram48_run32_eq (run_from_eq row21998Orientation.signs 32 13 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a940 box21998_14_gram48_run64_eq (box21998_14_gram48_run96_eq)))

def box21998_14_gram48 : Tree 12 := .close 109 0x40a9a9b794b7b4a7a097b7a4a0947094a974a9b2b492a042b73274914091978142819471847171909460b240213097ba74baa9b7b4a7a2874287b7a47194a874b2536072b73284914091978184715371b490749071909460a94074bab4a784a7a097a087b7a47194b25376826072409197815371b4a08690b49074907190a8609460a940a64074baa097a087b09276826072b73240918690b490a8609460a940a640a087b253b09276826072409197815371869071909460a897a097b25376826072409197815371869071909460928376827382708260823280
private theorem box21998_14_gram48_checked : box21998_14_gram48.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box21998_14_gram48_run (by decide +kernel)

private def box21998_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram47_right.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a48491b4a0b4907490946074baa097a0876072a842b732849140919781b051b4909460a940b198a097a287a0874286b25376826072b832849140915371b051869071909460b198a897b25376826072b83240919781537186907190946042969283b25376827382708260823280))).map Grid.toRows)
private def box21998_14_gram49_run0 : Option (Grid 12) := box21998_14_gram49_run0Rows.map Grid.ofRows
private theorem box21998_14_gram49_run0_eq : (box21998_14_gram47_right.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a48491b4a0b4907490946074baa097a0876072a842b732849140919781b051b4909460a940b198a097a287a0874286b25376826072b832849140915371b051869071909460b198a897b25376826072b83240919781537186907190946042969283b25376827382708260823280)) = box21998_14_gram49_run0 := by decide +kernel

private def box21998_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram49_run0.bind (run row21998Orientation.signs 26 0x42b9b4a74287b7a48491b4a0b4907490946074baa097a0876072a842b732849140919781b051b4909460a940b198a097a287a087))).map Grid.toRows)
private def box21998_14_gram49_run32 : Option (Grid 12) := box21998_14_gram49_run32Rows.map Grid.ofRows
private theorem box21998_14_gram49_run32_eq : (box21998_14_gram49_run0.bind (run row21998Orientation.signs 26 0x42b9b4a74287b7a48491b4a0b4907490946074baa097a0876072a842b732849140919781b051b4909460a940b198a097a287a087)) = box21998_14_gram49_run32 := by decide +kernel

private theorem box21998_14_gram49_run : box21998_14_gram47_right.bind (run row21998Orientation.signs 58 0x42b9b4a74287b7a48491b4a0b4907490946074baa097a0876072a842b732849140919781b051b4909460a940b198a097a287a0874286b25376826072b832849140915371b051869071909460b198a897b25376826072b83240919781537186907190946042969283b25376827382708260823280) = box21998_14_gram49_run32 :=
  run_from_eq row21998Orientation.signs 32 26 0x42b9b4a74287b7a48491b4a0b4907490946074baa097a0876072a842b732849140919781b051b4909460a940b198a097a287a0874286b25376826072b832849140915371b051869071909460b198a897b25376826072b83240919781537186907190946042969283b25376827382708260823280 box21998_14_gram49_run0_eq (box21998_14_gram49_run32_eq)

def box21998_14_gram49 : Tree 12 := .close 58 0x42b9b4a74287b7a48491b4a0b4907490946074baa097a0876072a842b732849140919781b051b4909460a940b198a097a287a0874286b25376826072b832849140915371b051869071909460b198a897b25376826072b83240919781537186907190946042969283b25376827382708260823280
private theorem box21998_14_gram49_checked : box21998_14_gram49.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box21998_14_gram49_run (by decide +kernel)

def box21998_14_gram47 : Tree 12 := .split 15 0x869161909460607276919781719061909781719091309083708297818130 2 8 (85649820395910) box21998_14_gram48 box21998_14_gram49
private theorem box21998_14_gram47_checked : box21998_14_gram47.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram47_run box21998_14_gram47_left_eq box21998_14_gram47_right_eq box21998_14_gram48_checked box21998_14_gram49_checked

def box21998_14_gram45 : Tree 12 := .split 3 0x719076827082 0 8 (176214689946537) box21998_14_gram46 box21998_14_gram47
private theorem box21998_14_gram45_checked : box21998_14_gram45.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram45_run box21998_14_gram45_left_eq box21998_14_gram45_right_eq box21998_14_gram46_checked box21998_14_gram47_checked

private theorem box21998_14_gram50_run : box21998_14_gram44_right.bind (run row21998Orientation.signs 0 0x0) = box21998_14_gram44_right :=
  run_from_zero row21998Orientation.signs 0 box21998_14_gram44_right

private def box21998_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram44_right 0 0 0 8 (176214689946537) false).map Grid.toRows)
private def box21998_14_gram50_left : Option (Grid 12) := box21998_14_gram50_leftRows.map Grid.ofRows
private theorem box21998_14_gram50_left_eq : splitChild? row21998Orientation.signs box21998_14_gram44_right 0 0 0 8 (176214689946537) false = box21998_14_gram50_left := by decide +kernel

private def box21998_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram44_right 0 0 0 8 (176214689946537) true).map Grid.toRows)
private def box21998_14_gram50_right : Option (Grid 12) := box21998_14_gram50_rightRows.map Grid.ofRows
private theorem box21998_14_gram50_right_eq : splitChild? row21998Orientation.signs box21998_14_gram44_right 0 0 0 8 (176214689946537) true = box21998_14_gram50_right := by decide +kernel

private def box21998_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram50_left.bind (run row21998Orientation.signs 32 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b8517190946095109210321071852185b2536052b1327091409197817681658185215321502186907190619097809460913071852185b0939083b25365827082325185318521532121808130))).map Grid.toRows)
private def box21998_14_gram51_run0 : Option (Grid 12) := box21998_14_gram51_run0Rows.map Grid.ofRows
private theorem box21998_14_gram51_run0_eq : (box21998_14_gram50_left.bind (run row21998Orientation.signs 32 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b8517190946095109210321071852185b2536052b1327091409197817681658185215321502186907190619097809460913071852185b0939083b25365827082325185318521532121808130)) = box21998_14_gram51_run0 := by decide +kernel

private def box21998_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram51_run0.bind (run row21998Orientation.signs 32 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b85171909460951092103210))).map Grid.toRows)
private def box21998_14_gram51_run32 : Option (Grid 12) := box21998_14_gram51_run32Rows.map Grid.ofRows
private theorem box21998_14_gram51_run32_eq : (box21998_14_gram51_run0.bind (run row21998Orientation.signs 32 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b85171909460951092103210)) = box21998_14_gram51_run32 := by decide +kernel

private def box21998_14_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram51_run32.bind (run row21998Orientation.signs 3 0xa097a9b0a097))).map Grid.toRows)
private def box21998_14_gram51_run64 : Option (Grid 12) := box21998_14_gram51_run64Rows.map Grid.ofRows
private theorem box21998_14_gram51_run64_eq : (box21998_14_gram51_run32.bind (run row21998Orientation.signs 3 0xa097a9b0a097)) = box21998_14_gram51_run64 := by decide +kernel

private theorem box21998_14_gram51_run : box21998_14_gram50_left.bind (run row21998Orientation.signs 67 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b8517190946095109210321071852185b2536052b1327091409197817681658185215321502186907190619097809460913071852185b0939083b25365827082325185318521532121808130) = box21998_14_gram51_run64 :=
  run_from_eq row21998Orientation.signs 32 35 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b8517190946095109210321071852185b2536052b1327091409197817681658185215321502186907190619097809460913071852185b0939083b25365827082325185318521532121808130 box21998_14_gram51_run0_eq (run_from_eq row21998Orientation.signs 32 3 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b85171909460951092103210 box21998_14_gram51_run32_eq (box21998_14_gram51_run64_eq))

private def box21998_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram51_run64 0 0 2 8 (105845945101075) false).map Grid.toRows)
private def box21998_14_gram51_left : Option (Grid 12) := box21998_14_gram51_leftRows.map Grid.ofRows
private theorem box21998_14_gram51_left_eq : splitChild? row21998Orientation.signs box21998_14_gram51_run64 0 0 2 8 (105845945101075) false = box21998_14_gram51_left := by decide +kernel

private def box21998_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram51_run64 0 0 2 8 (105845945101075) true).map Grid.toRows)
private def box21998_14_gram51_right : Option (Grid 12) := box21998_14_gram51_rightRows.map Grid.ofRows
private theorem box21998_14_gram51_right_eq : splitChild? row21998Orientation.signs box21998_14_gram51_run64 0 0 2 8 (105845945101075) true = box21998_14_gram51_right := by decide +kernel

private def box21998_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram51_left.bind (run row21998Orientation.signs 32 0xb0a4b094a094b05454b343b2429140915481a9b0b4a0b490849043909460a940a097607240919781b051a9b071909460b198a097718576827082a9b0b890a9408520))).map Grid.toRows)
private def box21998_14_gram52_run0 : Option (Grid 12) := box21998_14_gram52_run0Rows.map Grid.ofRows
private theorem box21998_14_gram52_run0_eq : (box21998_14_gram51_left.bind (run row21998Orientation.signs 32 0xb0a4b094a094b05454b343b2429140915481a9b0b4a0b490849043909460a940a097607240919781b051a9b071909460b198a097718576827082a9b0b890a9408520)) = box21998_14_gram52_run0 := by decide +kernel

private def box21998_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram52_run0.bind (run row21998Orientation.signs 1 0xb0a4))).map Grid.toRows)
private def box21998_14_gram52_run32 : Option (Grid 12) := box21998_14_gram52_run32Rows.map Grid.ofRows
private theorem box21998_14_gram52_run32_eq : (box21998_14_gram52_run0.bind (run row21998Orientation.signs 1 0xb0a4)) = box21998_14_gram52_run32 := by decide +kernel

private theorem box21998_14_gram52_run : box21998_14_gram51_left.bind (run row21998Orientation.signs 33 0xb0a4b094a094b05454b343b2429140915481a9b0b4a0b490849043909460a940a097607240919781b051a9b071909460b198a097718576827082a9b0b890a9408520) = box21998_14_gram52_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0xb0a4b094a094b05454b343b2429140915481a9b0b4a0b490849043909460a940a097607240919781b051a9b071909460b198a097718576827082a9b0b890a9408520 box21998_14_gram52_run0_eq (box21998_14_gram52_run32_eq)

def box21998_14_gram52 : Tree 12 := .close 33 0xb0a4b094a094b05454b343b2429140915481a9b0b4a0b490849043909460a940a097607240919781b051a9b071909460b198a097718576827082a9b0b890a9408520
private theorem box21998_14_gram52_checked : box21998_14_gram52.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box21998_14_gram52_run (by decide +kernel)

private def box21998_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram51_right.bind (run row21998Orientation.signs 9 0x815353828152853232518531532121808120))).map Grid.toRows)
private def box21998_14_gram53_run0 : Option (Grid 12) := box21998_14_gram53_run0Rows.map Grid.ofRows
private theorem box21998_14_gram53_run0_eq : (box21998_14_gram51_right.bind (run row21998Orientation.signs 9 0x815353828152853232518531532121808120)) = box21998_14_gram53_run0 := by decide +kernel

private theorem box21998_14_gram53_run : box21998_14_gram51_right.bind (run row21998Orientation.signs 9 0x815353828152853232518531532121808120) = box21998_14_gram53_run0 :=
  box21998_14_gram53_run0_eq

def box21998_14_gram53 : Tree 12 := .close 9 0x815353828152853232518531532121808120
private theorem box21998_14_gram53_checked : box21998_14_gram53.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box21998_14_gram53_run (by decide +kernel)

def box21998_14_gram51 : Tree 12 := .split 67 0xa097a9b0a097a9b0a940a0974091b0519460a940b198a0974091b89094604091b05186909460a0876052b198a8976592b1327091409197819281b8517190946095109210321071852185b2536052b1327091409197817681658185215321502186907190619097809460913071852185b0939083b25365827082325185318521532121808130 2 8 (105845945101075) box21998_14_gram52 box21998_14_gram53
private theorem box21998_14_gram51_checked : box21998_14_gram51.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram51_run box21998_14_gram51_left_eq box21998_14_gram51_right_eq box21998_14_gram52_checked box21998_14_gram53_checked

private def box21998_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram50_right.bind (run row21998Orientation.signs 12 0x869176919781619091307185908371828521218081308520))).map Grid.toRows)
private def box21998_14_gram54_run0 : Option (Grid 12) := box21998_14_gram54_run0Rows.map Grid.ofRows
private theorem box21998_14_gram54_run0_eq : (box21998_14_gram50_right.bind (run row21998Orientation.signs 12 0x869176919781619091307185908371828521218081308520)) = box21998_14_gram54_run0 := by decide +kernel

private theorem box21998_14_gram54_run : box21998_14_gram50_right.bind (run row21998Orientation.signs 12 0x869176919781619091307185908371828521218081308520) = box21998_14_gram54_run0 :=
  box21998_14_gram54_run0_eq

private def box21998_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram54_run0 0 0 2 8 (105845945101075) false).map Grid.toRows)
private def box21998_14_gram54_left : Option (Grid 12) := box21998_14_gram54_leftRows.map Grid.ofRows
private theorem box21998_14_gram54_left_eq : splitChild? row21998Orientation.signs box21998_14_gram54_run0 0 0 2 8 (105845945101075) false = box21998_14_gram54_left := by decide +kernel

private def box21998_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram54_run0 0 0 2 8 (105845945101075) true).map Grid.toRows)
private def box21998_14_gram54_right : Option (Grid 12) := box21998_14_gram54_rightRows.map Grid.ofRows
private theorem box21998_14_gram54_right_eq : splitChild? row21998Orientation.signs box21998_14_gram54_run0 0 0 2 8 (105845945101075) true = box21998_14_gram54_right := by decide +kernel

private def box21998_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram54_left.bind (run row21998Orientation.signs 32 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460b2537682607240915371b051869071909460b19876826072b83240919781869071909460b2537682607286919781537171906190768273827082608292803280))).map Grid.toRows)
private def box21998_14_gram55_run0 : Option (Grid 12) := box21998_14_gram55_run0Rows.map Grid.ofRows
private theorem box21998_14_gram55_run0_eq : (box21998_14_gram54_left.bind (run row21998Orientation.signs 32 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460b2537682607240915371b051869071909460b19876826072b83240919781869071909460b2537682607286919781537171906190768273827082608292803280)) = box21998_14_gram55_run0 := by decide +kernel

private def box21998_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram55_run0.bind (run row21998Orientation.signs 32 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460))).map Grid.toRows)
private def box21998_14_gram55_run32 : Option (Grid 12) := box21998_14_gram55_run32Rows.map Grid.ofRows
private theorem box21998_14_gram55_run32_eq : (box21998_14_gram55_run0.bind (run row21998Orientation.signs 32 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460)) = box21998_14_gram55_run32 := by decide +kernel

private def box21998_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram55_run32.bind (run row21998Orientation.signs 6 0x742074ba7098409742874286))).map Grid.toRows)
private def box21998_14_gram55_run64 : Option (Grid 12) := box21998_14_gram55_run64Rows.map Grid.ofRows
private theorem box21998_14_gram55_run64_eq : (box21998_14_gram55_run32.bind (run row21998Orientation.signs 6 0x742074ba7098409742874286)) = box21998_14_gram55_run64 := by decide +kernel

private theorem box21998_14_gram55_run : box21998_14_gram54_left.bind (run row21998Orientation.signs 70 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460b2537682607240915371b051869071909460b19876826072b83240919781869071909460b2537682607286919781537171906190768273827082608292803280) = box21998_14_gram55_run64 :=
  run_from_eq row21998Orientation.signs 32 38 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460b2537682607240915371b051869071909460b19876826072b83240919781869071909460b2537682607286919781537171906190768273827082608292803280 box21998_14_gram55_run0_eq (run_from_eq row21998Orientation.signs 32 6 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460 box21998_14_gram55_run32_eq (box21998_14_gram55_run64_eq))

def box21998_14_gram55 : Tree 12 := .close 70 0x742074ba7098409742874286807470648672407284914091978142818471b490749094609740764074ba428742967194607284914091b4907490946074ba76826072b73240918690b4909460b2537682607240915371b051869071909460b19876826072b83240919781869071909460b2537682607286919781537171906190768273827082608292803280
private theorem box21998_14_gram55_checked : box21998_14_gram55.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box21998_14_gram55_run (by decide +kernel)

private def box21998_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram54_right.bind (run row21998Orientation.signs 32 0x6072409176828690946060724091a9419460a19776824091a94186909460a19760724091946076824091a941869071909460607276828690b198718521856072b832b25376828521532176907082328021808520))).map Grid.toRows)
private def box21998_14_gram56_run0 : Option (Grid 12) := box21998_14_gram56_run0Rows.map Grid.ofRows
private theorem box21998_14_gram56_run0_eq : (box21998_14_gram54_right.bind (run row21998Orientation.signs 32 0x6072409176828690946060724091a9419460a19776824091a94186909460a19760724091946076824091a941869071909460607276828690b198718521856072b832b25376828521532176907082328021808520)) = box21998_14_gram56_run0 := by decide +kernel

private def box21998_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram56_run0.bind (run row21998Orientation.signs 10 0x6072409176828690946060724091a9419460a197))).map Grid.toRows)
private def box21998_14_gram56_run32 : Option (Grid 12) := box21998_14_gram56_run32Rows.map Grid.ofRows
private theorem box21998_14_gram56_run32_eq : (box21998_14_gram56_run0.bind (run row21998Orientation.signs 10 0x6072409176828690946060724091a9419460a197)) = box21998_14_gram56_run32 := by decide +kernel

private theorem box21998_14_gram56_run : box21998_14_gram54_right.bind (run row21998Orientation.signs 42 0x6072409176828690946060724091a9419460a19776824091a94186909460a19760724091946076824091a941869071909460607276828690b198718521856072b832b25376828521532176907082328021808520) = box21998_14_gram56_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x6072409176828690946060724091a9419460a19776824091a94186909460a19760724091946076824091a941869071909460607276828690b198718521856072b832b25376828521532176907082328021808520 box21998_14_gram56_run0_eq (box21998_14_gram56_run32_eq)

private def box21998_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram56_run32 0 0 0 8 (181733811912532) false).map Grid.toRows)
private def box21998_14_gram56_left : Option (Grid 12) := box21998_14_gram56_leftRows.map Grid.ofRows
private theorem box21998_14_gram56_left_eq : splitChild? row21998Orientation.signs box21998_14_gram56_run32 0 0 0 8 (181733811912532) false = box21998_14_gram56_left := by decide +kernel

private def box21998_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram56_run32 0 0 0 8 (181733811912532) true).map Grid.toRows)
private def box21998_14_gram56_right : Option (Grid 12) := box21998_14_gram56_rightRows.map Grid.ofRows
private theorem box21998_14_gram56_right_eq : splitChild? row21998Orientation.signs box21998_14_gram56_run32 0 0 0 8 (181733811912532) true = box21998_14_gram56_right := by decide +kernel

private def box21998_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram56_left.bind (run row21998Orientation.signs 8 0x82318120218585323251853121808130))).map Grid.toRows)
private def box21998_14_gram57_run0 : Option (Grid 12) := box21998_14_gram57_run0Rows.map Grid.ofRows
private theorem box21998_14_gram57_run0_eq : (box21998_14_gram56_left.bind (run row21998Orientation.signs 8 0x82318120218585323251853121808130)) = box21998_14_gram57_run0 := by decide +kernel

private theorem box21998_14_gram57_run : box21998_14_gram56_left.bind (run row21998Orientation.signs 8 0x82318120218585323251853121808130) = box21998_14_gram57_run0 :=
  box21998_14_gram57_run0_eq

def box21998_14_gram57 : Tree 12 := .close 8 0x82318120218585323251853121808130
private theorem box21998_14_gram57_checked : box21998_14_gram57.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box21998_14_gram57_run (by decide +kernel)

private def box21998_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram56_right.bind (run row21998Orientation.signs 32 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b25376827382607240919781b851b051a94185215321502186907190946091303210b198a197718521859183908376827082753240919781b85132518521869073802180946081308520))).map Grid.toRows)
private def box21998_14_gram58_run0 : Option (Grid 12) := box21998_14_gram58_run0Rows.map Grid.ofRows
private theorem box21998_14_gram58_run0_eq : (box21998_14_gram56_right.bind (run row21998Orientation.signs 32 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b25376827382607240919781b851b051a94185215321502186907190946091303210b198a197718521859183908376827082753240919781b85132518521869073802180946081308520)) = box21998_14_gram58_run0 := by decide +kernel

private def box21998_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram58_run0.bind (run row21998Orientation.signs 32 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b2537682738260724091))).map Grid.toRows)
private def box21998_14_gram58_run32 : Option (Grid 12) := box21998_14_gram58_run32Rows.map Grid.ofRows
private theorem box21998_14_gram58_run32_eq : (box21998_14_gram58_run0.bind (run row21998Orientation.signs 32 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b2537682738260724091)) = box21998_14_gram58_run32 := by decide +kernel

private def box21998_14_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram58_run32.bind (run row21998Orientation.signs 13 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521))).map Grid.toRows)
private def box21998_14_gram58_run64 : Option (Grid 12) := box21998_14_gram58_run64Rows.map Grid.ofRows
private theorem box21998_14_gram58_run64_eq : (box21998_14_gram58_run32.bind (run row21998Orientation.signs 13 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521)) = box21998_14_gram58_run64 := by decide +kernel

private theorem box21998_14_gram58_run : box21998_14_gram56_right.bind (run row21998Orientation.signs 77 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b25376827382607240919781b851b051a94185215321502186907190946091303210b198a197718521859183908376827082753240919781b85132518521869073802180946081308520) = box21998_14_gram58_run64 :=
  run_from_eq row21998Orientation.signs 32 45 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b25376827382607240919781b851b051a94185215321502186907190946091303210b198a197718521859183908376827082753240919781b85132518521869073802180946081308520 box21998_14_gram58_run0_eq (run_from_eq row21998Orientation.signs 32 13 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b2537682738260724091 box21998_14_gram58_run32_eq (box21998_14_gram58_run64_eq))

def box21998_14_gram58 : Tree 12 := .close 77 0x40b9b4a7409797b5b7a4b0547532409154819471847197418521b4a0b490849074907190946074baa09773826072b73240919781b051a9b0b49071909460a94095103210b198a097a087738571852185b25376827382607240919781b851b051a94185215321502186907190946091303210b198a197718521859183908376827082753240919781b85132518521869073802180946081308520
private theorem box21998_14_gram58_checked : box21998_14_gram58.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box21998_14_gram58_run (by decide +kernel)

def box21998_14_gram56 : Tree 12 := .split 42 0x6072409176828690946060724091a9419460a19776824091a94186909460a19760724091946076824091a941869071909460607276828690b198718521856072b832b25376828521532176907082328021808520 0 8 (181733811912532) box21998_14_gram57 box21998_14_gram58
private theorem box21998_14_gram56_checked : box21998_14_gram56.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram56_run box21998_14_gram56_left_eq box21998_14_gram56_right_eq box21998_14_gram57_checked box21998_14_gram58_checked

def box21998_14_gram54 : Tree 12 := .split 12 0x869176919781619091307185908371828521218081308520 2 8 (105845945101075) box21998_14_gram55 box21998_14_gram56
private theorem box21998_14_gram54_checked : box21998_14_gram54.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram54_run box21998_14_gram54_left_eq box21998_14_gram54_right_eq box21998_14_gram55_checked box21998_14_gram56_checked

def box21998_14_gram50 : Tree 12 := .split 0 0x0 0 8 (176214689946537) box21998_14_gram51 box21998_14_gram54
private theorem box21998_14_gram50_checked : box21998_14_gram50.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box21998_14_gram50_run box21998_14_gram50_left_eq box21998_14_gram50_right_eq box21998_14_gram51_checked box21998_14_gram54_checked

def box21998_14_gram44 : Tree 12 := .split 8 0xb0939783918390837382918081308410 2 8 (95747882748493) box21998_14_gram45 box21998_14_gram50
theorem box21998_14_gram44_checked : box21998_14_gram44.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram44_run box21998_14_gram44_left_eq box21998_14_gram44_right_eq box21998_14_gram45_checked box21998_14_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
