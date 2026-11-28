module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram53_right.bind (run row27970Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27970_13_gram69_run0 : Option (Grid 12) := box27970_13_gram69_run0Rows.map Grid.ofRows
private theorem box27970_13_gram69_run0_eq : (box27970_13_gram53_right.bind (run row27970Orientation.signs 2 0x98b3b093)) = box27970_13_gram69_run0 := by decide +kernel

private theorem box27970_13_gram69_run : box27970_13_gram53_right.bind (run row27970Orientation.signs 2 0x98b3b093) = box27970_13_gram69_run0 :=
  box27970_13_gram69_run0_eq

private def box27970_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram69_run0 0 0 1 11 (49213705954008) false).map Grid.toRows)
private def box27970_13_gram69_left : Option (Grid 12) := box27970_13_gram69_leftRows.map Grid.ofRows
private theorem box27970_13_gram69_left_eq : splitChild? row27970Orientation.signs box27970_13_gram69_run0 0 0 1 11 (49213705954008) false = box27970_13_gram69_left := by decide +kernel

private def box27970_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram69_run0 0 0 1 11 (49213705954008) true).map Grid.toRows)
private def box27970_13_gram69_right : Option (Grid 12) := box27970_13_gram69_rightRows.map Grid.ofRows
private theorem box27970_13_gram69_right_eq : splitChild? row27970Orientation.signs box27970_13_gram69_run0 0 0 1 11 (49213705954008) true = box27970_13_gram69_right := by decide +kernel

private def box27970_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram69_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451))).map Grid.toRows)
private def box27970_13_gram70_run0 : Option (Grid 12) := box27970_13_gram70_run0Rows.map Grid.ofRows
private theorem box27970_13_gram70_run0_eq : (box27970_13_gram69_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451)) = box27970_13_gram70_run0 := by decide +kernel

private theorem box27970_13_gram70_run : box27970_13_gram69_left.bind (run row27970Orientation.signs 5 0x437191b873b1b781b451) = box27970_13_gram70_run0 :=
  box27970_13_gram70_run0_eq

private def box27970_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram70_run0 0 0 3 11 (-84331571393968) false).map Grid.toRows)
private def box27970_13_gram70_left : Option (Grid 12) := box27970_13_gram70_leftRows.map Grid.ofRows
private theorem box27970_13_gram70_left_eq : splitChild? row27970Orientation.signs box27970_13_gram70_run0 0 0 3 11 (-84331571393968) false = box27970_13_gram70_left := by decide +kernel

private def box27970_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram70_run0 0 0 3 11 (-84331571393968) true).map Grid.toRows)
private def box27970_13_gram70_right : Option (Grid 12) := box27970_13_gram70_rightRows.map Grid.ofRows
private theorem box27970_13_gram70_right_eq : splitChild? row27970Orientation.signs box27970_13_gram70_run0 0 0 3 11 (-84331571393968) true = box27970_13_gram70_right := by decide +kernel

private def box27970_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram70_left.bind (run row27970Orientation.signs 16 0xb281827121b0b21073b871b4b45343b1b7818193b27161b898b391b381b3b031))).map Grid.toRows)
private def box27970_13_gram71_run0 : Option (Grid 12) := box27970_13_gram71_run0Rows.map Grid.ofRows
private theorem box27970_13_gram71_run0_eq : (box27970_13_gram70_left.bind (run row27970Orientation.signs 16 0xb281827121b0b21073b871b4b45343b1b7818193b27161b898b391b381b3b031)) = box27970_13_gram71_run0 := by decide +kernel

private theorem box27970_13_gram71_run : box27970_13_gram70_left.bind (run row27970Orientation.signs 16 0xb281827121b0b21073b871b4b45343b1b7818193b27161b898b391b381b3b031) = box27970_13_gram71_run0 :=
  box27970_13_gram71_run0_eq

private def box27970_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram71_run0 0 0 1 11 (38447999028168) false).map Grid.toRows)
private def box27970_13_gram71_left : Option (Grid 12) := box27970_13_gram71_leftRows.map Grid.ofRows
private theorem box27970_13_gram71_left_eq : splitChild? row27970Orientation.signs box27970_13_gram71_run0 0 0 1 11 (38447999028168) false = box27970_13_gram71_left := by decide +kernel

private def box27970_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram71_run0 0 0 1 11 (38447999028168) true).map Grid.toRows)
private def box27970_13_gram71_right : Option (Grid 12) := box27970_13_gram71_rightRows.map Grid.ofRows
private theorem box27970_13_gram71_right_eq : splitChild? row27970Orientation.signs box27970_13_gram71_run0 0 0 1 11 (38447999028168) true = box27970_13_gram71_right := by decide +kernel

private def box27970_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram71_left.bind (run row27970Orientation.signs 32 0x63727362763273b132b17681b261762161b02180b210321063b971b461b396836372607276b132b170b1b78176818271b26161b021b0b210321063b996b471b494b3b45353b143b180b1b781b271b451b03121b0b210))).map Grid.toRows)
private def box27970_13_gram72_run0 : Option (Grid 12) := box27970_13_gram72_run0Rows.map Grid.ofRows
private theorem box27970_13_gram72_run0_eq : (box27970_13_gram71_left.bind (run row27970Orientation.signs 32 0x63727362763273b132b17681b261762161b02180b210321063b971b461b396836372607276b132b170b1b78176818271b26161b021b0b210321063b996b471b494b3b45353b143b180b1b781b271b451b03121b0b210)) = box27970_13_gram72_run0 := by decide +kernel

private def box27970_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram72_run0.bind (run row27970Orientation.signs 11 0x63727362763273b132b17681b261762161b02180b210))).map Grid.toRows)
private def box27970_13_gram72_run32 : Option (Grid 12) := box27970_13_gram72_run32Rows.map Grid.ofRows
private theorem box27970_13_gram72_run32_eq : (box27970_13_gram72_run0.bind (run row27970Orientation.signs 11 0x63727362763273b132b17681b261762161b02180b210)) = box27970_13_gram72_run32 := by decide +kernel

private theorem box27970_13_gram72_run : box27970_13_gram71_left.bind (run row27970Orientation.signs 43 0x63727362763273b132b17681b261762161b02180b210321063b971b461b396836372607276b132b170b1b78176818271b26161b021b0b210321063b996b471b494b3b45353b143b180b1b781b271b451b03121b0b210) = box27970_13_gram72_run32 :=
  run_from_eq row27970Orientation.signs 32 11 0x63727362763273b132b17681b261762161b02180b210321063b971b461b396836372607276b132b170b1b78176818271b26161b021b0b210321063b996b471b494b3b45353b143b180b1b781b271b451b03121b0b210 box27970_13_gram72_run0_eq (box27970_13_gram72_run32_eq)

def box27970_13_gram72 : Tree 12 := .close 43 0x63727362763273b132b17681b261762161b02180b210321063b971b461b396836372607276b132b170b1b78176818271b26161b021b0b210321063b996b471b494b3b45353b143b180b1b781b271b451b03121b0b210
private theorem box27970_13_gram72_checked : box27970_13_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram72_run (by decide +kernel)

private def box27970_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram71_right.bind (run row27970Orientation.signs 32 0x40a9a0b6ba436082607276b170b160b1b78182714051ba41903161b021b0b21061b8a395a09571b4a05495b394b391b353b143b180b150b140b1b781b281b451b03121b0))).map Grid.toRows)
private def box27970_13_gram73_run0 : Option (Grid 12) := box27970_13_gram73_run0Rows.map Grid.ofRows
private theorem box27970_13_gram73_run0_eq : (box27970_13_gram71_right.bind (run row27970Orientation.signs 32 0x40a9a0b6ba436082607276b170b160b1b78182714051ba41903161b021b0b21061b8a395a09571b4a05495b394b391b353b143b180b150b140b1b781b281b451b03121b0)) = box27970_13_gram73_run0 := by decide +kernel

private def box27970_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram73_run0.bind (run row27970Orientation.signs 2 0x40a9a0b6))).map Grid.toRows)
private def box27970_13_gram73_run32 : Option (Grid 12) := box27970_13_gram73_run32Rows.map Grid.ofRows
private theorem box27970_13_gram73_run32_eq : (box27970_13_gram73_run0.bind (run row27970Orientation.signs 2 0x40a9a0b6)) = box27970_13_gram73_run32 := by decide +kernel

private theorem box27970_13_gram73_run : box27970_13_gram71_right.bind (run row27970Orientation.signs 34 0x40a9a0b6ba436082607276b170b160b1b78182714051ba41903161b021b0b21061b8a395a09571b4a05495b394b391b353b143b180b150b140b1b781b281b451b03121b0) = box27970_13_gram73_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x40a9a0b6ba436082607276b170b160b1b78182714051ba41903161b021b0b21061b8a395a09571b4a05495b394b391b353b143b180b150b140b1b781b281b451b03121b0 box27970_13_gram73_run0_eq (box27970_13_gram73_run32_eq)

def box27970_13_gram73 : Tree 12 := .close 34 0x40a9a0b6ba436082607276b170b160b1b78182714051ba41903161b021b0b21061b8a395a09571b4a05495b394b391b353b143b180b150b140b1b781b281b451b03121b0
private theorem box27970_13_gram73_checked : box27970_13_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram73_run (by decide +kernel)

def box27970_13_gram71 : Tree 12 := .split 16 0xb281827121b0b21073b871b4b45343b1b7818193b27161b898b391b381b3b031 1 11 (38447999028168) box27970_13_gram72 box27970_13_gram73
private theorem box27970_13_gram71_checked : box27970_13_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram71_run box27970_13_gram71_left_eq box27970_13_gram71_right_eq box27970_13_gram72_checked box27970_13_gram73_checked

private def box27970_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram70_right.bind (run row27970Orientation.signs 32 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b27121b0b21071b4b45343b1b781b27121b0b21061b38193b45343b1b27121b0b21063b891b3b031))).map Grid.toRows)
private def box27970_13_gram74_run0 : Option (Grid 12) := box27970_13_gram74_run0Rows.map Grid.ofRows
private theorem box27970_13_gram74_run0_eq : (box27970_13_gram70_right.bind (run row27970Orientation.signs 32 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b27121b0b21071b4b45343b1b781b27121b0b21061b38193b45343b1b27121b0b21063b891b3b031)) = box27970_13_gram74_run0 := by decide +kernel

private def box27970_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram74_run0.bind (run row27970Orientation.signs 32 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130))).map Grid.toRows)
private def box27970_13_gram74_run32 : Option (Grid 12) := box27970_13_gram74_run32Rows.map Grid.ofRows
private theorem box27970_13_gram74_run32_eq : (box27970_13_gram74_run0.bind (run row27970Orientation.signs 32 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130)) = box27970_13_gram74_run32 := by decide +kernel

private def box27970_13_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram74_run32.bind (run row27970Orientation.signs 7 0x32b1b2712130b210321032b1b271))).map Grid.toRows)
private def box27970_13_gram74_run64 : Option (Grid 12) := box27970_13_gram74_run64Rows.map Grid.ofRows
private theorem box27970_13_gram74_run64_eq : (box27970_13_gram74_run32.bind (run row27970Orientation.signs 7 0x32b1b2712130b210321032b1b271)) = box27970_13_gram74_run64 := by decide +kernel

private theorem box27970_13_gram74_run : box27970_13_gram70_right.bind (run row27970Orientation.signs 71 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b27121b0b21071b4b45343b1b781b27121b0b21061b38193b45343b1b27121b0b21063b891b3b031) = box27970_13_gram74_run64 :=
  run_from_eq row27970Orientation.signs 32 39 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b27121b0b21071b4b45343b1b781b27121b0b21061b38193b45343b1b27121b0b21063b891b3b031 box27970_13_gram74_run0_eq (run_from_eq row27970Orientation.signs 32 7 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130 box27970_13_gram74_run32_eq (box27970_13_gram74_run64_eq))

private def box27970_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram74_run64 0 0 1 11 (38447999028168) false).map Grid.toRows)
private def box27970_13_gram74_left : Option (Grid 12) := box27970_13_gram74_leftRows.map Grid.ofRows
private theorem box27970_13_gram74_left_eq : splitChild? row27970Orientation.signs box27970_13_gram74_run64 0 0 1 11 (38447999028168) false = box27970_13_gram74_left := by decide +kernel

private def box27970_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram74_run64 0 0 1 11 (38447999028168) true).map Grid.toRows)
private def box27970_13_gram74_right : Option (Grid 12) := box27970_13_gram74_rightRows.map Grid.ofRows
private theorem box27970_13_gram74_right_eq : splitChild? row27970Orientation.signs box27970_13_gram74_run64 0 0 1 11 (38447999028168) true = box27970_13_gram74_right := by decide +kernel

private def box27970_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram74_left.bind (run row27970Orientation.signs 25 0xb263637273b132b1b7817681b261762161b02130b210321071b4b45360b253b143b132b1b781b271b451b231b03121303210))).map Grid.toRows)
private def box27970_13_gram75_run0 : Option (Grid 12) := box27970_13_gram75_run0Rows.map Grid.ofRows
private theorem box27970_13_gram75_run0_eq : (box27970_13_gram74_left.bind (run row27970Orientation.signs 25 0xb263637273b132b1b7817681b261762161b02130b210321071b4b45360b253b143b132b1b781b271b451b231b03121303210)) = box27970_13_gram75_run0 := by decide +kernel

private theorem box27970_13_gram75_run : box27970_13_gram74_left.bind (run row27970Orientation.signs 25 0xb263637273b132b1b7817681b261762161b02130b210321071b4b45360b253b143b132b1b781b271b451b231b03121303210) = box27970_13_gram75_run0 :=
  box27970_13_gram75_run0_eq

def box27970_13_gram75 : Tree 12 := .close 25 0xb263637273b132b1b7817681b261762161b02130b210321071b4b45360b253b143b132b1b781b271b451b231b03121303210
private theorem box27970_13_gram75_checked : box27970_13_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram74_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram75_run (by decide +kernel)

private def box27970_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram74_right.bind (run row27970Orientation.signs 32 0x92a6a29692a5a29596a492a496b364b392b352b342b364a396839283b263637273b142b132b1b781768182715271b261762161b021b0b2103210a2b6a39571b495b394b364b361b3ba4376b153b143b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram76_run0 : Option (Grid 12) := box27970_13_gram76_run0Rows.map Grid.ofRows
private theorem box27970_13_gram76_run0_eq : (box27970_13_gram74_right.bind (run row27970Orientation.signs 32 0x92a6a29692a5a29596a492a496b364b392b352b342b364a396839283b263637273b142b132b1b781768182715271b261762161b021b0b2103210a2b6a39571b495b394b364b361b3ba4376b153b143b1b781b451b031)) = box27970_13_gram76_run0 := by decide +kernel

private def box27970_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram76_run0.bind (run row27970Orientation.signs 11 0x92a6a29692a5a29596a492a496b364b392b352b342b3))).map Grid.toRows)
private def box27970_13_gram76_run32 : Option (Grid 12) := box27970_13_gram76_run32Rows.map Grid.ofRows
private theorem box27970_13_gram76_run32_eq : (box27970_13_gram76_run0.bind (run row27970Orientation.signs 11 0x92a6a29692a5a29596a492a496b364b392b352b342b3)) = box27970_13_gram76_run32 := by decide +kernel

private theorem box27970_13_gram76_run : box27970_13_gram74_right.bind (run row27970Orientation.signs 43 0x92a6a29692a5a29596a492a496b364b392b352b342b364a396839283b263637273b142b132b1b781768182715271b261762161b021b0b2103210a2b6a39571b495b394b364b361b3ba4376b153b143b1b781b451b031) = box27970_13_gram76_run32 :=
  run_from_eq row27970Orientation.signs 32 11 0x92a6a29692a5a29596a492a496b364b392b352b342b364a396839283b263637273b142b132b1b781768182715271b261762161b021b0b2103210a2b6a39571b495b394b364b361b3ba4376b153b143b1b781b451b031 box27970_13_gram76_run0_eq (box27970_13_gram76_run32_eq)

def box27970_13_gram76 : Tree 12 := .close 43 0x92a6a29692a5a29596a492a496b364b392b352b342b364a396839283b263637273b142b132b1b781768182715271b261762161b021b0b2103210a2b6a39571b495b394b364b361b3ba4376b153b143b1b781b451b031
private theorem box27970_13_gram76_checked : box27970_13_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram76_run (by decide +kernel)

def box27970_13_gram74 : Tree 12 := .split 71 0x32b1b2712130b210321032b1b2712130b210321032b1b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b27121b0b21071b4b45343b1b781b27121b0b21061b38193b45343b1b27121b0b21063b891b3b031 1 11 (38447999028168) box27970_13_gram75 box27970_13_gram76
private theorem box27970_13_gram74_checked : box27970_13_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram74_run box27970_13_gram74_left_eq box27970_13_gram74_right_eq box27970_13_gram75_checked box27970_13_gram76_checked

def box27970_13_gram70 : Tree 12 := .split 5 0x437191b873b1b781b451 3 11 (-84331571393968) box27970_13_gram71 box27970_13_gram74
private theorem box27970_13_gram70_checked : box27970_13_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram70_run box27970_13_gram70_left_eq box27970_13_gram70_right_eq box27970_13_gram71_checked box27970_13_gram74_checked

private def box27970_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram69_right.bind (run row27970Orientation.signs 11 0xb210521091b875b4b27481b342b150b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram77_run0 : Option (Grid 12) := box27970_13_gram77_run0Rows.map Grid.ofRows
private theorem box27970_13_gram77_run0_eq : (box27970_13_gram69_right.bind (run row27970Orientation.signs 11 0xb210521091b875b4b27481b342b150b1b781b451b031)) = box27970_13_gram77_run0 := by decide +kernel

private theorem box27970_13_gram77_run : box27970_13_gram69_right.bind (run row27970Orientation.signs 11 0xb210521091b875b4b27481b342b150b1b781b451b031) = box27970_13_gram77_run0 :=
  box27970_13_gram77_run0_eq

private def box27970_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram77_run0 0 0 3 11 (-84331571393968) false).map Grid.toRows)
private def box27970_13_gram77_left : Option (Grid 12) := box27970_13_gram77_leftRows.map Grid.ofRows
private theorem box27970_13_gram77_left_eq : splitChild? row27970Orientation.signs box27970_13_gram77_run0 0 0 3 11 (-84331571393968) false = box27970_13_gram77_left := by decide +kernel

private def box27970_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram77_run0 0 0 3 11 (-84331571393968) true).map Grid.toRows)
private def box27970_13_gram77_right : Option (Grid 12) := box27970_13_gram77_rightRows.map Grid.ofRows
private theorem box27970_13_gram77_right_eq : splitChild? row27970Orientation.signs box27970_13_gram77_run0 0 0 3 11 (-84331571393968) true = box27970_13_gram77_right := by decide +kernel

private def box27970_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram77_left.bind (run row27970Orientation.signs 27 0x73b871b475b1b78121b071b4b27442b1b78171b4b78171b4b7818193a0939283827121b063b961b8a39598b395b391b381b353b1b031))).map Grid.toRows)
private def box27970_13_gram78_run0 : Option (Grid 12) := box27970_13_gram78_run0Rows.map Grid.ofRows
private theorem box27970_13_gram78_run0_eq : (box27970_13_gram77_left.bind (run row27970Orientation.signs 27 0x73b871b475b1b78121b071b4b27442b1b78171b4b78171b4b7818193a0939283827121b063b961b8a39598b395b391b381b353b1b031)) = box27970_13_gram78_run0 := by decide +kernel

private theorem box27970_13_gram78_run : box27970_13_gram77_left.bind (run row27970Orientation.signs 27 0x73b871b475b1b78121b071b4b27442b1b78171b4b78171b4b7818193a0939283827121b063b961b8a39598b395b391b381b353b1b031) = box27970_13_gram78_run0 :=
  box27970_13_gram78_run0_eq

private def box27970_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram78_run0 0 0 1 11 (59979412879848) false).map Grid.toRows)
private def box27970_13_gram78_left : Option (Grid 12) := box27970_13_gram78_leftRows.map Grid.ofRows
private theorem box27970_13_gram78_left_eq : splitChild? row27970Orientation.signs box27970_13_gram78_run0 0 0 1 11 (59979412879848) false = box27970_13_gram78_left := by decide +kernel

private def box27970_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram78_run0 0 0 1 11 (59979412879848) true).map Grid.toRows)
private def box27970_13_gram78_right : Option (Grid 12) := box27970_13_gram78_rightRows.map Grid.ofRows
private theorem box27970_13_gram78_right_eq : splitChild? row27970Orientation.signs box27970_13_gram78_run0 0 0 1 11 (59979412879848) true = box27970_13_gram78_right := by decide +kernel

private def box27970_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram78_left.bind (run row27970Orientation.signs 32 0xb0a660b464a3ba43a0436372607273b170b1b7817681762161b021b0b2103210a3b963b9a09596b471b4b27495b394b364b3ba4376b153b143b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram79_run0 : Option (Grid 12) := box27970_13_gram79_run0Rows.map Grid.ofRows
private theorem box27970_13_gram79_run0_eq : (box27970_13_gram78_left.bind (run row27970Orientation.signs 32 0xb0a660b464a3ba43a0436372607273b170b1b7817681762161b021b0b2103210a3b963b9a09596b471b4b27495b394b364b3ba4376b153b143b142b150b140b1b781b451b031)) = box27970_13_gram79_run0 := by decide +kernel

private def box27970_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram79_run0.bind (run row27970Orientation.signs 3 0xb0a660b464a3))).map Grid.toRows)
private def box27970_13_gram79_run32 : Option (Grid 12) := box27970_13_gram79_run32Rows.map Grid.ofRows
private theorem box27970_13_gram79_run32_eq : (box27970_13_gram79_run0.bind (run row27970Orientation.signs 3 0xb0a660b464a3)) = box27970_13_gram79_run32 := by decide +kernel

private theorem box27970_13_gram79_run : box27970_13_gram78_left.bind (run row27970Orientation.signs 35 0xb0a660b464a3ba43a0436372607273b170b1b7817681762161b021b0b2103210a3b963b9a09596b471b4b27495b394b364b3ba4376b153b143b142b150b140b1b781b451b031) = box27970_13_gram79_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0xb0a660b464a3ba43a0436372607273b170b1b7817681762161b021b0b2103210a3b963b9a09596b471b4b27495b394b364b3ba4376b153b143b142b150b140b1b781b451b031 box27970_13_gram79_run0_eq (box27970_13_gram79_run32_eq)

def box27970_13_gram79 : Tree 12 := .close 35 0xb0a660b464a3ba43a0436372607273b170b1b7817681762161b021b0b2103210a3b963b9a09596b471b4b27495b394b364b3ba4376b153b143b142b150b140b1b781b451b031
private theorem box27970_13_gram79_checked : box27970_13_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram79_run (by decide +kernel)

private def box27970_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram78_right.bind (run row27970Orientation.signs 32 0x42a992b842b7a2b692b6b2a682a6a253ba43a54342b1b28192818271b26152b061b021b0b2103210a8b9a3b961b8a2b6b2a696b471b494b391b3a253ba4353b143b150b1b7815271b451b03121b03210))).map Grid.toRows)
private def box27970_13_gram80_run0 : Option (Grid 12) := box27970_13_gram80_run0Rows.map Grid.ofRows
private theorem box27970_13_gram80_run0_eq : (box27970_13_gram78_right.bind (run row27970Orientation.signs 32 0x42a992b842b7a2b692b6b2a682a6a253ba43a54342b1b28192818271b26152b061b021b0b2103210a8b9a3b961b8a2b6b2a696b471b494b391b3a253ba4353b143b150b1b7815271b451b03121b03210)) = box27970_13_gram80_run0 := by decide +kernel

private def box27970_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram80_run0.bind (run row27970Orientation.signs 8 0x42a992b842b7a2b692b6b2a682a6a253))).map Grid.toRows)
private def box27970_13_gram80_run32 : Option (Grid 12) := box27970_13_gram80_run32Rows.map Grid.ofRows
private theorem box27970_13_gram80_run32_eq : (box27970_13_gram80_run0.bind (run row27970Orientation.signs 8 0x42a992b842b7a2b692b6b2a682a6a253)) = box27970_13_gram80_run32 := by decide +kernel

private theorem box27970_13_gram80_run : box27970_13_gram78_right.bind (run row27970Orientation.signs 40 0x42a992b842b7a2b692b6b2a682a6a253ba43a54342b1b28192818271b26152b061b021b0b2103210a8b9a3b961b8a2b6b2a696b471b494b391b3a253ba4353b143b150b1b7815271b451b03121b03210) = box27970_13_gram80_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x42a992b842b7a2b692b6b2a682a6a253ba43a54342b1b28192818271b26152b061b021b0b2103210a8b9a3b961b8a2b6b2a696b471b494b391b3a253ba4353b143b150b1b7815271b451b03121b03210 box27970_13_gram80_run0_eq (box27970_13_gram80_run32_eq)

def box27970_13_gram80 : Tree 12 := .close 40 0x42a992b842b7a2b692b6b2a682a6a253ba43a54342b1b28192818271b26152b061b021b0b2103210a8b9a3b961b8a2b6b2a696b471b494b391b3a253ba4353b143b150b1b7815271b451b03121b03210
private theorem box27970_13_gram80_checked : box27970_13_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram80_run (by decide +kernel)

def box27970_13_gram78 : Tree 12 := .split 27 0x73b871b475b1b78121b071b4b27442b1b78171b4b78171b4b7818193a0939283827121b063b961b8a39598b395b391b381b353b1b031 1 11 (59979412879848) box27970_13_gram79 box27970_13_gram80
private theorem box27970_13_gram78_checked : box27970_13_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram78_run box27970_13_gram78_left_eq box27970_13_gram78_right_eq box27970_13_gram79_checked box27970_13_gram80_checked

private def box27970_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram77_right.bind (run row27970Orientation.signs 21 0x73b871b4b78171b4b78171b4b78171b4b78161b8b274819342b121b0b21063b8a39595b391b353b1b031))).map Grid.toRows)
private def box27970_13_gram81_run0 : Option (Grid 12) := box27970_13_gram81_run0Rows.map Grid.ofRows
private theorem box27970_13_gram81_run0_eq : (box27970_13_gram77_right.bind (run row27970Orientation.signs 21 0x73b871b4b78171b4b78171b4b78171b4b78161b8b274819342b121b0b21063b8a39595b391b353b1b031)) = box27970_13_gram81_run0 := by decide +kernel

private theorem box27970_13_gram81_run : box27970_13_gram77_right.bind (run row27970Orientation.signs 21 0x73b871b4b78171b4b78171b4b78171b4b78161b8b274819342b121b0b21063b8a39595b391b353b1b031) = box27970_13_gram81_run0 :=
  box27970_13_gram81_run0_eq

private def box27970_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram81_run0 0 0 1 11 (59979412879848) false).map Grid.toRows)
private def box27970_13_gram81_left : Option (Grid 12) := box27970_13_gram81_leftRows.map Grid.ofRows
private theorem box27970_13_gram81_left_eq : splitChild? row27970Orientation.signs box27970_13_gram81_run0 0 0 1 11 (59979412879848) false = box27970_13_gram81_left := by decide +kernel

private def box27970_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram81_run0 0 0 1 11 (59979412879848) true).map Grid.toRows)
private def box27970_13_gram81_right : Option (Grid 12) := box27970_13_gram81_rightRows.map Grid.ofRows
private theorem box27970_13_gram81_right_eq : splitChild? row27970Orientation.signs box27970_13_gram81_run0 0 0 1 11 (59979412879848) true = box27970_13_gram81_right := by decide +kernel

private def box27970_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram81_left.bind (run row27970Orientation.signs 32 0x92a6a29696a492a496b364b364a396839283a253637232b1768182715271b261762161b021b0b2103210a3b9a2b671b4b274735494b364b3ba4376b175b153b143b142b1b781b451b03121b0b210))).map Grid.toRows)
private def box27970_13_gram82_run0 : Option (Grid 12) := box27970_13_gram82_run0Rows.map Grid.ofRows
private theorem box27970_13_gram82_run0_eq : (box27970_13_gram81_left.bind (run row27970Orientation.signs 32 0x92a6a29696a492a496b364b364a396839283a253637232b1768182715271b261762161b021b0b2103210a3b9a2b671b4b274735494b364b3ba4376b175b153b143b142b1b781b451b03121b0b210)) = box27970_13_gram82_run0 := by decide +kernel

private def box27970_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram82_run0.bind (run row27970Orientation.signs 7 0x92a6a29696a492a496b364b364a3))).map Grid.toRows)
private def box27970_13_gram82_run32 : Option (Grid 12) := box27970_13_gram82_run32Rows.map Grid.ofRows
private theorem box27970_13_gram82_run32_eq : (box27970_13_gram82_run0.bind (run row27970Orientation.signs 7 0x92a6a29696a492a496b364b364a3)) = box27970_13_gram82_run32 := by decide +kernel

private theorem box27970_13_gram82_run : box27970_13_gram81_left.bind (run row27970Orientation.signs 39 0x92a6a29696a492a496b364b364a396839283a253637232b1768182715271b261762161b021b0b2103210a3b9a2b671b4b274735494b364b3ba4376b175b153b143b142b1b781b451b03121b0b210) = box27970_13_gram82_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x92a6a29696a492a496b364b364a396839283a253637232b1768182715271b261762161b021b0b2103210a3b9a2b671b4b274735494b364b3ba4376b175b153b143b142b1b781b451b03121b0b210 box27970_13_gram82_run0_eq (box27970_13_gram82_run32_eq)

def box27970_13_gram82 : Tree 12 := .close 39 0x92a6a29696a492a496b364b364a396839283a253637232b1768182715271b261762161b021b0b2103210a3b9a2b671b4b274735494b364b3ba4376b175b153b143b142b1b781b451b03121b0b210
private theorem box27970_13_gram82_checked : box27970_13_gram82.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram82_run (by decide +kernel)

private def box27970_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram81_right.bind (run row27970Orientation.signs 20 0x53a2a352a53252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4343b142b150b1b451b031))).map Grid.toRows)
private def box27970_13_gram83_run0 : Option (Grid 12) := box27970_13_gram83_run0Rows.map Grid.ofRows
private theorem box27970_13_gram83_run0_eq : (box27970_13_gram81_right.bind (run row27970Orientation.signs 20 0x53a2a352a53252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4343b142b150b1b451b031)) = box27970_13_gram83_run0 := by decide +kernel

private theorem box27970_13_gram83_run : box27970_13_gram81_right.bind (run row27970Orientation.signs 20 0x53a2a352a53252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4343b142b150b1b451b031) = box27970_13_gram83_run0 :=
  box27970_13_gram83_run0_eq

def box27970_13_gram83 : Tree 12 := .close 20 0x53a2a352a53252b1b26152b061b021b0b2103210a3b961b8a2b6b274ba4343b142b150b1b451b031
private theorem box27970_13_gram83_checked : box27970_13_gram83.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram83_run (by decide +kernel)

def box27970_13_gram81 : Tree 12 := .split 21 0x73b871b4b78171b4b78171b4b78171b4b78161b8b274819342b121b0b21063b8a39595b391b353b1b031 1 11 (59979412879848) box27970_13_gram82 box27970_13_gram83
private theorem box27970_13_gram81_checked : box27970_13_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram81_run box27970_13_gram81_left_eq box27970_13_gram81_right_eq box27970_13_gram82_checked box27970_13_gram83_checked

def box27970_13_gram77 : Tree 12 := .split 11 0xb210521091b875b4b27481b342b150b1b781b451b031 3 11 (-84331571393968) box27970_13_gram78 box27970_13_gram81
private theorem box27970_13_gram77_checked : box27970_13_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram77_run box27970_13_gram77_left_eq box27970_13_gram77_right_eq box27970_13_gram78_checked box27970_13_gram81_checked

def box27970_13_gram69 : Tree 12 := .split 2 0x98b3b093 1 11 (49213705954008) box27970_13_gram70 box27970_13_gram77
theorem box27970_13_gram69_checked : box27970_13_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram69_run box27970_13_gram69_left_eq box27970_13_gram69_right_eq box27970_13_gram70_checked box27970_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
