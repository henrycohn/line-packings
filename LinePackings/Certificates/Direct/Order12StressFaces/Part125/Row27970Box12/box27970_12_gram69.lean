module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram53_right.bind (run row27970Orientation.signs 3 0x63b898b3b093))).map Grid.toRows)
private def box27970_12_gram69_run0 : Option (Grid 12) := box27970_12_gram69_run0Rows.map Grid.ofRows
private theorem box27970_12_gram69_run0_eq : (box27970_12_gram53_right.bind (run row27970Orientation.signs 3 0x63b898b3b093)) = box27970_12_gram69_run0 := by decide +kernel

private theorem box27970_12_gram69_run : box27970_12_gram53_right.bind (run row27970Orientation.signs 3 0x63b898b3b093) = box27970_12_gram69_run0 :=
  box27970_12_gram69_run0_eq

private def box27970_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram69_run0 0 0 1 11 (48370867256456) false).map Grid.toRows)
private def box27970_12_gram69_left : Option (Grid 12) := box27970_12_gram69_leftRows.map Grid.ofRows
private theorem box27970_12_gram69_left_eq : splitChild? row27970Orientation.signs box27970_12_gram69_run0 0 0 1 11 (48370867256456) false = box27970_12_gram69_left := by decide +kernel

private def box27970_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram69_run0 0 0 1 11 (48370867256456) true).map Grid.toRows)
private def box27970_12_gram69_right : Option (Grid 12) := box27970_12_gram69_rightRows.map Grid.ofRows
private theorem box27970_12_gram69_right_eq : splitChild? row27970Orientation.signs box27970_12_gram69_run0 0 0 1 11 (48370867256456) true = box27970_12_gram69_right := by decide +kernel

private def box27970_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram69_left.bind (run row27970Orientation.signs 9 0xb781b271819391b3437191b873b1b781b451))).map Grid.toRows)
private def box27970_12_gram70_run0 : Option (Grid 12) := box27970_12_gram70_run0Rows.map Grid.ofRows
private theorem box27970_12_gram70_run0_eq : (box27970_12_gram69_left.bind (run row27970Orientation.signs 9 0xb781b271819391b3437191b873b1b781b451)) = box27970_12_gram70_run0 := by decide +kernel

private theorem box27970_12_gram70_run : box27970_12_gram69_left.bind (run row27970Orientation.signs 9 0xb781b271819391b3437191b873b1b781b451) = box27970_12_gram70_run0 :=
  box27970_12_gram70_run0_eq

private def box27970_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram70_run0 0 0 3 11 (-83463907873266) false).map Grid.toRows)
private def box27970_12_gram70_left : Option (Grid 12) := box27970_12_gram70_leftRows.map Grid.ofRows
private theorem box27970_12_gram70_left_eq : splitChild? row27970Orientation.signs box27970_12_gram70_run0 0 0 3 11 (-83463907873266) false = box27970_12_gram70_left := by decide +kernel

private def box27970_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram70_run0 0 0 3 11 (-83463907873266) true).map Grid.toRows)
private def box27970_12_gram70_right : Option (Grid 12) := box27970_12_gram70_rightRows.map Grid.ofRows
private theorem box27970_12_gram70_right_eq : splitChild? row27970Orientation.signs box27970_12_gram70_run0 0 0 3 11 (-83463907873266) true = box27970_12_gram70_right := by decide +kernel

private def box27970_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram70_left.bind (run row27970Orientation.signs 32 0x71b4b781b271218071b4b7818271218071b4b7818271218071b4b78182712180827121b0b21071b4b45343b1b781b27121b0b21071b4b45343b180b1b781b27121b0b21061b8819398b391b3b031))).map Grid.toRows)
private def box27970_12_gram71_run0 : Option (Grid 12) := box27970_12_gram71_run0Rows.map Grid.ofRows
private theorem box27970_12_gram71_run0_eq : (box27970_12_gram70_left.bind (run row27970Orientation.signs 32 0x71b4b781b271218071b4b7818271218071b4b7818271218071b4b78182712180827121b0b21071b4b45343b1b781b27121b0b21071b4b45343b180b1b781b27121b0b21061b8819398b391b3b031)) = box27970_12_gram71_run0 := by decide +kernel

private def box27970_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram71_run0.bind (run row27970Orientation.signs 7 0x71b4b781b271218071b4b7818271))).map Grid.toRows)
private def box27970_12_gram71_run32 : Option (Grid 12) := box27970_12_gram71_run32Rows.map Grid.ofRows
private theorem box27970_12_gram71_run32_eq : (box27970_12_gram71_run0.bind (run row27970Orientation.signs 7 0x71b4b781b271218071b4b7818271)) = box27970_12_gram71_run32 := by decide +kernel

private theorem box27970_12_gram71_run : box27970_12_gram70_left.bind (run row27970Orientation.signs 39 0x71b4b781b271218071b4b7818271218071b4b7818271218071b4b78182712180827121b0b21071b4b45343b1b781b27121b0b21071b4b45343b180b1b781b27121b0b21061b8819398b391b3b031) = box27970_12_gram71_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x71b4b781b271218071b4b7818271218071b4b7818271218071b4b78182712180827121b0b21071b4b45343b1b781b27121b0b21071b4b45343b180b1b781b27121b0b21061b8819398b391b3b031 box27970_12_gram71_run0_eq (box27970_12_gram71_run32_eq)

private def box27970_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram71_run32 0 0 1 11 (37479514370457) false).map Grid.toRows)
private def box27970_12_gram71_left : Option (Grid 12) := box27970_12_gram71_leftRows.map Grid.ofRows
private theorem box27970_12_gram71_left_eq : splitChild? row27970Orientation.signs box27970_12_gram71_run32 0 0 1 11 (37479514370457) false = box27970_12_gram71_left := by decide +kernel

private def box27970_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram71_run32 0 0 1 11 (37479514370457) true).map Grid.toRows)
private def box27970_12_gram71_right : Option (Grid 12) := box27970_12_gram71_rightRows.map Grid.ofRows
private theorem box27970_12_gram71_right_eq : splitChild? row27970Orientation.signs box27970_12_gram71_run32 0 0 1 11 (37479514370457) true = box27970_12_gram71_right := by decide +kernel

private def box27970_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram71_left.bind (run row27970Orientation.signs 32 0x7362763232b17681b261762161b021306320321063b932b661b39683604360826372607276b173b132b170b1b7817681b271827161b021b0b210321063b996b471b494b364b3b45353b143b180b1b781b271b451b031))).map Grid.toRows)
private def box27970_12_gram72_run0 : Option (Grid 12) := box27970_12_gram72_run0Rows.map Grid.ofRows
private theorem box27970_12_gram72_run0_eq : (box27970_12_gram71_left.bind (run row27970Orientation.signs 32 0x7362763232b17681b261762161b021306320321063b932b661b39683604360826372607276b173b132b170b1b7817681b271827161b021b0b210321063b996b471b494b364b3b45353b143b180b1b781b271b451b031)) = box27970_12_gram72_run0 := by decide +kernel

private def box27970_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram72_run0.bind (run row27970Orientation.signs 11 0x7362763232b17681b261762161b021306320321063b9))).map Grid.toRows)
private def box27970_12_gram72_run32 : Option (Grid 12) := box27970_12_gram72_run32Rows.map Grid.ofRows
private theorem box27970_12_gram72_run32_eq : (box27970_12_gram72_run0.bind (run row27970Orientation.signs 11 0x7362763232b17681b261762161b021306320321063b9)) = box27970_12_gram72_run32 := by decide +kernel

private theorem box27970_12_gram72_run : box27970_12_gram71_left.bind (run row27970Orientation.signs 43 0x7362763232b17681b261762161b021306320321063b932b661b39683604360826372607276b173b132b170b1b7817681b271827161b021b0b210321063b996b471b494b364b3b45353b143b180b1b781b271b451b031) = box27970_12_gram72_run32 :=
  run_from_eq row27970Orientation.signs 32 11 0x7362763232b17681b261762161b021306320321063b932b661b39683604360826372607276b173b132b170b1b7817681b271827161b021b0b210321063b996b471b494b364b3b45353b143b180b1b781b271b451b031 box27970_12_gram72_run0_eq (box27970_12_gram72_run32_eq)

def box27970_12_gram72 : Tree 12 := .close 43 0x7362763232b17681b261762161b021306320321063b932b661b39683604360826372607276b173b132b170b1b7817681b271827161b021b0b210321063b996b471b494b364b3b45353b143b180b1b781b271b451b031
private theorem box27970_12_gram72_checked : box27970_12_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram72_run (by decide +kernel)

private def box27970_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram71_right.bind (run row27970Orientation.signs 32 0xb06464b364a360436372607273b132b170b1b7817681b2614051762161b021b0b210321063b973b861b8a39596b471b495b394b364b3607276b153b143b170b150b1b7817681b281b451b03161b021b0b210))).map Grid.toRows)
private def box27970_12_gram73_run0 : Option (Grid 12) := box27970_12_gram73_run0Rows.map Grid.ofRows
private theorem box27970_12_gram73_run0_eq : (box27970_12_gram71_right.bind (run row27970Orientation.signs 32 0xb06464b364a360436372607273b132b170b1b7817681b2614051762161b021b0b210321063b973b861b8a39596b471b495b394b364b3607276b153b143b170b150b1b7817681b281b451b03161b021b0b210)) = box27970_12_gram73_run0 := by decide +kernel

private def box27970_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram73_run0.bind (run row27970Orientation.signs 9 0xb06464b364a360436372607273b132b170b1))).map Grid.toRows)
private def box27970_12_gram73_run32 : Option (Grid 12) := box27970_12_gram73_run32Rows.map Grid.ofRows
private theorem box27970_12_gram73_run32_eq : (box27970_12_gram73_run0.bind (run row27970Orientation.signs 9 0xb06464b364a360436372607273b132b170b1)) = box27970_12_gram73_run32 := by decide +kernel

private theorem box27970_12_gram73_run : box27970_12_gram71_right.bind (run row27970Orientation.signs 41 0xb06464b364a360436372607273b132b170b1b7817681b2614051762161b021b0b210321063b973b861b8a39596b471b495b394b364b3607276b153b143b170b150b1b7817681b281b451b03161b021b0b210) = box27970_12_gram73_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0xb06464b364a360436372607273b132b170b1b7817681b2614051762161b021b0b210321063b973b861b8a39596b471b495b394b364b3607276b153b143b170b150b1b7817681b281b451b03161b021b0b210 box27970_12_gram73_run0_eq (box27970_12_gram73_run32_eq)

def box27970_12_gram73 : Tree 12 := .close 41 0xb06464b364a360436372607273b132b170b1b7817681b2614051762161b021b0b210321063b973b861b8a39596b471b495b394b364b3607276b153b143b170b150b1b7817681b281b451b03161b021b0b210
private theorem box27970_12_gram73_checked : box27970_12_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram73_run (by decide +kernel)

def box27970_12_gram71 : Tree 12 := .split 39 0x71b4b781b271218071b4b7818271218071b4b7818271218071b4b78182712180827121b0b21071b4b45343b1b781b27121b0b21071b4b45343b180b1b781b27121b0b21061b8819398b391b3b031 1 11 (37479514370457) box27970_12_gram72 box27970_12_gram73
private theorem box27970_12_gram71_checked : box27970_12_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram71_run box27970_12_gram71_left_eq box27970_12_gram71_right_eq box27970_12_gram72_checked box27970_12_gram73_checked

private def box27970_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram70_right.bind (run row27970Orientation.signs 32 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b4b45343b132b1b781b2712130b210321071b432b1b781b27121b0b21071b461b38193b45343b1b781b27161b021b0b21063b871b491b381b3b45343b1b031))).map Grid.toRows)
private def box27970_12_gram74_run0 : Option (Grid 12) := box27970_12_gram74_run0Rows.map Grid.ofRows
private theorem box27970_12_gram74_run0_eq : (box27970_12_gram70_right.bind (run row27970Orientation.signs 32 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b4b45343b132b1b781b2712130b210321071b432b1b781b27121b0b21071b461b38193b45343b1b781b27161b021b0b21063b871b491b381b3b45343b1b031)) = box27970_12_gram74_run0 := by decide +kernel

private def box27970_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram74_run0.bind (run row27970Orientation.signs 32 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b2103210))).map Grid.toRows)
private def box27970_12_gram74_run32 : Option (Grid 12) := box27970_12_gram74_run32Rows.map Grid.ofRows
private theorem box27970_12_gram74_run32_eq : (box27970_12_gram74_run0.bind (run row27970Orientation.signs 32 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b2103210)) = box27970_12_gram74_run32 := by decide +kernel

private def box27970_12_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram74_run32.bind (run row27970Orientation.signs 16 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b4))).map Grid.toRows)
private def box27970_12_gram74_run64 : Option (Grid 12) := box27970_12_gram74_run64Rows.map Grid.ofRows
private theorem box27970_12_gram74_run64_eq : (box27970_12_gram74_run32.bind (run row27970Orientation.signs 16 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b4)) = box27970_12_gram74_run64 := by decide +kernel

private theorem box27970_12_gram74_run : box27970_12_gram70_right.bind (run row27970Orientation.signs 80 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b4b45343b132b1b781b2712130b210321071b432b1b781b27121b0b21071b461b38193b45343b1b781b27161b021b0b21063b871b491b381b3b45343b1b031) = box27970_12_gram74_run64 :=
  run_from_eq row27970Orientation.signs 32 48 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b4b45343b132b1b781b2712130b210321071b432b1b781b27121b0b21071b461b38193b45343b1b781b27161b021b0b21063b871b491b381b3b45343b1b031 box27970_12_gram74_run0_eq (run_from_eq row27970Orientation.signs 32 16 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b2103210 box27970_12_gram74_run32_eq (box27970_12_gram74_run64_eq))

private def box27970_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram74_run64 0 0 1 11 (37479514370457) false).map Grid.toRows)
private def box27970_12_gram74_left : Option (Grid 12) := box27970_12_gram74_leftRows.map Grid.ofRows
private theorem box27970_12_gram74_left_eq : splitChild? row27970Orientation.signs box27970_12_gram74_run64 0 0 1 11 (37479514370457) false = box27970_12_gram74_left := by decide +kernel

private def box27970_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram74_run64 0 0 1 11 (37479514370457) true).map Grid.toRows)
private def box27970_12_gram74_right : Option (Grid 12) := box27970_12_gram74_rightRows.map Grid.ofRows
private theorem box27970_12_gram74_right_eq : splitChild? row27970Orientation.signs box27970_12_gram74_run64 0 0 1 11 (37479514370457) true = box27970_12_gram74_right := by decide +kernel

private def box27970_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram74_left.bind (run row27970Orientation.signs 32 0x7362763273b132b1b78176818671b261762161b021306320b210321063b932b671b49683b45360b2637276b173b153b143b132b160b1b781b261b451b231b03161b02130))).map Grid.toRows)
private def box27970_12_gram75_run0 : Option (Grid 12) := box27970_12_gram75_run0Rows.map Grid.ofRows
private theorem box27970_12_gram75_run0_eq : (box27970_12_gram74_left.bind (run row27970Orientation.signs 32 0x7362763273b132b1b78176818671b261762161b021306320b210321063b932b671b49683b45360b2637276b173b153b143b132b160b1b781b261b451b231b03161b02130)) = box27970_12_gram75_run0 := by decide +kernel

private def box27970_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram75_run0.bind (run row27970Orientation.signs 2 0x73627632))).map Grid.toRows)
private def box27970_12_gram75_run32 : Option (Grid 12) := box27970_12_gram75_run32Rows.map Grid.ofRows
private theorem box27970_12_gram75_run32_eq : (box27970_12_gram75_run0.bind (run row27970Orientation.signs 2 0x73627632)) = box27970_12_gram75_run32 := by decide +kernel

private theorem box27970_12_gram75_run : box27970_12_gram74_left.bind (run row27970Orientation.signs 34 0x7362763273b132b1b78176818671b261762161b021306320b210321063b932b671b49683b45360b2637276b173b153b143b132b160b1b781b261b451b231b03161b02130) = box27970_12_gram75_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x7362763273b132b1b78176818671b261762161b021306320b210321063b932b671b49683b45360b2637276b173b153b143b132b160b1b781b261b451b231b03161b02130 box27970_12_gram75_run0_eq (box27970_12_gram75_run32_eq)

def box27970_12_gram75 : Tree 12 := .close 34 0x7362763273b132b1b78176818671b261762161b021306320b210321063b932b671b49683b45360b2637276b173b153b143b132b160b1b781b261b451b231b03161b02130
private theorem box27970_12_gram75_checked : box27970_12_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram75_run (by decide +kernel)

private def box27970_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram74_right.bind (run row27970Orientation.signs 30 0xb2636372736273b132b1b7817681b261762161b02130b210321073b871b461b360b2637276b173b132b1b7817681b261b451b03161b02130b2103210))).map Grid.toRows)
private def box27970_12_gram76_run0 : Option (Grid 12) := box27970_12_gram76_run0Rows.map Grid.ofRows
private theorem box27970_12_gram76_run0_eq : (box27970_12_gram74_right.bind (run row27970Orientation.signs 30 0xb2636372736273b132b1b7817681b261762161b02130b210321073b871b461b360b2637276b173b132b1b7817681b261b451b03161b02130b2103210)) = box27970_12_gram76_run0 := by decide +kernel

private theorem box27970_12_gram76_run : box27970_12_gram74_right.bind (run row27970Orientation.signs 30 0xb2636372736273b132b1b7817681b261762161b02130b210321073b871b461b360b2637276b173b132b1b7817681b261b451b03161b02130b2103210) = box27970_12_gram76_run0 :=
  box27970_12_gram76_run0_eq

def box27970_12_gram76 : Tree 12 := .close 30 0xb2636372736273b132b1b7817681b261762161b02130b210321073b871b461b360b2637276b173b132b1b7817681b261b451b03161b02130b2103210
private theorem box27970_12_gram76_checked : box27970_12_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram76_run (by decide +kernel)

def box27970_12_gram74 : Tree 12 := .split 80 0x32b1b2612130b210321032b1b2612130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321071b432b1b781b2712130b210321032b1b2712130b210321071b432b1b781b2712130b210321071b4b45343b132b1b781b2712130b210321071b432b1b781b27121b0b21071b461b38193b45343b1b781b27161b021b0b21063b871b491b381b3b45343b1b031 1 11 (37479514370457) box27970_12_gram75 box27970_12_gram76
private theorem box27970_12_gram74_checked : box27970_12_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram70_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram74_run box27970_12_gram74_left_eq box27970_12_gram74_right_eq box27970_12_gram75_checked box27970_12_gram76_checked

def box27970_12_gram70 : Tree 12 := .split 9 0xb781b271819391b3437191b873b1b781b451 3 11 (-83463907873266) box27970_12_gram71 box27970_12_gram74
private theorem box27970_12_gram70_checked : box27970_12_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram70_run box27970_12_gram70_left_eq box27970_12_gram70_right_eq box27970_12_gram71_checked box27970_12_gram74_checked

private def box27970_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram69_right.bind (run row27970Orientation.signs 7 0xb21091b875b4b274b781b451b031))).map Grid.toRows)
private def box27970_12_gram77_run0 : Option (Grid 12) := box27970_12_gram77_run0Rows.map Grid.ofRows
private theorem box27970_12_gram77_run0_eq : (box27970_12_gram69_right.bind (run row27970Orientation.signs 7 0xb21091b875b4b274b781b451b031)) = box27970_12_gram77_run0 := by decide +kernel

private theorem box27970_12_gram77_run : box27970_12_gram69_right.bind (run row27970Orientation.signs 7 0xb21091b875b4b274b781b451b031) = box27970_12_gram77_run0 :=
  box27970_12_gram77_run0_eq

private def box27970_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram77_run0 0 0 3 11 (-83463907873266) false).map Grid.toRows)
private def box27970_12_gram77_left : Option (Grid 12) := box27970_12_gram77_leftRows.map Grid.ofRows
private theorem box27970_12_gram77_left_eq : splitChild? row27970Orientation.signs box27970_12_gram77_run0 0 0 3 11 (-83463907873266) false = box27970_12_gram77_left := by decide +kernel

private def box27970_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram77_run0 0 0 3 11 (-83463907873266) true).map Grid.toRows)
private def box27970_12_gram77_right : Option (Grid 12) := box27970_12_gram77_rightRows.map Grid.ofRows
private theorem box27970_12_gram77_right_eq : splitChild? row27970Orientation.signs box27970_12_gram77_run0 0 0 3 11 (-83463907873266) true = box27970_12_gram77_right := by decide +kernel

private def box27970_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram77_left.bind (run row27970Orientation.signs 32 0x71b4b27475b1b78121b0428771b4b274b781827121b0428771b4b27442b1b7818271428771b4827121b0b78171b4b78171b484b1b78161b881935210a39598b395b391b3504353b143b1b031))).map Grid.toRows)
private def box27970_12_gram78_run0 : Option (Grid 12) := box27970_12_gram78_run0Rows.map Grid.ofRows
private theorem box27970_12_gram78_run0_eq : (box27970_12_gram77_left.bind (run row27970Orientation.signs 32 0x71b4b27475b1b78121b0428771b4b274b781827121b0428771b4b27442b1b7818271428771b4827121b0b78171b4b78171b484b1b78161b881935210a39598b395b391b3504353b143b1b031)) = box27970_12_gram78_run0 := by decide +kernel

private def box27970_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram78_run0.bind (run row27970Orientation.signs 6 0x71b4b27475b1b78121b04287))).map Grid.toRows)
private def box27970_12_gram78_run32 : Option (Grid 12) := box27970_12_gram78_run32Rows.map Grid.ofRows
private theorem box27970_12_gram78_run32_eq : (box27970_12_gram78_run0.bind (run row27970Orientation.signs 6 0x71b4b27475b1b78121b04287)) = box27970_12_gram78_run32 := by decide +kernel

private theorem box27970_12_gram78_run : box27970_12_gram77_left.bind (run row27970Orientation.signs 38 0x71b4b27475b1b78121b0428771b4b274b781827121b0428771b4b27442b1b7818271428771b4827121b0b78171b4b78171b484b1b78161b881935210a39598b395b391b3504353b143b1b031) = box27970_12_gram78_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x71b4b27475b1b78121b0428771b4b274b781827121b0428771b4b27442b1b7818271428771b4827121b0b78171b4b78171b484b1b78161b881935210a39598b395b391b3504353b143b1b031 box27970_12_gram78_run0_eq (box27970_12_gram78_run32_eq)

private def box27970_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram78_run32 0 0 1 11 (59262220142455) false).map Grid.toRows)
private def box27970_12_gram78_left : Option (Grid 12) := box27970_12_gram78_leftRows.map Grid.ofRows
private theorem box27970_12_gram78_left_eq : splitChild? row27970Orientation.signs box27970_12_gram78_run32 0 0 1 11 (59262220142455) false = box27970_12_gram78_left := by decide +kernel

private def box27970_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram78_run32 0 0 1 11 (59262220142455) true).map Grid.toRows)
private def box27970_12_gram78_right : Option (Grid 12) := box27970_12_gram78_rightRows.map Grid.ofRows
private theorem box27970_12_gram78_right_eq : splitChild? row27970Orientation.signs box27970_12_gram78_run32 0 0 1 11 (59262220142455) true = box27970_12_gram78_right := by decide +kernel

private def box27970_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram78_left.bind (run row27970Orientation.signs 32 0x64a364826472637273b142b132b1b7817681b2818271b2618261762161b021b0b210a3b963b9b2a696b471b494b3a253ba43607276b184b153b143b170b1b7815271b451b03161b021b0b2103210))).map Grid.toRows)
private def box27970_12_gram79_run0 : Option (Grid 12) := box27970_12_gram79_run0Rows.map Grid.ofRows
private theorem box27970_12_gram79_run0_eq : (box27970_12_gram78_left.bind (run row27970Orientation.signs 32 0x64a364826472637273b142b132b1b7817681b2818271b2618261762161b021b0b210a3b963b9b2a696b471b494b3a253ba43607276b184b153b143b170b1b7815271b451b03161b021b0b2103210)) = box27970_12_gram79_run0 := by decide +kernel

private def box27970_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram79_run0.bind (run row27970Orientation.signs 7 0x64a364826472637273b142b132b1))).map Grid.toRows)
private def box27970_12_gram79_run32 : Option (Grid 12) := box27970_12_gram79_run32Rows.map Grid.ofRows
private theorem box27970_12_gram79_run32_eq : (box27970_12_gram79_run0.bind (run row27970Orientation.signs 7 0x64a364826472637273b142b132b1)) = box27970_12_gram79_run32 := by decide +kernel

private theorem box27970_12_gram79_run : box27970_12_gram78_left.bind (run row27970Orientation.signs 39 0x64a364826472637273b142b132b1b7817681b2818271b2618261762161b021b0b210a3b963b9b2a696b471b494b3a253ba43607276b184b153b143b170b1b7815271b451b03161b021b0b2103210) = box27970_12_gram79_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x64a364826472637273b142b132b1b7817681b2818271b2618261762161b021b0b210a3b963b9b2a696b471b494b3a253ba43607276b184b153b143b170b1b7815271b451b03161b021b0b2103210 box27970_12_gram79_run0_eq (box27970_12_gram79_run32_eq)

def box27970_12_gram79 : Tree 12 := .close 39 0x64a364826472637273b142b132b1b7817681b2818271b2618261762161b021b0b210a3b963b9b2a696b471b494b3a253ba43607276b184b153b143b170b1b7815271b451b03161b021b0b2103210
private theorem box27970_12_gram79_checked : box27970_12_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram79_run (by decide +kernel)

private def box27970_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram78_right.bind (run row27970Orientation.signs 32 0xa286a8b3ba93a893a253ba43a543a35252b132b1b2818271b261826152b061b021b0b2103210a3b961b8a2b6b2a671b4a253ba4353b143b160b150b1b7815271b451b03161b021b03210))).map Grid.toRows)
private def box27970_12_gram80_run0 : Option (Grid 12) := box27970_12_gram80_run0Rows.map Grid.ofRows
private theorem box27970_12_gram80_run0_eq : (box27970_12_gram78_right.bind (run row27970Orientation.signs 32 0xa286a8b3ba93a893a253ba43a543a35252b132b1b2818271b261826152b061b021b0b2103210a3b961b8a2b6b2a671b4a253ba4353b143b160b150b1b7815271b451b03161b021b03210)) = box27970_12_gram80_run0 := by decide +kernel

private def box27970_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram80_run0.bind (run row27970Orientation.signs 5 0xa286a8b3ba93a893a253))).map Grid.toRows)
private def box27970_12_gram80_run32 : Option (Grid 12) := box27970_12_gram80_run32Rows.map Grid.ofRows
private theorem box27970_12_gram80_run32_eq : (box27970_12_gram80_run0.bind (run row27970Orientation.signs 5 0xa286a8b3ba93a893a253)) = box27970_12_gram80_run32 := by decide +kernel

private theorem box27970_12_gram80_run : box27970_12_gram78_right.bind (run row27970Orientation.signs 37 0xa286a8b3ba93a893a253ba43a543a35252b132b1b2818271b261826152b061b021b0b2103210a3b961b8a2b6b2a671b4a253ba4353b143b160b150b1b7815271b451b03161b021b03210) = box27970_12_gram80_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0xa286a8b3ba93a893a253ba43a543a35252b132b1b2818271b261826152b061b021b0b2103210a3b961b8a2b6b2a671b4a253ba4353b143b160b150b1b7815271b451b03161b021b03210 box27970_12_gram80_run0_eq (box27970_12_gram80_run32_eq)

def box27970_12_gram80 : Tree 12 := .close 37 0xa286a8b3ba93a893a253ba43a543a35252b132b1b2818271b261826152b061b021b0b2103210a3b961b8a2b6b2a671b4a253ba4353b143b160b150b1b7815271b451b03161b021b03210
private theorem box27970_12_gram80_checked : box27970_12_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram80_run (by decide +kernel)

def box27970_12_gram78 : Tree 12 := .split 38 0x71b4b27475b1b78121b0428771b4b274b781827121b0428771b4b27442b1b7818271428771b4827121b0b78171b4b78171b484b1b78161b881935210a39598b395b391b3504353b143b1b031 1 11 (59262220142455) box27970_12_gram79 box27970_12_gram80
private theorem box27970_12_gram78_checked : box27970_12_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram78_run box27970_12_gram78_left_eq box27970_12_gram78_right_eq box27970_12_gram79_checked box27970_12_gram80_checked

private def box27970_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram77_right.bind (run row27970Orientation.signs 20 0x73b8321075b1b2748193928342b1b7818271903121b0b21063b861b8a39595b391b381b353b1b031))).map Grid.toRows)
private def box27970_12_gram81_run0 : Option (Grid 12) := box27970_12_gram81_run0Rows.map Grid.ofRows
private theorem box27970_12_gram81_run0_eq : (box27970_12_gram77_right.bind (run row27970Orientation.signs 20 0x73b8321075b1b2748193928342b1b7818271903121b0b21063b861b8a39595b391b381b353b1b031)) = box27970_12_gram81_run0 := by decide +kernel

private theorem box27970_12_gram81_run : box27970_12_gram77_right.bind (run row27970Orientation.signs 20 0x73b8321075b1b2748193928342b1b7818271903121b0b21063b861b8a39595b391b381b353b1b031) = box27970_12_gram81_run0 :=
  box27970_12_gram81_run0_eq

private def box27970_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram81_run0 0 0 1 11 (59262220142455) false).map Grid.toRows)
private def box27970_12_gram81_left : Option (Grid 12) := box27970_12_gram81_leftRows.map Grid.ofRows
private theorem box27970_12_gram81_left_eq : splitChild? row27970Orientation.signs box27970_12_gram81_run0 0 0 1 11 (59262220142455) false = box27970_12_gram81_left := by decide +kernel

private def box27970_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram81_run0 0 0 1 11 (59262220142455) true).map Grid.toRows)
private def box27970_12_gram81_right : Option (Grid 12) := box27970_12_gram81_rightRows.map Grid.ofRows
private theorem box27970_12_gram81_right_eq : splitChild? row27970Orientation.signs box27970_12_gram81_run0 0 0 1 11 (59262220142455) true = box27970_12_gram81_right := by decide +kernel

private def box27970_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram81_left.bind (run row27970Orientation.signs 32 0x52b352a3b2636372a35232b176815271b261762161b021b0b2103210a3b952a9a2b692b696b471b4b274735495b394b3a253ba4376b175b153b143b152b142b1b781b2815271b4519231b03121b0b210))).map Grid.toRows)
private def box27970_12_gram82_run0 : Option (Grid 12) := box27970_12_gram82_run0Rows.map Grid.ofRows
private theorem box27970_12_gram82_run0_eq : (box27970_12_gram81_left.bind (run row27970Orientation.signs 32 0x52b352a3b2636372a35232b176815271b261762161b021b0b2103210a3b952a9a2b692b696b471b4b274735495b394b3a253ba4376b175b153b143b152b142b1b781b2815271b4519231b03121b0b210)) = box27970_12_gram82_run0 := by decide +kernel

private def box27970_12_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram82_run0.bind (run row27970Orientation.signs 8 0x52b352a3b2636372a35232b176815271))).map Grid.toRows)
private def box27970_12_gram82_run32 : Option (Grid 12) := box27970_12_gram82_run32Rows.map Grid.ofRows
private theorem box27970_12_gram82_run32_eq : (box27970_12_gram82_run0.bind (run row27970Orientation.signs 8 0x52b352a3b2636372a35232b176815271)) = box27970_12_gram82_run32 := by decide +kernel

private theorem box27970_12_gram82_run : box27970_12_gram81_left.bind (run row27970Orientation.signs 40 0x52b352a3b2636372a35232b176815271b261762161b021b0b2103210a3b952a9a2b692b696b471b4b274735495b394b3a253ba4376b175b153b143b152b142b1b781b2815271b4519231b03121b0b210) = box27970_12_gram82_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x52b352a3b2636372a35232b176815271b261762161b021b0b2103210a3b952a9a2b692b696b471b4b274735495b394b3a253ba4376b175b153b143b152b142b1b781b2815271b4519231b03121b0b210 box27970_12_gram82_run0_eq (box27970_12_gram82_run32_eq)

def box27970_12_gram82 : Tree 12 := .close 40 0x52b352a3b2636372a35232b176815271b261762161b021b0b2103210a3b952a9a2b692b696b471b4b274735495b394b3a253ba4376b175b153b143b152b142b1b781b2815271b4519231b03121b0b210
private theorem box27970_12_gram82_checked : box27970_12_gram82.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram82_run (by decide +kernel)

private def box27970_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram81_right.bind (run row27970Orientation.signs 25 0xa53252b1b26161b021b05290b210a3b961b8a2b692b696b4b274527494b3ba4375b143b142b150b1b781b281b4519231b031))).map Grid.toRows)
private def box27970_12_gram83_run0 : Option (Grid 12) := box27970_12_gram83_run0Rows.map Grid.ofRows
private theorem box27970_12_gram83_run0_eq : (box27970_12_gram81_right.bind (run row27970Orientation.signs 25 0xa53252b1b26161b021b05290b210a3b961b8a2b692b696b4b274527494b3ba4375b143b142b150b1b781b281b4519231b031)) = box27970_12_gram83_run0 := by decide +kernel

private theorem box27970_12_gram83_run : box27970_12_gram81_right.bind (run row27970Orientation.signs 25 0xa53252b1b26161b021b05290b210a3b961b8a2b692b696b4b274527494b3ba4375b143b142b150b1b781b281b4519231b031) = box27970_12_gram83_run0 :=
  box27970_12_gram83_run0_eq

def box27970_12_gram83 : Tree 12 := .close 25 0xa53252b1b26161b021b05290b210a3b961b8a2b692b696b4b274527494b3ba4375b143b142b150b1b781b281b4519231b031
private theorem box27970_12_gram83_checked : box27970_12_gram83.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram83_run (by decide +kernel)

def box27970_12_gram81 : Tree 12 := .split 20 0x73b8321075b1b2748193928342b1b7818271903121b0b21063b861b8a39595b391b381b353b1b031 1 11 (59262220142455) box27970_12_gram82 box27970_12_gram83
private theorem box27970_12_gram81_checked : box27970_12_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram77_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram81_run box27970_12_gram81_left_eq box27970_12_gram81_right_eq box27970_12_gram82_checked box27970_12_gram83_checked

def box27970_12_gram77 : Tree 12 := .split 7 0xb21091b875b4b274b781b451b031 3 11 (-83463907873266) box27970_12_gram78 box27970_12_gram81
private theorem box27970_12_gram77_checked : box27970_12_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram77_run box27970_12_gram77_left_eq box27970_12_gram77_right_eq box27970_12_gram78_checked box27970_12_gram81_checked

def box27970_12_gram69 : Tree 12 := .split 3 0x63b898b3b093 1 11 (48370867256456) box27970_12_gram70 box27970_12_gram77
theorem box27970_12_gram69_checked : box27970_12_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram69_run box27970_12_gram69_left_eq box27970_12_gram69_right_eq box27970_12_gram70_checked box27970_12_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
