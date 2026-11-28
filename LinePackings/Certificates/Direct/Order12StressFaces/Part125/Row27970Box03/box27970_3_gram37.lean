module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box03.Bounds

/-! # Gram checks for row 27970 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram1_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
private def box27970_3_gram37_run0 : Option (Grid 12) := box27970_3_gram37_run0Rows.map Grid.ofRows
private theorem box27970_3_gram37_run0_eq : (box27970_3_gram1_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_3_gram37_run0 := by decide +kernel

private theorem box27970_3_gram37_run : box27970_3_gram1_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_3_gram37_run0 :=
  box27970_3_gram37_run0_eq

private def box27970_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram37_run0 0 0 3 11 (-63937605559043) false).map Grid.toRows)
private def box27970_3_gram37_left : Option (Grid 12) := box27970_3_gram37_leftRows.map Grid.ofRows
private theorem box27970_3_gram37_left_eq : splitChild? row27970Orientation.signs box27970_3_gram37_run0 0 0 3 11 (-63937605559043) false = box27970_3_gram37_left := by decide +kernel

private def box27970_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram37_run0 0 0 3 11 (-63937605559043) true).map Grid.toRows)
private def box27970_3_gram37_right : Option (Grid 12) := box27970_3_gram37_rightRows.map Grid.ofRows
private theorem box27970_3_gram37_right_eq : splitChild? row27970Orientation.signs box27970_3_gram37_run0 0 0 3 11 (-63937605559043) true = box27970_3_gram37_right := by decide +kernel

private theorem box27970_3_gram38_run : box27970_3_gram37_left.bind (run row27970Orientation.signs 0 0x0) = box27970_3_gram37_left :=
  run_from_zero row27970Orientation.signs 0 box27970_3_gram37_left

private def box27970_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram37_left 0 0 1 11 (63937605559042) false).map Grid.toRows)
private def box27970_3_gram38_left : Option (Grid 12) := box27970_3_gram38_leftRows.map Grid.ofRows
private theorem box27970_3_gram38_left_eq : splitChild? row27970Orientation.signs box27970_3_gram37_left 0 0 1 11 (63937605559042) false = box27970_3_gram38_left := by decide +kernel

private def box27970_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram37_left 0 0 1 11 (63937605559042) true).map Grid.toRows)
private def box27970_3_gram38_right : Option (Grid 12) := box27970_3_gram38_rightRows.map Grid.ofRows
private theorem box27970_3_gram38_right_eq : splitChild? row27970Orientation.signs box27970_3_gram37_left 0 0 1 11 (63937605559042) true = box27970_3_gram38_right := by decide +kernel

private def box27970_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram38_left.bind (run row27970Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27970_3_gram39_run0 : Option (Grid 12) := box27970_3_gram39_run0Rows.map Grid.ofRows
private theorem box27970_3_gram39_run0_eq : (box27970_3_gram38_left.bind (run row27970Orientation.signs 1 0xb781)) = box27970_3_gram39_run0 := by decide +kernel

private theorem box27970_3_gram39_run : box27970_3_gram38_left.bind (run row27970Orientation.signs 1 0xb781) = box27970_3_gram39_run0 :=
  box27970_3_gram39_run0_eq

private def box27970_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram39_run0 0 0 3 11 (-87492275760244) false).map Grid.toRows)
private def box27970_3_gram39_left : Option (Grid 12) := box27970_3_gram39_leftRows.map Grid.ofRows
private theorem box27970_3_gram39_left_eq : splitChild? row27970Orientation.signs box27970_3_gram39_run0 0 0 3 11 (-87492275760244) false = box27970_3_gram39_left := by decide +kernel

private def box27970_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram39_run0 0 0 3 11 (-87492275760244) true).map Grid.toRows)
private def box27970_3_gram39_right : Option (Grid 12) := box27970_3_gram39_rightRows.map Grid.ofRows
private theorem box27970_3_gram39_right_eq : splitChild? row27970Orientation.signs box27970_3_gram39_run0 0 0 3 11 (-87492275760244) true = box27970_3_gram39_right := by decide +kernel

private def box27970_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram39_left.bind (run row27970Orientation.signs 5 0x437173b891b898b3ba53))).map Grid.toRows)
private def box27970_3_gram40_run0 : Option (Grid 12) := box27970_3_gram40_run0Rows.map Grid.ofRows
private theorem box27970_3_gram40_run0_eq : (box27970_3_gram39_left.bind (run row27970Orientation.signs 5 0x437173b891b898b3ba53)) = box27970_3_gram40_run0 := by decide +kernel

private theorem box27970_3_gram40_run : box27970_3_gram39_left.bind (run row27970Orientation.signs 5 0x437173b891b898b3ba53) = box27970_3_gram40_run0 :=
  box27970_3_gram40_run0_eq

private def box27970_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram40_run0 0 0 1 11 (40382935357842) false).map Grid.toRows)
private def box27970_3_gram40_left : Option (Grid 12) := box27970_3_gram40_leftRows.map Grid.ofRows
private theorem box27970_3_gram40_left_eq : splitChild? row27970Orientation.signs box27970_3_gram40_run0 0 0 1 11 (40382935357842) false = box27970_3_gram40_left := by decide +kernel

private def box27970_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram40_run0 0 0 1 11 (40382935357842) true).map Grid.toRows)
private def box27970_3_gram40_right : Option (Grid 12) := box27970_3_gram40_rightRows.map Grid.ofRows
private theorem box27970_3_gram40_right_eq : splitChild? row27970Orientation.signs box27970_3_gram40_run0 0 0 1 11 (40382935357842) true = box27970_3_gram40_right := by decide +kernel

private def box27970_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram40_left.bind (run row27970Orientation.signs 32 0x6543635243b15261654165a064a02160643061306120321063b960a9a0b69683a043607263b170b1b781768161b021b071b4b453607243b170b1b781768161b063b961b896b471b48193b4539453607243b170b1b781768161b0521061b843b7a09591b381b373b150b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram41_run0 : Option (Grid 12) := box27970_3_gram41_run0Rows.map Grid.ofRows
private theorem box27970_3_gram41_run0_eq : (box27970_3_gram40_left.bind (run row27970Orientation.signs 32 0x6543635243b15261654165a064a02160643061306120321063b960a9a0b69683a043607263b170b1b781768161b021b071b4b453607243b170b1b781768161b063b961b896b471b48193b4539453607243b170b1b781768161b0521061b843b7a09591b381b373b150b1b781b451b031)) = box27970_3_gram41_run0 := by decide +kernel

private def box27970_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram41_run0.bind (run row27970Orientation.signs 24 0x6543635243b15261654165a064a02160643061306120321063b960a9a0b69683a043607263b170b1b781768161b021b0))).map Grid.toRows)
private def box27970_3_gram41_run32 : Option (Grid 12) := box27970_3_gram41_run32Rows.map Grid.ofRows
private theorem box27970_3_gram41_run32_eq : (box27970_3_gram41_run0.bind (run row27970Orientation.signs 24 0x6543635243b15261654165a064a02160643061306120321063b960a9a0b69683a043607263b170b1b781768161b021b0)) = box27970_3_gram41_run32 := by decide +kernel

private theorem box27970_3_gram41_run : box27970_3_gram40_left.bind (run row27970Orientation.signs 56 0x6543635243b15261654165a064a02160643061306120321063b960a9a0b69683a043607263b170b1b781768161b021b071b4b453607243b170b1b781768161b063b961b896b471b48193b4539453607243b170b1b781768161b0521061b843b7a09591b381b373b150b1b781b451b031) = box27970_3_gram41_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0x6543635243b15261654165a064a02160643061306120321063b960a9a0b69683a043607263b170b1b781768161b021b071b4b453607243b170b1b781768161b063b961b896b471b48193b4539453607243b170b1b781768161b0521061b843b7a09591b381b373b150b1b781b451b031 box27970_3_gram41_run0_eq (box27970_3_gram41_run32_eq)

def box27970_3_gram41 : Tree 12 := .close 56 0x6543635243b15261654165a064a02160643061306120321063b960a9a0b69683a043607263b170b1b781768161b021b071b4b453607243b170b1b781768161b063b961b896b471b48193b4539453607243b170b1b781768161b0521061b843b7a09591b381b373b150b1b781b451b031
private theorem box27970_3_gram41_checked : box27970_3_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram41_run (by decide +kernel)

private def box27970_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram40_right.bind (run row27970Orientation.signs 32 0x108661b565a380636372607276b173b170b1b781768161b0a3b971b4ba43607270b1b781768161b0a3b971b480b48193ba43b781b03163b973b861b896b494b391b381b3b04343b1b781b451))).map Grid.toRows)
private def box27970_3_gram42_run0 : Option (Grid 12) := box27970_3_gram42_run0Rows.map Grid.ofRows
private theorem box27970_3_gram42_run0_eq : (box27970_3_gram40_right.bind (run row27970Orientation.signs 32 0x108661b565a380636372607276b173b170b1b781768161b0a3b971b4ba43607270b1b781768161b0a3b971b480b48193ba43b781b03163b973b861b896b494b391b381b3b04343b1b781b451)) = box27970_3_gram42_run0 := by decide +kernel

private def box27970_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram42_run0.bind (run row27970Orientation.signs 6 0x108661b565a3806363726072))).map Grid.toRows)
private def box27970_3_gram42_run32 : Option (Grid 12) := box27970_3_gram42_run32Rows.map Grid.ofRows
private theorem box27970_3_gram42_run32_eq : (box27970_3_gram42_run0.bind (run row27970Orientation.signs 6 0x108661b565a3806363726072)) = box27970_3_gram42_run32 := by decide +kernel

private theorem box27970_3_gram42_run : box27970_3_gram40_right.bind (run row27970Orientation.signs 38 0x108661b565a380636372607276b173b170b1b781768161b0a3b971b4ba43607270b1b781768161b0a3b971b480b48193ba43b781b03163b973b861b896b494b391b381b3b04343b1b781b451) = box27970_3_gram42_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x108661b565a380636372607276b173b170b1b781768161b0a3b971b4ba43607270b1b781768161b0a3b971b480b48193ba43b781b03163b973b861b896b494b391b381b3b04343b1b781b451 box27970_3_gram42_run0_eq (box27970_3_gram42_run32_eq)

def box27970_3_gram42 : Tree 12 := .close 38 0x108661b565a380636372607276b173b170b1b781768161b0a3b971b4ba43607270b1b781768161b0a3b971b480b48193ba43b781b03163b973b861b896b494b391b381b3b04343b1b781b451
private theorem box27970_3_gram42_checked : box27970_3_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram42_run (by decide +kernel)

def box27970_3_gram40 : Tree 12 := .split 5 0x437173b891b898b3ba53 1 11 (40382935357842) box27970_3_gram41 box27970_3_gram42
private theorem box27970_3_gram40_checked : box27970_3_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram40_run box27970_3_gram40_left_eq box27970_3_gram40_right_eq box27970_3_gram41_checked box27970_3_gram42_checked

private def box27970_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram39_right.bind (run row27970Orientation.signs 7 0x437173b161b8819391b391b898b3))).map Grid.toRows)
private def box27970_3_gram43_run0 : Option (Grid 12) := box27970_3_gram43_run0Rows.map Grid.ofRows
private theorem box27970_3_gram43_run0_eq : (box27970_3_gram39_right.bind (run row27970Orientation.signs 7 0x437173b161b8819391b391b898b3)) = box27970_3_gram43_run0 := by decide +kernel

private theorem box27970_3_gram43_run : box27970_3_gram39_right.bind (run row27970Orientation.signs 7 0x437173b161b8819391b391b898b3) = box27970_3_gram43_run0 :=
  box27970_3_gram43_run0_eq

private def box27970_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram43_run0 0 0 1 11 (40382935357842) false).map Grid.toRows)
private def box27970_3_gram43_left : Option (Grid 12) := box27970_3_gram43_leftRows.map Grid.ofRows
private theorem box27970_3_gram43_left_eq : splitChild? row27970Orientation.signs box27970_3_gram43_run0 0 0 1 11 (40382935357842) false = box27970_3_gram43_left := by decide +kernel

private def box27970_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram43_run0 0 0 1 11 (40382935357842) true).map Grid.toRows)
private def box27970_3_gram43_right : Option (Grid 12) := box27970_3_gram43_rightRows.map Grid.ofRows
private theorem box27970_3_gram43_right_eq : splitChild? row27970Orientation.signs box27970_3_gram43_run0 0 0 1 11 (40382935357842) true = box27970_3_gram43_right := by decide +kernel

private def box27970_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram43_left.bind (run row27970Orientation.signs 32 0x827182a02130a8b932a8a2b6a0b680a632a571b4ba436072b7817681827161b02180a820b2103210a8b9a2b6a0b671b470b4b453ba43a043607243b170b1b78176818271405161b021b0b210521071b4b45343b180b150b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram44_run0 : Option (Grid 12) := box27970_3_gram44_run0Rows.map Grid.ofRows
private theorem box27970_3_gram44_run0_eq : (box27970_3_gram43_left.bind (run row27970Orientation.signs 32 0x827182a02130a8b932a8a2b6a0b680a632a571b4ba436072b7817681827161b02180a820b2103210a8b9a2b6a0b671b470b4b453ba43a043607243b170b1b78176818271405161b021b0b210521071b4b45343b180b150b1b781b451b031)) = box27970_3_gram44_run0 := by decide +kernel

private def box27970_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram44_run0.bind (run row27970Orientation.signs 15 0x827182a02130a8b932a8a2b6a0b680a632a571b4ba436072b78176818271))).map Grid.toRows)
private def box27970_3_gram44_run32 : Option (Grid 12) := box27970_3_gram44_run32Rows.map Grid.ofRows
private theorem box27970_3_gram44_run32_eq : (box27970_3_gram44_run0.bind (run row27970Orientation.signs 15 0x827182a02130a8b932a8a2b6a0b680a632a571b4ba436072b78176818271)) = box27970_3_gram44_run32 := by decide +kernel

private theorem box27970_3_gram44_run : box27970_3_gram43_left.bind (run row27970Orientation.signs 47 0x827182a02130a8b932a8a2b6a0b680a632a571b4ba436072b7817681827161b02180a820b2103210a8b9a2b6a0b671b470b4b453ba43a043607243b170b1b78176818271405161b021b0b210521071b4b45343b180b150b1b781b451b031) = box27970_3_gram44_run32 :=
  run_from_eq row27970Orientation.signs 32 15 0x827182a02130a8b932a8a2b6a0b680a632a571b4ba436072b7817681827161b02180a820b2103210a8b9a2b6a0b671b470b4b453ba43a043607243b170b1b78176818271405161b021b0b210521071b4b45343b180b150b1b781b451b031 box27970_3_gram44_run0_eq (box27970_3_gram44_run32_eq)

def box27970_3_gram44 : Tree 12 := .close 47 0x827182a02130a8b932a8a2b6a0b680a632a571b4ba436072b7817681827161b02180a820b2103210a8b9a2b6a0b671b470b4b453ba43a043607243b170b1b78176818271405161b021b0b210521071b4b45343b180b150b1b781b451b031
private theorem box27970_3_gram44_checked : box27970_3_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram43_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram44_run (by decide +kernel)

private def box27970_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram43_right.bind (run row27970Orientation.signs 16 0x205452a342a33210a3b9a2b6ba4321b0b2105210a3b9ba4343b150b1b451b031))).map Grid.toRows)
private def box27970_3_gram45_run0 : Option (Grid 12) := box27970_3_gram45_run0Rows.map Grid.ofRows
private theorem box27970_3_gram45_run0_eq : (box27970_3_gram43_right.bind (run row27970Orientation.signs 16 0x205452a342a33210a3b9a2b6ba4321b0b2105210a3b9ba4343b150b1b451b031)) = box27970_3_gram45_run0 := by decide +kernel

private theorem box27970_3_gram45_run : box27970_3_gram43_right.bind (run row27970Orientation.signs 16 0x205452a342a33210a3b9a2b6ba4321b0b2105210a3b9ba4343b150b1b451b031) = box27970_3_gram45_run0 :=
  box27970_3_gram45_run0_eq

def box27970_3_gram45 : Tree 12 := .close 16 0x205452a342a33210a3b9a2b6ba4321b0b2105210a3b9ba4343b150b1b451b031
private theorem box27970_3_gram45_checked : box27970_3_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram45_run (by decide +kernel)

def box27970_3_gram43 : Tree 12 := .split 7 0x437173b161b8819391b391b898b3 1 11 (40382935357842) box27970_3_gram44 box27970_3_gram45
private theorem box27970_3_gram43_checked : box27970_3_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram43_run box27970_3_gram43_left_eq box27970_3_gram43_right_eq box27970_3_gram44_checked box27970_3_gram45_checked

def box27970_3_gram39 : Tree 12 := .split 1 0xb781 3 11 (-87492275760244) box27970_3_gram40 box27970_3_gram43
private theorem box27970_3_gram39_checked : box27970_3_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram39_run box27970_3_gram39_left_eq box27970_3_gram39_right_eq box27970_3_gram40_checked box27970_3_gram43_checked

private def box27970_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram38_right.bind (run row27970Orientation.signs 2 0x75b4b451))).map Grid.toRows)
private def box27970_3_gram46_run0 : Option (Grid 12) := box27970_3_gram46_run0Rows.map Grid.ofRows
private theorem box27970_3_gram46_run0_eq : (box27970_3_gram38_right.bind (run row27970Orientation.signs 2 0x75b4b451)) = box27970_3_gram46_run0 := by decide +kernel

private theorem box27970_3_gram46_run : box27970_3_gram38_right.bind (run row27970Orientation.signs 2 0x75b4b451) = box27970_3_gram46_run0 :=
  box27970_3_gram46_run0_eq

private def box27970_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram46_run0 0 0 1 11 (87492275760242) false).map Grid.toRows)
private def box27970_3_gram46_left : Option (Grid 12) := box27970_3_gram46_leftRows.map Grid.ofRows
private theorem box27970_3_gram46_left_eq : splitChild? row27970Orientation.signs box27970_3_gram46_run0 0 0 1 11 (87492275760242) false = box27970_3_gram46_left := by decide +kernel

private def box27970_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram46_run0 0 0 1 11 (87492275760242) true).map Grid.toRows)
private def box27970_3_gram46_right : Option (Grid 12) := box27970_3_gram46_rightRows.map Grid.ofRows
private theorem box27970_3_gram46_right_eq : splitChild? row27970Orientation.signs box27970_3_gram46_run0 0 0 1 11 (87492275760242) true = box27970_3_gram46_right := by decide +kernel

private def box27970_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram46_left.bind (run row27970Orientation.signs 5 0xb27475b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram47_run0 : Option (Grid 12) := box27970_3_gram47_run0Rows.map Grid.ofRows
private theorem box27970_3_gram47_run0_eq : (box27970_3_gram46_left.bind (run row27970Orientation.signs 5 0xb27475b1b781b451b031)) = box27970_3_gram47_run0 := by decide +kernel

private theorem box27970_3_gram47_run : box27970_3_gram46_left.bind (run row27970Orientation.signs 5 0xb27475b1b781b451b031) = box27970_3_gram47_run0 :=
  box27970_3_gram47_run0_eq

private def box27970_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram47_run0 0 0 3 11 (-87492275760244) false).map Grid.toRows)
private def box27970_3_gram47_left : Option (Grid 12) := box27970_3_gram47_leftRows.map Grid.ofRows
private theorem box27970_3_gram47_left_eq : splitChild? row27970Orientation.signs box27970_3_gram47_run0 0 0 3 11 (-87492275760244) false = box27970_3_gram47_left := by decide +kernel

private def box27970_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram47_run0 0 0 3 11 (-87492275760244) true).map Grid.toRows)
private def box27970_3_gram47_right : Option (Grid 12) := box27970_3_gram47_rightRows.map Grid.ofRows
private theorem box27970_3_gram47_right_eq : splitChild? row27970Orientation.signs box27970_3_gram47_run0 0 0 3 11 (-87492275760244) true = box27970_3_gram47_right := by decide +kernel

private def box27970_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram47_left.bind (run row27970Orientation.signs 4 0xb04343b143b898b3))).map Grid.toRows)
private def box27970_3_gram48_run0 : Option (Grid 12) := box27970_3_gram48_run0Rows.map Grid.ofRows
private theorem box27970_3_gram48_run0_eq : (box27970_3_gram47_left.bind (run row27970Orientation.signs 4 0xb04343b143b898b3)) = box27970_3_gram48_run0 := by decide +kernel

private theorem box27970_3_gram48_run : box27970_3_gram47_left.bind (run row27970Orientation.signs 4 0xb04343b143b898b3) = box27970_3_gram48_run0 :=
  box27970_3_gram48_run0_eq

private def box27970_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram48_run0 0 0 1 11 (75714940659642) false).map Grid.toRows)
private def box27970_3_gram48_left : Option (Grid 12) := box27970_3_gram48_leftRows.map Grid.ofRows
private theorem box27970_3_gram48_left_eq : splitChild? row27970Orientation.signs box27970_3_gram48_run0 0 0 1 11 (75714940659642) false = box27970_3_gram48_left := by decide +kernel

private def box27970_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram48_run0 0 0 1 11 (75714940659642) true).map Grid.toRows)
private def box27970_3_gram48_right : Option (Grid 12) := box27970_3_gram48_rightRows.map Grid.ofRows
private theorem box27970_3_gram48_right_eq : splitChild? row27970Orientation.signs box27970_3_gram48_run0 0 0 1 11 (75714940659642) true = box27970_3_gram48_right := by decide +kernel

private def box27970_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram48_left.bind (run row27970Orientation.signs 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253a143b781527121b05210a3b975b4b27481b3ba4353b143b150b1b451b031))).map Grid.toRows)
private def box27970_3_gram49_run0 : Option (Grid 12) := box27970_3_gram49_run0Rows.map Grid.ofRows
private theorem box27970_3_gram49_run0_eq : (box27970_3_gram48_left.bind (run row27970Orientation.signs 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253a143b781527121b05210a3b975b4b27481b3ba4353b143b150b1b451b031)) = box27970_3_gram49_run0 := by decide +kernel

private theorem box27970_3_gram49_run : box27970_3_gram48_left.bind (run row27970Orientation.signs 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253a143b781527121b05210a3b975b4b27481b3ba4353b143b150b1b451b031) = box27970_3_gram49_run0 :=
  box27970_3_gram49_run0_eq

def box27970_3_gram49 : Tree 12 := .close 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253a143b781527121b05210a3b975b4b27481b3ba4353b143b150b1b451b031
private theorem box27970_3_gram49_checked : box27970_3_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram49_run (by decide +kernel)

private def box27970_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram48_right.bind (run row27970Orientation.signs 32 0xa532325032b952a9a2b692a55274a25352b142b19281b271827121b0321092b6b2a671b4ba53a25352b152b021b092303210b2a6a395ba53a2539053b78152717541534121b091b8a39571b4b27491b381b353b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_3_gram50_run0 : Option (Grid 12) := box27970_3_gram50_run0Rows.map Grid.ofRows
private theorem box27970_3_gram50_run0_eq : (box27970_3_gram48_right.bind (run row27970Orientation.signs 32 0xa532325032b952a9a2b692a55274a25352b142b19281b271827121b0321092b6b2a671b4ba53a25352b152b021b092303210b2a6a395ba53a2539053b78152717541534121b091b8a39571b4b27491b381b353b143b152b150b1b781b451b031)) = box27970_3_gram50_run0 := by decide +kernel

private def box27970_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram50_run0.bind (run row27970Orientation.signs 16 0xa532325032b952a9a2b692a55274a25352b142b19281b271827121b0321092b6))).map Grid.toRows)
private def box27970_3_gram50_run32 : Option (Grid 12) := box27970_3_gram50_run32Rows.map Grid.ofRows
private theorem box27970_3_gram50_run32_eq : (box27970_3_gram50_run0.bind (run row27970Orientation.signs 16 0xa532325032b952a9a2b692a55274a25352b142b19281b271827121b0321092b6)) = box27970_3_gram50_run32 := by decide +kernel

private theorem box27970_3_gram50_run : box27970_3_gram48_right.bind (run row27970Orientation.signs 48 0xa532325032b952a9a2b692a55274a25352b142b19281b271827121b0321092b6b2a671b4ba53a25352b152b021b092303210b2a6a395ba53a2539053b78152717541534121b091b8a39571b4b27491b381b353b143b152b150b1b781b451b031) = box27970_3_gram50_run32 :=
  run_from_eq row27970Orientation.signs 32 16 0xa532325032b952a9a2b692a55274a25352b142b19281b271827121b0321092b6b2a671b4ba53a25352b152b021b092303210b2a6a395ba53a2539053b78152717541534121b091b8a39571b4b27491b381b353b143b152b150b1b781b451b031 box27970_3_gram50_run0_eq (box27970_3_gram50_run32_eq)

def box27970_3_gram50 : Tree 12 := .close 48 0xa532325032b952a9a2b692a55274a25352b142b19281b271827121b0321092b6b2a671b4ba53a25352b152b021b092303210b2a6a395ba53a2539053b78152717541534121b091b8a39571b4b27491b381b353b143b152b150b1b781b451b031
private theorem box27970_3_gram50_checked : box27970_3_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram50_run (by decide +kernel)

def box27970_3_gram48 : Tree 12 := .split 4 0xb04343b143b898b3 1 11 (75714940659642) box27970_3_gram49 box27970_3_gram50
private theorem box27970_3_gram48_checked : box27970_3_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram48_run box27970_3_gram48_left_eq box27970_3_gram48_right_eq box27970_3_gram49_checked box27970_3_gram50_checked

private def box27970_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram47_right.bind (run row27970Orientation.signs 31 0x321021b7b2a632a552b3a25352b021b03210a3b9a2b6b2a6a25352b021b0b210b2a6a253ba4350b1b7815271b03121b05210a39581b3b043504353b143b1))).map Grid.toRows)
private def box27970_3_gram51_run0 : Option (Grid 12) := box27970_3_gram51_run0Rows.map Grid.ofRows
private theorem box27970_3_gram51_run0_eq : (box27970_3_gram47_right.bind (run row27970Orientation.signs 31 0x321021b7b2a632a552b3a25352b021b03210a3b9a2b6b2a6a25352b021b0b210b2a6a253ba4350b1b7815271b03121b05210a39581b3b043504353b143b1)) = box27970_3_gram51_run0 := by decide +kernel

private theorem box27970_3_gram51_run : box27970_3_gram47_right.bind (run row27970Orientation.signs 31 0x321021b7b2a632a552b3a25352b021b03210a3b9a2b6b2a6a25352b021b0b210b2a6a253ba4350b1b7815271b03121b05210a39581b3b043504353b143b1) = box27970_3_gram51_run0 :=
  box27970_3_gram51_run0_eq

def box27970_3_gram51 : Tree 12 := .close 31 0x321021b7b2a632a552b3a25352b021b03210a3b9a2b6b2a6a25352b021b0b210b2a6a253ba4350b1b7815271b03121b05210a39581b3b043504353b143b1
private theorem box27970_3_gram51_checked : box27970_3_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram51_run (by decide +kernel)

def box27970_3_gram47 : Tree 12 := .split 5 0xb27475b1b781b451b031 3 11 (-87492275760244) box27970_3_gram48 box27970_3_gram51
private theorem box27970_3_gram47_checked : box27970_3_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram47_run box27970_3_gram47_left_eq box27970_3_gram47_right_eq box27970_3_gram48_checked box27970_3_gram51_checked

private def box27970_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram46_right.bind (run row27970Orientation.signs 19 0x71b4b154b781b45171b4b154b451b154b781b451b154b45171b4b154b45175b4b154b781b451))).map Grid.toRows)
private def box27970_3_gram52_run0 : Option (Grid 12) := box27970_3_gram52_run0Rows.map Grid.ofRows
private theorem box27970_3_gram52_run0_eq : (box27970_3_gram46_right.bind (run row27970Orientation.signs 19 0x71b4b154b781b45171b4b154b451b154b781b451b154b45171b4b154b45175b4b154b781b451)) = box27970_3_gram52_run0 := by decide +kernel

private theorem box27970_3_gram52_run : box27970_3_gram46_right.bind (run row27970Orientation.signs 19 0x71b4b154b781b45171b4b154b451b154b781b451b154b45171b4b154b45175b4b154b781b451) = box27970_3_gram52_run0 :=
  box27970_3_gram52_run0_eq

private def box27970_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram52_run0 0 0 3 11 (-87492275760244) false).map Grid.toRows)
private def box27970_3_gram52_left : Option (Grid 12) := box27970_3_gram52_leftRows.map Grid.ofRows
private theorem box27970_3_gram52_left_eq : splitChild? row27970Orientation.signs box27970_3_gram52_run0 0 0 3 11 (-87492275760244) false = box27970_3_gram52_left := by decide +kernel

private def box27970_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram52_run0 0 0 3 11 (-87492275760244) true).map Grid.toRows)
private def box27970_3_gram52_right : Option (Grid 12) := box27970_3_gram52_rightRows.map Grid.ofRows
private theorem box27970_3_gram52_right_eq : splitChild? row27970Orientation.signs box27970_3_gram52_run0 0 0 3 11 (-87492275760244) true = box27970_3_gram52_right := by decide +kernel

private def box27970_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram52_left.bind (run row27970Orientation.signs 5 0x43b884b1b4517541b041))).map Grid.toRows)
private def box27970_3_gram53_run0 : Option (Grid 12) := box27970_3_gram53_run0Rows.map Grid.ofRows
private theorem box27970_3_gram53_run0_eq : (box27970_3_gram52_left.bind (run row27970Orientation.signs 5 0x43b884b1b4517541b041)) = box27970_3_gram53_run0 := by decide +kernel

private theorem box27970_3_gram53_run : box27970_3_gram52_left.bind (run row27970Orientation.signs 5 0x43b884b1b4517541b041) = box27970_3_gram53_run0 :=
  box27970_3_gram53_run0_eq

private def box27970_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram53_run0 0 0 3 11 (-99269610860844) false).map Grid.toRows)
private def box27970_3_gram53_left : Option (Grid 12) := box27970_3_gram53_leftRows.map Grid.ofRows
private theorem box27970_3_gram53_left_eq : splitChild? row27970Orientation.signs box27970_3_gram53_run0 0 0 3 11 (-99269610860844) false = box27970_3_gram53_left := by decide +kernel

private def box27970_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram53_run0 0 0 3 11 (-99269610860844) true).map Grid.toRows)
private def box27970_3_gram53_right : Option (Grid 12) := box27970_3_gram53_rightRows.map Grid.ofRows
private theorem box27970_3_gram53_right_eq : splitChild? row27970Orientation.signs box27970_3_gram53_run0 0 0 3 11 (-99269610860844) true = box27970_3_gram53_right := by decide +kernel

private def box27970_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram53_left.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a385939083ba53a753a253b05350b1809163b9a39595b385b3a8938593a193968391835273b0535341403163b973b843b896b463b498b352b391b343b150b1b031))).map Grid.toRows)
private def box27970_3_gram54_run0 : Option (Grid 12) := box27970_3_gram54_run0Rows.map Grid.ofRows
private theorem box27970_3_gram54_run0_eq : (box27970_3_gram53_left.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a385939083ba53a753a253b05350b1809163b9a39595b385b3a8938593a193968391835273b0535341403163b973b843b896b463b498b352b391b343b150b1b031)) = box27970_3_gram54_run0 := by decide +kernel

private def box27970_3_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram54_run0.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a3))).map Grid.toRows)
private def box27970_3_gram54_run32 : Option (Grid 12) := box27970_3_gram54_run32Rows.map Grid.ofRows
private theorem box27970_3_gram54_run32_eq : (box27970_3_gram54_run0.bind (run row27970Orientation.signs 32 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a3)) = box27970_3_gram54_run32 := by decide +kernel

private def box27970_3_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram54_run32.bind (run row27970Orientation.signs 10 0x40a990a4a062a281a871827194a02190a8b960a9))).map Grid.toRows)
private def box27970_3_gram54_run64 : Option (Grid 12) := box27970_3_gram54_run64Rows.map Grid.ofRows
private theorem box27970_3_gram54_run64_eq : (box27970_3_gram54_run32.bind (run row27970Orientation.signs 10 0x40a990a4a062a281a871827194a02190a8b960a9)) = box27970_3_gram54_run64 := by decide +kernel

private theorem box27970_3_gram54_run : box27970_3_gram53_left.bind (run row27970Orientation.signs 74 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a385939083ba53a753a253b05350b1809163b9a39595b385b3a8938593a193968391835273b0535341403163b973b843b896b463b498b352b391b343b150b1b031) = box27970_3_gram54_run64 :=
  run_from_eq row27970Orientation.signs 32 42 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a385939083ba53a753a253b05350b1809163b9a39595b385b3a8938593a193968391835273b0535341403163b973b843b896b463b498b352b391b343b150b1b031 box27970_3_gram54_run0_eq (run_from_eq row27970Orientation.signs 32 10 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a3 box27970_3_gram54_run32_eq (box27970_3_gram54_run64_eq))

def box27970_3_gram54 : Tree 12 := .close 74 0x40a990a4a062a281a871827194a02190a8b960a992a6a1b4a184a2539253a0629281ba902190923032105274a253a06294b042b0219060b9b2a692a6a0955274a253b05350b142b09230a8b952b6b2a6a89565a385939083ba53a753a253b05350b1809163b9a39595b385b3a8938593a193968391835273b0535341403163b973b843b896b463b498b352b391b343b150b1b031
private theorem box27970_3_gram54_checked : box27970_3_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram54_run (by decide +kernel)

private def box27970_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram53_right.bind (run row27970Orientation.signs 11 0x5274a8b9a3b961b3ba5363b9a395534198b3b04343b1))).map Grid.toRows)
private def box27970_3_gram55_run0 : Option (Grid 12) := box27970_3_gram55_run0Rows.map Grid.ofRows
private theorem box27970_3_gram55_run0_eq : (box27970_3_gram53_right.bind (run row27970Orientation.signs 11 0x5274a8b9a3b961b3ba5363b9a395534198b3b04343b1)) = box27970_3_gram55_run0 := by decide +kernel

private theorem box27970_3_gram55_run : box27970_3_gram53_right.bind (run row27970Orientation.signs 11 0x5274a8b9a3b961b3ba5363b9a395534198b3b04343b1) = box27970_3_gram55_run0 :=
  box27970_3_gram55_run0_eq

private def box27970_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram55_run0 0 0 1 11 (96734764747882) false).map Grid.toRows)
private def box27970_3_gram55_left : Option (Grid 12) := box27970_3_gram55_leftRows.map Grid.ofRows
private theorem box27970_3_gram55_left_eq : splitChild? row27970Orientation.signs box27970_3_gram55_run0 0 0 1 11 (96734764747882) false = box27970_3_gram55_left := by decide +kernel

private def box27970_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram55_run0 0 0 1 11 (96734764747882) true).map Grid.toRows)
private def box27970_3_gram55_right : Option (Grid 12) := box27970_3_gram55_rightRows.map Grid.ofRows
private theorem box27970_3_gram55_right_eq : splitChild? row27970Orientation.signs box27970_3_gram55_run0 0 0 1 11 (96734764747882) true = box27970_3_gram55_right := by decide +kernel

private def box27970_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram55_left.bind (run row27970Orientation.signs 30 0xa06260b1a281827161b021b0a840a8b961a8a0b6b2a6a095a18495b381b380b3ba53a2539053a143607284b153b152b170b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_3_gram56_run0 : Option (Grid 12) := box27970_3_gram56_run0Rows.map Grid.ofRows
private theorem box27970_3_gram56_run0_eq : (box27970_3_gram55_left.bind (run row27970Orientation.signs 30 0xa06260b1a281827161b021b0a840a8b961a8a0b6b2a6a095a18495b381b380b3ba53a2539053a143607284b153b152b170b150b140b1b451b741b031)) = box27970_3_gram56_run0 := by decide +kernel

private theorem box27970_3_gram56_run : box27970_3_gram55_left.bind (run row27970Orientation.signs 30 0xa06260b1a281827161b021b0a840a8b961a8a0b6b2a6a095a18495b381b380b3ba53a2539053a143607284b153b152b170b150b140b1b451b741b031) = box27970_3_gram56_run0 :=
  box27970_3_gram56_run0_eq

def box27970_3_gram56 : Tree 12 := .close 30 0xa06260b1a281827161b021b0a840a8b961a8a0b6b2a6a095a18495b381b380b3ba53a2539053a143607284b153b152b170b150b140b1b451b741b031
private theorem box27970_3_gram56_checked : box27970_3_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram56_run (by decide +kernel)

private def box27970_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram55_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_3_gram57_run0 : Option (Grid 12) := box27970_3_gram57_run0Rows.map Grid.ofRows
private theorem box27970_3_gram57_run0_eq : (box27970_3_gram55_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_3_gram57_run0 := by decide +kernel

private theorem box27970_3_gram57_run : box27970_3_gram55_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_3_gram57_run0 :=
  box27970_3_gram57_run0_eq

def box27970_3_gram57 : Tree 12 := .close 1 0x41b5
private theorem box27970_3_gram57_checked : box27970_3_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram57_run (by decide +kernel)

def box27970_3_gram55 : Tree 12 := .split 11 0x5274a8b9a3b961b3ba5363b9a395534198b3b04343b1 1 11 (96734764747882) box27970_3_gram56 box27970_3_gram57
private theorem box27970_3_gram55_checked : box27970_3_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram53_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram55_run box27970_3_gram55_left_eq box27970_3_gram55_right_eq box27970_3_gram56_checked box27970_3_gram57_checked

def box27970_3_gram53 : Tree 12 := .split 5 0x43b884b1b4517541b041 3 11 (-99269610860844) box27970_3_gram54 box27970_3_gram55
private theorem box27970_3_gram53_checked : box27970_3_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram53_run box27970_3_gram53_left_eq box27970_3_gram53_right_eq box27970_3_gram54_checked box27970_3_gram55_checked

private def box27970_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram52_right.bind (run row27970Orientation.signs 32 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a25343b152b1b7818271b451534152b042b021b0b2a6a39585b4b154ba53a25384b143b152b150b140b1b4515341b031a3955274b15498b3b04353b143b1b4517541))).map Grid.toRows)
private def box27970_3_gram58_run0 : Option (Grid 12) := box27970_3_gram58_run0Rows.map Grid.ofRows
private theorem box27970_3_gram58_run0_eq : (box27970_3_gram52_right.bind (run row27970Orientation.signs 32 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a25343b152b1b7818271b451534152b042b021b0b2a6a39585b4b154ba53a25384b143b152b150b140b1b4515341b031a3955274b15498b3b04353b143b1b4517541)) = box27970_3_gram58_run0 := by decide +kernel

private def box27970_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram58_run0.bind (run row27970Orientation.signs 32 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a253))).map Grid.toRows)
private def box27970_3_gram58_run32 : Option (Grid 12) := box27970_3_gram58_run32Rows.map Grid.ofRows
private theorem box27970_3_gram58_run32_eq : (box27970_3_gram58_run0.bind (run row27970Orientation.signs 32 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a253)) = box27970_3_gram58_run32 := by decide +kernel

private def box27970_3_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram58_run32.bind (run row27970Orientation.signs 16 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62))).map Grid.toRows)
private def box27970_3_gram58_run64 : Option (Grid 12) := box27970_3_gram58_run64Rows.map Grid.ofRows
private theorem box27970_3_gram58_run64_eq : (box27970_3_gram58_run32.bind (run row27970Orientation.signs 16 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62)) = box27970_3_gram58_run64 := by decide +kernel

private theorem box27970_3_gram58_run : box27970_3_gram52_right.bind (run row27970Orientation.signs 80 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a25343b152b1b7818271b451534152b042b021b0b2a6a39585b4b154ba53a25384b143b152b150b140b1b4515341b031a3955274b15498b3b04353b143b1b4517541) = box27970_3_gram58_run64 :=
  run_from_eq row27970Orientation.signs 32 48 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a25343b152b1b7818271b451534152b042b021b0b2a6a39585b4b154ba53a25384b143b152b150b140b1b4515341b031a3955274b15498b3b04353b143b1b4517541 box27970_3_gram58_run0_eq (run_from_eq row27970Orientation.signs 32 16 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a253 box27970_3_gram58_run32_eq (box27970_3_gram58_run64_eq))

def box27970_3_gram58 : Tree 12 := .close 80 0xa8628271a82121303210a8b932b9a2b6b2a682a692a5a18452749283a253ba62a85252b142b1b2718271b74121b03210528792b6b2a682a681b3ba53a25352b175415341b03152b021b03210a8b9b2a6a39571b45274b15485b3a1b3ba53a25343b152b1b7818271b451534152b042b021b0b2a6a39585b4b154ba53a25384b143b152b150b140b1b4515341b031a3955274b15498b3b04353b143b1b4517541
private theorem box27970_3_gram58_checked : box27970_3_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram58_run (by decide +kernel)

def box27970_3_gram52 : Tree 12 := .split 19 0x71b4b154b781b45171b4b154b451b154b781b451b154b45171b4b154b45175b4b154b781b451 3 11 (-87492275760244) box27970_3_gram53 box27970_3_gram58
private theorem box27970_3_gram52_checked : box27970_3_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram46_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram52_run box27970_3_gram52_left_eq box27970_3_gram52_right_eq box27970_3_gram53_checked box27970_3_gram58_checked

def box27970_3_gram46 : Tree 12 := .split 2 0x75b4b451 1 11 (87492275760242) box27970_3_gram47 box27970_3_gram52
private theorem box27970_3_gram46_checked : box27970_3_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram46_run box27970_3_gram46_left_eq box27970_3_gram46_right_eq box27970_3_gram47_checked box27970_3_gram52_checked

def box27970_3_gram38 : Tree 12 := .split 0 0x0 1 11 (63937605559042) box27970_3_gram39 box27970_3_gram46
private theorem box27970_3_gram38_checked : box27970_3_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box27970_3_gram38_run box27970_3_gram38_left_eq box27970_3_gram38_right_eq box27970_3_gram39_checked box27970_3_gram46_checked

private def box27970_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram37_right.bind (run row27970Orientation.signs 15 0xa8b9b39898b3b39898b3b39898b3b39898b361b3ba5363b8b39898b3b093))).map Grid.toRows)
private def box27970_3_gram59_run0 : Option (Grid 12) := box27970_3_gram59_run0Rows.map Grid.ofRows
private theorem box27970_3_gram59_run0_eq : (box27970_3_gram37_right.bind (run row27970Orientation.signs 15 0xa8b9b39898b3b39898b3b39898b3b39898b361b3ba5363b8b39898b3b093)) = box27970_3_gram59_run0 := by decide +kernel

private theorem box27970_3_gram59_run : box27970_3_gram37_right.bind (run row27970Orientation.signs 15 0xa8b9b39898b3b39898b3b39898b3b39898b361b3ba5363b8b39898b3b093) = box27970_3_gram59_run0 :=
  box27970_3_gram59_run0_eq

private def box27970_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram59_run0 0 0 1 11 (63937605559042) false).map Grid.toRows)
private def box27970_3_gram59_left : Option (Grid 12) := box27970_3_gram59_leftRows.map Grid.ofRows
private theorem box27970_3_gram59_left_eq : splitChild? row27970Orientation.signs box27970_3_gram59_run0 0 0 1 11 (63937605559042) false = box27970_3_gram59_left := by decide +kernel

private def box27970_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram59_run0 0 0 1 11 (63937605559042) true).map Grid.toRows)
private def box27970_3_gram59_right : Option (Grid 12) := box27970_3_gram59_rightRows.map Grid.ofRows
private theorem box27970_3_gram59_right_eq : splitChild? row27970Orientation.signs box27970_3_gram59_run0 0 0 1 11 (63937605559042) true = box27970_3_gram59_right := by decide +kernel

private def box27970_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram59_left.bind (run row27970Orientation.signs 29 0x82b3b2a382a3ba93a283a38232b18271b26121803210a8b9a3b961a8a2b621b682b380b38193ba5361b021b0b210a3b991b861a891b381b3b031))).map Grid.toRows)
private def box27970_3_gram60_run0 : Option (Grid 12) := box27970_3_gram60_run0Rows.map Grid.ofRows
private theorem box27970_3_gram60_run0_eq : (box27970_3_gram59_left.bind (run row27970Orientation.signs 29 0x82b3b2a382a3ba93a283a38232b18271b26121803210a8b9a3b961a8a2b621b682b380b38193ba5361b021b0b210a3b991b861a891b381b3b031)) = box27970_3_gram60_run0 := by decide +kernel

private theorem box27970_3_gram60_run : box27970_3_gram59_left.bind (run row27970Orientation.signs 29 0x82b3b2a382a3ba93a283a38232b18271b26121803210a8b9a3b961a8a2b621b682b380b38193ba5361b021b0b210a3b991b861a891b381b3b031) = box27970_3_gram60_run0 :=
  box27970_3_gram60_run0_eq

def box27970_3_gram60 : Tree 12 := .close 29 0x82b3b2a382a3ba93a283a38232b18271b26121803210a8b9a3b961a8a2b621b682b380b38193ba5361b021b0b210a3b991b861a891b381b3b031
private theorem box27970_3_gram60_checked : box27970_3_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram60_run (by decide +kernel)

private def box27970_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram59_right.bind (run row27970Orientation.signs 9 0xa3b991b8b398a09598b381b3ba5350b1b031))).map Grid.toRows)
private def box27970_3_gram61_run0 : Option (Grid 12) := box27970_3_gram61_run0Rows.map Grid.ofRows
private theorem box27970_3_gram61_run0_eq : (box27970_3_gram59_right.bind (run row27970Orientation.signs 9 0xa3b991b8b398a09598b381b3ba5350b1b031)) = box27970_3_gram61_run0 := by decide +kernel

private theorem box27970_3_gram61_run : box27970_3_gram59_right.bind (run row27970Orientation.signs 9 0xa3b991b8b398a09598b381b3ba5350b1b031) = box27970_3_gram61_run0 :=
  box27970_3_gram61_run0_eq

private def box27970_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram61_run0 0 0 1 11 (87492275760242) false).map Grid.toRows)
private def box27970_3_gram61_left : Option (Grid 12) := box27970_3_gram61_leftRows.map Grid.ofRows
private theorem box27970_3_gram61_left_eq : splitChild? row27970Orientation.signs box27970_3_gram61_run0 0 0 1 11 (87492275760242) false = box27970_3_gram61_left := by decide +kernel

private def box27970_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_3_gram61_run0 0 0 1 11 (87492275760242) true).map Grid.toRows)
private def box27970_3_gram61_right : Option (Grid 12) := box27970_3_gram61_rightRows.map Grid.ofRows
private theorem box27970_3_gram61_right_eq : splitChild? row27970Orientation.signs box27970_3_gram61_run0 0 0 1 11 (87492275760242) true = box27970_3_gram61_right := by decide +kernel

private def box27970_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram61_left.bind (run row27970Orientation.signs 20 0x81628271826161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031))).map Grid.toRows)
private def box27970_3_gram62_run0 : Option (Grid 12) := box27970_3_gram62_run0Rows.map Grid.ofRows
private theorem box27970_3_gram62_run0_eq : (box27970_3_gram61_left.bind (run row27970Orientation.signs 20 0x81628271826161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031)) = box27970_3_gram62_run0 := by decide +kernel

private theorem box27970_3_gram62_run : box27970_3_gram61_left.bind (run row27970Orientation.signs 20 0x81628271826161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031) = box27970_3_gram62_run0 :=
  box27970_3_gram62_run0_eq

def box27970_3_gram62 : Tree 12 := .close 20 0x81628271826161b021b0b21061a860a8a0b6b2a6a19494b391b381b380b3ba43a04343b1b451b031
private theorem box27970_3_gram62_checked : box27970_3_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram61_left = true :=
  Tree.checkToFrom_close_eq box27970_3_gram62_run (by decide +kernel)

private def box27970_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_3_gram61_right.bind (run row27970Orientation.signs 16 0x607260b1709197817681b03161b097b861a8a184b15491b381b384b1b451b031))).map Grid.toRows)
private def box27970_3_gram63_run0 : Option (Grid 12) := box27970_3_gram63_run0Rows.map Grid.ofRows
private theorem box27970_3_gram63_run0_eq : (box27970_3_gram61_right.bind (run row27970Orientation.signs 16 0x607260b1709197817681b03161b097b861a8a184b15491b381b384b1b451b031)) = box27970_3_gram63_run0 := by decide +kernel

private theorem box27970_3_gram63_run : box27970_3_gram61_right.bind (run row27970Orientation.signs 16 0x607260b1709197817681b03161b097b861a8a184b15491b381b384b1b451b031) = box27970_3_gram63_run0 :=
  box27970_3_gram63_run0_eq

def box27970_3_gram63 : Tree 12 := .close 16 0x607260b1709197817681b03161b097b861a8a184b15491b381b384b1b451b031
private theorem box27970_3_gram63_checked : box27970_3_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram61_right = true :=
  Tree.checkToFrom_close_eq box27970_3_gram63_run (by decide +kernel)

def box27970_3_gram61 : Tree 12 := .split 9 0xa3b991b8b398a09598b381b3ba5350b1b031 1 11 (87492275760242) box27970_3_gram62 box27970_3_gram63
private theorem box27970_3_gram61_checked : box27970_3_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram59_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram61_run box27970_3_gram61_left_eq box27970_3_gram61_right_eq box27970_3_gram62_checked box27970_3_gram63_checked

def box27970_3_gram59 : Tree 12 := .split 15 0xa8b9b39898b3b39898b3b39898b3b39898b361b3ba5363b8b39898b3b093 1 11 (63937605559042) box27970_3_gram60 box27970_3_gram61
private theorem box27970_3_gram59_checked : box27970_3_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram59_run box27970_3_gram59_left_eq box27970_3_gram59_right_eq box27970_3_gram60_checked box27970_3_gram61_checked

def box27970_3_gram37 : Tree 12 := .split 1 0xb093 3 11 (-63937605559043) box27970_3_gram38 box27970_3_gram59
theorem box27970_3_gram37_checked : box27970_3_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_3_gram37_run box27970_3_gram37_left_eq box27970_3_gram37_right_eq box27970_3_gram38_checked box27970_3_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
