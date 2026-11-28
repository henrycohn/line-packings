module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.Bounds

/-! # Gram checks for row 27970 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram1_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
private def box27970_4_gram39_run0 : Option (Grid 12) := box27970_4_gram39_run0Rows.map Grid.ofRows
private theorem box27970_4_gram39_run0_eq : (box27970_4_gram1_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_4_gram39_run0 := by decide +kernel

private theorem box27970_4_gram39_run : box27970_4_gram1_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_4_gram39_run0 :=
  box27970_4_gram39_run0_eq

private def box27970_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram39_run0 0 0 3 11 (-64837470614227) false).map Grid.toRows)
private def box27970_4_gram39_left : Option (Grid 12) := box27970_4_gram39_leftRows.map Grid.ofRows
private theorem box27970_4_gram39_left_eq : splitChild? row27970Orientation.signs box27970_4_gram39_run0 0 0 3 11 (-64837470614227) false = box27970_4_gram39_left := by decide +kernel

private def box27970_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram39_run0 0 0 3 11 (-64837470614227) true).map Grid.toRows)
private def box27970_4_gram39_right : Option (Grid 12) := box27970_4_gram39_rightRows.map Grid.ofRows
private theorem box27970_4_gram39_right_eq : splitChild? row27970Orientation.signs box27970_4_gram39_run0 0 0 3 11 (-64837470614227) true = box27970_4_gram39_right := by decide +kernel

private theorem box27970_4_gram40_run : box27970_4_gram39_left.bind (run row27970Orientation.signs 0 0x0) = box27970_4_gram39_left :=
  run_from_zero row27970Orientation.signs 0 box27970_4_gram39_left

private def box27970_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram39_left 0 0 1 11 (64837470614226) false).map Grid.toRows)
private def box27970_4_gram40_left : Option (Grid 12) := box27970_4_gram40_leftRows.map Grid.ofRows
private theorem box27970_4_gram40_left_eq : splitChild? row27970Orientation.signs box27970_4_gram39_left 0 0 1 11 (64837470614226) false = box27970_4_gram40_left := by decide +kernel

private def box27970_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram39_left 0 0 1 11 (64837470614226) true).map Grid.toRows)
private def box27970_4_gram40_right : Option (Grid 12) := box27970_4_gram40_rightRows.map Grid.ofRows
private theorem box27970_4_gram40_right_eq : splitChild? row27970Orientation.signs box27970_4_gram39_left 0 0 1 11 (64837470614226) true = box27970_4_gram40_right := by decide +kernel

private def box27970_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram40_left.bind (run row27970Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27970_4_gram41_run0 : Option (Grid 12) := box27970_4_gram41_run0Rows.map Grid.ofRows
private theorem box27970_4_gram41_run0_eq : (box27970_4_gram40_left.bind (run row27970Orientation.signs 1 0xb781)) = box27970_4_gram41_run0 := by decide +kernel

private theorem box27970_4_gram41_run : box27970_4_gram40_left.bind (run row27970Orientation.signs 1 0xb781) = box27970_4_gram41_run0 :=
  box27970_4_gram41_run0_eq

private def box27970_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram41_run0 0 0 3 11 (-88303735957386) false).map Grid.toRows)
private def box27970_4_gram41_left : Option (Grid 12) := box27970_4_gram41_leftRows.map Grid.ofRows
private theorem box27970_4_gram41_left_eq : splitChild? row27970Orientation.signs box27970_4_gram41_run0 0 0 3 11 (-88303735957386) false = box27970_4_gram41_left := by decide +kernel

private def box27970_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram41_run0 0 0 3 11 (-88303735957386) true).map Grid.toRows)
private def box27970_4_gram41_right : Option (Grid 12) := box27970_4_gram41_rightRows.map Grid.ofRows
private theorem box27970_4_gram41_right_eq : splitChild? row27970Orientation.signs box27970_4_gram41_run0 0 0 3 11 (-88303735957386) true = box27970_4_gram41_right := by decide +kernel

private def box27970_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram41_left.bind (run row27970Orientation.signs 4 0x437173b891b898b3))).map Grid.toRows)
private def box27970_4_gram42_run0 : Option (Grid 12) := box27970_4_gram42_run0Rows.map Grid.ofRows
private theorem box27970_4_gram42_run0_eq : (box27970_4_gram41_left.bind (run row27970Orientation.signs 4 0x437173b891b898b3)) = box27970_4_gram42_run0 := by decide +kernel

private theorem box27970_4_gram42_run : box27970_4_gram41_left.bind (run row27970Orientation.signs 4 0x437173b891b898b3) = box27970_4_gram42_run0 :=
  box27970_4_gram42_run0_eq

private def box27970_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram42_run0 0 0 1 11 (41371205271068) false).map Grid.toRows)
private def box27970_4_gram42_left : Option (Grid 12) := box27970_4_gram42_leftRows.map Grid.ofRows
private theorem box27970_4_gram42_left_eq : splitChild? row27970Orientation.signs box27970_4_gram42_run0 0 0 1 11 (41371205271068) false = box27970_4_gram42_left := by decide +kernel

private def box27970_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram42_run0 0 0 1 11 (41371205271068) true).map Grid.toRows)
private def box27970_4_gram42_right : Option (Grid 12) := box27970_4_gram42_rightRows.map Grid.ofRows
private theorem box27970_4_gram42_right_eq : splitChild? row27970Orientation.signs box27970_4_gram42_run0 0 0 1 11 (41371205271068) true = box27970_4_gram42_right := by decide +kernel

private def box27970_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram42_left.bind (run row27970Orientation.signs 32 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b781768161b063b971b49683b453607263b143b170b1b781768161b063b996b471b4b4539453607243b180b170b1b781768161b88193437161b091b373b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram43_run0 : Option (Grid 12) := box27970_4_gram43_run0Rows.map Grid.ofRows
private theorem box27970_4_gram43_run0_eq : (box27970_4_gram42_left.bind (run row27970Orientation.signs 32 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b781768161b063b971b49683b453607263b143b170b1b781768161b063b996b471b4b4539453607243b180b170b1b781768161b88193437161b091b373b1b781b451b031)) = box27970_4_gram43_run0 := by decide +kernel

private def box27970_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram43_run0.bind (run row27970Orientation.signs 32 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b7817681))).map Grid.toRows)
private def box27970_4_gram43_run32 : Option (Grid 12) := box27970_4_gram43_run32Rows.map Grid.ofRows
private theorem box27970_4_gram43_run32_eq : (box27970_4_gram43_run0.bind (run row27970Orientation.signs 32 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b7817681)) = box27970_4_gram43_run32 := by decide +kernel

private def box27970_4_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram43_run32.bind (run row27970Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27970_4_gram43_run64 : Option (Grid 12) := box27970_4_gram43_run64Rows.map Grid.ofRows
private theorem box27970_4_gram43_run64_eq : (box27970_4_gram43_run32.bind (run row27970Orientation.signs 1 0x7062)) = box27970_4_gram43_run64 := by decide +kernel

private theorem box27970_4_gram43_run : box27970_4_gram42_left.bind (run row27970Orientation.signs 65 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b781768161b063b971b49683b453607263b143b170b1b781768161b063b996b471b4b4539453607243b180b170b1b781768161b88193437161b091b373b1b781b451b031) = box27970_4_gram43_run64 :=
  run_from_eq row27970Orientation.signs 32 33 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b781768161b063b971b49683b453607263b143b170b1b781768161b063b996b471b4b4539453607243b180b170b1b781768161b88193437161b091b373b1b781b451b031 box27970_4_gram43_run0_eq (run_from_eq row27970Orientation.signs 32 1 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b7817681 box27970_4_gram43_run32_eq (box27970_4_gram43_run64_eq))

def box27970_4_gram43 : Tree 12 := .close 65 0x706276b170b1b781768160316180634043a671b463a464b361b3b46380636043607286b163b143b170b1b781768161b0643063b971b49683607263b170b1b781768161b063b971b49683b453607263b143b170b1b781768161b063b996b471b4b4539453607243b180b170b1b781768161b88193437161b091b373b1b781b451b031
private theorem box27970_4_gram43_checked : box27970_4_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram43_run (by decide +kernel)

private def box27970_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram42_right.bind (run row27970Orientation.signs 32 0x90a6a0869683806363726072768161b073b8a0b671b4ba43607276b170b1b78171b480b1b78161b0a8b9a3b961b871b48193ba43b781b03163b9a395a09596b494b391b381b3b043504353b143b150b1b451b031))).map Grid.toRows)
private def box27970_4_gram44_run0 : Option (Grid 12) := box27970_4_gram44_run0Rows.map Grid.ofRows
private theorem box27970_4_gram44_run0_eq : (box27970_4_gram42_right.bind (run row27970Orientation.signs 32 0x90a6a0869683806363726072768161b073b8a0b671b4ba43607276b170b1b78171b480b1b78161b0a8b9a3b961b871b48193ba43b781b03163b9a395a09596b494b391b381b3b043504353b143b150b1b451b031)) = box27970_4_gram44_run0 := by decide +kernel

private def box27970_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram44_run0.bind (run row27970Orientation.signs 10 0x90a6a0869683806363726072768161b073b8a0b6))).map Grid.toRows)
private def box27970_4_gram44_run32 : Option (Grid 12) := box27970_4_gram44_run32Rows.map Grid.ofRows
private theorem box27970_4_gram44_run32_eq : (box27970_4_gram44_run0.bind (run row27970Orientation.signs 10 0x90a6a0869683806363726072768161b073b8a0b6)) = box27970_4_gram44_run32 := by decide +kernel

private theorem box27970_4_gram44_run : box27970_4_gram42_right.bind (run row27970Orientation.signs 42 0x90a6a0869683806363726072768161b073b8a0b671b4ba43607276b170b1b78171b480b1b78161b0a8b9a3b961b871b48193ba43b781b03163b9a395a09596b494b391b381b3b043504353b143b150b1b451b031) = box27970_4_gram44_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0x90a6a0869683806363726072768161b073b8a0b671b4ba43607276b170b1b78171b480b1b78161b0a8b9a3b961b871b48193ba43b781b03163b9a395a09596b494b391b381b3b043504353b143b150b1b451b031 box27970_4_gram44_run0_eq (box27970_4_gram44_run32_eq)

def box27970_4_gram44 : Tree 12 := .close 42 0x90a6a0869683806363726072768161b073b8a0b671b4ba43607276b170b1b78171b480b1b78161b0a8b9a3b961b871b48193ba43b781b03163b9a395a09596b494b391b381b3b043504353b143b150b1b451b031
private theorem box27970_4_gram44_checked : box27970_4_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram44_run (by decide +kernel)

def box27970_4_gram42 : Tree 12 := .split 4 0x437173b891b898b3 1 11 (41371205271068) box27970_4_gram43 box27970_4_gram44
private theorem box27970_4_gram42_checked : box27970_4_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram42_run box27970_4_gram42_left_eq box27970_4_gram42_right_eq box27970_4_gram43_checked box27970_4_gram44_checked

private def box27970_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram41_right.bind (run row27970Orientation.signs 7 0x437173b161b8819391b391b898b3))).map Grid.toRows)
private def box27970_4_gram45_run0 : Option (Grid 12) := box27970_4_gram45_run0Rows.map Grid.ofRows
private theorem box27970_4_gram45_run0_eq : (box27970_4_gram41_right.bind (run row27970Orientation.signs 7 0x437173b161b8819391b391b898b3)) = box27970_4_gram45_run0 := by decide +kernel

private theorem box27970_4_gram45_run : box27970_4_gram41_right.bind (run row27970Orientation.signs 7 0x437173b161b8819391b391b898b3) = box27970_4_gram45_run0 :=
  box27970_4_gram45_run0_eq

private def box27970_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram45_run0 0 0 1 11 (41371205271068) false).map Grid.toRows)
private def box27970_4_gram45_left : Option (Grid 12) := box27970_4_gram45_leftRows.map Grid.ofRows
private theorem box27970_4_gram45_left_eq : splitChild? row27970Orientation.signs box27970_4_gram45_run0 0 0 1 11 (41371205271068) false = box27970_4_gram45_left := by decide +kernel

private def box27970_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram45_run0 0 0 1 11 (41371205271068) true).map Grid.toRows)
private def box27970_4_gram45_right : Option (Grid 12) := box27970_4_gram45_rightRows.map Grid.ofRows
private theorem box27970_4_gram45_right_eq : splitChild? row27970Orientation.signs box27970_4_gram45_run0 0 0 1 11 (41371205271068) true = box27970_4_gram45_right := by decide +kernel

private def box27970_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram45_left.bind (run row27970Orientation.signs 32 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1b7817681827161b02180b210a8b971b470b4b453ba43a143a043607243b1b78176818271405161b021b0b210a09571b470b4b45343b180b150b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram46_run0 : Option (Grid 12) := box27970_4_gram46_run0Rows.map Grid.ofRows
private theorem box27970_4_gram46_run0_eq : (box27970_4_gram45_left.bind (run row27970Orientation.signs 32 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1b7817681827161b02180b210a8b971b470b4b453ba43a143a043607243b1b78176818271405161b021b0b210a09571b470b4b45343b180b150b1b781b451b031)) = box27970_4_gram46_run0 := by decide +kernel

private def box27970_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram46_run0.bind (run row27970Orientation.signs 32 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1))).map Grid.toRows)
private def box27970_4_gram46_run32 : Option (Grid 12) := box27970_4_gram46_run32Rows.map Grid.ofRows
private theorem box27970_4_gram46_run32_eq : (box27970_4_gram46_run0.bind (run row27970Orientation.signs 32 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1)) = box27970_4_gram46_run32 := by decide +kernel

private def box27970_4_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram46_run32.bind (run row27970Orientation.signs 3 0xb21021a8a2b6))).map Grid.toRows)
private def box27970_4_gram46_run64 : Option (Grid 12) := box27970_4_gram46_run64Rows.map Grid.ofRows
private theorem box27970_4_gram46_run64_eq : (box27970_4_gram46_run32.bind (run row27970Orientation.signs 3 0xb21021a8a2b6)) = box27970_4_gram46_run64 := by decide +kernel

private theorem box27970_4_gram46_run : box27970_4_gram45_left.bind (run row27970Orientation.signs 67 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1b7817681827161b02180b210a8b971b470b4b453ba43a143a043607243b1b78176818271405161b021b0b210a09571b470b4b45343b180b150b1b781b451b031) = box27970_4_gram46_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1b7817681827161b02180b210a8b971b470b4b453ba43a143a043607243b1b78176818271405161b021b0b210a09571b470b4b45343b180b150b1b781b451b031 box27970_4_gram46_run0_eq (run_from_eq row27970Orientation.signs 32 3 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1 box27970_4_gram46_run32_eq (box27970_4_gram46_run64_eq))

def box27970_4_gram46 : Tree 12 := .close 67 0xb21021a8a2b6b2a6b0a6a086ba93a893a283ba43a043a3826082607232b17681b281a281827161b082a02180a820b2103210a8b960a8a2b6a0b671b470b4b453ba43607243b1b7817681827161b02180b210a8b971b470b4b453ba43a143a043607243b1b78176818271405161b021b0b210a09571b470b4b45343b180b150b1b781b451b031
private theorem box27970_4_gram46_checked : box27970_4_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram46_run (by decide +kernel)

private def box27970_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram45_right.bind (run row27970Orientation.signs 32 0xa832a28182718261a82161b021303210a8b9a3b9a2b632a571b452a3ba43607270b1b78176818271527161b0a3b961b8a2b671b48193ba4375b182b1b78121b0b2105210a3b975b471b491b381b3ba4343b150b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram47_run0 : Option (Grid 12) := box27970_4_gram47_run0Rows.map Grid.ofRows
private theorem box27970_4_gram47_run0_eq : (box27970_4_gram45_right.bind (run row27970Orientation.signs 32 0xa832a28182718261a82161b021303210a8b9a3b9a2b632a571b452a3ba43607270b1b78176818271527161b0a3b961b8a2b671b48193ba4375b182b1b78121b0b2105210a3b975b471b491b381b3ba4343b150b1b781b451b031)) = box27970_4_gram47_run0 := by decide +kernel

private def box27970_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram47_run0.bind (run row27970Orientation.signs 13 0xa832a28182718261a82161b021303210a8b9a3b9a2b632a571b4))).map Grid.toRows)
private def box27970_4_gram47_run32 : Option (Grid 12) := box27970_4_gram47_run32Rows.map Grid.ofRows
private theorem box27970_4_gram47_run32_eq : (box27970_4_gram47_run0.bind (run row27970Orientation.signs 13 0xa832a28182718261a82161b021303210a8b9a3b9a2b632a571b4)) = box27970_4_gram47_run32 := by decide +kernel

private theorem box27970_4_gram47_run : box27970_4_gram45_right.bind (run row27970Orientation.signs 45 0xa832a28182718261a82161b021303210a8b9a3b9a2b632a571b452a3ba43607270b1b78176818271527161b0a3b961b8a2b671b48193ba4375b182b1b78121b0b2105210a3b975b471b491b381b3ba4343b150b1b781b451b031) = box27970_4_gram47_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0xa832a28182718261a82161b021303210a8b9a3b9a2b632a571b452a3ba43607270b1b78176818271527161b0a3b961b8a2b671b48193ba4375b182b1b78121b0b2105210a3b975b471b491b381b3ba4343b150b1b781b451b031 box27970_4_gram47_run0_eq (box27970_4_gram47_run32_eq)

def box27970_4_gram47 : Tree 12 := .close 45 0xa832a28182718261a82161b021303210a8b9a3b9a2b632a571b452a3ba43607270b1b78176818271527161b0a3b961b8a2b671b48193ba4375b182b1b78121b0b2105210a3b975b471b491b381b3ba4343b150b1b781b451b031
private theorem box27970_4_gram47_checked : box27970_4_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram47_run (by decide +kernel)

def box27970_4_gram45 : Tree 12 := .split 7 0x437173b161b8819391b391b898b3 1 11 (41371205271068) box27970_4_gram46 box27970_4_gram47
private theorem box27970_4_gram45_checked : box27970_4_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram45_run box27970_4_gram45_left_eq box27970_4_gram45_right_eq box27970_4_gram46_checked box27970_4_gram47_checked

def box27970_4_gram41 : Tree 12 := .split 1 0xb781 3 11 (-88303735957386) box27970_4_gram42 box27970_4_gram45
private theorem box27970_4_gram41_checked : box27970_4_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram41_run box27970_4_gram41_left_eq box27970_4_gram41_right_eq box27970_4_gram42_checked box27970_4_gram45_checked

private def box27970_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram40_right.bind (run row27970Orientation.signs 2 0x75b4b451))).map Grid.toRows)
private def box27970_4_gram48_run0 : Option (Grid 12) := box27970_4_gram48_run0Rows.map Grid.ofRows
private theorem box27970_4_gram48_run0_eq : (box27970_4_gram40_right.bind (run row27970Orientation.signs 2 0x75b4b451)) = box27970_4_gram48_run0 := by decide +kernel

private theorem box27970_4_gram48_run : box27970_4_gram40_right.bind (run row27970Orientation.signs 2 0x75b4b451) = box27970_4_gram48_run0 :=
  box27970_4_gram48_run0_eq

private def box27970_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram48_run0 0 0 1 11 (88303735957384) false).map Grid.toRows)
private def box27970_4_gram48_left : Option (Grid 12) := box27970_4_gram48_leftRows.map Grid.ofRows
private theorem box27970_4_gram48_left_eq : splitChild? row27970Orientation.signs box27970_4_gram48_run0 0 0 1 11 (88303735957384) false = box27970_4_gram48_left := by decide +kernel

private def box27970_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram48_run0 0 0 1 11 (88303735957384) true).map Grid.toRows)
private def box27970_4_gram48_right : Option (Grid 12) := box27970_4_gram48_rightRows.map Grid.ofRows
private theorem box27970_4_gram48_right_eq : splitChild? row27970Orientation.signs box27970_4_gram48_run0 0 0 1 11 (88303735957384) true = box27970_4_gram48_right := by decide +kernel

private def box27970_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram48_left.bind (run row27970Orientation.signs 4 0xb274b781b451b031))).map Grid.toRows)
private def box27970_4_gram49_run0 : Option (Grid 12) := box27970_4_gram49_run0Rows.map Grid.ofRows
private theorem box27970_4_gram49_run0_eq : (box27970_4_gram48_left.bind (run row27970Orientation.signs 4 0xb274b781b451b031)) = box27970_4_gram49_run0 := by decide +kernel

private theorem box27970_4_gram49_run : box27970_4_gram48_left.bind (run row27970Orientation.signs 4 0xb274b781b451b031) = box27970_4_gram49_run0 :=
  box27970_4_gram49_run0_eq

private def box27970_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram49_run0 0 0 3 11 (-88303735957386) false).map Grid.toRows)
private def box27970_4_gram49_left : Option (Grid 12) := box27970_4_gram49_leftRows.map Grid.ofRows
private theorem box27970_4_gram49_left_eq : splitChild? row27970Orientation.signs box27970_4_gram49_run0 0 0 3 11 (-88303735957386) false = box27970_4_gram49_left := by decide +kernel

private def box27970_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram49_run0 0 0 3 11 (-88303735957386) true).map Grid.toRows)
private def box27970_4_gram49_right : Option (Grid 12) := box27970_4_gram49_rightRows.map Grid.ofRows
private theorem box27970_4_gram49_right_eq : splitChild? row27970Orientation.signs box27970_4_gram49_run0 0 0 3 11 (-88303735957386) true = box27970_4_gram49_right := by decide +kernel

private def box27970_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram49_left.bind (run row27970Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box27970_4_gram50_run0 : Option (Grid 12) := box27970_4_gram50_run0Rows.map Grid.ofRows
private theorem box27970_4_gram50_run0_eq : (box27970_4_gram49_left.bind (run row27970Orientation.signs 1 0x43b8)) = box27970_4_gram50_run0 := by decide +kernel

private theorem box27970_4_gram50_run : box27970_4_gram49_left.bind (run row27970Orientation.signs 1 0x43b8) = box27970_4_gram50_run0 :=
  box27970_4_gram50_run0_eq

private def box27970_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram50_run0 0 0 1 11 (76570603285805) false).map Grid.toRows)
private def box27970_4_gram50_left : Option (Grid 12) := box27970_4_gram50_leftRows.map Grid.ofRows
private theorem box27970_4_gram50_left_eq : splitChild? row27970Orientation.signs box27970_4_gram50_run0 0 0 1 11 (76570603285805) false = box27970_4_gram50_left := by decide +kernel

private def box27970_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram50_run0 0 0 1 11 (76570603285805) true).map Grid.toRows)
private def box27970_4_gram50_right : Option (Grid 12) := box27970_4_gram50_rightRows.map Grid.ofRows
private theorem box27970_4_gram50_right_eq : splitChild? row27970Orientation.signs box27970_4_gram50_run0 0 0 1 11 (76570603285805) true = box27970_4_gram50_right := by decide +kernel

private def box27970_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram50_left.bind (run row27970Orientation.signs 29 0x321021b7b2a632a5ba53a25352b1b781b27152b021b0a3b9b2a671b4a253ba4350b1b781b031a3b9527481b3ba43b04375b153b143b152b1b451))).map Grid.toRows)
private def box27970_4_gram51_run0 : Option (Grid 12) := box27970_4_gram51_run0Rows.map Grid.ofRows
private theorem box27970_4_gram51_run0_eq : (box27970_4_gram50_left.bind (run row27970Orientation.signs 29 0x321021b7b2a632a5ba53a25352b1b781b27152b021b0a3b9b2a671b4a253ba4350b1b781b031a3b9527481b3ba43b04375b153b143b152b1b451)) = box27970_4_gram51_run0 := by decide +kernel

private theorem box27970_4_gram51_run : box27970_4_gram50_left.bind (run row27970Orientation.signs 29 0x321021b7b2a632a5ba53a25352b1b781b27152b021b0a3b9b2a671b4a253ba4350b1b781b031a3b9527481b3ba43b04375b153b143b152b1b451) = box27970_4_gram51_run0 :=
  box27970_4_gram51_run0_eq

def box27970_4_gram51 : Tree 12 := .close 29 0x321021b7b2a632a5ba53a25352b1b781b27152b021b0a3b9b2a671b4a253ba4350b1b781b031a3b9527481b3ba43b04375b153b143b152b1b451
private theorem box27970_4_gram51_checked : box27970_4_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram51_run (by decide +kernel)

private def box27970_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram50_right.bind (run row27970Orientation.signs 32 0x21b6618282b1b281827121303210b2a632a55274a25352b142b152b042b021b03210b2a6a25352b152b021b03210b2a661b3ba53a25321b063b9b2a6a39596b45274ba53a25350b140b175415341b03171b461b4527494b381b3b04375b143b152b1b781b451))).map Grid.toRows)
private def box27970_4_gram52_run0 : Option (Grid 12) := box27970_4_gram52_run0Rows.map Grid.ofRows
private theorem box27970_4_gram52_run0_eq : (box27970_4_gram50_right.bind (run row27970Orientation.signs 32 0x21b6618282b1b281827121303210b2a632a55274a25352b142b152b042b021b03210b2a6a25352b152b021b03210b2a661b3ba53a25321b063b9b2a6a39596b45274ba53a25350b140b175415341b03171b461b4527494b381b3b04375b143b152b1b781b451)) = box27970_4_gram52_run0 := by decide +kernel

private def box27970_4_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram52_run0.bind (run row27970Orientation.signs 19 0x21b6618282b1b281827121303210b2a632a55274a25352b142b152b042b021b03210b2a6a253))).map Grid.toRows)
private def box27970_4_gram52_run32 : Option (Grid 12) := box27970_4_gram52_run32Rows.map Grid.ofRows
private theorem box27970_4_gram52_run32_eq : (box27970_4_gram52_run0.bind (run row27970Orientation.signs 19 0x21b6618282b1b281827121303210b2a632a55274a25352b142b152b042b021b03210b2a6a253)) = box27970_4_gram52_run32 := by decide +kernel

private theorem box27970_4_gram52_run : box27970_4_gram50_right.bind (run row27970Orientation.signs 51 0x21b6618282b1b281827121303210b2a632a55274a25352b142b152b042b021b03210b2a6a25352b152b021b03210b2a661b3ba53a25321b063b9b2a6a39596b45274ba53a25350b140b175415341b03171b461b4527494b381b3b04375b143b152b1b781b451) = box27970_4_gram52_run32 :=
  run_from_eq row27970Orientation.signs 32 19 0x21b6618282b1b281827121303210b2a632a55274a25352b142b152b042b021b03210b2a6a25352b152b021b03210b2a661b3ba53a25321b063b9b2a6a39596b45274ba53a25350b140b175415341b03171b461b4527494b381b3b04375b143b152b1b781b451 box27970_4_gram52_run0_eq (box27970_4_gram52_run32_eq)

def box27970_4_gram52 : Tree 12 := .close 51 0x21b6618282b1b281827121303210b2a632a55274a25352b142b152b042b021b03210b2a6a25352b152b021b03210b2a661b3ba53a25321b063b9b2a6a39596b45274ba53a25350b140b175415341b03171b461b4527494b381b3b04375b143b152b1b781b451
private theorem box27970_4_gram52_checked : box27970_4_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram52_run (by decide +kernel)

def box27970_4_gram50 : Tree 12 := .split 1 0x43b8 1 11 (76570603285805) box27970_4_gram51 box27970_4_gram52
private theorem box27970_4_gram50_checked : box27970_4_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram50_run box27970_4_gram50_left_eq box27970_4_gram50_right_eq box27970_4_gram51_checked box27970_4_gram52_checked

private def box27970_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram49_right.bind (run row27970Orientation.signs 32 0x218381b2b17282b1b281827121303210b2a621b3a253ba4332b13210b2a6a25352b021b03210a3b9b2a6a253ba43527121b0321075b150b1b781b03121b05210a39581b3b043504353b143b1))).map Grid.toRows)
private def box27970_4_gram53_run0 : Option (Grid 12) := box27970_4_gram53_run0Rows.map Grid.ofRows
private theorem box27970_4_gram53_run0_eq : (box27970_4_gram49_right.bind (run row27970Orientation.signs 32 0x218381b2b17282b1b281827121303210b2a621b3a253ba4332b13210b2a6a25352b021b03210a3b9b2a6a253ba43527121b0321075b150b1b781b03121b05210a39581b3b043504353b143b1)) = box27970_4_gram53_run0 := by decide +kernel

private def box27970_4_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram53_run0.bind (run row27970Orientation.signs 6 0x218381b2b17282b1b2818271))).map Grid.toRows)
private def box27970_4_gram53_run32 : Option (Grid 12) := box27970_4_gram53_run32Rows.map Grid.ofRows
private theorem box27970_4_gram53_run32_eq : (box27970_4_gram53_run0.bind (run row27970Orientation.signs 6 0x218381b2b17282b1b2818271)) = box27970_4_gram53_run32 := by decide +kernel

private theorem box27970_4_gram53_run : box27970_4_gram49_right.bind (run row27970Orientation.signs 38 0x218381b2b17282b1b281827121303210b2a621b3a253ba4332b13210b2a6a25352b021b03210a3b9b2a6a253ba43527121b0321075b150b1b781b03121b05210a39581b3b043504353b143b1) = box27970_4_gram53_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x218381b2b17282b1b281827121303210b2a621b3a253ba4332b13210b2a6a25352b021b03210a3b9b2a6a253ba43527121b0321075b150b1b781b03121b05210a39581b3b043504353b143b1 box27970_4_gram53_run0_eq (box27970_4_gram53_run32_eq)

def box27970_4_gram53 : Tree 12 := .close 38 0x218381b2b17282b1b281827121303210b2a621b3a253ba4332b13210b2a6a25352b021b03210a3b9b2a6a253ba43527121b0321075b150b1b781b03121b05210a39581b3b043504353b143b1
private theorem box27970_4_gram53_checked : box27970_4_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram53_run (by decide +kernel)

def box27970_4_gram49 : Tree 12 := .split 4 0xb274b781b451b031 3 11 (-88303735957386) box27970_4_gram50 box27970_4_gram53
private theorem box27970_4_gram49_checked : box27970_4_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram49_run box27970_4_gram49_left_eq box27970_4_gram49_right_eq box27970_4_gram50_checked box27970_4_gram53_checked

private def box27970_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram48_right.bind (run row27970Orientation.signs 32 0x71b4b154b781b45171b4b154b781b45171b4b154b781b45185b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451))).map Grid.toRows)
private def box27970_4_gram54_run0 : Option (Grid 12) := box27970_4_gram54_run0Rows.map Grid.ofRows
private theorem box27970_4_gram54_run0_eq : (box27970_4_gram48_right.bind (run row27970Orientation.signs 32 0x71b4b154b781b45171b4b154b781b45171b4b154b781b45185b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451)) = box27970_4_gram54_run0 := by decide +kernel

private def box27970_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram54_run0.bind (run row27970Orientation.signs 2 0x71b4b154))).map Grid.toRows)
private def box27970_4_gram54_run32 : Option (Grid 12) := box27970_4_gram54_run32Rows.map Grid.ofRows
private theorem box27970_4_gram54_run32_eq : (box27970_4_gram54_run0.bind (run row27970Orientation.signs 2 0x71b4b154)) = box27970_4_gram54_run32 := by decide +kernel

private theorem box27970_4_gram54_run : box27970_4_gram48_right.bind (run row27970Orientation.signs 34 0x71b4b154b781b45171b4b154b781b45171b4b154b781b45185b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451) = box27970_4_gram54_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x71b4b154b781b45171b4b154b781b45171b4b154b781b45185b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451 box27970_4_gram54_run0_eq (box27970_4_gram54_run32_eq)

private def box27970_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram54_run32 0 0 3 11 (-88303735957386) false).map Grid.toRows)
private def box27970_4_gram54_left : Option (Grid 12) := box27970_4_gram54_leftRows.map Grid.ofRows
private theorem box27970_4_gram54_left_eq : splitChild? row27970Orientation.signs box27970_4_gram54_run32 0 0 3 11 (-88303735957386) false = box27970_4_gram54_left := by decide +kernel

private def box27970_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram54_run32 0 0 3 11 (-88303735957386) true).map Grid.toRows)
private def box27970_4_gram54_right : Option (Grid 12) := box27970_4_gram54_rightRows.map Grid.ofRows
private theorem box27970_4_gram54_right_eq : splitChild? row27970Orientation.signs box27970_4_gram54_run32 0 0 3 11 (-88303735957386) true = box27970_4_gram54_right := by decide +kernel

private def box27970_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram54_left.bind (run row27970Orientation.signs 9 0x84b1b74175415341b041403143b1827143b8))).map Grid.toRows)
private def box27970_4_gram55_run0 : Option (Grid 12) := box27970_4_gram55_run0Rows.map Grid.ofRows
private theorem box27970_4_gram55_run0_eq : (box27970_4_gram54_left.bind (run row27970Orientation.signs 9 0x84b1b74175415341b041403143b1827143b8)) = box27970_4_gram55_run0 := by decide +kernel

private theorem box27970_4_gram55_run : box27970_4_gram54_left.bind (run row27970Orientation.signs 9 0x84b1b74175415341b041403143b1827143b8) = box27970_4_gram55_run0 :=
  box27970_4_gram55_run0_eq

private def box27970_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram55_run0 0 0 3 11 (-100036868628965) false).map Grid.toRows)
private def box27970_4_gram55_left : Option (Grid 12) := box27970_4_gram55_leftRows.map Grid.ofRows
private theorem box27970_4_gram55_left_eq : splitChild? row27970Orientation.signs box27970_4_gram55_run0 0 0 3 11 (-100036868628965) false = box27970_4_gram55_left := by decide +kernel

private def box27970_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram55_run0 0 0 3 11 (-100036868628965) true).map Grid.toRows)
private def box27970_4_gram55_right : Option (Grid 12) := box27970_4_gram55_rightRows.map Grid.ofRows
private theorem box27970_4_gram55_right_eq : splitChild? row27970Orientation.signs box27970_4_gram55_run0 0 0 3 11 (-100036868628965) true = box27970_4_gram55_right := by decide +kernel

private def box27970_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram55_left.bind (run row27970Orientation.signs 32 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753a253b05350b180919230a8b963b95287a39595b38593a1939683918390835273ba53b05380915341403163b973b843b896b463b498b395b391b343b150b1b031))).map Grid.toRows)
private def box27970_4_gram56_run0 : Option (Grid 12) := box27970_4_gram56_run0Rows.map Grid.ofRows
private theorem box27970_4_gram56_run0_eq : (box27970_4_gram55_left.bind (run row27970Orientation.signs 32 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753a253b05350b180919230a8b963b95287a39595b38593a1939683918390835273ba53b05380915341403163b973b843b896b463b498b395b391b343b150b1b031)) = box27970_4_gram56_run0 := by decide +kernel

private def box27970_4_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram56_run0.bind (run row27970Orientation.signs 32 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753))).map Grid.toRows)
private def box27970_4_gram56_run32 : Option (Grid 12) := box27970_4_gram56_run32Rows.map Grid.ofRows
private theorem box27970_4_gram56_run32_eq : (box27970_4_gram56_run0.bind (run row27970Orientation.signs 32 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753)) = box27970_4_gram56_run32 := by decide +kernel

private def box27970_4_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram56_run32.bind (run row27970Orientation.signs 5 0x90a4a062a281a8718271))).map Grid.toRows)
private def box27970_4_gram56_run64 : Option (Grid 12) := box27970_4_gram56_run64Rows.map Grid.ofRows
private theorem box27970_4_gram56_run64_eq : (box27970_4_gram56_run32.bind (run row27970Orientation.signs 5 0x90a4a062a281a8718271)) = box27970_4_gram56_run64 := by decide +kernel

private theorem box27970_4_gram56_run : box27970_4_gram55_left.bind (run row27970Orientation.signs 69 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753a253b05350b180919230a8b963b95287a39595b38593a1939683918390835273ba53b05380915341403163b973b843b896b463b498b395b391b343b150b1b031) = box27970_4_gram56_run64 :=
  run_from_eq row27970Orientation.signs 32 37 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753a253b05350b180919230a8b963b95287a39595b38593a1939683918390835273ba53b05380915341403163b973b843b896b463b498b395b391b343b150b1b031 box27970_4_gram56_run0_eq (run_from_eq row27970Orientation.signs 32 5 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753 box27970_4_gram56_run32_eq (box27970_4_gram56_run64_eq))

def box27970_4_gram56 : Tree 12 := .close 69 0x90a4a062a281a871827194a02190a8b960a992a6a1b4a253a0629281827194b0ba9021909230321092a6a1845274a253a06242b0219060b952b6b2a692a6a895a09565b39083ba53a753a253b05350b180919230a8b963b95287a39595b38593a1939683918390835273ba53b05380915341403163b973b843b896b463b498b395b391b343b150b1b031
private theorem box27970_4_gram56_checked : box27970_4_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram56_run (by decide +kernel)

private def box27970_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram55_right.bind (run row27970Orientation.signs 12 0x5274a8b961b3ba5363b9a39596b495b3534194b843b898b3))).map Grid.toRows)
private def box27970_4_gram57_run0 : Option (Grid 12) := box27970_4_gram57_run0Rows.map Grid.ofRows
private theorem box27970_4_gram57_run0_eq : (box27970_4_gram55_right.bind (run row27970Orientation.signs 12 0x5274a8b961b3ba5363b9a39596b495b3534194b843b898b3)) = box27970_4_gram57_run0 := by decide +kernel

private theorem box27970_4_gram57_run : box27970_4_gram55_right.bind (run row27970Orientation.signs 12 0x5274a8b961b3ba5363b9a39596b495b3534194b843b898b3) = box27970_4_gram57_run0 :=
  box27970_4_gram57_run0_eq

private def box27970_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram57_run0 0 0 1 11 (97479527409615) false).map Grid.toRows)
private def box27970_4_gram57_left : Option (Grid 12) := box27970_4_gram57_leftRows.map Grid.ofRows
private theorem box27970_4_gram57_left_eq : splitChild? row27970Orientation.signs box27970_4_gram57_run0 0 0 1 11 (97479527409615) false = box27970_4_gram57_left := by decide +kernel

private def box27970_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram57_run0 0 0 1 11 (97479527409615) true).map Grid.toRows)
private def box27970_4_gram57_right : Option (Grid 12) := box27970_4_gram57_rightRows.map Grid.ofRows
private theorem box27970_4_gram57_right_eq : splitChild? row27970Orientation.signs box27970_4_gram57_run0 0 0 1 11 (97479527409615) true = box27970_4_gram57_right := by decide +kernel

private def box27970_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram57_left.bind (run row27970Orientation.signs 29 0x60b260a2a062b281a281827121b0a8b960b9b2a6a09596b471b4a18495b394b381b3ba53a2539053a14384b153b143b152b160b150b1b451b031))).map Grid.toRows)
private def box27970_4_gram58_run0 : Option (Grid 12) := box27970_4_gram58_run0Rows.map Grid.ofRows
private theorem box27970_4_gram58_run0_eq : (box27970_4_gram57_left.bind (run row27970Orientation.signs 29 0x60b260a2a062b281a281827121b0a8b960b9b2a6a09596b471b4a18495b394b381b3ba53a2539053a14384b153b143b152b160b150b1b451b031)) = box27970_4_gram58_run0 := by decide +kernel

private theorem box27970_4_gram58_run : box27970_4_gram57_left.bind (run row27970Orientation.signs 29 0x60b260a2a062b281a281827121b0a8b960b9b2a6a09596b471b4a18495b394b381b3ba53a2539053a14384b153b143b152b160b150b1b451b031) = box27970_4_gram58_run0 :=
  box27970_4_gram58_run0_eq

def box27970_4_gram58 : Tree 12 := .close 29 0x60b260a2a062b281a281827121b0a8b960b9b2a6a09596b471b4a18495b394b381b3ba53a2539053a14384b153b143b152b160b150b1b451b031
private theorem box27970_4_gram58_checked : box27970_4_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram58_run (by decide +kernel)

private def box27970_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram57_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_4_gram59_run0 : Option (Grid 12) := box27970_4_gram59_run0Rows.map Grid.ofRows
private theorem box27970_4_gram59_run0_eq : (box27970_4_gram57_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_4_gram59_run0 := by decide +kernel

private theorem box27970_4_gram59_run : box27970_4_gram57_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_4_gram59_run0 :=
  box27970_4_gram59_run0_eq

def box27970_4_gram59 : Tree 12 := .close 1 0x41b5
private theorem box27970_4_gram59_checked : box27970_4_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram59_run (by decide +kernel)

def box27970_4_gram57 : Tree 12 := .split 12 0x5274a8b961b3ba5363b9a39596b495b3534194b843b898b3 1 11 (97479527409615) box27970_4_gram58 box27970_4_gram59
private theorem box27970_4_gram57_checked : box27970_4_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram57_run box27970_4_gram57_left_eq box27970_4_gram57_right_eq box27970_4_gram58_checked box27970_4_gram59_checked

def box27970_4_gram55 : Tree 12 := .split 9 0x84b1b74175415341b041403143b1827143b8 3 11 (-100036868628965) box27970_4_gram56 box27970_4_gram57
private theorem box27970_4_gram55_checked : box27970_4_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram55_run box27970_4_gram55_left_eq box27970_4_gram55_right_eq box27970_4_gram56_checked box27970_4_gram57_checked

private def box27970_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram54_right.bind (run row27970Orientation.signs 32 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b0b2a6a39571b45274b154ba53a25343b140b1b781b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541))).map Grid.toRows)
private def box27970_4_gram60_run0 : Option (Grid 12) := box27970_4_gram60_run0Rows.map Grid.ofRows
private theorem box27970_4_gram60_run0_eq : (box27970_4_gram54_right.bind (run row27970Orientation.signs 32 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b0b2a6a39571b45274b154ba53a25343b140b1b781b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541)) = box27970_4_gram60_run0 := by decide +kernel

private def box27970_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram60_run0.bind (run row27970Orientation.signs 32 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b0))).map Grid.toRows)
private def box27970_4_gram60_run32 : Option (Grid 12) := box27970_4_gram60_run32Rows.map Grid.ofRows
private theorem box27970_4_gram60_run32_eq : (box27970_4_gram60_run0.bind (run row27970Orientation.signs 32 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b0)) = box27970_4_gram60_run32 := by decide +kernel

private def box27970_4_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram60_run32.bind (run row27970Orientation.signs 32 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b4))).map Grid.toRows)
private def box27970_4_gram60_run64 : Option (Grid 12) := box27970_4_gram60_run64Rows.map Grid.ofRows
private theorem box27970_4_gram60_run64_eq : (box27970_4_gram60_run32.bind (run row27970Orientation.signs 32 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b4)) = box27970_4_gram60_run64 := by decide +kernel

private def box27970_4_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram60_run64.bind (run row27970Orientation.signs 30 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1))).map Grid.toRows)
private def box27970_4_gram60_run96 : Option (Grid 12) := box27970_4_gram60_run96Rows.map Grid.ofRows
private theorem box27970_4_gram60_run96_eq : (box27970_4_gram60_run64.bind (run row27970Orientation.signs 30 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1)) = box27970_4_gram60_run96 := by decide +kernel

private theorem box27970_4_gram60_run : box27970_4_gram54_right.bind (run row27970Orientation.signs 126 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b0b2a6a39571b45274b154ba53a25343b140b1b781b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541) = box27970_4_gram60_run96 :=
  run_from_eq row27970Orientation.signs 32 94 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b0b2a6a39571b45274b154ba53a25343b140b1b781b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541 box27970_4_gram60_run0_eq (run_from_eq row27970Orientation.signs 32 62 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b0 box27970_4_gram60_run32_eq (run_from_eq row27970Orientation.signs 32 30 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b4 box27970_4_gram60_run64_eq (box27970_4_gram60_run96_eq)))

def box27970_4_gram60 : Tree 12 := .close 126 0x321032b921b7b2a692a55274ba53a253ba6252b142b1b271b7415341b7212130321032b95297b2a692a5a39571b45274b154ba53a25343b152b142b1b2719271b451b7415341b72121b0321097b892b6b2a6a39571b45274b154ba53a25343b152b1b78192818271b451b7415341b03142b021b03210b2a6a39571b45274b1549283ba53a25343b152b140b1b7818271b4515341b03142b021b03210b2a6a39571b45274b154ba53a25343b152b140b1b781b45175415341b03142b021b0b2a6a39571b45274b154ba53a25343b140b1b781b45175415341b0315287a39585b471b45274b15498b385b391b3b04384b153b143b1b7818271b4517541
private theorem box27970_4_gram60_checked : box27970_4_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram60_run (by decide +kernel)

def box27970_4_gram54 : Tree 12 := .split 34 0x71b4b154b781b45171b4b154b781b45171b4b154b781b45185b471b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451 3 11 (-88303735957386) box27970_4_gram55 box27970_4_gram60
private theorem box27970_4_gram54_checked : box27970_4_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram48_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram54_run box27970_4_gram54_left_eq box27970_4_gram54_right_eq box27970_4_gram55_checked box27970_4_gram60_checked

def box27970_4_gram48 : Tree 12 := .split 2 0x75b4b451 1 11 (88303735957384) box27970_4_gram49 box27970_4_gram54
private theorem box27970_4_gram48_checked : box27970_4_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram48_run box27970_4_gram48_left_eq box27970_4_gram48_right_eq box27970_4_gram49_checked box27970_4_gram54_checked

def box27970_4_gram40 : Tree 12 := .split 0 0x0 1 11 (64837470614226) box27970_4_gram41 box27970_4_gram48
private theorem box27970_4_gram40_checked : box27970_4_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram40_run box27970_4_gram40_left_eq box27970_4_gram40_right_eq box27970_4_gram41_checked box27970_4_gram48_checked

private def box27970_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram39_right.bind (run row27970Orientation.signs 16 0xa3b9b39898b3b39898b3b39898b3b39898b3b39898b3ba5363b8b39898b3b093))).map Grid.toRows)
private def box27970_4_gram61_run0 : Option (Grid 12) := box27970_4_gram61_run0Rows.map Grid.ofRows
private theorem box27970_4_gram61_run0_eq : (box27970_4_gram39_right.bind (run row27970Orientation.signs 16 0xa3b9b39898b3b39898b3b39898b3b39898b3b39898b3ba5363b8b39898b3b093)) = box27970_4_gram61_run0 := by decide +kernel

private theorem box27970_4_gram61_run : box27970_4_gram39_right.bind (run row27970Orientation.signs 16 0xa3b9b39898b3b39898b3b39898b3b39898b3b39898b3ba5363b8b39898b3b093) = box27970_4_gram61_run0 :=
  box27970_4_gram61_run0_eq

private def box27970_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram61_run0 0 0 1 11 (64837470614226) false).map Grid.toRows)
private def box27970_4_gram61_left : Option (Grid 12) := box27970_4_gram61_leftRows.map Grid.ofRows
private theorem box27970_4_gram61_left_eq : splitChild? row27970Orientation.signs box27970_4_gram61_run0 0 0 1 11 (64837470614226) false = box27970_4_gram61_left := by decide +kernel

private def box27970_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram61_run0 0 0 1 11 (64837470614226) true).map Grid.toRows)
private def box27970_4_gram61_right : Option (Grid 12) := box27970_4_gram61_rightRows.map Grid.ofRows
private theorem box27970_4_gram61_right_eq : splitChild? row27970Orientation.signs box27970_4_gram61_run0 0 0 1 11 (64837470614226) true = box27970_4_gram61_right := by decide +kernel

private def box27970_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram61_left.bind (run row27970Orientation.signs 32 0x312032a821a8a2b632a58193ba4343b182712180b210a8b9a3b9a2b671b498b382b391b380b38193ba53b45343b1b781437121b0b2105210a3b991b8b39898b391b381b3ba5373b150b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram62_run0 : Option (Grid 12) := box27970_4_gram62_run0Rows.map Grid.ofRows
private theorem box27970_4_gram62_run0_eq : (box27970_4_gram61_left.bind (run row27970Orientation.signs 32 0x312032a821a8a2b632a58193ba4343b182712180b210a8b9a3b9a2b671b498b382b391b380b38193ba53b45343b1b781437121b0b2105210a3b991b8b39898b391b381b3ba5373b150b1b781b451b031)) = box27970_4_gram62_run0 := by decide +kernel

private def box27970_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram62_run0.bind (run row27970Orientation.signs 8 0x312032a821a8a2b632a58193ba4343b1))).map Grid.toRows)
private def box27970_4_gram62_run32 : Option (Grid 12) := box27970_4_gram62_run32Rows.map Grid.ofRows
private theorem box27970_4_gram62_run32_eq : (box27970_4_gram62_run0.bind (run row27970Orientation.signs 8 0x312032a821a8a2b632a58193ba4343b1)) = box27970_4_gram62_run32 := by decide +kernel

private theorem box27970_4_gram62_run : box27970_4_gram61_left.bind (run row27970Orientation.signs 40 0x312032a821a8a2b632a58193ba4343b182712180b210a8b9a3b9a2b671b498b382b391b380b38193ba53b45343b1b781437121b0b2105210a3b991b8b39898b391b381b3ba5373b150b1b781b451b031) = box27970_4_gram62_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x312032a821a8a2b632a58193ba4343b182712180b210a8b9a3b9a2b671b498b382b391b380b38193ba53b45343b1b781437121b0b2105210a3b991b8b39898b391b381b3ba5373b150b1b781b451b031 box27970_4_gram62_run0_eq (box27970_4_gram62_run32_eq)

def box27970_4_gram62 : Tree 12 := .close 40 0x312032a821a8a2b632a58193ba4343b182712180b210a8b9a3b9a2b671b498b382b391b380b38193ba53b45343b1b781437121b0b2105210a3b991b8b39898b391b381b3ba5373b150b1b781b451b031
private theorem box27970_4_gram62_checked : box27970_4_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram61_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram62_run (by decide +kernel)

private def box27970_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram61_right.bind (run row27970Orientation.signs 4 0xa8b991b881b361b3))).map Grid.toRows)
private def box27970_4_gram63_run0 : Option (Grid 12) := box27970_4_gram63_run0Rows.map Grid.ofRows
private theorem box27970_4_gram63_run0_eq : (box27970_4_gram61_right.bind (run row27970Orientation.signs 4 0xa8b991b881b361b3)) = box27970_4_gram63_run0 := by decide +kernel

private theorem box27970_4_gram63_run : box27970_4_gram61_right.bind (run row27970Orientation.signs 4 0xa8b991b881b361b3) = box27970_4_gram63_run0 :=
  box27970_4_gram63_run0_eq

private def box27970_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram63_run0 0 0 1 11 (88303735957384) false).map Grid.toRows)
private def box27970_4_gram63_left : Option (Grid 12) := box27970_4_gram63_leftRows.map Grid.ofRows
private theorem box27970_4_gram63_left_eq : splitChild? row27970Orientation.signs box27970_4_gram63_run0 0 0 1 11 (88303735957384) false = box27970_4_gram63_left := by decide +kernel

private def box27970_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram63_run0 0 0 1 11 (88303735957384) true).map Grid.toRows)
private def box27970_4_gram63_right : Option (Grid 12) := box27970_4_gram63_rightRows.map Grid.ofRows
private theorem box27970_4_gram63_right_eq : splitChild? row27970Orientation.signs box27970_4_gram63_run0 0 0 1 11 (88303735957384) true = box27970_4_gram63_right := by decide +kernel

private def box27970_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram63_left.bind (run row27970Orientation.signs 21 0x608260727681708160818271826161b021b0b21061a8a194b27494b391b381b380b343b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram64_run0 : Option (Grid 12) := box27970_4_gram64_run0Rows.map Grid.ofRows
private theorem box27970_4_gram64_run0_eq : (box27970_4_gram63_left.bind (run row27970Orientation.signs 21 0x608260727681708160818271826161b021b0b21061a8a194b27494b391b381b380b343b1b781b451b031)) = box27970_4_gram64_run0 := by decide +kernel

private theorem box27970_4_gram64_run : box27970_4_gram63_left.bind (run row27970Orientation.signs 21 0x608260727681708160818271826161b021b0b21061a8a194b27494b391b381b380b343b1b781b451b031) = box27970_4_gram64_run0 :=
  box27970_4_gram64_run0_eq

def box27970_4_gram64 : Tree 12 := .close 21 0x608260727681708160818271826161b021b0b21061a8a194b27494b391b381b380b343b1b781b451b031
private theorem box27970_4_gram64_checked : box27970_4_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram64_run (by decide +kernel)

private def box27970_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram63_right.bind (run row27970Orientation.signs 23 0x60826072809170919781768160818271826161b021b097b861a8a184b274b15491b381b380b384b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram65_run0 : Option (Grid 12) := box27970_4_gram65_run0Rows.map Grid.ofRows
private theorem box27970_4_gram65_run0_eq : (box27970_4_gram63_right.bind (run row27970Orientation.signs 23 0x60826072809170919781768160818271826161b021b097b861a8a184b274b15491b381b380b384b1b781b451b031)) = box27970_4_gram65_run0 := by decide +kernel

private theorem box27970_4_gram65_run : box27970_4_gram63_right.bind (run row27970Orientation.signs 23 0x60826072809170919781768160818271826161b021b097b861a8a184b274b15491b381b380b384b1b781b451b031) = box27970_4_gram65_run0 :=
  box27970_4_gram65_run0_eq

def box27970_4_gram65 : Tree 12 := .close 23 0x60826072809170919781768160818271826161b021b097b861a8a184b274b15491b381b380b384b1b781b451b031
private theorem box27970_4_gram65_checked : box27970_4_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram65_run (by decide +kernel)

def box27970_4_gram63 : Tree 12 := .split 4 0xa8b991b881b361b3 1 11 (88303735957384) box27970_4_gram64 box27970_4_gram65
private theorem box27970_4_gram63_checked : box27970_4_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram61_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram63_run box27970_4_gram63_left_eq box27970_4_gram63_right_eq box27970_4_gram64_checked box27970_4_gram65_checked

def box27970_4_gram61 : Tree 12 := .split 16 0xa3b9b39898b3b39898b3b39898b3b39898b3b39898b3ba5363b8b39898b3b093 1 11 (64837470614226) box27970_4_gram62 box27970_4_gram63
private theorem box27970_4_gram61_checked : box27970_4_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram61_run box27970_4_gram61_left_eq box27970_4_gram61_right_eq box27970_4_gram62_checked box27970_4_gram63_checked

def box27970_4_gram39 : Tree 12 := .split 1 0xb093 3 11 (-64837470614227) box27970_4_gram40 box27970_4_gram61
theorem box27970_4_gram39_checked : box27970_4_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram39_run box27970_4_gram39_left_eq box27970_4_gram39_right_eq box27970_4_gram40_checked box27970_4_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
