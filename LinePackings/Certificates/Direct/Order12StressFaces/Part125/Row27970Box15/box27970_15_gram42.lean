module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

/-! # Gram checks for row 27970 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram41_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_15_gram42_run0 : Option (Grid 12) := box27970_15_gram42_run0Rows.map Grid.ofRows
private theorem box27970_15_gram42_run0_eq : (box27970_15_gram41_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_15_gram42_run0 := by decide +kernel

private theorem box27970_15_gram42_run : box27970_15_gram41_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_15_gram42_run0 :=
  box27970_15_gram42_run0_eq

private def box27970_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram42_run0 0 0 1 11 (50899150641365) false).map Grid.toRows)
private def box27970_15_gram42_left : Option (Grid 12) := box27970_15_gram42_leftRows.map Grid.ofRows
private theorem box27970_15_gram42_left_eq : splitChild? row27970Orientation.signs box27970_15_gram42_run0 0 0 1 11 (50899150641365) false = box27970_15_gram42_left := by decide +kernel

private def box27970_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram42_run0 0 0 1 11 (50899150641365) true).map Grid.toRows)
private def box27970_15_gram42_right : Option (Grid 12) := box27970_15_gram42_rightRows.map Grid.ofRows
private theorem box27970_15_gram42_right_eq : splitChild? row27970Orientation.signs box27970_15_gram42_run0 0 0 1 11 (50899150641365) true = box27970_15_gram42_right := by decide +kernel

private def box27970_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram42_left.bind (run row27970Orientation.signs 6 0x43818193b09191b391b881b3))).map Grid.toRows)
private def box27970_15_gram43_run0 : Option (Grid 12) := box27970_15_gram43_run0Rows.map Grid.ofRows
private theorem box27970_15_gram43_run0_eq : (box27970_15_gram42_left.bind (run row27970Orientation.signs 6 0x43818193b09191b391b881b3)) = box27970_15_gram43_run0 := by decide +kernel

private theorem box27970_15_gram43_run : box27970_15_gram42_left.bind (run row27970Orientation.signs 6 0x43818193b09191b391b881b3) = box27970_15_gram43_run0 :=
  box27970_15_gram43_run0_eq

private def box27970_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram43_run0 0 0 3 11 (-108548709445532) false).map Grid.toRows)
private def box27970_15_gram43_left : Option (Grid 12) := box27970_15_gram43_leftRows.map Grid.ofRows
private theorem box27970_15_gram43_left_eq : splitChild? row27970Orientation.signs box27970_15_gram43_run0 0 0 3 11 (-108548709445532) false = box27970_15_gram43_left := by decide +kernel

private def box27970_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram43_run0 0 0 3 11 (-108548709445532) true).map Grid.toRows)
private def box27970_15_gram43_right : Option (Grid 12) := box27970_15_gram43_rightRows.map Grid.ofRows
private theorem box27970_15_gram43_right_eq : splitChild? row27970Orientation.signs box27970_15_gram43_run0 0 0 3 11 (-108548709445532) true = box27970_15_gram43_right := by decide +kernel

private def box27970_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram43_left.bind (run row27970Orientation.signs 13 0xb28121b0b28163b996a565b3819363b996a5a19598b391b3b031))).map Grid.toRows)
private def box27970_15_gram44_run0 : Option (Grid 12) := box27970_15_gram44_run0Rows.map Grid.ofRows
private theorem box27970_15_gram44_run0_eq : (box27970_15_gram43_left.bind (run row27970Orientation.signs 13 0xb28121b0b28163b996a565b3819363b996a5a19598b391b3b031)) = box27970_15_gram44_run0 := by decide +kernel

private theorem box27970_15_gram44_run : box27970_15_gram43_left.bind (run row27970Orientation.signs 13 0xb28121b0b28163b996a565b3819363b996a5a19598b391b3b031) = box27970_15_gram44_run0 :=
  box27970_15_gram44_run0_eq

private def box27970_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram44_run0 0 0 1 11 (40387761297483) false).map Grid.toRows)
private def box27970_15_gram44_left : Option (Grid 12) := box27970_15_gram44_leftRows.map Grid.ofRows
private theorem box27970_15_gram44_left_eq : splitChild? row27970Orientation.signs box27970_15_gram44_run0 0 0 1 11 (40387761297483) false = box27970_15_gram44_left := by decide +kernel

private def box27970_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram44_run0 0 0 1 11 (40387761297483) true).map Grid.toRows)
private def box27970_15_gram44_right : Option (Grid 12) := box27970_15_gram44_rightRows.map Grid.ofRows
private theorem box27970_15_gram44_right_eq : splitChild? row27970Orientation.signs box27970_15_gram44_run0 0 0 1 11 (40387761297483) true = box27970_15_gram44_right := by decide +kernel

private def box27970_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram44_left.bind (run row27970Orientation.signs 32 0x763276b1b781736132617621632161b021b0b260321063b932b960b992b671b461b38193968392836372607276b173b170b1b781b2818271903121b0b210321063b973b896b471b461b491b361b3b781b281b451b03121b0))).map Grid.toRows)
private def box27970_15_gram45_run0 : Option (Grid 12) := box27970_15_gram45_run0Rows.map Grid.ofRows
private theorem box27970_15_gram45_run0_eq : (box27970_15_gram44_left.bind (run row27970Orientation.signs 32 0x763276b1b781736132617621632161b021b0b260321063b932b960b992b671b461b38193968392836372607276b173b170b1b781b2818271903121b0b210321063b973b896b471b461b491b361b3b781b281b451b03121b0)) = box27970_15_gram45_run0 := by decide +kernel

private def box27970_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram45_run0.bind (run row27970Orientation.signs 12 0x763276b1b781736132617621632161b021b0b260321063b9))).map Grid.toRows)
private def box27970_15_gram45_run32 : Option (Grid 12) := box27970_15_gram45_run32Rows.map Grid.ofRows
private theorem box27970_15_gram45_run32_eq : (box27970_15_gram45_run0.bind (run row27970Orientation.signs 12 0x763276b1b781736132617621632161b021b0b260321063b9)) = box27970_15_gram45_run32 := by decide +kernel

private theorem box27970_15_gram45_run : box27970_15_gram44_left.bind (run row27970Orientation.signs 44 0x763276b1b781736132617621632161b021b0b260321063b932b960b992b671b461b38193968392836372607276b173b170b1b781b2818271903121b0b210321063b973b896b471b461b491b361b3b781b281b451b03121b0) = box27970_15_gram45_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0x763276b1b781736132617621632161b021b0b260321063b932b960b992b671b461b38193968392836372607276b173b170b1b781b2818271903121b0b210321063b973b896b471b461b491b361b3b781b281b451b03121b0 box27970_15_gram45_run0_eq (box27970_15_gram45_run32_eq)

def box27970_15_gram45 : Tree 12 := .close 44 0x763276b1b781736132617621632161b021b0b260321063b932b960b992b671b461b38193968392836372607276b173b170b1b781b2818271903121b0b210321063b973b896b471b461b491b361b3b781b281b451b03121b0
private theorem box27970_15_gram45_checked : box27970_15_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram45_run (by decide +kernel)

private def box27970_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram44_right.bind (run row27970Orientation.signs 25 0x40a9a0b6a095ba74607276b170b160b1a791b7819781903197b871b461b4a05494b391b361b343b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_15_gram46_run0 : Option (Grid 12) := box27970_15_gram46_run0Rows.map Grid.ofRows
private theorem box27970_15_gram46_run0_eq : (box27970_15_gram44_right.bind (run row27970Orientation.signs 25 0x40a9a0b6a095ba74607276b170b160b1a791b7819781903197b871b461b4a05494b391b361b343b150b140b1b781b451b031)) = box27970_15_gram46_run0 := by decide +kernel

private theorem box27970_15_gram46_run : box27970_15_gram44_right.bind (run row27970Orientation.signs 25 0x40a9a0b6a095ba74607276b170b160b1a791b7819781903197b871b461b4a05494b391b361b343b150b140b1b781b451b031) = box27970_15_gram46_run0 :=
  box27970_15_gram46_run0_eq

def box27970_15_gram46 : Tree 12 := .close 25 0x40a9a0b6a095ba74607276b170b160b1a791b7819781903197b871b461b4a05494b391b361b343b150b140b1b781b451b031
private theorem box27970_15_gram46_checked : box27970_15_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram46_run (by decide +kernel)

def box27970_15_gram44 : Tree 12 := .split 13 0xb28121b0b28163b996a565b3819363b996a5a19598b391b3b031 1 11 (40387761297483) box27970_15_gram45 box27970_15_gram46
private theorem box27970_15_gram44_checked : box27970_15_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram44_run box27970_15_gram44_left_eq box27970_15_gram44_right_eq box27970_15_gram45_checked box27970_15_gram46_checked

private def box27970_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram43_right.bind (run row27970Orientation.signs 31 0x63b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b363b996a58193b281b21098b391b3b031))).map Grid.toRows)
private def box27970_15_gram47_run0 : Option (Grid 12) := box27970_15_gram47_run0Rows.map Grid.ofRows
private theorem box27970_15_gram47_run0_eq : (box27970_15_gram43_right.bind (run row27970Orientation.signs 31 0x63b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b363b996a58193b281b21098b391b3b031)) = box27970_15_gram47_run0 := by decide +kernel

private theorem box27970_15_gram47_run : box27970_15_gram43_right.bind (run row27970Orientation.signs 31 0x63b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b363b996a58193b281b21098b391b3b031) = box27970_15_gram47_run0 :=
  box27970_15_gram47_run0_eq

private def box27970_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram47_run0 0 0 1 11 (40387761297483) false).map Grid.toRows)
private def box27970_15_gram47_left : Option (Grid 12) := box27970_15_gram47_leftRows.map Grid.ofRows
private theorem box27970_15_gram47_left_eq : splitChild? row27970Orientation.signs box27970_15_gram47_run0 0 0 1 11 (40387761297483) false = box27970_15_gram47_left := by decide +kernel

private def box27970_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram47_run0 0 0 1 11 (40387761297483) true).map Grid.toRows)
private def box27970_15_gram47_right : Option (Grid 12) := box27970_15_gram47_rightRows.map Grid.ofRows
private theorem box27970_15_gram47_right_eq : splitChild? row27970Orientation.signs box27970_15_gram47_run0 0 0 1 11 (40387761297483) true = box27970_15_gram47_right := by decide +kernel

private def box27970_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram47_left.bind (run row27970Orientation.signs 32 0x63727362763276b132b1b781b261762161b0321063b973b871b461b3819396836372607276b132b170b1b78161b021b0b210321063b973b896b471b494b391b361b343b1b781b2818271b451b03121b0b210))).map Grid.toRows)
private def box27970_15_gram48_run0 : Option (Grid 12) := box27970_15_gram48_run0Rows.map Grid.ofRows
private theorem box27970_15_gram48_run0_eq : (box27970_15_gram47_left.bind (run row27970Orientation.signs 32 0x63727362763276b132b1b781b261762161b0321063b973b871b461b3819396836372607276b132b170b1b78161b021b0b210321063b973b896b471b494b391b361b343b1b781b2818271b451b03121b0b210)) = box27970_15_gram48_run0 := by decide +kernel

private def box27970_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram48_run0.bind (run row27970Orientation.signs 9 0x63727362763276b132b1b781b261762161b0))).map Grid.toRows)
private def box27970_15_gram48_run32 : Option (Grid 12) := box27970_15_gram48_run32Rows.map Grid.ofRows
private theorem box27970_15_gram48_run32_eq : (box27970_15_gram48_run0.bind (run row27970Orientation.signs 9 0x63727362763276b132b1b781b261762161b0)) = box27970_15_gram48_run32 := by decide +kernel

private theorem box27970_15_gram48_run : box27970_15_gram47_left.bind (run row27970Orientation.signs 41 0x63727362763276b132b1b781b261762161b0321063b973b871b461b3819396836372607276b132b170b1b78161b021b0b210321063b973b896b471b494b391b361b343b1b781b2818271b451b03121b0b210) = box27970_15_gram48_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0x63727362763276b132b1b781b261762161b0321063b973b871b461b3819396836372607276b132b170b1b78161b021b0b210321063b973b896b471b494b391b361b343b1b781b2818271b451b03121b0b210 box27970_15_gram48_run0_eq (box27970_15_gram48_run32_eq)

def box27970_15_gram48 : Tree 12 := .close 41 0x63727362763276b132b1b781b261762161b0321063b973b871b461b3819396836372607276b132b170b1b78161b021b0b210321063b973b896b471b494b391b361b343b1b781b2818271b451b03121b0b210
private theorem box27970_15_gram48_checked : box27970_15_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram48_run (by decide +kernel)

private def box27970_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram47_right.bind (run row27970Orientation.signs 32 0x40a9a0b6ba43604360826372607276b173b170b1b78182714051ba41903161b021b0b210321063b9a395a09596b471b4a05495b394b364b391b361b353b143b180b150b140b1b781b281b451b031))).map Grid.toRows)
private def box27970_15_gram49_run0 : Option (Grid 12) := box27970_15_gram49_run0Rows.map Grid.ofRows
private theorem box27970_15_gram49_run0_eq : (box27970_15_gram47_right.bind (run row27970Orientation.signs 32 0x40a9a0b6ba43604360826372607276b173b170b1b78182714051ba41903161b021b0b210321063b9a395a09596b471b4a05495b394b364b391b361b353b143b180b150b140b1b781b281b451b031)) = box27970_15_gram49_run0 := by decide +kernel

private def box27970_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram49_run0.bind (run row27970Orientation.signs 7 0x40a9a0b6ba436043608263726072))).map Grid.toRows)
private def box27970_15_gram49_run32 : Option (Grid 12) := box27970_15_gram49_run32Rows.map Grid.ofRows
private theorem box27970_15_gram49_run32_eq : (box27970_15_gram49_run0.bind (run row27970Orientation.signs 7 0x40a9a0b6ba436043608263726072)) = box27970_15_gram49_run32 := by decide +kernel

private theorem box27970_15_gram49_run : box27970_15_gram47_right.bind (run row27970Orientation.signs 39 0x40a9a0b6ba43604360826372607276b173b170b1b78182714051ba41903161b021b0b210321063b9a395a09596b471b4a05495b394b364b391b361b353b143b180b150b140b1b781b281b451b031) = box27970_15_gram49_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x40a9a0b6ba43604360826372607276b173b170b1b78182714051ba41903161b021b0b210321063b9a395a09596b471b4a05495b394b364b391b361b353b143b180b150b140b1b781b281b451b031 box27970_15_gram49_run0_eq (box27970_15_gram49_run32_eq)

def box27970_15_gram49 : Tree 12 := .close 39 0x40a9a0b6ba43604360826372607276b173b170b1b78182714051ba41903161b021b0b210321063b9a395a09596b471b4a05495b394b364b391b361b353b143b180b150b140b1b781b281b451b031
private theorem box27970_15_gram49_checked : box27970_15_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram49_run (by decide +kernel)

def box27970_15_gram47 : Tree 12 := .split 31 0x63b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b3b28121b063b996a565b363b996a58193b281b21098b391b3b031 1 11 (40387761297483) box27970_15_gram48 box27970_15_gram49
private theorem box27970_15_gram47_checked : box27970_15_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram47_run box27970_15_gram47_left_eq box27970_15_gram47_right_eq box27970_15_gram48_checked box27970_15_gram49_checked

def box27970_15_gram43 : Tree 12 := .split 6 0x43818193b09191b391b881b3 3 11 (-108548709445532) box27970_15_gram44 box27970_15_gram47
private theorem box27970_15_gram43_checked : box27970_15_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram43_run box27970_15_gram43_left_eq box27970_15_gram43_right_eq box27970_15_gram44_checked box27970_15_gram47_checked

private def box27970_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram42_right.bind (run row27970Orientation.signs 6 0x43b875b4b274b781b451b031))).map Grid.toRows)
private def box27970_15_gram50_run0 : Option (Grid 12) := box27970_15_gram50_run0Rows.map Grid.ofRows
private theorem box27970_15_gram50_run0_eq : (box27970_15_gram42_right.bind (run row27970Orientation.signs 6 0x43b875b4b274b781b451b031)) = box27970_15_gram50_run0 := by decide +kernel

private theorem box27970_15_gram50_run : box27970_15_gram42_right.bind (run row27970Orientation.signs 6 0x43b875b4b274b781b451b031) = box27970_15_gram50_run0 :=
  box27970_15_gram50_run0_eq

private def box27970_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram50_run0 0 0 3 11 (-108548709445532) false).map Grid.toRows)
private def box27970_15_gram50_left : Option (Grid 12) := box27970_15_gram50_leftRows.map Grid.ofRows
private theorem box27970_15_gram50_left_eq : splitChild? row27970Orientation.signs box27970_15_gram50_run0 0 0 3 11 (-108548709445532) false = box27970_15_gram50_left := by decide +kernel

private def box27970_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram50_run0 0 0 3 11 (-108548709445532) true).map Grid.toRows)
private def box27970_15_gram50_right : Option (Grid 12) := box27970_15_gram50_rightRows.map Grid.ofRows
private theorem box27970_15_gram50_right_eq : splitChild? row27970Orientation.signs box27970_15_gram50_run0 0 0 3 11 (-108548709445532) true = box27970_15_gram50_right := by decide +kernel

private def box27970_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram50_left.bind (run row27970Orientation.signs 6 0xb083809191b898b391b381b3))).map Grid.toRows)
private def box27970_15_gram51_run0 : Option (Grid 12) := box27970_15_gram51_run0Rows.map Grid.ofRows
private theorem box27970_15_gram51_run0_eq : (box27970_15_gram50_left.bind (run row27970Orientation.signs 6 0xb083809191b898b391b381b3)) = box27970_15_gram51_run0 := by decide +kernel

private theorem box27970_15_gram51_run : box27970_15_gram50_left.bind (run row27970Orientation.signs 6 0xb083809191b898b391b381b3) = box27970_15_gram51_run0 :=
  box27970_15_gram51_run0_eq

private def box27970_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram51_run0 0 0 1 11 (61410539985247) false).map Grid.toRows)
private def box27970_15_gram51_left : Option (Grid 12) := box27970_15_gram51_leftRows.map Grid.ofRows
private theorem box27970_15_gram51_left_eq : splitChild? row27970Orientation.signs box27970_15_gram51_run0 0 0 1 11 (61410539985247) false = box27970_15_gram51_left := by decide +kernel

private def box27970_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram51_run0 0 0 1 11 (61410539985247) true).map Grid.toRows)
private def box27970_15_gram51_right : Option (Grid 12) := box27970_15_gram51_rightRows.map Grid.ofRows
private theorem box27970_15_gram51_right_eq : splitChild? row27970Orientation.signs box27970_15_gram51_run0 0 0 1 11 (61410539985247) true = box27970_15_gram51_right := by decide +kernel

private def box27970_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram51_left.bind (run row27970Orientation.signs 32 0x40a9a0b6ba43607276b170b1b78161b071b49083607276b180b170b160b1b781a395a09571b461b495b364b361b3819353b1b781534163b996b4a05494b391b381b343b150b140b1b451b031))).map Grid.toRows)
private def box27970_15_gram52_run0 : Option (Grid 12) := box27970_15_gram52_run0Rows.map Grid.ofRows
private theorem box27970_15_gram52_run0_eq : (box27970_15_gram51_left.bind (run row27970Orientation.signs 32 0x40a9a0b6ba43607276b170b1b78161b071b49083607276b180b170b160b1b781a395a09571b461b495b364b361b3819353b1b781534163b996b4a05494b391b381b343b150b140b1b451b031)) = box27970_15_gram52_run0 := by decide +kernel

private def box27970_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram52_run0.bind (run row27970Orientation.signs 6 0x40a9a0b6ba43607276b170b1))).map Grid.toRows)
private def box27970_15_gram52_run32 : Option (Grid 12) := box27970_15_gram52_run32Rows.map Grid.ofRows
private theorem box27970_15_gram52_run32_eq : (box27970_15_gram52_run0.bind (run row27970Orientation.signs 6 0x40a9a0b6ba43607276b170b1)) = box27970_15_gram52_run32 := by decide +kernel

private theorem box27970_15_gram52_run : box27970_15_gram51_left.bind (run row27970Orientation.signs 38 0x40a9a0b6ba43607276b170b1b78161b071b49083607276b180b170b160b1b781a395a09571b461b495b364b361b3819353b1b781534163b996b4a05494b391b381b343b150b140b1b451b031) = box27970_15_gram52_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x40a9a0b6ba43607276b170b1b78161b071b49083607276b180b170b160b1b781a395a09571b461b495b364b361b3819353b1b781534163b996b4a05494b391b381b343b150b140b1b451b031 box27970_15_gram52_run0_eq (box27970_15_gram52_run32_eq)

def box27970_15_gram52 : Tree 12 := .close 38 0x40a9a0b6ba43607276b170b1b78161b071b49083607276b180b170b160b1b781a395a09571b461b495b364b361b3819353b1b781534163b996b4a05494b391b381b343b150b140b1b451b031
private theorem box27970_15_gram52_checked : box27970_15_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram52_run (by decide +kernel)

private def box27970_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram51_right.bind (run row27970Orientation.signs 32 0x5274a253b26142b021b052b1b26121b03210b26121b0b26121b0b26121b0b26121b0b26121b061b480b484b164b1b26121b0b27461b3a893819342b063b9a39575b461b4b27495b364b391b39683527353b142b140b1b7815341b03163b973b891b896b475b463b471b4b27494b381b3b04343b1b781b451))).map Grid.toRows)
private def box27970_15_gram53_run0 : Option (Grid 12) := box27970_15_gram53_run0Rows.map Grid.ofRows
private theorem box27970_15_gram53_run0_eq : (box27970_15_gram51_right.bind (run row27970Orientation.signs 32 0x5274a253b26142b021b052b1b26121b03210b26121b0b26121b0b26121b0b26121b0b26121b061b480b484b164b1b26121b0b27461b3a893819342b063b9a39575b461b4b27495b364b391b39683527353b142b140b1b7815341b03163b973b891b896b475b463b471b4b27494b381b3b04343b1b781b451)) = box27970_15_gram53_run0 := by decide +kernel

private def box27970_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram53_run0.bind (run row27970Orientation.signs 28 0x5274a253b26142b021b052b1b26121b03210b26121b0b26121b0b26121b0b26121b0b26121b061b480b484b164b1b26121b0b27461b3a893))).map Grid.toRows)
private def box27970_15_gram53_run32 : Option (Grid 12) := box27970_15_gram53_run32Rows.map Grid.ofRows
private theorem box27970_15_gram53_run32_eq : (box27970_15_gram53_run0.bind (run row27970Orientation.signs 28 0x5274a253b26142b021b052b1b26121b03210b26121b0b26121b0b26121b0b26121b0b26121b061b480b484b164b1b26121b0b27461b3a893)) = box27970_15_gram53_run32 := by decide +kernel

private theorem box27970_15_gram53_run : box27970_15_gram51_right.bind (run row27970Orientation.signs 60 0x5274a253b26142b021b052b1b26121b03210b26121b0b26121b0b26121b0b26121b0b26121b061b480b484b164b1b26121b0b27461b3a893819342b063b9a39575b461b4b27495b364b391b39683527353b142b140b1b7815341b03163b973b891b896b475b463b471b4b27494b381b3b04343b1b781b451) = box27970_15_gram53_run32 :=
  run_from_eq row27970Orientation.signs 32 28 0x5274a253b26142b021b052b1b26121b03210b26121b0b26121b0b26121b0b26121b0b26121b061b480b484b164b1b26121b0b27461b3a893819342b063b9a39575b461b4b27495b364b391b39683527353b142b140b1b7815341b03163b973b891b896b475b463b471b4b27494b381b3b04343b1b781b451 box27970_15_gram53_run0_eq (box27970_15_gram53_run32_eq)

private def box27970_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram53_run32 0 0 3 11 (-114168162123527) false).map Grid.toRows)
private def box27970_15_gram53_left : Option (Grid 12) := box27970_15_gram53_leftRows.map Grid.ofRows
private theorem box27970_15_gram53_left_eq : splitChild? row27970Orientation.signs box27970_15_gram53_run32 0 0 3 11 (-114168162123527) false = box27970_15_gram53_left := by decide +kernel

private def box27970_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram53_run32 0 0 3 11 (-114168162123527) true).map Grid.toRows)
private def box27970_15_gram53_right : Option (Grid 12) := box27970_15_gram53_rightRows.map Grid.ofRows
private theorem box27970_15_gram53_right_eq : splitChild? row27970Orientation.signs box27970_15_gram53_run32 0 0 3 11 (-114168162123527) true = box27970_15_gram53_right := by decide +kernel

private def box27970_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram53_left.bind (run row27970Orientation.signs 32 0xb49394a043a0a340a3b9a0959083a06280b1a2b0ba90ba4060b9b2a6a09581939083a253ba4360b2a0629681b26152b021b0321060b9a39596b498b395b394b391b361b380b39083a25360b253b143b180b150b1b261b03121b03210))).map Grid.toRows)
private def box27970_15_gram54_run0 : Option (Grid 12) := box27970_15_gram54_run0Rows.map Grid.ofRows
private theorem box27970_15_gram54_run0_eq : (box27970_15_gram53_left.bind (run row27970Orientation.signs 32 0xb49394a043a0a340a3b9a0959083a06280b1a2b0ba90ba4060b9b2a6a09581939083a253ba4360b2a0629681b26152b021b0321060b9a39596b498b395b394b391b361b380b39083a25360b253b143b180b150b1b261b03121b03210)) = box27970_15_gram54_run0 := by decide +kernel

private def box27970_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram54_run0.bind (run row27970Orientation.signs 14 0xb49394a043a0a340a3b9a0959083a06280b1a2b0ba90ba4060b9b2a6))).map Grid.toRows)
private def box27970_15_gram54_run32 : Option (Grid 12) := box27970_15_gram54_run32Rows.map Grid.ofRows
private theorem box27970_15_gram54_run32_eq : (box27970_15_gram54_run0.bind (run row27970Orientation.signs 14 0xb49394a043a0a340a3b9a0959083a06280b1a2b0ba90ba4060b9b2a6)) = box27970_15_gram54_run32 := by decide +kernel

private theorem box27970_15_gram54_run : box27970_15_gram53_left.bind (run row27970Orientation.signs 46 0xb49394a043a0a340a3b9a0959083a06280b1a2b0ba90ba4060b9b2a6a09581939083a253ba4360b2a0629681b26152b021b0321060b9a39596b498b395b394b391b361b380b39083a25360b253b143b180b150b1b261b03121b03210) = box27970_15_gram54_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0xb49394a043a0a340a3b9a0959083a06280b1a2b0ba90ba4060b9b2a6a09581939083a253ba4360b2a0629681b26152b021b0321060b9a39596b498b395b394b391b361b380b39083a25360b253b143b180b150b1b261b03121b03210 box27970_15_gram54_run0_eq (box27970_15_gram54_run32_eq)

def box27970_15_gram54 : Tree 12 := .close 46 0xb49394a043a0a340a3b9a0959083a06280b1a2b0ba90ba4060b9b2a6a09581939083a253ba4360b2a0629681b26152b021b0321060b9a39596b498b395b394b391b361b380b39083a25360b253b143b180b150b1b261b03121b03210
private theorem box27970_15_gram54_checked : box27970_15_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram54_run (by decide +kernel)

private def box27970_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram53_right.bind (run row27970Orientation.signs 32 0xb0a6a0b460b2ba62b281a281827121b0ba40a8b9b2a6a89571b4a18485938193a253ba43a043a06284b152b1b781a2818271b26152b021b0321060b9b2a6a895a395a09596b4a194a8b398b395b385b394b391b381b361b3859390839453a253ba4360b2a06253b143b180b160b150b140b1b031))).map Grid.toRows)
private def box27970_15_gram55_run0 : Option (Grid 12) := box27970_15_gram55_run0Rows.map Grid.ofRows
private theorem box27970_15_gram55_run0_eq : (box27970_15_gram53_right.bind (run row27970Orientation.signs 32 0xb0a6a0b460b2ba62b281a281827121b0ba40a8b9b2a6a89571b4a18485938193a253ba43a043a06284b152b1b781a2818271b26152b021b0321060b9b2a6a895a395a09596b4a194a8b398b395b385b394b391b381b361b3859390839453a253ba4360b2a06253b143b180b160b150b140b1b031)) = box27970_15_gram55_run0 := by decide +kernel

private def box27970_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram55_run0.bind (run row27970Orientation.signs 26 0xb0a6a0b460b2ba62b281a281827121b0ba40a8b9b2a6a89571b4a18485938193a253ba43a043a06284b152b1b781a2818271b261))).map Grid.toRows)
private def box27970_15_gram55_run32 : Option (Grid 12) := box27970_15_gram55_run32Rows.map Grid.ofRows
private theorem box27970_15_gram55_run32_eq : (box27970_15_gram55_run0.bind (run row27970Orientation.signs 26 0xb0a6a0b460b2ba62b281a281827121b0ba40a8b9b2a6a89571b4a18485938193a253ba43a043a06284b152b1b781a2818271b261)) = box27970_15_gram55_run32 := by decide +kernel

private theorem box27970_15_gram55_run : box27970_15_gram53_right.bind (run row27970Orientation.signs 58 0xb0a6a0b460b2ba62b281a281827121b0ba40a8b9b2a6a89571b4a18485938193a253ba43a043a06284b152b1b781a2818271b26152b021b0321060b9b2a6a895a395a09596b4a194a8b398b395b385b394b391b381b361b3859390839453a253ba4360b2a06253b143b180b160b150b140b1b031) = box27970_15_gram55_run32 :=
  run_from_eq row27970Orientation.signs 32 26 0xb0a6a0b460b2ba62b281a281827121b0ba40a8b9b2a6a89571b4a18485938193a253ba43a043a06284b152b1b781a2818271b26152b021b0321060b9b2a6a895a395a09596b4a194a8b398b395b385b394b391b381b361b3859390839453a253ba4360b2a06253b143b180b160b150b140b1b031 box27970_15_gram55_run0_eq (box27970_15_gram55_run32_eq)

def box27970_15_gram55 : Tree 12 := .close 58 0xb0a6a0b460b2ba62b281a281827121b0ba40a8b9b2a6a89571b4a18485938193a253ba43a043a06284b152b1b781a2818271b26152b021b0321060b9b2a6a895a395a09596b4a194a8b398b395b385b394b391b381b361b3859390839453a253ba4360b2a06253b143b180b160b150b140b1b031
private theorem box27970_15_gram55_checked : box27970_15_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram55_run (by decide +kernel)

def box27970_15_gram53 : Tree 12 := .split 60 0x5274a253b26142b021b052b1b26121b03210b26121b0b26121b0b26121b0b26121b0b26121b061b480b484b164b1b26121b0b27461b3a893819342b063b9a39575b461b4b27495b364b391b39683527353b142b140b1b7815341b03163b973b891b896b475b463b471b4b27494b381b3b04343b1b781b451 3 11 (-114168162123527) box27970_15_gram54 box27970_15_gram55
private theorem box27970_15_gram53_checked : box27970_15_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram53_run box27970_15_gram53_left_eq box27970_15_gram53_right_eq box27970_15_gram54_checked box27970_15_gram55_checked

def box27970_15_gram51 : Tree 12 := .split 6 0xb083809191b898b391b381b3 1 11 (61410539985247) box27970_15_gram52 box27970_15_gram53
private theorem box27970_15_gram51_checked : box27970_15_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram51_run box27970_15_gram51_left_eq box27970_15_gram51_right_eq box27970_15_gram52_checked box27970_15_gram53_checked

private def box27970_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram50_right.bind (run row27970Orientation.signs 14 0x3210819321b091b361b3b03163b991b896b498b394b381b3b04343b1))).map Grid.toRows)
private def box27970_15_gram56_run0 : Option (Grid 12) := box27970_15_gram56_run0Rows.map Grid.ofRows
private theorem box27970_15_gram56_run0_eq : (box27970_15_gram50_right.bind (run row27970Orientation.signs 14 0x3210819321b091b361b3b03163b991b896b498b394b381b3b04343b1)) = box27970_15_gram56_run0 := by decide +kernel

private theorem box27970_15_gram56_run : box27970_15_gram50_right.bind (run row27970Orientation.signs 14 0x3210819321b091b361b3b03163b991b896b498b394b381b3b04343b1) = box27970_15_gram56_run0 :=
  box27970_15_gram56_run0_eq

private def box27970_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram56_run0 0 0 1 11 (61410539985247) false).map Grid.toRows)
private def box27970_15_gram56_left : Option (Grid 12) := box27970_15_gram56_leftRows.map Grid.ofRows
private theorem box27970_15_gram56_left_eq : splitChild? row27970Orientation.signs box27970_15_gram56_run0 0 0 1 11 (61410539985247) false = box27970_15_gram56_left := by decide +kernel

private def box27970_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram56_run0 0 0 1 11 (61410539985247) true).map Grid.toRows)
private def box27970_15_gram56_right : Option (Grid 12) := box27970_15_gram56_rightRows.map Grid.ofRows
private theorem box27970_15_gram56_right_eq : splitChild? row27970Orientation.signs box27970_15_gram56_run0 0 0 1 11 (61410539985247) true = box27970_15_gram56_right := by decide +kernel

private def box27970_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram56_left.bind (run row27970Orientation.signs 32 0x81628271826161b021b0b2a671b461b38193a253ba43607276b170b1b781527161b021b063b9a39596b471b4b27495b394b391b375b153b143b152b1b781b451b031))).map Grid.toRows)
private def box27970_15_gram57_run0 : Option (Grid 12) := box27970_15_gram57_run0Rows.map Grid.ofRows
private theorem box27970_15_gram57_run0_eq : (box27970_15_gram56_left.bind (run row27970Orientation.signs 32 0x81628271826161b021b0b2a671b461b38193a253ba43607276b170b1b781527161b021b063b9a39596b471b4b27495b394b391b375b153b143b152b1b781b451b031)) = box27970_15_gram57_run0 := by decide +kernel

private def box27970_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram57_run0.bind (run row27970Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27970_15_gram57_run32 : Option (Grid 12) := box27970_15_gram57_run32Rows.map Grid.ofRows
private theorem box27970_15_gram57_run32_eq : (box27970_15_gram57_run0.bind (run row27970Orientation.signs 1 0x8162)) = box27970_15_gram57_run32 := by decide +kernel

private theorem box27970_15_gram57_run : box27970_15_gram56_left.bind (run row27970Orientation.signs 33 0x81628271826161b021b0b2a671b461b38193a253ba43607276b170b1b781527161b021b063b9a39596b471b4b27495b394b391b375b153b143b152b1b781b451b031) = box27970_15_gram57_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0x81628271826161b021b0b2a671b461b38193a253ba43607276b170b1b781527161b021b063b9a39596b471b4b27495b394b391b375b153b143b152b1b781b451b031 box27970_15_gram57_run0_eq (box27970_15_gram57_run32_eq)

def box27970_15_gram57 : Tree 12 := .close 33 0x81628271826161b021b0b2a671b461b38193a253ba43607276b170b1b781527161b021b063b9a39596b471b4b27495b394b391b375b153b143b152b1b781b451b031
private theorem box27970_15_gram57_checked : box27970_15_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram57_run (by decide +kernel)

private def box27970_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram56_right.bind (run row27970Orientation.signs 32 0x106464b261b26182b281827142b021b082b942b792b6b2a671b4a253ba4352b1b781b2819281827152b021b03210a3b9b2a692a671b48193ba53a253ba43b78152b021b0a39596b471b4b27495b394b391b361b353b143b152b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_15_gram58_run0 : Option (Grid 12) := box27970_15_gram58_run0Rows.map Grid.ofRows
private theorem box27970_15_gram58_run0_eq : (box27970_15_gram56_right.bind (run row27970Orientation.signs 32 0x106464b261b26182b281827142b021b082b942b792b6b2a671b4a253ba4352b1b781b2819281827152b021b03210a3b9b2a692a671b48193ba53a253ba43b78152b021b0a39596b471b4b27495b394b391b361b353b143b152b142b150b140b1b781b451b031)) = box27970_15_gram58_run0 := by decide +kernel

private def box27970_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram58_run0.bind (run row27970Orientation.signs 19 0x106464b261b26182b281827142b021b082b942b792b6b2a671b4a253ba4352b1b781b2819281))).map Grid.toRows)
private def box27970_15_gram58_run32 : Option (Grid 12) := box27970_15_gram58_run32Rows.map Grid.ofRows
private theorem box27970_15_gram58_run32_eq : (box27970_15_gram58_run0.bind (run row27970Orientation.signs 19 0x106464b261b26182b281827142b021b082b942b792b6b2a671b4a253ba4352b1b781b2819281)) = box27970_15_gram58_run32 := by decide +kernel

private theorem box27970_15_gram58_run : box27970_15_gram56_right.bind (run row27970Orientation.signs 51 0x106464b261b26182b281827142b021b082b942b792b6b2a671b4a253ba4352b1b781b2819281827152b021b03210a3b9b2a692a671b48193ba53a253ba43b78152b021b0a39596b471b4b27495b394b391b361b353b143b152b142b150b140b1b781b451b031) = box27970_15_gram58_run32 :=
  run_from_eq row27970Orientation.signs 32 19 0x106464b261b26182b281827142b021b082b942b792b6b2a671b4a253ba4352b1b781b2819281827152b021b03210a3b9b2a692a671b48193ba53a253ba43b78152b021b0a39596b471b4b27495b394b391b361b353b143b152b142b150b140b1b781b451b031 box27970_15_gram58_run0_eq (box27970_15_gram58_run32_eq)

def box27970_15_gram58 : Tree 12 := .close 51 0x106464b261b26182b281827142b021b082b942b792b6b2a671b4a253ba4352b1b781b2819281827152b021b03210a3b9b2a692a671b48193ba53a253ba43b78152b021b0a39596b471b4b27495b394b391b361b353b143b152b142b150b140b1b781b451b031
private theorem box27970_15_gram58_checked : box27970_15_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram58_run (by decide +kernel)

def box27970_15_gram56 : Tree 12 := .split 14 0x3210819321b091b361b3b03163b991b896b498b394b381b3b04343b1 1 11 (61410539985247) box27970_15_gram57 box27970_15_gram58
private theorem box27970_15_gram56_checked : box27970_15_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram56_run box27970_15_gram56_left_eq box27970_15_gram56_right_eq box27970_15_gram57_checked box27970_15_gram58_checked

def box27970_15_gram50 : Tree 12 := .split 6 0x43b875b4b274b781b451b031 3 11 (-108548709445532) box27970_15_gram51 box27970_15_gram56
private theorem box27970_15_gram50_checked : box27970_15_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram50_run box27970_15_gram50_left_eq box27970_15_gram50_right_eq box27970_15_gram51_checked box27970_15_gram56_checked

def box27970_15_gram42 : Tree 12 := .split 1 0x98b3 1 11 (50899150641365) box27970_15_gram43 box27970_15_gram50
theorem box27970_15_gram42_checked : box27970_15_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram42_run box27970_15_gram42_left_eq box27970_15_gram42_right_eq box27970_15_gram43_checked box27970_15_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
