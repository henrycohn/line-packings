module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_6_gram11_run : box27970_6_gram10_left.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram10_left :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram10_left

private def box27970_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram10_left 0 0 3 11 (-136507749586644) false).map Grid.toRows)
private def box27970_6_gram11_left : Option (Grid 12) := box27970_6_gram11_leftRows.map Grid.ofRows
private theorem box27970_6_gram11_left_eq : splitChild? row27970Orientation.signs box27970_6_gram10_left 0 0 3 11 (-136507749586644) false = box27970_6_gram11_left := by decide +kernel

private def box27970_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram10_left 0 0 3 11 (-136507749586644) true).map Grid.toRows)
private def box27970_6_gram11_right : Option (Grid 12) := box27970_6_gram11_rightRows.map Grid.ofRows
private theorem box27970_6_gram11_right_eq : splitChild? row27970Orientation.signs box27970_6_gram10_left 0 0 3 11 (-136507749586644) true = box27970_6_gram11_right := by decide +kernel

private def box27970_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram11_left.bind (run row27970Orientation.signs 4 0x61b363b9809398b3))).map Grid.toRows)
private def box27970_6_gram12_run0 : Option (Grid 12) := box27970_6_gram12_run0Rows.map Grid.ofRows
private theorem box27970_6_gram12_run0_eq : (box27970_6_gram11_left.bind (run row27970Orientation.signs 4 0x61b363b9809398b3)) = box27970_6_gram12_run0 := by decide +kernel

private theorem box27970_6_gram12_run : box27970_6_gram11_left.bind (run row27970Orientation.signs 4 0x61b363b9809398b3) = box27970_6_gram12_run0 :=
  box27970_6_gram12_run0_eq

private def box27970_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram12_run0 0 0 1 11 (35435645785528) false).map Grid.toRows)
private def box27970_6_gram12_left : Option (Grid 12) := box27970_6_gram12_leftRows.map Grid.ofRows
private theorem box27970_6_gram12_left_eq : splitChild? row27970Orientation.signs box27970_6_gram12_run0 0 0 1 11 (35435645785528) false = box27970_6_gram12_left := by decide +kernel

private def box27970_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram12_run0 0 0 1 11 (35435645785528) true).map Grid.toRows)
private def box27970_6_gram12_right : Option (Grid 12) := box27970_6_gram12_rightRows.map Grid.ofRows
private theorem box27970_6_gram12_right_eq : splitChild? row27970Orientation.signs box27970_6_gram12_run0 0 0 1 11 (35435645785528) true = box27970_6_gram12_right := by decide +kernel

private def box27970_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram12_left.bind (run row27970Orientation.signs 11 0x71b4b78171b4b78171b4b78171b461b4b083b781b451))).map Grid.toRows)
private def box27970_6_gram13_run0 : Option (Grid 12) := box27970_6_gram13_run0Rows.map Grid.ofRows
private theorem box27970_6_gram13_run0_eq : (box27970_6_gram12_left.bind (run row27970Orientation.signs 11 0x71b4b78171b4b78171b4b78171b461b4b083b781b451)) = box27970_6_gram13_run0 := by decide +kernel

private theorem box27970_6_gram13_run : box27970_6_gram12_left.bind (run row27970Orientation.signs 11 0x71b4b78171b4b78171b4b78171b461b4b083b781b451) = box27970_6_gram13_run0 :=
  box27970_6_gram13_run0_eq

private def box27970_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram13_run0 0 0 3 11 (-148152113736711) false).map Grid.toRows)
private def box27970_6_gram13_left : Option (Grid 12) := box27970_6_gram13_leftRows.map Grid.ofRows
private theorem box27970_6_gram13_left_eq : splitChild? row27970Orientation.signs box27970_6_gram13_run0 0 0 3 11 (-148152113736711) false = box27970_6_gram13_left := by decide +kernel

private def box27970_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram13_run0 0 0 3 11 (-148152113736711) true).map Grid.toRows)
private def box27970_6_gram13_right : Option (Grid 12) := box27970_6_gram13_rightRows.map Grid.ofRows
private theorem box27970_6_gram13_right_eq : splitChild? row27970Orientation.signs box27970_6_gram13_run0 0 0 3 11 (-148152113736711) true = box27970_6_gram13_right := by decide +kernel

private def box27970_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram13_left.bind (run row27970Orientation.signs 6 0x968161b464b1619898b391b3))).map Grid.toRows)
private def box27970_6_gram14_run0 : Option (Grid 12) := box27970_6_gram14_run0Rows.map Grid.ofRows
private theorem box27970_6_gram14_run0_eq : (box27970_6_gram13_left.bind (run row27970Orientation.signs 6 0x968161b464b1619898b391b3)) = box27970_6_gram14_run0 := by decide +kernel

private theorem box27970_6_gram14_run : box27970_6_gram13_left.bind (run row27970Orientation.signs 6 0x968161b464b1619898b391b3) = box27970_6_gram14_run0 :=
  box27970_6_gram14_run0_eq

private def box27970_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram14_run0 0 0 1 11 (27749876935753) false).map Grid.toRows)
private def box27970_6_gram14_left : Option (Grid 12) := box27970_6_gram14_leftRows.map Grid.ofRows
private theorem box27970_6_gram14_left_eq : splitChild? row27970Orientation.signs box27970_6_gram14_run0 0 0 1 11 (27749876935753) false = box27970_6_gram14_left := by decide +kernel

private def box27970_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram14_run0 0 0 1 11 (27749876935753) true).map Grid.toRows)
private def box27970_6_gram14_right : Option (Grid 12) := box27970_6_gram14_rightRows.map Grid.ofRows
private theorem box27970_6_gram14_right_eq : splitChild? row27970Orientation.signs box27970_6_gram14_run0 0 0 1 11 (27749876935753) true = box27970_6_gram14_right := by decide +kernel

private def box27970_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram14_left.bind (run row27970Orientation.signs 19 0xb2818271b261826161b021b0b26060b9619871b481b39083607276b180b170b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram15_run0 : Option (Grid 12) := box27970_6_gram15_run0Rows.map Grid.ofRows
private theorem box27970_6_gram15_run0_eq : (box27970_6_gram14_left.bind (run row27970Orientation.signs 19 0xb2818271b261826161b021b0b26060b9619871b481b39083607276b180b170b1b781b451b031)) = box27970_6_gram15_run0 := by decide +kernel

private theorem box27970_6_gram15_run : box27970_6_gram14_left.bind (run row27970Orientation.signs 19 0xb2818271b261826161b021b0b26060b9619871b481b39083607276b180b170b1b781b451b031) = box27970_6_gram15_run0 :=
  box27970_6_gram15_run0_eq

def box27970_6_gram15 : Tree 12 := .close 19 0xb2818271b261826161b021b0b26060b9619871b481b39083607276b180b170b1b781b451b031
private theorem box27970_6_gram15_checked : box27970_6_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram15_run (by decide +kernel)

private def box27970_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram14_right.bind (run row27970Orientation.signs 9 0x706276b170b160b1b78171b461b4b451b031))).map Grid.toRows)
private def box27970_6_gram16_run0 : Option (Grid 12) := box27970_6_gram16_run0Rows.map Grid.ofRows
private theorem box27970_6_gram16_run0_eq : (box27970_6_gram14_right.bind (run row27970Orientation.signs 9 0x706276b170b160b1b78171b461b4b451b031)) = box27970_6_gram16_run0 := by decide +kernel

private theorem box27970_6_gram16_run : box27970_6_gram14_right.bind (run row27970Orientation.signs 9 0x706276b170b160b1b78171b461b4b451b031) = box27970_6_gram16_run0 :=
  box27970_6_gram16_run0_eq

def box27970_6_gram16 : Tree 12 := .close 9 0x706276b170b160b1b78171b461b4b451b031
private theorem box27970_6_gram16_checked : box27970_6_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram16_run (by decide +kernel)

def box27970_6_gram14 : Tree 12 := .split 6 0x968161b464b1619898b391b3 1 11 (27749876935753) box27970_6_gram15 box27970_6_gram16
private theorem box27970_6_gram14_checked : box27970_6_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram14_run box27970_6_gram14_left_eq box27970_6_gram14_right_eq box27970_6_gram15_checked box27970_6_gram16_checked

private def box27970_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram13_right.bind (run row27970Orientation.signs 16 0x706276b1603161b0631063b9607276b170b1b7819681619898b391b381b3b031))).map Grid.toRows)
private def box27970_6_gram17_run0 : Option (Grid 12) := box27970_6_gram17_run0Rows.map Grid.ofRows
private theorem box27970_6_gram17_run0_eq : (box27970_6_gram13_right.bind (run row27970Orientation.signs 16 0x706276b1603161b0631063b9607276b170b1b7819681619898b391b381b3b031)) = box27970_6_gram17_run0 := by decide +kernel

private theorem box27970_6_gram17_run : box27970_6_gram13_right.bind (run row27970Orientation.signs 16 0x706276b1603161b0631063b9607276b170b1b7819681619898b391b381b3b031) = box27970_6_gram17_run0 :=
  box27970_6_gram17_run0_eq

def box27970_6_gram17 : Tree 12 := .close 16 0x706276b1603161b0631063b9607276b170b1b7819681619898b391b381b3b031
private theorem box27970_6_gram17_checked : box27970_6_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram17_run (by decide +kernel)

def box27970_6_gram13 : Tree 12 := .split 11 0x71b4b78171b4b78171b4b78171b461b4b083b781b451 3 11 (-148152113736711) box27970_6_gram14 box27970_6_gram17
private theorem box27970_6_gram13_checked : box27970_6_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram13_run box27970_6_gram13_left_eq box27970_6_gram13_right_eq box27970_6_gram14_checked box27970_6_gram17_checked

private def box27970_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram12_right.bind (run row27970Orientation.signs 32 0x71b461b470b464b140b1b781a09571b461b3b08380b150b1b78163b996b471b4b08380b1b78194b071b4b08380b140b1b781b08380b143b871b4b08384b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram18_run0 : Option (Grid 12) := box27970_6_gram18_run0Rows.map Grid.ofRows
private theorem box27970_6_gram18_run0_eq : (box27970_6_gram12_right.bind (run row27970Orientation.signs 32 0x71b461b470b464b140b1b781a09571b461b3b08380b150b1b78163b996b471b4b08380b1b78194b071b4b08380b140b1b781b08380b143b871b4b08384b1b781b451b031)) = box27970_6_gram18_run0 := by decide +kernel

private def box27970_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram18_run0.bind (run row27970Orientation.signs 2 0x71b461b4))).map Grid.toRows)
private def box27970_6_gram18_run32 : Option (Grid 12) := box27970_6_gram18_run32Rows.map Grid.ofRows
private theorem box27970_6_gram18_run32_eq : (box27970_6_gram18_run0.bind (run row27970Orientation.signs 2 0x71b461b4)) = box27970_6_gram18_run32 := by decide +kernel

private theorem box27970_6_gram18_run : box27970_6_gram12_right.bind (run row27970Orientation.signs 34 0x71b461b470b464b140b1b781a09571b461b3b08380b150b1b78163b996b471b4b08380b1b78194b071b4b08380b140b1b781b08380b143b871b4b08384b1b781b451b031) = box27970_6_gram18_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x71b461b470b464b140b1b781a09571b461b3b08380b150b1b78163b996b471b4b08380b1b78194b071b4b08380b140b1b781b08380b143b871b4b08384b1b781b451b031 box27970_6_gram18_run0_eq (box27970_6_gram18_run32_eq)

private def box27970_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram18_run32 0 0 3 11 (-148152113736711) false).map Grid.toRows)
private def box27970_6_gram18_left : Option (Grid 12) := box27970_6_gram18_leftRows.map Grid.ofRows
private theorem box27970_6_gram18_left_eq : splitChild? row27970Orientation.signs box27970_6_gram18_run32 0 0 3 11 (-148152113736711) false = box27970_6_gram18_left := by decide +kernel

private def box27970_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram18_run32 0 0 3 11 (-148152113736711) true).map Grid.toRows)
private def box27970_6_gram18_right : Option (Grid 12) := box27970_6_gram18_rightRows.map Grid.ofRows
private theorem box27970_6_gram18_right_eq : splitChild? row27970Orientation.signs box27970_6_gram18_run32 0 0 3 11 (-148152113736711) true = box27970_6_gram18_right := by decide +kernel

private def box27970_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram18_left.bind (run row27970Orientation.signs 32 0xb0a6ba74a7b3ba93a0536072a062706276b1b78161b0a3b960b9619871b470b4ba7481939183a753607276b175b170b150b140b1b78196815341a3b973b8619871b470b4ba7498b391b3ba93b08343b180b1b781b031a740))).map Grid.toRows)
private def box27970_6_gram19_run0 : Option (Grid 12) := box27970_6_gram19_run0Rows.map Grid.ofRows
private theorem box27970_6_gram19_run0_eq : (box27970_6_gram18_left.bind (run row27970Orientation.signs 32 0xb0a6ba74a7b3ba93a0536072a062706276b1b78161b0a3b960b9619871b470b4ba7481939183a753607276b175b170b150b140b1b78196815341a3b973b8619871b470b4ba7498b391b3ba93b08343b180b1b781b031a740)) = box27970_6_gram19_run0 := by decide +kernel

private def box27970_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram19_run0.bind (run row27970Orientation.signs 12 0xb0a6ba74a7b3ba93a0536072a062706276b1b78161b0a3b9))).map Grid.toRows)
private def box27970_6_gram19_run32 : Option (Grid 12) := box27970_6_gram19_run32Rows.map Grid.ofRows
private theorem box27970_6_gram19_run32_eq : (box27970_6_gram19_run0.bind (run row27970Orientation.signs 12 0xb0a6ba74a7b3ba93a0536072a062706276b1b78161b0a3b9)) = box27970_6_gram19_run32 := by decide +kernel

private theorem box27970_6_gram19_run : box27970_6_gram18_left.bind (run row27970Orientation.signs 44 0xb0a6ba74a7b3ba93a0536072a062706276b1b78161b0a3b960b9619871b470b4ba7481939183a753607276b175b170b150b140b1b78196815341a3b973b8619871b470b4ba7498b391b3ba93b08343b180b1b781b031a740) = box27970_6_gram19_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0xb0a6ba74a7b3ba93a0536072a062706276b1b78161b0a3b960b9619871b470b4ba7481939183a753607276b175b170b150b140b1b78196815341a3b973b8619871b470b4ba7498b391b3ba93b08343b180b1b781b031a740 box27970_6_gram19_run0_eq (box27970_6_gram19_run32_eq)

def box27970_6_gram19 : Tree 12 := .close 44 0xb0a6ba74a7b3ba93a0536072a062706276b1b78161b0a3b960b9619871b470b4ba7481939183a753607276b175b170b150b140b1b78196815341a3b973b8619871b470b4ba7498b391b3ba93b08343b180b1b781b031a740
private theorem box27970_6_gram19_checked : box27970_6_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram19_run (by decide +kernel)

private def box27970_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram18_right.bind (run row27970Orientation.signs 17 0x631063b960b96072706276b160b1968161b0619898b391b3607276b170b1b781b031))).map Grid.toRows)
private def box27970_6_gram20_run0 : Option (Grid 12) := box27970_6_gram20_run0Rows.map Grid.ofRows
private theorem box27970_6_gram20_run0_eq : (box27970_6_gram18_right.bind (run row27970Orientation.signs 17 0x631063b960b96072706276b160b1968161b0619898b391b3607276b170b1b781b031)) = box27970_6_gram20_run0 := by decide +kernel

private theorem box27970_6_gram20_run : box27970_6_gram18_right.bind (run row27970Orientation.signs 17 0x631063b960b96072706276b160b1968161b0619898b391b3607276b170b1b781b031) = box27970_6_gram20_run0 :=
  box27970_6_gram20_run0_eq

def box27970_6_gram20 : Tree 12 := .close 17 0x631063b960b96072706276b160b1968161b0619898b391b3607276b170b1b781b031
private theorem box27970_6_gram20_checked : box27970_6_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram20_run (by decide +kernel)

def box27970_6_gram18 : Tree 12 := .split 34 0x71b461b470b464b140b1b781a09571b461b3b08380b150b1b78163b996b471b4b08380b1b78194b071b4b08380b140b1b781b08380b143b871b4b08384b1b781b451b031 3 11 (-148152113736711) box27970_6_gram19 box27970_6_gram20
private theorem box27970_6_gram18_checked : box27970_6_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram18_run box27970_6_gram18_left_eq box27970_6_gram18_right_eq box27970_6_gram19_checked box27970_6_gram20_checked

def box27970_6_gram12 : Tree 12 := .split 4 0x61b363b9809398b3 1 11 (35435645785528) box27970_6_gram13 box27970_6_gram18
private theorem box27970_6_gram12_checked : box27970_6_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram12_run box27970_6_gram12_left_eq box27970_6_gram12_right_eq box27970_6_gram13_checked box27970_6_gram18_checked

private def box27970_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram11_right.bind (run row27970Orientation.signs 5 0xb083809363b991b898b3))).map Grid.toRows)
private def box27970_6_gram21_run0 : Option (Grid 12) := box27970_6_gram21_run0Rows.map Grid.ofRows
private theorem box27970_6_gram21_run0_eq : (box27970_6_gram11_right.bind (run row27970Orientation.signs 5 0xb083809363b991b898b3)) = box27970_6_gram21_run0 := by decide +kernel

private theorem box27970_6_gram21_run : box27970_6_gram11_right.bind (run row27970Orientation.signs 5 0xb083809363b991b898b3) = box27970_6_gram21_run0 :=
  box27970_6_gram21_run0_eq

private def box27970_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram21_run0 0 0 1 11 (35435645785528) false).map Grid.toRows)
private def box27970_6_gram21_left : Option (Grid 12) := box27970_6_gram21_leftRows.map Grid.ofRows
private theorem box27970_6_gram21_left_eq : splitChild? row27970Orientation.signs box27970_6_gram21_run0 0 0 1 11 (35435645785528) false = box27970_6_gram21_left := by decide +kernel

private def box27970_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram21_run0 0 0 1 11 (35435645785528) true).map Grid.toRows)
private def box27970_6_gram21_right : Option (Grid 12) := box27970_6_gram21_rightRows.map Grid.ofRows
private theorem box27970_6_gram21_right_eq : splitChild? row27970Orientation.signs box27970_6_gram21_run0 0 0 1 11 (35435645785528) true = box27970_6_gram21_right := by decide +kernel

private def box27970_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram21_left.bind (run row27970Orientation.signs 29 0x60b9908696838063607263b180b170b1b781768161b071b48193607276b170b1b78191b871b461b38193b78163b996b461b491b381b3b451b031))).map Grid.toRows)
private def box27970_6_gram22_run0 : Option (Grid 12) := box27970_6_gram22_run0Rows.map Grid.ofRows
private theorem box27970_6_gram22_run0_eq : (box27970_6_gram21_left.bind (run row27970Orientation.signs 29 0x60b9908696838063607263b180b170b1b781768161b071b48193607276b170b1b78191b871b461b38193b78163b996b461b491b381b3b451b031)) = box27970_6_gram22_run0 := by decide +kernel

private theorem box27970_6_gram22_run : box27970_6_gram21_left.bind (run row27970Orientation.signs 29 0x60b9908696838063607263b180b170b1b781768161b071b48193607276b170b1b78191b871b461b38193b78163b996b461b491b381b3b451b031) = box27970_6_gram22_run0 :=
  box27970_6_gram22_run0_eq

def box27970_6_gram22 : Tree 12 := .close 29 0x60b9908696838063607263b180b170b1b781768161b071b48193607276b170b1b78191b871b461b38193b78163b996b461b491b381b3b451b031
private theorem box27970_6_gram22_checked : box27970_6_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram22_run (by decide +kernel)

private def box27970_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram21_right.bind (run row27970Orientation.signs 32 0xba60ba40a0b6607276b170b160b1b78161b071b461b38193a043607276b170b140b1b781b03163b9a09596b471b494b391b3ba43b043504343b1b78143b891b871b461b481b361b384b150b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram23_run0 : Option (Grid 12) := box27970_6_gram23_run0Rows.map Grid.ofRows
private theorem box27970_6_gram23_run0_eq : (box27970_6_gram21_right.bind (run row27970Orientation.signs 32 0xba60ba40a0b6607276b170b160b1b78161b071b461b38193a043607276b170b140b1b781b03163b9a09596b471b494b391b3ba43b043504343b1b78143b891b871b461b481b361b384b150b1b781b451b031)) = box27970_6_gram23_run0 := by decide +kernel

private def box27970_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram23_run0.bind (run row27970Orientation.signs 9 0xba60ba40a0b6607276b170b160b1b78161b0))).map Grid.toRows)
private def box27970_6_gram23_run32 : Option (Grid 12) := box27970_6_gram23_run32Rows.map Grid.ofRows
private theorem box27970_6_gram23_run32_eq : (box27970_6_gram23_run0.bind (run row27970Orientation.signs 9 0xba60ba40a0b6607276b170b160b1b78161b0)) = box27970_6_gram23_run32 := by decide +kernel

private theorem box27970_6_gram23_run : box27970_6_gram21_right.bind (run row27970Orientation.signs 41 0xba60ba40a0b6607276b170b160b1b78161b071b461b38193a043607276b170b140b1b781b03163b9a09596b471b494b391b3ba43b043504343b1b78143b891b871b461b481b361b384b150b1b781b451b031) = box27970_6_gram23_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0xba60ba40a0b6607276b170b160b1b78161b071b461b38193a043607276b170b140b1b781b03163b9a09596b471b494b391b3ba43b043504343b1b78143b891b871b461b481b361b384b150b1b781b451b031 box27970_6_gram23_run0_eq (box27970_6_gram23_run32_eq)

def box27970_6_gram23 : Tree 12 := .close 41 0xba60ba40a0b6607276b170b160b1b78161b071b461b38193a043607276b170b140b1b781b03163b9a09596b471b494b391b3ba43b043504343b1b78143b891b871b461b481b361b384b150b1b781b451b031
private theorem box27970_6_gram23_checked : box27970_6_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram23_run (by decide +kernel)

def box27970_6_gram21 : Tree 12 := .split 5 0xb083809363b991b898b3 1 11 (35435645785528) box27970_6_gram22 box27970_6_gram23
private theorem box27970_6_gram21_checked : box27970_6_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram21_run box27970_6_gram21_left_eq box27970_6_gram21_right_eq box27970_6_gram22_checked box27970_6_gram23_checked

def box27970_6_gram11 : Tree 12 := .split 0 0x0 3 11 (-136507749586644) box27970_6_gram12 box27970_6_gram21
theorem box27970_6_gram11_checked : box27970_6_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram11_run box27970_6_gram11_left_eq box27970_6_gram11_right_eq box27970_6_gram12_checked box27970_6_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
