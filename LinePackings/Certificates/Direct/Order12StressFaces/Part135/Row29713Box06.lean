module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box29713_6_start : Option (Grid 12) := box29713_6_startRows.map Grid.ofRows
private theorem box29713_6_start_eq : (some (angleStart row29713Pattern row29713Cuts (206004498580110, 206373934487043))) = box29713_6_start := by decide +kernel

private def box29713_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_start.bind (run row29713Orientation.signs 4 0xa8648563b891a470))).map Grid.toRows)
private def box29713_6_gram0_run0 : Option (Grid 12) := box29713_6_gram0_run0Rows.map Grid.ofRows
private theorem box29713_6_gram0_run0_eq : (box29713_6_start.bind (run row29713Orientation.signs 4 0xa8648563b891a470)) = box29713_6_gram0_run0 := by decide +kernel

private theorem box29713_6_gram0_run : box29713_6_start.bind (run row29713Orientation.signs 4 0xa8648563b891a470) = box29713_6_gram0_run0 :=
  box29713_6_gram0_run0_eq

private def box29713_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram0_run0 0 0 1 10 (113914578479183) false).map Grid.toRows)
private def box29713_6_gram0_left : Option (Grid 12) := box29713_6_gram0_leftRows.map Grid.ofRows
private theorem box29713_6_gram0_left_eq : splitChild? row29713Orientation.signs box29713_6_gram0_run0 0 0 1 10 (113914578479183) false = box29713_6_gram0_left := by decide +kernel

private def box29713_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram0_run0 0 0 1 10 (113914578479183) true).map Grid.toRows)
private def box29713_6_gram0_right : Option (Grid 12) := box29713_6_gram0_rightRows.map Grid.ofRows
private theorem box29713_6_gram0_right_eq : splitChild? row29713Orientation.signs box29713_6_gram0_run0 0 0 1 10 (113914578479183) true = box29713_6_gram0_right := by decide +kernel

private theorem box29713_6_gram1_run : box29713_6_gram0_left.bind (run row29713Orientation.signs 0 0x0) = box29713_6_gram0_left :=
  run_from_zero row29713Orientation.signs 0 box29713_6_gram0_left

private def box29713_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram0_left 0 0 5 10 (-99543001749589) false).map Grid.toRows)
private def box29713_6_gram1_left : Option (Grid 12) := box29713_6_gram1_leftRows.map Grid.ofRows
private theorem box29713_6_gram1_left_eq : splitChild? row29713Orientation.signs box29713_6_gram0_left 0 0 5 10 (-99543001749589) false = box29713_6_gram1_left := by decide +kernel

private def box29713_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram0_left 0 0 5 10 (-99543001749589) true).map Grid.toRows)
private def box29713_6_gram1_right : Option (Grid 12) := box29713_6_gram1_rightRows.map Grid.ofRows
private theorem box29713_6_gram1_right_eq : splitChild? row29713Orientation.signs box29713_6_gram0_left 0 0 5 10 (-99543001749589) true = box29713_6_gram1_right := by decide +kernel

private def box29713_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram1_left.bind (run row29713Orientation.signs 1 0xa953))).map Grid.toRows)
private def box29713_6_gram2_run0 : Option (Grid 12) := box29713_6_gram2_run0Rows.map Grid.ofRows
private theorem box29713_6_gram2_run0_eq : (box29713_6_gram1_left.bind (run row29713Orientation.signs 1 0xa953)) = box29713_6_gram2_run0 := by decide +kernel

private theorem box29713_6_gram2_run : box29713_6_gram1_left.bind (run row29713Orientation.signs 1 0xa953) = box29713_6_gram2_run0 :=
  box29713_6_gram2_run0_eq

private def box29713_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram2_run0 0 0 1 10 (69217702881028) false).map Grid.toRows)
private def box29713_6_gram2_left : Option (Grid 12) := box29713_6_gram2_leftRows.map Grid.ofRows
private theorem box29713_6_gram2_left_eq : splitChild? row29713Orientation.signs box29713_6_gram2_run0 0 0 1 10 (69217702881028) false = box29713_6_gram2_left := by decide +kernel

private def box29713_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram2_run0 0 0 1 10 (69217702881028) true).map Grid.toRows)
private def box29713_6_gram2_right : Option (Grid 12) := box29713_6_gram2_rightRows.map Grid.ofRows
private theorem box29713_6_gram2_right_eq : splitChild? row29713Orientation.signs box29713_6_gram2_run0 0 0 1 10 (69217702881028) true = box29713_6_gram2_right := by decide +kernel

private def box29713_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram2_left.bind (run row29713Orientation.signs 20 0x985495b185b195a185a194a1b891a891a451a54195bab1a985a691a3a593a193a9b1a8b1a931a831))).map Grid.toRows)
private def box29713_6_gram3_run0 : Option (Grid 12) := box29713_6_gram3_run0Rows.map Grid.ofRows
private theorem box29713_6_gram3_run0_eq : (box29713_6_gram2_left.bind (run row29713Orientation.signs 20 0x985495b185b195a185a194a1b891a891a451a54195bab1a985a691a3a593a193a9b1a8b1a931a831)) = box29713_6_gram3_run0 := by decide +kernel

private theorem box29713_6_gram3_run : box29713_6_gram2_left.bind (run row29713Orientation.signs 20 0x985495b185b195a185a194a1b891a891a451a54195bab1a985a691a3a593a193a9b1a8b1a931a831) = box29713_6_gram3_run0 :=
  box29713_6_gram3_run0_eq

def box29713_6_gram3 : Tree 12 := .close 20 0x985495b185b195a185a194a1b891a891a451a54195bab1a985a691a3a593a193a9b1a8b1a931a831
private theorem box29713_6_gram3_checked : box29713_6_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_6_gram3_run (by decide +kernel)

private def box29713_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram2_right.bind (run row29713Orientation.signs 15 0x85a6a85385a6a85385a6a85385a6a85385a6a874a8b187b1a891a9b1a541))).map Grid.toRows)
private def box29713_6_gram4_run0 : Option (Grid 12) := box29713_6_gram4_run0Rows.map Grid.ofRows
private theorem box29713_6_gram4_run0_eq : (box29713_6_gram2_right.bind (run row29713Orientation.signs 15 0x85a6a85385a6a85385a6a85385a6a85385a6a874a8b187b1a891a9b1a541)) = box29713_6_gram4_run0 := by decide +kernel

private theorem box29713_6_gram4_run : box29713_6_gram2_right.bind (run row29713Orientation.signs 15 0x85a6a85385a6a85385a6a85385a6a85385a6a874a8b187b1a891a9b1a541) = box29713_6_gram4_run0 :=
  box29713_6_gram4_run0_eq

private def box29713_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram4_run0 0 0 1 10 (91566140680105) false).map Grid.toRows)
private def box29713_6_gram4_left : Option (Grid 12) := box29713_6_gram4_leftRows.map Grid.ofRows
private theorem box29713_6_gram4_left_eq : splitChild? row29713Orientation.signs box29713_6_gram4_run0 0 0 1 10 (91566140680105) false = box29713_6_gram4_left := by decide +kernel

private def box29713_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram4_run0 0 0 1 10 (91566140680105) true).map Grid.toRows)
private def box29713_6_gram4_right : Option (Grid 12) := box29713_6_gram4_rightRows.map Grid.ofRows
private theorem box29713_6_gram4_right_eq : splitChild? row29713Orientation.signs box29713_6_gram4_run0 0 0 1 10 (91566140680105) true = box29713_6_gram4_right := by decide +kernel

private def box29713_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram4_left.bind (run row29713Orientation.signs 28 0xa941a490a4709486a9b596b5958494a190a140a1b6819681a931a47096ba95ba85a6b6a561a591a3a853a9b1a8b140a1a451a541a931a031))).map Grid.toRows)
private def box29713_6_gram5_run0 : Option (Grid 12) := box29713_6_gram5_run0Rows.map Grid.ofRows
private theorem box29713_6_gram5_run0_eq : (box29713_6_gram4_left.bind (run row29713Orientation.signs 28 0xa941a490a4709486a9b596b5958494a190a140a1b6819681a931a47096ba95ba85a6b6a561a591a3a853a9b1a8b140a1a451a541a931a031)) = box29713_6_gram5_run0 := by decide +kernel

private theorem box29713_6_gram5_run : box29713_6_gram4_left.bind (run row29713Orientation.signs 28 0xa941a490a4709486a9b596b5958494a190a140a1b6819681a931a47096ba95ba85a6b6a561a591a3a853a9b1a8b140a1a451a541a931a031) = box29713_6_gram5_run0 :=
  box29713_6_gram5_run0_eq

def box29713_6_gram5 : Tree 12 := .close 28 0xa941a490a4709486a9b596b5958494a190a140a1b6819681a931a47096ba95ba85a6b6a561a591a3a853a9b1a8b140a1a451a541a931a031
private theorem box29713_6_gram5_checked : box29713_6_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box29713_6_gram5_run (by decide +kernel)

private def box29713_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram4_right.bind (run row29713Orientation.signs 7 0x864161b881b6b186b6a561a5a541))).map Grid.toRows)
private def box29713_6_gram6_run0 : Option (Grid 12) := box29713_6_gram6_run0Rows.map Grid.ofRows
private theorem box29713_6_gram6_run0_eq : (box29713_6_gram4_right.bind (run row29713Orientation.signs 7 0x864161b881b6b186b6a561a5a541)) = box29713_6_gram6_run0 := by decide +kernel

private theorem box29713_6_gram6_run : box29713_6_gram4_right.bind (run row29713Orientation.signs 7 0x864161b881b6b186b6a561a5a541) = box29713_6_gram6_run0 :=
  box29713_6_gram6_run0_eq

def box29713_6_gram6 : Tree 12 := .close 7 0x864161b881b6b186b6a561a5a541
private theorem box29713_6_gram6_checked : box29713_6_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram6_run (by decide +kernel)

def box29713_6_gram4 : Tree 12 := .split 15 0x85a6a85385a6a85385a6a85385a6a85385a6a874a8b187b1a891a9b1a541 1 10 (91566140680105) box29713_6_gram5 box29713_6_gram6
private theorem box29713_6_gram4_checked : box29713_6_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_6_gram4_run box29713_6_gram4_left_eq box29713_6_gram4_right_eq box29713_6_gram5_checked box29713_6_gram6_checked

def box29713_6_gram2 : Tree 12 := .split 1 0xa953 1 10 (69217702881028) box29713_6_gram3 box29713_6_gram4
private theorem box29713_6_gram2_checked : box29713_6_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_6_gram2_run box29713_6_gram2_left_eq box29713_6_gram2_right_eq box29713_6_gram3_checked box29713_6_gram4_checked

private theorem box29713_6_gram7_run : box29713_6_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_6_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_6_gram1_right

private def box29713_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram1_right 0 0 1 10 (69217702881028) false).map Grid.toRows)
private def box29713_6_gram7_left : Option (Grid 12) := box29713_6_gram7_leftRows.map Grid.ofRows
private theorem box29713_6_gram7_left_eq : splitChild? row29713Orientation.signs box29713_6_gram1_right 0 0 1 10 (69217702881028) false = box29713_6_gram7_left := by decide +kernel

private def box29713_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram1_right 0 0 1 10 (69217702881028) true).map Grid.toRows)
private def box29713_6_gram7_right : Option (Grid 12) := box29713_6_gram7_rightRows.map Grid.ofRows
private theorem box29713_6_gram7_right_eq : splitChild? row29713Orientation.signs box29713_6_gram1_right 0 0 1 10 (69217702881028) true = box29713_6_gram7_right := by decide +kernel

private def box29713_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram7_left.bind (run row29713Orientation.signs 7 0xa5b1a541b1a991a3a193a9b1a931))).map Grid.toRows)
private def box29713_6_gram8_run0 : Option (Grid 12) := box29713_6_gram8_run0Rows.map Grid.ofRows
private theorem box29713_6_gram8_run0_eq : (box29713_6_gram7_left.bind (run row29713Orientation.signs 7 0xa5b1a541b1a991a3a193a9b1a931)) = box29713_6_gram8_run0 := by decide +kernel

private theorem box29713_6_gram8_run : box29713_6_gram7_left.bind (run row29713Orientation.signs 7 0xa5b1a541b1a991a3a193a9b1a931) = box29713_6_gram8_run0 :=
  box29713_6_gram8_run0_eq

def box29713_6_gram8 : Tree 12 := .close 7 0xa5b1a541b1a991a3a193a9b1a931
private theorem box29713_6_gram8_checked : box29713_6_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_6_gram8_run (by decide +kernel)

private def box29713_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram7_right.bind (run row29713Orientation.signs 7 0xa470a8b187b1a891a9b1a931a031))).map Grid.toRows)
private def box29713_6_gram9_run0 : Option (Grid 12) := box29713_6_gram9_run0Rows.map Grid.ofRows
private theorem box29713_6_gram9_run0_eq : (box29713_6_gram7_right.bind (run row29713Orientation.signs 7 0xa470a8b187b1a891a9b1a931a031)) = box29713_6_gram9_run0 := by decide +kernel

private theorem box29713_6_gram9_run : box29713_6_gram7_right.bind (run row29713Orientation.signs 7 0xa470a8b187b1a891a9b1a931a031) = box29713_6_gram9_run0 :=
  box29713_6_gram9_run0_eq

private def box29713_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram9_run0 0 0 5 10 (-67971111534533) false).map Grid.toRows)
private def box29713_6_gram9_left : Option (Grid 12) := box29713_6_gram9_leftRows.map Grid.ofRows
private theorem box29713_6_gram9_left_eq : splitChild? row29713Orientation.signs box29713_6_gram9_run0 0 0 5 10 (-67971111534533) false = box29713_6_gram9_left := by decide +kernel

private def box29713_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram9_run0 0 0 5 10 (-67971111534533) true).map Grid.toRows)
private def box29713_6_gram9_right : Option (Grid 12) := box29713_6_gram9_rightRows.map Grid.ofRows
private theorem box29713_6_gram9_right_eq : splitChild? row29713Orientation.signs box29713_6_gram9_run0 0 0 5 10 (-67971111534533) true = box29713_6_gram9_right := by decide +kernel

private def box29713_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram9_left.bind (run row29713Orientation.signs 2 0x76b5b6a5))).map Grid.toRows)
private def box29713_6_gram10_run0 : Option (Grid 12) := box29713_6_gram10_run0Rows.map Grid.ofRows
private theorem box29713_6_gram10_run0_eq : (box29713_6_gram9_left.bind (run row29713Orientation.signs 2 0x76b5b6a5)) = box29713_6_gram10_run0 := by decide +kernel

private theorem box29713_6_gram10_run : box29713_6_gram9_left.bind (run row29713Orientation.signs 2 0x76b5b6a5) = box29713_6_gram10_run0 :=
  box29713_6_gram10_run0_eq

private def box29713_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram10_run0 0 0 1 10 (91566140680105) false).map Grid.toRows)
private def box29713_6_gram10_left : Option (Grid 12) := box29713_6_gram10_leftRows.map Grid.ofRows
private theorem box29713_6_gram10_left_eq : splitChild? row29713Orientation.signs box29713_6_gram10_run0 0 0 1 10 (91566140680105) false = box29713_6_gram10_left := by decide +kernel

private def box29713_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram10_run0 0 0 1 10 (91566140680105) true).map Grid.toRows)
private def box29713_6_gram10_right : Option (Grid 12) := box29713_6_gram10_rightRows.map Grid.ofRows
private theorem box29713_6_gram10_right_eq : splitChild? row29713Orientation.signs box29713_6_gram10_run0 0 0 1 10 (91566140680105) true = box29713_6_gram10_right := by decide +kernel

private def box29713_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram10_left.bind (run row29713Orientation.signs 28 0xb18686b5b6a5618585a481a4a874a8b185a1b891a541a470b1a561a581a4a874708280a140a1a541a470a874a8b187b140a1a451a03171a0))).map Grid.toRows)
private def box29713_6_gram11_run0 : Option (Grid 12) := box29713_6_gram11_run0Rows.map Grid.ofRows
private theorem box29713_6_gram11_run0_eq : (box29713_6_gram10_left.bind (run row29713Orientation.signs 28 0xb18686b5b6a5618585a481a4a874a8b185a1b891a541a470b1a561a581a4a874708280a140a1a541a470a874a8b187b140a1a451a03171a0)) = box29713_6_gram11_run0 := by decide +kernel

private theorem box29713_6_gram11_run : box29713_6_gram10_left.bind (run row29713Orientation.signs 28 0xb18686b5b6a5618585a481a4a874a8b185a1b891a541a470b1a561a581a4a874708280a140a1a541a470a874a8b187b140a1a451a03171a0) = box29713_6_gram11_run0 :=
  box29713_6_gram11_run0_eq

def box29713_6_gram11 : Tree 12 := .close 28 0xb18686b5b6a5618585a481a4a874a8b185a1b891a541a470b1a561a581a4a874708280a140a1a541a470a874a8b187b140a1a451a03171a0
private theorem box29713_6_gram11_checked : box29713_6_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box29713_6_gram11_run (by decide +kernel)

private def box29713_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram10_right.bind (run row29713Orientation.signs 9 0xa8b187b1504171a0a470b0a190a140a1a031))).map Grid.toRows)
private def box29713_6_gram12_run0 : Option (Grid 12) := box29713_6_gram12_run0Rows.map Grid.ofRows
private theorem box29713_6_gram12_run0_eq : (box29713_6_gram10_right.bind (run row29713Orientation.signs 9 0xa8b187b1504171a0a470b0a190a140a1a031)) = box29713_6_gram12_run0 := by decide +kernel

private theorem box29713_6_gram12_run : box29713_6_gram10_right.bind (run row29713Orientation.signs 9 0xa8b187b1504171a0a470b0a190a140a1a031) = box29713_6_gram12_run0 :=
  box29713_6_gram12_run0_eq

private def box29713_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram12_run0 0 0 5 10 (-83757056642061) false).map Grid.toRows)
private def box29713_6_gram12_left : Option (Grid 12) := box29713_6_gram12_leftRows.map Grid.ofRows
private theorem box29713_6_gram12_left_eq : splitChild? row29713Orientation.signs box29713_6_gram12_run0 0 0 5 10 (-83757056642061) false = box29713_6_gram12_left := by decide +kernel

private def box29713_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram12_run0 0 0 5 10 (-83757056642061) true).map Grid.toRows)
private def box29713_6_gram12_right : Option (Grid 12) := box29713_6_gram12_rightRows.map Grid.ofRows
private theorem box29713_6_gram12_right_eq : splitChild? row29713Orientation.signs box29713_6_gram12_run0 0 0 5 10 (-83757056642061) true = box29713_6_gram12_right := by decide +kernel

private def box29713_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram12_left.bind (run row29713Orientation.signs 20 0x806286b1b891803181b961b88396b1868174609387b196b1b8919681b86196ba61b8b186b6a561a5))).map Grid.toRows)
private def box29713_6_gram13_run0 : Option (Grid 12) := box29713_6_gram13_run0Rows.map Grid.ofRows
private theorem box29713_6_gram13_run0_eq : (box29713_6_gram12_left.bind (run row29713Orientation.signs 20 0x806286b1b891803181b961b88396b1868174609387b196b1b8919681b86196ba61b8b186b6a561a5)) = box29713_6_gram13_run0 := by decide +kernel

private theorem box29713_6_gram13_run : box29713_6_gram12_left.bind (run row29713Orientation.signs 20 0x806286b1b891803181b961b88396b1868174609387b196b1b8919681b86196ba61b8b186b6a561a5) = box29713_6_gram13_run0 :=
  box29713_6_gram13_run0_eq

def box29713_6_gram13 : Tree 12 := .close 20 0x806286b1b891803181b961b88396b1868174609387b196b1b8919681b86196ba61b8b186b6a561a5
private theorem box29713_6_gram13_checked : box29713_6_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box29713_6_gram13_run (by decide +kernel)

private def box29713_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram12_right.bind (run row29713Orientation.signs 32 0x832083b9b398b8a6328686b5b3a5b86585a480a4a86483648563a853854343a1b8915341a47083b9b8a6438664b5b4a5a8748174a853875385438672706243a1b4a0a47063ba60ba83b9b8a6b6a576a5b3a573a5b0a5b075b365b06571a4a874504353a143a150a140a1a451))).map Grid.toRows)
private def box29713_6_gram14_run0 : Option (Grid 12) := box29713_6_gram14_run0Rows.map Grid.ofRows
private theorem box29713_6_gram14_run0_eq : (box29713_6_gram12_right.bind (run row29713Orientation.signs 32 0x832083b9b398b8a6328686b5b3a5b86585a480a4a86483648563a853854343a1b8915341a47083b9b8a6438664b5b4a5a8748174a853875385438672706243a1b4a0a47063ba60ba83b9b8a6b6a576a5b3a573a5b0a5b075b365b06571a4a874504353a143a150a140a1a451)) = box29713_6_gram14_run0 := by decide +kernel

private def box29713_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram14_run0.bind (run row29713Orientation.signs 22 0x832083b9b398b8a6328686b5b3a5b86585a480a4a86483648563a853854343a1b8915341a47083b9b8a64386))).map Grid.toRows)
private def box29713_6_gram14_run32 : Option (Grid 12) := box29713_6_gram14_run32Rows.map Grid.ofRows
private theorem box29713_6_gram14_run32_eq : (box29713_6_gram14_run0.bind (run row29713Orientation.signs 22 0x832083b9b398b8a6328686b5b3a5b86585a480a4a86483648563a853854343a1b8915341a47083b9b8a64386)) = box29713_6_gram14_run32 := by decide +kernel

private theorem box29713_6_gram14_run : box29713_6_gram12_right.bind (run row29713Orientation.signs 54 0x832083b9b398b8a6328686b5b3a5b86585a480a4a86483648563a853854343a1b8915341a47083b9b8a6438664b5b4a5a8748174a853875385438672706243a1b4a0a47063ba60ba83b9b8a6b6a576a5b3a573a5b0a5b075b365b06571a4a874504353a143a150a140a1a451) = box29713_6_gram14_run32 :=
  run_from_eq row29713Orientation.signs 32 22 0x832083b9b398b8a6328686b5b3a5b86585a480a4a86483648563a853854343a1b8915341a47083b9b8a6438664b5b4a5a8748174a853875385438672706243a1b4a0a47063ba60ba83b9b8a6b6a576a5b3a573a5b0a5b075b365b06571a4a874504353a143a150a140a1a451 box29713_6_gram14_run0_eq (box29713_6_gram14_run32_eq)

def box29713_6_gram14 : Tree 12 := .close 54 0x832083b9b398b8a6328686b5b3a5b86585a480a4a86483648563a853854343a1b8915341a47083b9b8a6438664b5b4a5a8748174a853875385438672706243a1b4a0a47063ba60ba83b9b8a6b6a576a5b3a573a5b0a5b075b365b06571a4a874504353a143a150a140a1a451
private theorem box29713_6_gram14_checked : box29713_6_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram14_run (by decide +kernel)

def box29713_6_gram12 : Tree 12 := .split 9 0xa8b187b1504171a0a470b0a190a140a1a031 5 10 (-83757056642061) box29713_6_gram13 box29713_6_gram14
private theorem box29713_6_gram12_checked : box29713_6_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box29713_6_gram12_run box29713_6_gram12_left_eq box29713_6_gram12_right_eq box29713_6_gram13_checked box29713_6_gram14_checked

def box29713_6_gram10 : Tree 12 := .split 2 0x76b5b6a5 1 10 (91566140680105) box29713_6_gram11 box29713_6_gram12
private theorem box29713_6_gram10_checked : box29713_6_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box29713_6_gram10_run box29713_6_gram10_left_eq box29713_6_gram10_right_eq box29713_6_gram11_checked box29713_6_gram12_checked

private def box29713_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram9_right.bind (run row29713Orientation.signs 26 0xa6b8a8b6b8a6b6a5a8748672b891a451a47076a5b1a581a4a874a15487b140a1a470a8b6a5b6b8a676b5b6a571a4a87440a1a451))).map Grid.toRows)
private def box29713_6_gram15_run0 : Option (Grid 12) := box29713_6_gram15_run0Rows.map Grid.ofRows
private theorem box29713_6_gram15_run0_eq : (box29713_6_gram9_right.bind (run row29713Orientation.signs 26 0xa6b8a8b6b8a6b6a5a8748672b891a451a47076a5b1a581a4a874a15487b140a1a470a8b6a5b6b8a676b5b6a571a4a87440a1a451)) = box29713_6_gram15_run0 := by decide +kernel

private theorem box29713_6_gram15_run : box29713_6_gram9_right.bind (run row29713Orientation.signs 26 0xa6b8a8b6b8a6b6a5a8748672b891a451a47076a5b1a581a4a874a15487b140a1a470a8b6a5b6b8a676b5b6a571a4a87440a1a451) = box29713_6_gram15_run0 :=
  box29713_6_gram15_run0_eq

def box29713_6_gram15 : Tree 12 := .close 26 0xa6b8a8b6b8a6b6a5a8748672b891a451a47076a5b1a581a4a874a15487b140a1a470a8b6a5b6b8a676b5b6a571a4a87440a1a451
private theorem box29713_6_gram15_checked : box29713_6_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram15_run (by decide +kernel)

def box29713_6_gram9 : Tree 12 := .split 7 0xa470a8b187b1a891a9b1a931a031 5 10 (-67971111534533) box29713_6_gram10 box29713_6_gram15
private theorem box29713_6_gram9_checked : box29713_6_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box29713_6_gram9_run box29713_6_gram9_left_eq box29713_6_gram9_right_eq box29713_6_gram10_checked box29713_6_gram15_checked

def box29713_6_gram7 : Tree 12 := .split 0 0x0 1 10 (69217702881028) box29713_6_gram8 box29713_6_gram9
private theorem box29713_6_gram7_checked : box29713_6_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_6_gram7_run box29713_6_gram7_left_eq box29713_6_gram7_right_eq box29713_6_gram8_checked box29713_6_gram9_checked

def box29713_6_gram1 : Tree 12 := .split 0 0x0 5 10 (-99543001749589) box29713_6_gram2 box29713_6_gram7
private theorem box29713_6_gram1_checked : box29713_6_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_6_gram1_run box29713_6_gram1_left_eq box29713_6_gram1_right_eq box29713_6_gram2_checked box29713_6_gram7_checked

private def box29713_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram0_right.bind (run row29713Orientation.signs 3 0x96baa9b1b6a1))).map Grid.toRows)
private def box29713_6_gram16_run0 : Option (Grid 12) := box29713_6_gram16_run0Rows.map Grid.ofRows
private theorem box29713_6_gram16_run0_eq : (box29713_6_gram0_right.bind (run row29713Orientation.signs 3 0x96baa9b1b6a1)) = box29713_6_gram16_run0 := by decide +kernel

private theorem box29713_6_gram16_run : box29713_6_gram0_right.bind (run row29713Orientation.signs 3 0x96baa9b1b6a1) = box29713_6_gram16_run0 :=
  box29713_6_gram16_run0_eq

private def box29713_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram16_run0 0 0 5 10 (-74009658509240) false).map Grid.toRows)
private def box29713_6_gram16_left : Option (Grid 12) := box29713_6_gram16_leftRows.map Grid.ofRows
private theorem box29713_6_gram16_left_eq : splitChild? row29713Orientation.signs box29713_6_gram16_run0 0 0 5 10 (-74009658509240) false = box29713_6_gram16_left := by decide +kernel

private def box29713_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram16_run0 0 0 5 10 (-74009658509240) true).map Grid.toRows)
private def box29713_6_gram16_right : Option (Grid 12) := box29713_6_gram16_rightRows.map Grid.ofRows
private theorem box29713_6_gram16_right_eq : splitChild? row29713Orientation.signs box29713_6_gram16_run0 0 0 5 10 (-74009658509240) true = box29713_6_gram16_right := by decide +kernel

private theorem box29713_6_gram17_run : box29713_6_gram16_left.bind (run row29713Orientation.signs 0 0x0) = box29713_6_gram16_left :=
  run_from_zero row29713Orientation.signs 0 box29713_6_gram16_left

private def box29713_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram16_left 0 0 1 10 (141713496482804) false).map Grid.toRows)
private def box29713_6_gram17_left : Option (Grid 12) := box29713_6_gram17_leftRows.map Grid.ofRows
private theorem box29713_6_gram17_left_eq : splitChild? row29713Orientation.signs box29713_6_gram16_left 0 0 1 10 (141713496482804) false = box29713_6_gram17_left := by decide +kernel

private def box29713_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram16_left 0 0 1 10 (141713496482804) true).map Grid.toRows)
private def box29713_6_gram17_right : Option (Grid 12) := box29713_6_gram17_rightRows.map Grid.ofRows
private theorem box29713_6_gram17_right_eq : splitChild? row29713Orientation.signs box29713_6_gram16_left 0 0 1 10 (141713496482804) true = box29713_6_gram17_right := by decide +kernel

private def box29713_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram17_left.bind (run row29713Orientation.signs 8 0xb36587b1b681b861a47061a5a541a031))).map Grid.toRows)
private def box29713_6_gram18_run0 : Option (Grid 12) := box29713_6_gram18_run0Rows.map Grid.ofRows
private theorem box29713_6_gram18_run0_eq : (box29713_6_gram17_left.bind (run row29713Orientation.signs 8 0xb36587b1b681b861a47061a5a541a031)) = box29713_6_gram18_run0 := by decide +kernel

private theorem box29713_6_gram18_run : box29713_6_gram17_left.bind (run row29713Orientation.signs 8 0xb36587b1b681b861a47061a5a541a031) = box29713_6_gram18_run0 :=
  box29713_6_gram18_run0_eq

private def box29713_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram18_run0 0 0 5 10 (-91367689274571) false).map Grid.toRows)
private def box29713_6_gram18_left : Option (Grid 12) := box29713_6_gram18_leftRows.map Grid.ofRows
private theorem box29713_6_gram18_left_eq : splitChild? row29713Orientation.signs box29713_6_gram18_run0 0 0 5 10 (-91367689274571) false = box29713_6_gram18_left := by decide +kernel

private def box29713_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram18_run0 0 0 5 10 (-91367689274571) true).map Grid.toRows)
private def box29713_6_gram18_right : Option (Grid 12) := box29713_6_gram18_rightRows.map Grid.ofRows
private theorem box29713_6_gram18_right_eq : splitChild? row29713Orientation.signs box29713_6_gram18_run0 0 0 5 10 (-91367689274571) true = box29713_6_gram18_right := by decide +kernel

private def box29713_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram18_left.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_6_gram19_run0 : Option (Grid 12) := box29713_6_gram19_run0Rows.map Grid.ofRows
private theorem box29713_6_gram19_run0_eq : (box29713_6_gram18_left.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_6_gram19_run0 := by decide +kernel

private theorem box29713_6_gram19_run : box29713_6_gram18_left.bind (run row29713Orientation.signs 1 0x41a5) = box29713_6_gram19_run0 :=
  box29713_6_gram19_run0_eq

def box29713_6_gram19 : Tree 12 := .close 1 0x41a5
private theorem box29713_6_gram19_checked : box29713_6_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box29713_6_gram19_run (by decide +kernel)

private def box29713_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram18_right.bind (run row29713Orientation.signs 32 0x815481a3854383a143a1a43185a6438686b564b5b485a865a8748154854343a1a831a43183b985a64396948664b5a87496b186b19681b861b4619461a83163ba83b961b8b6a5b4a5b3a561a5))).map Grid.toRows)
private def box29713_6_gram20_run0 : Option (Grid 12) := box29713_6_gram20_run0Rows.map Grid.ofRows
private theorem box29713_6_gram20_run0_eq : (box29713_6_gram18_right.bind (run row29713Orientation.signs 32 0x815481a3854383a143a1a43185a6438686b564b5b485a865a8748154854343a1a831a43183b985a64396948664b5a87496b186b19681b861b4619461a83163ba83b961b8b6a5b4a5b3a561a5)) = box29713_6_gram20_run0 := by decide +kernel

private def box29713_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram20_run0.bind (run row29713Orientation.signs 6 0x815481a3854383a143a1a431))).map Grid.toRows)
private def box29713_6_gram20_run32 : Option (Grid 12) := box29713_6_gram20_run32Rows.map Grid.ofRows
private theorem box29713_6_gram20_run32_eq : (box29713_6_gram20_run0.bind (run row29713Orientation.signs 6 0x815481a3854383a143a1a431)) = box29713_6_gram20_run32 := by decide +kernel

private theorem box29713_6_gram20_run : box29713_6_gram18_right.bind (run row29713Orientation.signs 38 0x815481a3854383a143a1a43185a6438686b564b5b485a865a8748154854343a1a831a43183b985a64396948664b5a87496b186b19681b861b4619461a83163ba83b961b8b6a5b4a5b3a561a5) = box29713_6_gram20_run32 :=
  run_from_eq row29713Orientation.signs 32 6 0x815481a3854383a143a1a43185a6438686b564b5b485a865a8748154854343a1a831a43183b985a64396948664b5a87496b186b19681b861b4619461a83163ba83b961b8b6a5b4a5b3a561a5 box29713_6_gram20_run0_eq (box29713_6_gram20_run32_eq)

def box29713_6_gram20 : Tree 12 := .close 38 0x815481a3854383a143a1a43185a6438686b564b5b485a865a8748154854343a1a831a43183b985a64396948664b5a87496b186b19681b861b4619461a83163ba83b961b8b6a5b4a5b3a561a5
private theorem box29713_6_gram20_checked : box29713_6_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram20_run (by decide +kernel)

def box29713_6_gram18 : Tree 12 := .split 8 0xb36587b1b681b861a47061a5a541a031 5 10 (-91367689274571) box29713_6_gram19 box29713_6_gram20
private theorem box29713_6_gram18_checked : box29713_6_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box29713_6_gram18_run box29713_6_gram18_left_eq box29713_6_gram18_right_eq box29713_6_gram19_checked box29713_6_gram20_checked

private def box29713_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram17_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_6_gram21_run0 : Option (Grid 12) := box29713_6_gram21_run0Rows.map Grid.ofRows
private theorem box29713_6_gram21_run0_eq : (box29713_6_gram17_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_6_gram21_run0 := by decide +kernel

private theorem box29713_6_gram21_run : box29713_6_gram17_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_6_gram21_run0 :=
  box29713_6_gram21_run0_eq

def box29713_6_gram21 : Tree 12 := .close 1 0xa051
private theorem box29713_6_gram21_checked : box29713_6_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram21_run (by decide +kernel)

def box29713_6_gram17 : Tree 12 := .split 0 0x0 1 10 (141713496482804) box29713_6_gram18 box29713_6_gram21
private theorem box29713_6_gram17_checked : box29713_6_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box29713_6_gram17_run box29713_6_gram17_left_eq box29713_6_gram17_right_eq box29713_6_gram18_checked box29713_6_gram21_checked

private def box29713_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram16_right.bind (run row29713Orientation.signs 5 0xb6a5b365a5b676b5b6a5))).map Grid.toRows)
private def box29713_6_gram22_run0 : Option (Grid 12) := box29713_6_gram22_run0Rows.map Grid.ofRows
private theorem box29713_6_gram22_run0_eq : (box29713_6_gram16_right.bind (run row29713Orientation.signs 5 0xb6a5b365a5b676b5b6a5)) = box29713_6_gram22_run0 := by decide +kernel

private theorem box29713_6_gram22_run : box29713_6_gram16_right.bind (run row29713Orientation.signs 5 0xb6a5b365a5b676b5b6a5) = box29713_6_gram22_run0 :=
  box29713_6_gram22_run0_eq

private def box29713_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram22_run0 0 0 1 10 (155120004594602) false).map Grid.toRows)
private def box29713_6_gram22_left : Option (Grid 12) := box29713_6_gram22_leftRows.map Grid.ofRows
private theorem box29713_6_gram22_left_eq : splitChild? row29713Orientation.signs box29713_6_gram22_run0 0 0 1 10 (155120004594602) false = box29713_6_gram22_left := by decide +kernel

private def box29713_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram22_run0 0 0 1 10 (155120004594602) true).map Grid.toRows)
private def box29713_6_gram22_right : Option (Grid 12) := box29713_6_gram22_rightRows.map Grid.ofRows
private theorem box29713_6_gram22_right_eq : splitChild? row29713Orientation.signs box29713_6_gram22_run0 0 0 1 10 (155120004594602) true = box29713_6_gram22_right := by decide +kernel

private theorem box29713_6_gram23_run : box29713_6_gram22_left.bind (run row29713Orientation.signs 0 0x0) = box29713_6_gram22_left :=
  run_from_zero row29713Orientation.signs 0 box29713_6_gram22_left

private def box29713_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram22_left 0 0 1 10 (134517291536892) false).map Grid.toRows)
private def box29713_6_gram23_left : Option (Grid 12) := box29713_6_gram23_leftRows.map Grid.ofRows
private theorem box29713_6_gram23_left_eq : splitChild? row29713Orientation.signs box29713_6_gram22_left 0 0 1 10 (134517291536892) false = box29713_6_gram23_left := by decide +kernel

private def box29713_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram22_left 0 0 1 10 (134517291536892) true).map Grid.toRows)
private def box29713_6_gram23_right : Option (Grid 12) := box29713_6_gram23_rightRows.map Grid.ofRows
private theorem box29713_6_gram23_right_eq : splitChild? row29713Orientation.signs box29713_6_gram22_left 0 0 1 10 (134517291536892) true = box29713_6_gram23_right := by decide +kernel

private def box29713_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram23_left.bind (run row29713Orientation.signs 4 0x43a171a0a470a031))).map Grid.toRows)
private def box29713_6_gram24_run0 : Option (Grid 12) := box29713_6_gram24_run0Rows.map Grid.ofRows
private theorem box29713_6_gram24_run0_eq : (box29713_6_gram23_left.bind (run row29713Orientation.signs 4 0x43a171a0a470a031)) = box29713_6_gram24_run0 := by decide +kernel

private theorem box29713_6_gram24_run : box29713_6_gram23_left.bind (run row29713Orientation.signs 4 0x43a171a0a470a031) = box29713_6_gram24_run0 :=
  box29713_6_gram24_run0_eq

private def box29713_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram24_run0 0 0 5 10 (-56292098619725) false).map Grid.toRows)
private def box29713_6_gram24_left : Option (Grid 12) := box29713_6_gram24_leftRows.map Grid.ofRows
private theorem box29713_6_gram24_left_eq : splitChild? row29713Orientation.signs box29713_6_gram24_run0 0 0 5 10 (-56292098619725) false = box29713_6_gram24_left := by decide +kernel

private def box29713_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_6_gram24_run0 0 0 5 10 (-56292098619725) true).map Grid.toRows)
private def box29713_6_gram24_right : Option (Grid 12) := box29713_6_gram24_rightRows.map Grid.ofRows
private theorem box29713_6_gram24_right_eq : splitChild? row29713Orientation.signs box29713_6_gram24_run0 0 0 5 10 (-56292098619725) true = box29713_6_gram24_right := by decide +kernel

private def box29713_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram24_left.bind (run row29713Orientation.signs 31 0xb58686b5b865854383a143a1b891a43183b9b8a685a6438686b5a8758174856387538543867287a1a83183b9a87487b1b86163bab6a576a5b3a573a561a5))).map Grid.toRows)
private def box29713_6_gram25_run0 : Option (Grid 12) := box29713_6_gram25_run0Rows.map Grid.ofRows
private theorem box29713_6_gram25_run0_eq : (box29713_6_gram24_left.bind (run row29713Orientation.signs 31 0xb58686b5b865854383a143a1b891a43183b9b8a685a6438686b5a8758174856387538543867287a1a83183b9a87487b1b86163bab6a576a5b3a573a561a5)) = box29713_6_gram25_run0 := by decide +kernel

private theorem box29713_6_gram25_run : box29713_6_gram24_left.bind (run row29713Orientation.signs 31 0xb58686b5b865854383a143a1b891a43183b9b8a685a6438686b5a8758174856387538543867287a1a83183b9a87487b1b86163bab6a576a5b3a573a561a5) = box29713_6_gram25_run0 :=
  box29713_6_gram25_run0_eq

def box29713_6_gram25 : Tree 12 := .close 31 0xb58686b5b865854383a143a1b891a43183b9b8a685a6438686b5a8758174856387538543867287a1a83183b9a87487b1b86163bab6a576a5b3a573a561a5
private theorem box29713_6_gram25_checked : box29713_6_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box29713_6_gram25_run (by decide +kernel)

private def box29713_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram24_right.bind (run row29713Orientation.signs 1 0xba65))).map Grid.toRows)
private def box29713_6_gram26_run0 : Option (Grid 12) := box29713_6_gram26_run0Rows.map Grid.ofRows
private theorem box29713_6_gram26_run0_eq : (box29713_6_gram24_right.bind (run row29713Orientation.signs 1 0xba65)) = box29713_6_gram26_run0 := by decide +kernel

private theorem box29713_6_gram26_run : box29713_6_gram24_right.bind (run row29713Orientation.signs 1 0xba65) = box29713_6_gram26_run0 :=
  box29713_6_gram26_run0_eq

def box29713_6_gram26 : Tree 12 := .close 1 0xba65
private theorem box29713_6_gram26_checked : box29713_6_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram26_run (by decide +kernel)

def box29713_6_gram24 : Tree 12 := .split 4 0x43a171a0a470a031 5 10 (-56292098619725) box29713_6_gram25 box29713_6_gram26
private theorem box29713_6_gram24_checked : box29713_6_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box29713_6_gram24_run box29713_6_gram24_left_eq box29713_6_gram24_right_eq box29713_6_gram25_checked box29713_6_gram26_checked

private def box29713_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram23_right.bind (run row29713Orientation.signs 5 0xb186b89161ba91a3a9b1))).map Grid.toRows)
private def box29713_6_gram27_run0 : Option (Grid 12) := box29713_6_gram27_run0Rows.map Grid.ofRows
private theorem box29713_6_gram27_run0_eq : (box29713_6_gram23_right.bind (run row29713Orientation.signs 5 0xb186b89161ba91a3a9b1)) = box29713_6_gram27_run0 := by decide +kernel

private theorem box29713_6_gram27_run : box29713_6_gram23_right.bind (run row29713Orientation.signs 5 0xb186b89161ba91a3a9b1) = box29713_6_gram27_run0 :=
  box29713_6_gram27_run0_eq

def box29713_6_gram27 : Tree 12 := .close 5 0xb186b89161ba91a3a9b1
private theorem box29713_6_gram27_checked : box29713_6_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram27_run (by decide +kernel)

def box29713_6_gram23 : Tree 12 := .split 0 0x0 1 10 (134517291536892) box29713_6_gram24 box29713_6_gram27
private theorem box29713_6_gram23_checked : box29713_6_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box29713_6_gram23_run box29713_6_gram23_left_eq box29713_6_gram23_right_eq box29713_6_gram24_checked box29713_6_gram27_checked

private def box29713_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_6_gram22_right.bind (run row29713Orientation.signs 1 0xb6a1))).map Grid.toRows)
private def box29713_6_gram28_run0 : Option (Grid 12) := box29713_6_gram28_run0Rows.map Grid.ofRows
private theorem box29713_6_gram28_run0_eq : (box29713_6_gram22_right.bind (run row29713Orientation.signs 1 0xb6a1)) = box29713_6_gram28_run0 := by decide +kernel

private theorem box29713_6_gram28_run : box29713_6_gram22_right.bind (run row29713Orientation.signs 1 0xb6a1) = box29713_6_gram28_run0 :=
  box29713_6_gram28_run0_eq

def box29713_6_gram28 : Tree 12 := .close 1 0xb6a1
private theorem box29713_6_gram28_checked : box29713_6_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box29713_6_gram28_run (by decide +kernel)

def box29713_6_gram22 : Tree 12 := .split 5 0xb6a5b365a5b676b5b6a5 1 10 (155120004594602) box29713_6_gram23 box29713_6_gram28
private theorem box29713_6_gram22_checked : box29713_6_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box29713_6_gram22_run box29713_6_gram22_left_eq box29713_6_gram22_right_eq box29713_6_gram23_checked box29713_6_gram28_checked

def box29713_6_gram16 : Tree 12 := .split 3 0x96baa9b1b6a1 5 10 (-74009658509240) box29713_6_gram17 box29713_6_gram22
private theorem box29713_6_gram16_checked : box29713_6_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_6_gram16_run box29713_6_gram16_left_eq box29713_6_gram16_right_eq box29713_6_gram17_checked box29713_6_gram22_checked

def box29713_6_gram0 : Tree 12 := .split 4 0xa8648563b891a470 1 10 (113914578479183) box29713_6_gram1 box29713_6_gram16
private theorem box29713_6_gram0_checked : box29713_6_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_6_start = true :=
  Tree.checkToFrom_split_eq box29713_6_gram0_run box29713_6_gram0_left_eq box29713_6_gram0_right_eq box29713_6_gram1_checked box29713_6_gram16_checked

def box29713_6 : CoherenceTree 12 := .box box29713_6_gram0

theorem box29713_6_checked : box29713_6.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box29713_6_gram0)
    box29713_6_start_eq box29713_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
