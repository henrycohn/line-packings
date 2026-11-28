module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box29713_3_start : Option (Grid 12) := box29713_3_startRows.map Grid.ofRows
private theorem box29713_3_start_eq : (some (angleStart row29713Pattern row29713Cuts (204896190859312, 205265626766245))) = box29713_3_start := by decide +kernel

private def box29713_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_start.bind (run row29713Orientation.signs 4 0x61b89653b891a470))).map Grid.toRows)
private def box29713_3_gram0_run0 : Option (Grid 12) := box29713_3_gram0_run0Rows.map Grid.ofRows
private theorem box29713_3_gram0_run0_eq : (box29713_3_start.bind (run row29713Orientation.signs 4 0x61b89653b891a470)) = box29713_3_gram0_run0 := by decide +kernel

private theorem box29713_3_gram0_run : box29713_3_start.bind (run row29713Orientation.signs 4 0x61b89653b891a470) = box29713_3_gram0_run0 :=
  box29713_3_gram0_run0_eq

private def box29713_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram0_run0 0 0 5 10 (-100638950182116) false).map Grid.toRows)
private def box29713_3_gram0_left : Option (Grid 12) := box29713_3_gram0_leftRows.map Grid.ofRows
private theorem box29713_3_gram0_left_eq : splitChild? row29713Orientation.signs box29713_3_gram0_run0 0 0 5 10 (-100638950182116) false = box29713_3_gram0_left := by decide +kernel

private def box29713_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram0_run0 0 0 5 10 (-100638950182116) true).map Grid.toRows)
private def box29713_3_gram0_right : Option (Grid 12) := box29713_3_gram0_rightRows.map Grid.ofRows
private theorem box29713_3_gram0_right_eq : splitChild? row29713Orientation.signs box29713_3_gram0_run0 0 0 5 10 (-100638950182116) true = box29713_3_gram0_right := by decide +kernel

private def box29713_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram0_left.bind (run row29713Orientation.signs 1 0xa165))).map Grid.toRows)
private def box29713_3_gram1_run0 : Option (Grid 12) := box29713_3_gram1_run0Rows.map Grid.ofRows
private theorem box29713_3_gram1_run0_eq : (box29713_3_gram0_left.bind (run row29713Orientation.signs 1 0xa165)) = box29713_3_gram1_run0 := by decide +kernel

private theorem box29713_3_gram1_run : box29713_3_gram0_left.bind (run row29713Orientation.signs 1 0xa165) = box29713_3_gram1_run0 :=
  box29713_3_gram1_run0_eq

private def box29713_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram1_run0 0 0 1 10 (83678253536207) false).map Grid.toRows)
private def box29713_3_gram1_left : Option (Grid 12) := box29713_3_gram1_leftRows.map Grid.ofRows
private theorem box29713_3_gram1_left_eq : splitChild? row29713Orientation.signs box29713_3_gram1_run0 0 0 1 10 (83678253536207) false = box29713_3_gram1_left := by decide +kernel

private def box29713_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram1_run0 0 0 1 10 (83678253536207) true).map Grid.toRows)
private def box29713_3_gram1_right : Option (Grid 12) := box29713_3_gram1_rightRows.map Grid.ofRows
private theorem box29713_3_gram1_right_eq : splitChild? row29713Orientation.signs box29713_3_gram1_run0 0 0 1 10 (83678253536207) true = box29713_3_gram1_right := by decide +kernel

private def box29713_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram1_left.bind (run row29713Orientation.signs 13 0x95baa5b995a6968494a19681a451a93195a391a3a593a193a9b1))).map Grid.toRows)
private def box29713_3_gram2_run0 : Option (Grid 12) := box29713_3_gram2_run0Rows.map Grid.ofRows
private theorem box29713_3_gram2_run0_eq : (box29713_3_gram1_left.bind (run row29713Orientation.signs 13 0x95baa5b995a6968494a19681a451a93195a391a3a593a193a9b1)) = box29713_3_gram2_run0 := by decide +kernel

private theorem box29713_3_gram2_run : box29713_3_gram1_left.bind (run row29713Orientation.signs 13 0x95baa5b995a6968494a19681a451a93195a391a3a593a193a9b1) = box29713_3_gram2_run0 :=
  box29713_3_gram2_run0_eq

def box29713_3_gram2 : Tree 12 := .close 13 0x95baa5b995a6968494a19681a451a93195a391a3a593a193a9b1
private theorem box29713_3_gram2_checked : box29713_3_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box29713_3_gram2_run (by decide +kernel)

private def box29713_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram1_right.bind (run row29713Orientation.signs 6 0xb186b891b186b6a561a5a541))).map Grid.toRows)
private def box29713_3_gram3_run0 : Option (Grid 12) := box29713_3_gram3_run0Rows.map Grid.ofRows
private theorem box29713_3_gram3_run0_eq : (box29713_3_gram1_right.bind (run row29713Orientation.signs 6 0xb186b891b186b6a561a5a541)) = box29713_3_gram3_run0 := by decide +kernel

private theorem box29713_3_gram3_run : box29713_3_gram1_right.bind (run row29713Orientation.signs 6 0xb186b891b186b6a561a5a541) = box29713_3_gram3_run0 :=
  box29713_3_gram3_run0_eq

def box29713_3_gram3 : Tree 12 := .close 6 0xb186b891b186b6a561a5a541
private theorem box29713_3_gram3_checked : box29713_3_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box29713_3_gram3_run (by decide +kernel)

def box29713_3_gram1 : Tree 12 := .split 1 0xa165 1 10 (83678253536207) box29713_3_gram2 box29713_3_gram3
private theorem box29713_3_gram1_checked : box29713_3_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_3_gram1_run box29713_3_gram1_left_eq box29713_3_gram1_right_eq box29713_3_gram2_checked box29713_3_gram3_checked

private def box29713_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_3_gram4_run0 : Option (Grid 12) := box29713_3_gram4_run0Rows.map Grid.ofRows
private theorem box29713_3_gram4_run0_eq : (box29713_3_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_3_gram4_run0 := by decide +kernel

private theorem box29713_3_gram4_run : box29713_3_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_3_gram4_run0 :=
  box29713_3_gram4_run0_eq

private def box29713_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram4_run0 0 0 1 10 (99944401230797) false).map Grid.toRows)
private def box29713_3_gram4_left : Option (Grid 12) := box29713_3_gram4_leftRows.map Grid.ofRows
private theorem box29713_3_gram4_left_eq : splitChild? row29713Orientation.signs box29713_3_gram4_run0 0 0 1 10 (99944401230797) false = box29713_3_gram4_left := by decide +kernel

private def box29713_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram4_run0 0 0 1 10 (99944401230797) true).map Grid.toRows)
private def box29713_3_gram4_right : Option (Grid 12) := box29713_3_gram4_rightRows.map Grid.ofRows
private theorem box29713_3_gram4_right_eq : splitChild? row29713Orientation.signs box29713_3_gram4_run0 0 0 1 10 (99944401230797) true = box29713_3_gram4_right := by decide +kernel

private def box29713_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram4_left.bind (run row29713Orientation.signs 21 0xa47094a140a1a47097b197a395a340a19031a47073a5b36590a140a1a541a931a8b991a3a193a9b187b1))).map Grid.toRows)
private def box29713_3_gram5_run0 : Option (Grid 12) := box29713_3_gram5_run0Rows.map Grid.ofRows
private theorem box29713_3_gram5_run0_eq : (box29713_3_gram4_left.bind (run row29713Orientation.signs 21 0xa47094a140a1a47097b197a395a340a19031a47073a5b36590a140a1a541a931a8b991a3a193a9b187b1)) = box29713_3_gram5_run0 := by decide +kernel

private theorem box29713_3_gram5_run : box29713_3_gram4_left.bind (run row29713Orientation.signs 21 0xa47094a140a1a47097b197a395a340a19031a47073a5b36590a140a1a541a931a8b991a3a193a9b187b1) = box29713_3_gram5_run0 :=
  box29713_3_gram5_run0_eq

private def box29713_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram5_run0 0 0 5 10 (-74082592716547) false).map Grid.toRows)
private def box29713_3_gram5_left : Option (Grid 12) := box29713_3_gram5_leftRows.map Grid.ofRows
private theorem box29713_3_gram5_left_eq : splitChild? row29713Orientation.signs box29713_3_gram5_run0 0 0 5 10 (-74082592716547) false = box29713_3_gram5_left := by decide +kernel

private def box29713_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram5_run0 0 0 5 10 (-74082592716547) true).map Grid.toRows)
private def box29713_3_gram5_right : Option (Grid 12) := box29713_3_gram5_rightRows.map Grid.ofRows
private theorem box29713_3_gram5_right_eq : splitChild? row29713Orientation.signs box29713_3_gram5_run0 0 0 5 10 (-74082592716547) true = box29713_3_gram5_right := by decide +kernel

private def box29713_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram5_left.bind (run row29713Orientation.signs 9 0x95b7978495419486b093968196bab6a561a5))).map Grid.toRows)
private def box29713_3_gram6_run0 : Option (Grid 12) := box29713_3_gram6_run0Rows.map Grid.ofRows
private theorem box29713_3_gram6_run0_eq : (box29713_3_gram5_left.bind (run row29713Orientation.signs 9 0x95b7978495419486b093968196bab6a561a5)) = box29713_3_gram6_run0 := by decide +kernel

private theorem box29713_3_gram6_run : box29713_3_gram5_left.bind (run row29713Orientation.signs 9 0x95b7978495419486b093968196bab6a561a5) = box29713_3_gram6_run0 :=
  box29713_3_gram6_run0_eq

private def box29713_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram6_run0 0 0 1 10 (74354764588201) false).map Grid.toRows)
private def box29713_3_gram6_left : Option (Grid 12) := box29713_3_gram6_leftRows.map Grid.ofRows
private theorem box29713_3_gram6_left_eq : splitChild? row29713Orientation.signs box29713_3_gram6_run0 0 0 1 10 (74354764588201) false = box29713_3_gram6_left := by decide +kernel

private def box29713_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram6_run0 0 0 1 10 (74354764588201) true).map Grid.toRows)
private def box29713_3_gram6_right : Option (Grid 12) := box29713_3_gram6_rightRows.map Grid.ofRows
private theorem box29713_3_gram6_right_eq : splitChild? row29713Orientation.signs box29713_3_gram6_run0 0 0 1 10 (74354764588201) true = box29713_3_gram6_right := by decide +kernel

private def box29713_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram6_left.bind (run row29713Orientation.signs 10 0xa18787a471a4a874a193a9b1a8b187b1a45171a0))).map Grid.toRows)
private def box29713_3_gram7_run0 : Option (Grid 12) := box29713_3_gram7_run0Rows.map Grid.ofRows
private theorem box29713_3_gram7_run0_eq : (box29713_3_gram6_left.bind (run row29713Orientation.signs 10 0xa18787a471a4a874a193a9b1a8b187b1a45171a0)) = box29713_3_gram7_run0 := by decide +kernel

private theorem box29713_3_gram7_run : box29713_3_gram6_left.bind (run row29713Orientation.signs 10 0xa18787a471a4a874a193a9b1a8b187b1a45171a0) = box29713_3_gram7_run0 :=
  box29713_3_gram7_run0_eq

def box29713_3_gram7 : Tree 12 := .close 10 0xa18787a471a4a874a193a9b1a8b187b1a45171a0
private theorem box29713_3_gram7_checked : box29713_3_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box29713_3_gram7_run (by decide +kernel)

private def box29713_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram6_right.bind (run row29713Orientation.signs 21 0xb48686b564b5b4858594b85494a1b4a0a47095b7b09785a697a59784a874a8b194a1b0a140a1a491a031))).map Grid.toRows)
private def box29713_3_gram8_run0 : Option (Grid 12) := box29713_3_gram8_run0Rows.map Grid.ofRows
private theorem box29713_3_gram8_run0_eq : (box29713_3_gram6_right.bind (run row29713Orientation.signs 21 0xb48686b564b5b4858594b85494a1b4a0a47095b7b09785a697a59784a874a8b194a1b0a140a1a491a031)) = box29713_3_gram8_run0 := by decide +kernel

private theorem box29713_3_gram8_run : box29713_3_gram6_right.bind (run row29713Orientation.signs 21 0xb48686b564b5b4858594b85494a1b4a0a47095b7b09785a697a59784a874a8b194a1b0a140a1a491a031) = box29713_3_gram8_run0 :=
  box29713_3_gram8_run0_eq

def box29713_3_gram8 : Tree 12 := .close 21 0xb48686b564b5b4858594b85494a1b4a0a47095b7b09785a697a59784a874a8b194a1b0a140a1a491a031
private theorem box29713_3_gram8_checked : box29713_3_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box29713_3_gram8_run (by decide +kernel)

def box29713_3_gram6 : Tree 12 := .split 9 0x95b7978495419486b093968196bab6a561a5 1 10 (74354764588201) box29713_3_gram7 box29713_3_gram8
private theorem box29713_3_gram6_checked : box29713_3_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box29713_3_gram6_run box29713_3_gram6_left_eq box29713_3_gram6_right_eq box29713_3_gram7_checked box29713_3_gram8_checked

private def box29713_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram5_right.bind (run row29713Orientation.signs 2 0x41a5a451))).map Grid.toRows)
private def box29713_3_gram9_run0 : Option (Grid 12) := box29713_3_gram9_run0Rows.map Grid.ofRows
private theorem box29713_3_gram9_run0_eq : (box29713_3_gram5_right.bind (run row29713Orientation.signs 2 0x41a5a451)) = box29713_3_gram9_run0 := by decide +kernel

private theorem box29713_3_gram9_run : box29713_3_gram5_right.bind (run row29713Orientation.signs 2 0x41a5a451) = box29713_3_gram9_run0 :=
  box29713_3_gram9_run0_eq

def box29713_3_gram9 : Tree 12 := .close 2 0x41a5a451
private theorem box29713_3_gram9_checked : box29713_3_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box29713_3_gram9_run (by decide +kernel)

def box29713_3_gram5 : Tree 12 := .split 21 0xa47094a140a1a47097b197a395a340a19031a47073a5b36590a140a1a541a931a8b991a3a193a9b187b1 5 10 (-74082592716547) box29713_3_gram6 box29713_3_gram9
private theorem box29713_3_gram5_checked : box29713_3_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box29713_3_gram5_run box29713_3_gram5_left_eq box29713_3_gram5_right_eq box29713_3_gram6_checked box29713_3_gram9_checked

private def box29713_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram4_right.bind (run row29713Orientation.signs 2 0x96baa9b1))).map Grid.toRows)
private def box29713_3_gram10_run0 : Option (Grid 12) := box29713_3_gram10_run0Rows.map Grid.ofRows
private theorem box29713_3_gram10_run0_eq : (box29713_3_gram4_right.bind (run row29713Orientation.signs 2 0x96baa9b1)) = box29713_3_gram10_run0 := by decide +kernel

private theorem box29713_3_gram10_run : box29713_3_gram4_right.bind (run row29713Orientation.signs 2 0x96baa9b1) = box29713_3_gram10_run0 :=
  box29713_3_gram10_run0_eq

private def box29713_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram10_run0 0 0 5 10 (-58733607669379) false).map Grid.toRows)
private def box29713_3_gram10_left : Option (Grid 12) := box29713_3_gram10_leftRows.map Grid.ofRows
private theorem box29713_3_gram10_left_eq : splitChild? row29713Orientation.signs box29713_3_gram10_run0 0 0 5 10 (-58733607669379) false = box29713_3_gram10_left := by decide +kernel

private def box29713_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_3_gram10_run0 0 0 5 10 (-58733607669379) true).map Grid.toRows)
private def box29713_3_gram10_right : Option (Grid 12) := box29713_3_gram10_rightRows.map Grid.ofRows
private theorem box29713_3_gram10_right_eq : splitChild? row29713Orientation.signs box29713_3_gram10_run0 0 0 5 10 (-58733607669379) true = box29713_3_gram10_right := by decide +kernel

private def box29713_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram10_left.bind (run row29713Orientation.signs 32 0xa6b8b6a8b8a6a874a831a43183964396948687b196b186b1b891b681645161b8b165b891b681b86161b8b165a163b891b681b86161b8b16561b8b165b891b681b861a8b961b8b165b6819681b86161a5))).map Grid.toRows)
private def box29713_3_gram11_run0 : Option (Grid 12) := box29713_3_gram11_run0Rows.map Grid.ofRows
private theorem box29713_3_gram11_run0_eq : (box29713_3_gram10_left.bind (run row29713Orientation.signs 32 0xa6b8b6a8b8a6a874a831a43183964396948687b196b186b1b891b681645161b8b165b891b681b86161b8b165a163b891b681b86161b8b16561b8b165b891b681b861a8b961b8b165b6819681b86161a5)) = box29713_3_gram11_run0 := by decide +kernel

private def box29713_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram11_run0.bind (run row29713Orientation.signs 8 0xa6b8b6a8b8a6a874a831a43183964396))).map Grid.toRows)
private def box29713_3_gram11_run32 : Option (Grid 12) := box29713_3_gram11_run32Rows.map Grid.ofRows
private theorem box29713_3_gram11_run32_eq : (box29713_3_gram11_run0.bind (run row29713Orientation.signs 8 0xa6b8b6a8b8a6a874a831a43183964396)) = box29713_3_gram11_run32 := by decide +kernel

private theorem box29713_3_gram11_run : box29713_3_gram10_left.bind (run row29713Orientation.signs 40 0xa6b8b6a8b8a6a874a831a43183964396948687b196b186b1b891b681645161b8b165b891b681b86161b8b165a163b891b681b86161b8b16561b8b165b891b681b861a8b961b8b165b6819681b86161a5) = box29713_3_gram11_run32 :=
  run_from_eq row29713Orientation.signs 32 8 0xa6b8b6a8b8a6a874a831a43183964396948687b196b186b1b891b681645161b8b165b891b681b86161b8b165a163b891b681b86161b8b16561b8b165b891b681b861a8b961b8b165b6819681b86161a5 box29713_3_gram11_run0_eq (box29713_3_gram11_run32_eq)

def box29713_3_gram11 : Tree 12 := .close 40 0xa6b8b6a8b8a6a874a831a43183964396948687b196b186b1b891b681645161b8b165b891b681b86161b8b165a163b891b681b86161b8b16561b8b165b891b681b861a8b961b8b165b6819681b86161a5
private theorem box29713_3_gram11_checked : box29713_3_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box29713_3_gram11_run (by decide +kernel)

private def box29713_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_3_gram10_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5))).map Grid.toRows)
private def box29713_3_gram12_run0 : Option (Grid 12) := box29713_3_gram12_run0Rows.map Grid.ofRows
private theorem box29713_3_gram12_run0_eq : (box29713_3_gram10_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5)) = box29713_3_gram12_run0 := by decide +kernel

private theorem box29713_3_gram12_run : box29713_3_gram10_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5) = box29713_3_gram12_run0 :=
  box29713_3_gram12_run0_eq

def box29713_3_gram12 : Tree 12 := .close 2 0xb5a6b6a5
private theorem box29713_3_gram12_checked : box29713_3_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box29713_3_gram12_run (by decide +kernel)

def box29713_3_gram10 : Tree 12 := .split 2 0x96baa9b1 5 10 (-58733607669379) box29713_3_gram11 box29713_3_gram12
private theorem box29713_3_gram10_checked : box29713_3_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box29713_3_gram10_run box29713_3_gram10_left_eq box29713_3_gram10_right_eq box29713_3_gram11_checked box29713_3_gram12_checked

def box29713_3_gram4 : Tree 12 := .split 1 0xb6a5 1 10 (99944401230797) box29713_3_gram5 box29713_3_gram10
private theorem box29713_3_gram4_checked : box29713_3_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_3_gram4_run box29713_3_gram4_left_eq box29713_3_gram4_right_eq box29713_3_gram5_checked box29713_3_gram10_checked

def box29713_3_gram0 : Tree 12 := .split 4 0x61b89653b891a470 5 10 (-100638950182116) box29713_3_gram1 box29713_3_gram4
private theorem box29713_3_gram0_checked : box29713_3_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_3_start = true :=
  Tree.checkToFrom_split_eq box29713_3_gram0_run box29713_3_gram0_left_eq box29713_3_gram0_right_eq box29713_3_gram1_checked box29713_3_gram4_checked

def box29713_3 : CoherenceTree 12 := .box box29713_3_gram0

theorem box29713_3_checked : box29713_3.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box29713_3_gram0)
    box29713_3_start_eq box29713_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
