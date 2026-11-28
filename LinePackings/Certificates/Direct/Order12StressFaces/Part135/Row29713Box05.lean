module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box29713_5_start : Option (Grid 12) := box29713_5_startRows.map Grid.ofRows
private theorem box29713_5_start_eq : (some (angleStart row29713Pattern row29713Cuts (205635062673177, 206004498580110))) = box29713_5_start := by decide +kernel

private def box29713_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_start.bind (run row29713Orientation.signs 4 0x83649653b891a470))).map Grid.toRows)
private def box29713_5_gram0_run0 : Option (Grid 12) := box29713_5_gram0_run0Rows.map Grid.ofRows
private theorem box29713_5_gram0_run0_eq : (box29713_5_start.bind (run row29713Orientation.signs 4 0x83649653b891a470)) = box29713_5_gram0_run0 := by decide +kernel

private theorem box29713_5_gram0_run : box29713_5_start.bind (run row29713Orientation.signs 4 0x83649653b891a470) = box29713_5_gram0_run0 :=
  box29713_5_gram0_run0_eq

private def box29713_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram0_run0 0 0 1 10 (108719444120708) false).map Grid.toRows)
private def box29713_5_gram0_left : Option (Grid 12) := box29713_5_gram0_leftRows.map Grid.ofRows
private theorem box29713_5_gram0_left_eq : splitChild? row29713Orientation.signs box29713_5_gram0_run0 0 0 1 10 (108719444120708) false = box29713_5_gram0_left := by decide +kernel

private def box29713_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram0_run0 0 0 1 10 (108719444120708) true).map Grid.toRows)
private def box29713_5_gram0_right : Option (Grid 12) := box29713_5_gram0_rightRows.map Grid.ofRows
private theorem box29713_5_gram0_right_eq : splitChild? row29713Orientation.signs box29713_5_gram0_run0 0 0 1 10 (108719444120708) true = box29713_5_gram0_right := by decide +kernel

private def box29713_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram0_left.bind (run row29713Orientation.signs 7 0xa8b1a891a541a931a8b9a193a9b1))).map Grid.toRows)
private def box29713_5_gram1_run0 : Option (Grid 12) := box29713_5_gram1_run0Rows.map Grid.ofRows
private theorem box29713_5_gram1_run0_eq : (box29713_5_gram0_left.bind (run row29713Orientation.signs 7 0xa8b1a891a541a931a8b9a193a9b1)) = box29713_5_gram1_run0 := by decide +kernel

private theorem box29713_5_gram1_run : box29713_5_gram0_left.bind (run row29713Orientation.signs 7 0xa8b1a891a541a931a8b9a193a9b1) = box29713_5_gram1_run0 :=
  box29713_5_gram1_run0_eq

private def box29713_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram1_run0 0 0 5 10 (-95364144861065) false).map Grid.toRows)
private def box29713_5_gram1_left : Option (Grid 12) := box29713_5_gram1_leftRows.map Grid.ofRows
private theorem box29713_5_gram1_left_eq : splitChild? row29713Orientation.signs box29713_5_gram1_run0 0 0 5 10 (-95364144861065) false = box29713_5_gram1_left := by decide +kernel

private def box29713_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram1_run0 0 0 5 10 (-95364144861065) true).map Grid.toRows)
private def box29713_5_gram1_right : Option (Grid 12) := box29713_5_gram1_rightRows.map Grid.ofRows
private theorem box29713_5_gram1_right_eq : splitChild? row29713Orientation.signs box29713_5_gram1_run0 0 0 5 10 (-95364144861065) true = box29713_5_gram1_right := by decide +kernel

private def box29713_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram1_left.bind (run row29713Orientation.signs 5 0x85a6a85385a6b375a853))).map Grid.toRows)
private def box29713_5_gram2_run0 : Option (Grid 12) := box29713_5_gram2_run0Rows.map Grid.ofRows
private theorem box29713_5_gram2_run0_eq : (box29713_5_gram1_left.bind (run row29713Orientation.signs 5 0x85a6a85385a6b375a853)) = box29713_5_gram2_run0 := by decide +kernel

private theorem box29713_5_gram2_run : box29713_5_gram1_left.bind (run row29713Orientation.signs 5 0x85a6a85385a6b375a853) = box29713_5_gram2_run0 :=
  box29713_5_gram2_run0_eq

private def box29713_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram2_run0 0 0 5 10 (-133554440172754) false).map Grid.toRows)
private def box29713_5_gram2_left : Option (Grid 12) := box29713_5_gram2_leftRows.map Grid.ofRows
private theorem box29713_5_gram2_left_eq : splitChild? row29713Orientation.signs box29713_5_gram2_run0 0 0 5 10 (-133554440172754) false = box29713_5_gram2_left := by decide +kernel

private def box29713_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram2_run0 0 0 5 10 (-133554440172754) true).map Grid.toRows)
private def box29713_5_gram2_right : Option (Grid 12) := box29713_5_gram2_rightRows.map Grid.ofRows
private theorem box29713_5_gram2_right_eq : splitChild? row29713Orientation.signs box29713_5_gram2_run0 0 0 5 10 (-133554440172754) true = box29713_5_gram2_right := by decide +kernel

private def box29713_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram2_left.bind (run row29713Orientation.signs 17 0x8762763287b186b1b891b681713061ba61b832a7b18676b5b6a573a571a561a5a275))).map Grid.toRows)
private def box29713_5_gram3_run0 : Option (Grid 12) := box29713_5_gram3_run0Rows.map Grid.ofRows
private theorem box29713_5_gram3_run0_eq : (box29713_5_gram2_left.bind (run row29713Orientation.signs 17 0x8762763287b186b1b891b681713061ba61b832a7b18676b5b6a573a571a561a5a275)) = box29713_5_gram3_run0 := by decide +kernel

private theorem box29713_5_gram3_run : box29713_5_gram2_left.bind (run row29713Orientation.signs 17 0x8762763287b186b1b891b681713061ba61b832a7b18676b5b6a573a571a561a5a275) = box29713_5_gram3_run0 :=
  box29713_5_gram3_run0_eq

def box29713_5_gram3 : Tree 12 := .close 17 0x8762763287b186b1b891b681713061ba61b832a7b18676b5b6a573a571a561a5a275
private theorem box29713_5_gram3_checked : box29713_5_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_5_gram3_run (by decide +kernel)

private def box29713_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram2_right.bind (run row29713Orientation.signs 6 0x8396968196ba61b8b6a583a5))).map Grid.toRows)
private def box29713_5_gram4_run0 : Option (Grid 12) := box29713_5_gram4_run0Rows.map Grid.ofRows
private theorem box29713_5_gram4_run0_eq : (box29713_5_gram2_right.bind (run row29713Orientation.signs 6 0x8396968196ba61b8b6a583a5)) = box29713_5_gram4_run0 := by decide +kernel

private theorem box29713_5_gram4_run : box29713_5_gram2_right.bind (run row29713Orientation.signs 6 0x8396968196ba61b8b6a583a5) = box29713_5_gram4_run0 :=
  box29713_5_gram4_run0_eq

private def box29713_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram4_run0 0 0 1 10 (71374595921685) false).map Grid.toRows)
private def box29713_5_gram4_left : Option (Grid 12) := box29713_5_gram4_leftRows.map Grid.ofRows
private theorem box29713_5_gram4_left_eq : splitChild? row29713Orientation.signs box29713_5_gram4_run0 0 0 1 10 (71374595921685) false = box29713_5_gram4_left := by decide +kernel

private def box29713_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram4_run0 0 0 1 10 (71374595921685) true).map Grid.toRows)
private def box29713_5_gram4_right : Option (Grid 12) := box29713_5_gram4_rightRows.map Grid.ofRows
private theorem box29713_5_gram4_right_eq : splitChild? row29713Orientation.signs box29713_5_gram4_run0 0 0 1 10 (71374595921685) true = box29713_5_gram4_right := by decide +kernel

private def box29713_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram4_left.bind (run row29713Orientation.signs 10 0x5491945195ba948696a595a391a3a9b194a1a931))).map Grid.toRows)
private def box29713_5_gram5_run0 : Option (Grid 12) := box29713_5_gram5_run0Rows.map Grid.ofRows
private theorem box29713_5_gram5_run0_eq : (box29713_5_gram4_left.bind (run row29713Orientation.signs 10 0x5491945195ba948696a595a391a3a9b194a1a931)) = box29713_5_gram5_run0 := by decide +kernel

private theorem box29713_5_gram5_run : box29713_5_gram4_left.bind (run row29713Orientation.signs 10 0x5491945195ba948696a595a391a3a9b194a1a931) = box29713_5_gram5_run0 :=
  box29713_5_gram5_run0_eq

def box29713_5_gram5 : Tree 12 := .close 10 0x5491945195ba948696a595a391a3a9b194a1a931
private theorem box29713_5_gram5_checked : box29713_5_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box29713_5_gram5_run (by decide +kernel)

private def box29713_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram4_right.bind (run row29713Orientation.signs 32 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1b891b68161b885a69486b165a87495a391a38563a9b1a8b187b196b1b891b681b861a47063ba61b8b386b16540a1b6819681b86171a0a47061a540a1a931a031))).map Grid.toRows)
private def box29713_5_gram6_run0 : Option (Grid 12) := box29713_5_gram6_run0Rows.map Grid.ofRows
private theorem box29713_5_gram6_run0_eq : (box29713_5_gram4_right.bind (run row29713Orientation.signs 32 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1b891b68161b885a69486b165a87495a391a38563a9b1a8b187b196b1b891b681b861a47063ba61b8b386b16540a1b6819681b86171a0a47061a540a1a931a031)) = box29713_5_gram6_run0 := by decide +kernel

private def box29713_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram6_run0.bind (run row29713Orientation.signs 32 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1))).map Grid.toRows)
private def box29713_5_gram6_run32 : Option (Grid 12) := box29713_5_gram6_run32Rows.map Grid.ofRows
private theorem box29713_5_gram6_run32_eq : (box29713_5_gram6_run0.bind (run row29713Orientation.signs 32 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1)) = box29713_5_gram6_run32 := by decide +kernel

private def box29713_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram6_run32.bind (run row29713Orientation.signs 12 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b681))).map Grid.toRows)
private def box29713_5_gram6_run64 : Option (Grid 12) := box29713_5_gram6_run64Rows.map Grid.ofRows
private theorem box29713_5_gram6_run64_eq : (box29713_5_gram6_run32.bind (run row29713Orientation.signs 12 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b681)) = box29713_5_gram6_run64 := by decide +kernel

private theorem box29713_5_gram6_run : box29713_5_gram4_right.bind (run row29713Orientation.signs 76 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1b891b68161b885a69486b165a87495a391a38563a9b1a8b187b196b1b891b681b861a47063ba61b8b386b16540a1b6819681b86171a0a47061a540a1a931a031) = box29713_5_gram6_run64 :=
  run_from_eq row29713Orientation.signs 32 44 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1b891b68161b885a69486b165a87495a391a38563a9b1a8b187b196b1b891b681b861a47063ba61b8b386b16540a1b6819681b86171a0a47061a540a1a931a031 box29713_5_gram6_run0_eq (run_from_eq row29713Orientation.signs 32 12 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1 box29713_5_gram6_run32_eq (box29713_5_gram6_run64_eq))

def box29713_5_gram6 : Tree 12 := .close 76 0xb8a6a8b586b5b87585947584a87487b194a1b891a491b68195b785a69486b165859497847584815491a3a953a853a9b1a8b187b196b1b891b681b861954161b895b785a69486b1659784815491a3a853a9b1a8b196b194a1b891b68161b885a69486b165a87495a391a38563a9b1a8b187b196b1b891b681b861a47063ba61b8b386b16540a1b6819681b86171a0a47061a540a1a931a031
private theorem box29713_5_gram6_checked : box29713_5_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram6_run (by decide +kernel)

def box29713_5_gram4 : Tree 12 := .split 6 0x8396968196ba61b8b6a583a5 1 10 (71374595921685) box29713_5_gram5 box29713_5_gram6
private theorem box29713_5_gram4_checked : box29713_5_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_5_gram4_run box29713_5_gram4_left_eq box29713_5_gram4_right_eq box29713_5_gram5_checked box29713_5_gram6_checked

def box29713_5_gram2 : Tree 12 := .split 5 0x85a6a85385a6b375a853 5 10 (-133554440172754) box29713_5_gram3 box29713_5_gram4
private theorem box29713_5_gram2_checked : box29713_5_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram2_run box29713_5_gram2_left_eq box29713_5_gram2_right_eq box29713_5_gram3_checked box29713_5_gram4_checked

private theorem box29713_5_gram7_run : box29713_5_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_5_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_5_gram1_right

private def box29713_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram1_right 0 0 5 10 (-57173849549376) false).map Grid.toRows)
private def box29713_5_gram7_left : Option (Grid 12) := box29713_5_gram7_leftRows.map Grid.ofRows
private theorem box29713_5_gram7_left_eq : splitChild? row29713Orientation.signs box29713_5_gram1_right 0 0 5 10 (-57173849549376) false = box29713_5_gram7_left := by decide +kernel

private def box29713_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram1_right 0 0 5 10 (-57173849549376) true).map Grid.toRows)
private def box29713_5_gram7_right : Option (Grid 12) := box29713_5_gram7_rightRows.map Grid.ofRows
private theorem box29713_5_gram7_right_eq : splitChild? row29713Orientation.signs box29713_5_gram1_right 0 0 5 10 (-57173849549376) true = box29713_5_gram7_right := by decide +kernel

private def box29713_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram7_left.bind (run row29713Orientation.signs 3 0xb36576b5b6a5))).map Grid.toRows)
private def box29713_5_gram8_run0 : Option (Grid 12) := box29713_5_gram8_run0Rows.map Grid.ofRows
private theorem box29713_5_gram8_run0_eq : (box29713_5_gram7_left.bind (run row29713Orientation.signs 3 0xb36576b5b6a5)) = box29713_5_gram8_run0 := by decide +kernel

private theorem box29713_5_gram8_run : box29713_5_gram7_left.bind (run row29713Orientation.signs 3 0xb36576b5b6a5) = box29713_5_gram8_run0 :=
  box29713_5_gram8_run0_eq

private def box29713_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram8_run0 0 0 1 10 (71374595921685) false).map Grid.toRows)
private def box29713_5_gram8_left : Option (Grid 12) := box29713_5_gram8_leftRows.map Grid.ofRows
private theorem box29713_5_gram8_left_eq : splitChild? row29713Orientation.signs box29713_5_gram8_run0 0 0 1 10 (71374595921685) false = box29713_5_gram8_left := by decide +kernel

private def box29713_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram8_run0 0 0 1 10 (71374595921685) true).map Grid.toRows)
private def box29713_5_gram8_right : Option (Grid 12) := box29713_5_gram8_rightRows.map Grid.ofRows
private theorem box29713_5_gram8_right_eq : splitChild? row29713Orientation.signs box29713_5_gram8_run0 0 0 1 10 (71374595921685) true = box29713_5_gram8_right := by decide +kernel

private def box29713_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram8_left.bind (run row29713Orientation.signs 14 0xa841a47081a981a4a874a193a093a9b1a8b187b190a1a451a93171a0))).map Grid.toRows)
private def box29713_5_gram9_run0 : Option (Grid 12) := box29713_5_gram9_run0Rows.map Grid.ofRows
private theorem box29713_5_gram9_run0_eq : (box29713_5_gram8_left.bind (run row29713Orientation.signs 14 0xa841a47081a981a4a874a193a093a9b1a8b187b190a1a451a93171a0)) = box29713_5_gram9_run0 := by decide +kernel

private theorem box29713_5_gram9_run : box29713_5_gram8_left.bind (run row29713Orientation.signs 14 0xa841a47081a981a4a874a193a093a9b1a8b187b190a1a451a93171a0) = box29713_5_gram9_run0 :=
  box29713_5_gram9_run0_eq

def box29713_5_gram9 : Tree 12 := .close 14 0xa841a47081a981a4a874a193a093a9b1a8b187b190a1a451a93171a0
private theorem box29713_5_gram9_checked : box29713_5_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box29713_5_gram9_run (by decide +kernel)

private def box29713_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram8_right.bind (run row29713Orientation.signs 9 0xa47087b140a171a0a470a8b190a140a1a031))).map Grid.toRows)
private def box29713_5_gram10_run0 : Option (Grid 12) := box29713_5_gram10_run0Rows.map Grid.ofRows
private theorem box29713_5_gram10_run0_eq : (box29713_5_gram8_right.bind (run row29713Orientation.signs 9 0xa47087b140a171a0a470a8b190a140a1a031)) = box29713_5_gram10_run0 := by decide +kernel

private theorem box29713_5_gram10_run : box29713_5_gram8_right.bind (run row29713Orientation.signs 9 0xa47087b140a171a0a470a8b190a140a1a031) = box29713_5_gram10_run0 :=
  box29713_5_gram10_run0_eq

private def box29713_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram10_run0 0 0 5 10 (-76268997205221) false).map Grid.toRows)
private def box29713_5_gram10_left : Option (Grid 12) := box29713_5_gram10_leftRows.map Grid.ofRows
private theorem box29713_5_gram10_left_eq : splitChild? row29713Orientation.signs box29713_5_gram10_run0 0 0 5 10 (-76268997205221) false = box29713_5_gram10_left := by decide +kernel

private def box29713_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram10_run0 0 0 5 10 (-76268997205221) true).map Grid.toRows)
private def box29713_5_gram10_right : Option (Grid 12) := box29713_5_gram10_rightRows.map Grid.ofRows
private theorem box29713_5_gram10_right_eq : splitChild? row29713Orientation.signs box29713_5_gram10_run0 0 0 5 10 (-76268997205221) true = box29713_5_gram10_right := by decide +kernel

private def box29713_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram10_left.bind (run row29713Orientation.signs 11 0xb093856396b1968196ba63ba61b8b6a576a5b3a561a5))).map Grid.toRows)
private def box29713_5_gram11_run0 : Option (Grid 12) := box29713_5_gram11_run0Rows.map Grid.ofRows
private theorem box29713_5_gram11_run0_eq : (box29713_5_gram10_left.bind (run row29713Orientation.signs 11 0xb093856396b1968196ba63ba61b8b6a576a5b3a561a5)) = box29713_5_gram11_run0 := by decide +kernel

private theorem box29713_5_gram11_run : box29713_5_gram10_left.bind (run row29713Orientation.signs 11 0xb093856396b1968196ba63ba61b8b6a576a5b3a561a5) = box29713_5_gram11_run0 :=
  box29713_5_gram11_run0_eq

private def box29713_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram11_run0 0 0 1 10 (90047020021196) false).map Grid.toRows)
private def box29713_5_gram11_left : Option (Grid 12) := box29713_5_gram11_leftRows.map Grid.ofRows
private theorem box29713_5_gram11_left_eq : splitChild? row29713Orientation.signs box29713_5_gram11_run0 0 0 1 10 (90047020021196) false = box29713_5_gram11_left := by decide +kernel

private def box29713_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram11_run0 0 0 1 10 (90047020021196) true).map Grid.toRows)
private def box29713_5_gram11_right : Option (Grid 12) := box29713_5_gram11_rightRows.map Grid.ofRows
private theorem box29713_5_gram11_right_eq : splitChild? row29713Orientation.signs box29713_5_gram11_run0 0 0 1 10 (90047020021196) true = box29713_5_gram11_right := by decide +kernel

private def box29713_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram11_left.bind (run row29713Orientation.signs 14 0x874171a081b9b8a6b1a587a481a471a4a874a8b187b1a451a03171a0))).map Grid.toRows)
private def box29713_5_gram12_run0 : Option (Grid 12) := box29713_5_gram12_run0Rows.map Grid.ofRows
private theorem box29713_5_gram12_run0_eq : (box29713_5_gram11_left.bind (run row29713Orientation.signs 14 0x874171a081b9b8a6b1a587a481a471a4a874a8b187b1a451a03171a0)) = box29713_5_gram12_run0 := by decide +kernel

private theorem box29713_5_gram12_run : box29713_5_gram11_left.bind (run row29713Orientation.signs 14 0x874171a081b9b8a6b1a587a481a471a4a874a8b187b1a451a03171a0) = box29713_5_gram12_run0 :=
  box29713_5_gram12_run0_eq

def box29713_5_gram12 : Tree 12 := .close 14 0x874171a081b9b8a6b1a587a481a471a4a874a8b187b1a451a03171a0
private theorem box29713_5_gram12_checked : box29713_5_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box29713_5_gram12_run (by decide +kernel)

private def box29713_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram11_right.bind (run row29713Orientation.signs 32 0x854181b9b8a685a6a8b586b5b685b865b165a864854343a1b891a47061b885a683964396948664b5b4a5a8748174706287b196b19681b861b7a0b4a071a0a47060ba61a56093b0a190a140a1a031))).map Grid.toRows)
private def box29713_5_gram13_run0 : Option (Grid 12) := box29713_5_gram13_run0Rows.map Grid.ofRows
private theorem box29713_5_gram13_run0_eq : (box29713_5_gram11_right.bind (run row29713Orientation.signs 32 0x854181b9b8a685a6a8b586b5b685b865b165a864854343a1b891a47061b885a683964396948664b5b4a5a8748174706287b196b19681b861b7a0b4a071a0a47060ba61a56093b0a190a140a1a031)) = box29713_5_gram13_run0 := by decide +kernel

private def box29713_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram13_run0.bind (run row29713Orientation.signs 7 0x854181b9b8a685a6a8b586b5b685))).map Grid.toRows)
private def box29713_5_gram13_run32 : Option (Grid 12) := box29713_5_gram13_run32Rows.map Grid.ofRows
private theorem box29713_5_gram13_run32_eq : (box29713_5_gram13_run0.bind (run row29713Orientation.signs 7 0x854181b9b8a685a6a8b586b5b685)) = box29713_5_gram13_run32 := by decide +kernel

private theorem box29713_5_gram13_run : box29713_5_gram11_right.bind (run row29713Orientation.signs 39 0x854181b9b8a685a6a8b586b5b685b865b165a864854343a1b891a47061b885a683964396948664b5b4a5a8748174706287b196b19681b861b7a0b4a071a0a47060ba61a56093b0a190a140a1a031) = box29713_5_gram13_run32 :=
  run_from_eq row29713Orientation.signs 32 7 0x854181b9b8a685a6a8b586b5b685b865b165a864854343a1b891a47061b885a683964396948664b5b4a5a8748174706287b196b19681b861b7a0b4a071a0a47060ba61a56093b0a190a140a1a031 box29713_5_gram13_run0_eq (box29713_5_gram13_run32_eq)

def box29713_5_gram13 : Tree 12 := .close 39 0x854181b9b8a685a6a8b586b5b685b865b165a864854343a1b891a47061b885a683964396948664b5b4a5a8748174706287b196b19681b861b7a0b4a071a0a47060ba61a56093b0a190a140a1a031
private theorem box29713_5_gram13_checked : box29713_5_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram13_run (by decide +kernel)

def box29713_5_gram11 : Tree 12 := .split 11 0xb093856396b1968196ba63ba61b8b6a576a5b3a561a5 1 10 (90047020021196) box29713_5_gram12 box29713_5_gram13
private theorem box29713_5_gram11_checked : box29713_5_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram11_run box29713_5_gram11_left_eq box29713_5_gram11_right_eq box29713_5_gram12_checked box29713_5_gram13_checked

private def box29713_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram10_right.bind (run row29713Orientation.signs 16 0xa184a874a183a8b1b891a47083b981b9b8a6b6a5b3a5b1a581a4a87440a1a451))).map Grid.toRows)
private def box29713_5_gram14_run0 : Option (Grid 12) := box29713_5_gram14_run0Rows.map Grid.ofRows
private theorem box29713_5_gram14_run0_eq : (box29713_5_gram10_right.bind (run row29713Orientation.signs 16 0xa184a874a183a8b1b891a47083b981b9b8a6b6a5b3a5b1a581a4a87440a1a451)) = box29713_5_gram14_run0 := by decide +kernel

private theorem box29713_5_gram14_run : box29713_5_gram10_right.bind (run row29713Orientation.signs 16 0xa184a874a183a8b1b891a47083b981b9b8a6b6a5b3a5b1a581a4a87440a1a451) = box29713_5_gram14_run0 :=
  box29713_5_gram14_run0_eq

def box29713_5_gram14 : Tree 12 := .close 16 0xa184a874a183a8b1b891a47083b981b9b8a6b6a5b3a5b1a581a4a87440a1a451
private theorem box29713_5_gram14_checked : box29713_5_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram14_run (by decide +kernel)

def box29713_5_gram10 : Tree 12 := .split 9 0xa47087b140a171a0a470a8b190a140a1a031 5 10 (-76268997205221) box29713_5_gram11 box29713_5_gram14
private theorem box29713_5_gram10_checked : box29713_5_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box29713_5_gram10_run box29713_5_gram10_left_eq box29713_5_gram10_right_eq box29713_5_gram11_checked box29713_5_gram14_checked

def box29713_5_gram8 : Tree 12 := .split 3 0xb36576b5b6a5 1 10 (71374595921685) box29713_5_gram9 box29713_5_gram10
private theorem box29713_5_gram8_checked : box29713_5_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram8_run box29713_5_gram8_left_eq box29713_5_gram8_right_eq box29713_5_gram9_checked box29713_5_gram10_checked

private def box29713_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram7_right.bind (run row29713Orientation.signs 3 0x41a5a154a451))).map Grid.toRows)
private def box29713_5_gram15_run0 : Option (Grid 12) := box29713_5_gram15_run0Rows.map Grid.ofRows
private theorem box29713_5_gram15_run0_eq : (box29713_5_gram7_right.bind (run row29713Orientation.signs 3 0x41a5a154a451)) = box29713_5_gram15_run0 := by decide +kernel

private theorem box29713_5_gram15_run : box29713_5_gram7_right.bind (run row29713Orientation.signs 3 0x41a5a154a451) = box29713_5_gram15_run0 :=
  box29713_5_gram15_run0_eq

def box29713_5_gram15 : Tree 12 := .close 3 0x41a5a154a451
private theorem box29713_5_gram15_checked : box29713_5_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram15_run (by decide +kernel)

def box29713_5_gram7 : Tree 12 := .split 0 0x0 5 10 (-57173849549376) box29713_5_gram8 box29713_5_gram15
private theorem box29713_5_gram7_checked : box29713_5_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_5_gram7_run box29713_5_gram7_left_eq box29713_5_gram7_right_eq box29713_5_gram8_checked box29713_5_gram15_checked

def box29713_5_gram1 : Tree 12 := .split 7 0xa8b1a891a541a931a8b9a193a9b1 5 10 (-95364144861065) box29713_5_gram2 box29713_5_gram7
private theorem box29713_5_gram1_checked : box29713_5_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram1_run box29713_5_gram1_left_eq box29713_5_gram1_right_eq box29713_5_gram2_checked box29713_5_gram7_checked

private def box29713_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram0_right.bind (run row29713Orientation.signs 3 0x96baa9b1b6a1))).map Grid.toRows)
private def box29713_5_gram16_run0 : Option (Grid 12) := box29713_5_gram16_run0Rows.map Grid.ofRows
private theorem box29713_5_gram16_run0_eq : (box29713_5_gram0_right.bind (run row29713Orientation.signs 3 0x96baa9b1b6a1)) = box29713_5_gram16_run0 := by decide +kernel

private theorem box29713_5_gram16_run : box29713_5_gram0_right.bind (run row29713Orientation.signs 3 0x96baa9b1b6a1) = box29713_5_gram16_run0 :=
  box29713_5_gram16_run0_eq

private def box29713_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram16_run0 0 0 5 10 (-75222380500807) false).map Grid.toRows)
private def box29713_5_gram16_left : Option (Grid 12) := box29713_5_gram16_leftRows.map Grid.ofRows
private theorem box29713_5_gram16_left_eq : splitChild? row29713Orientation.signs box29713_5_gram16_run0 0 0 5 10 (-75222380500807) false = box29713_5_gram16_left := by decide +kernel

private def box29713_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram16_run0 0 0 5 10 (-75222380500807) true).map Grid.toRows)
private def box29713_5_gram16_right : Option (Grid 12) := box29713_5_gram16_rightRows.map Grid.ofRows
private theorem box29713_5_gram16_right_eq : splitChild? row29713Orientation.signs box29713_5_gram16_run0 0 0 5 10 (-75222380500807) true = box29713_5_gram16_right := by decide +kernel

private def box29713_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram16_left.bind (run row29713Orientation.signs 1 0x61b8))).map Grid.toRows)
private def box29713_5_gram17_run0 : Option (Grid 12) := box29713_5_gram17_run0Rows.map Grid.ofRows
private theorem box29713_5_gram17_run0_eq : (box29713_5_gram16_left.bind (run row29713Orientation.signs 1 0x61b8)) = box29713_5_gram17_run0 := by decide +kernel

private theorem box29713_5_gram17_run : box29713_5_gram16_left.bind (run row29713Orientation.signs 1 0x61b8) = box29713_5_gram17_run0 :=
  box29713_5_gram17_run0_eq

private def box29713_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram17_run0 0 0 1 10 (138747645301590) false).map Grid.toRows)
private def box29713_5_gram17_left : Option (Grid 12) := box29713_5_gram17_leftRows.map Grid.ofRows
private theorem box29713_5_gram17_left_eq : splitChild? row29713Orientation.signs box29713_5_gram17_run0 0 0 1 10 (138747645301590) false = box29713_5_gram17_left := by decide +kernel

private def box29713_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram17_run0 0 0 1 10 (138747645301590) true).map Grid.toRows)
private def box29713_5_gram17_right : Option (Grid 12) := box29713_5_gram17_rightRows.map Grid.ofRows
private theorem box29713_5_gram17_right_eq : splitChild? row29713Orientation.signs box29713_5_gram17_run0 0 0 1 10 (138747645301590) true = box29713_5_gram17_right := by decide +kernel

private def box29713_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram17_left.bind (run row29713Orientation.signs 11 0x43868563839676b596b1b6819681b86171a061a5a541))).map Grid.toRows)
private def box29713_5_gram18_run0 : Option (Grid 12) := box29713_5_gram18_run0Rows.map Grid.ofRows
private theorem box29713_5_gram18_run0_eq : (box29713_5_gram17_left.bind (run row29713Orientation.signs 11 0x43868563839676b596b1b6819681b86171a061a5a541)) = box29713_5_gram18_run0 := by decide +kernel

private theorem box29713_5_gram18_run : box29713_5_gram17_left.bind (run row29713Orientation.signs 11 0x43868563839676b596b1b6819681b86171a061a5a541) = box29713_5_gram18_run0 :=
  box29713_5_gram18_run0_eq

private def box29713_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram18_run0 0 0 5 10 (-94729749720878) false).map Grid.toRows)
private def box29713_5_gram18_left : Option (Grid 12) := box29713_5_gram18_leftRows.map Grid.ofRows
private theorem box29713_5_gram18_left_eq : splitChild? row29713Orientation.signs box29713_5_gram18_run0 0 0 5 10 (-94729749720878) false = box29713_5_gram18_left := by decide +kernel

private def box29713_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram18_run0 0 0 5 10 (-94729749720878) true).map Grid.toRows)
private def box29713_5_gram18_right : Option (Grid 12) := box29713_5_gram18_rightRows.map Grid.ofRows
private theorem box29713_5_gram18_right_eq : splitChild? row29713Orientation.signs box29713_5_gram18_run0 0 0 5 10 (-94729749720878) true = box29713_5_gram18_right := by decide +kernel

private def box29713_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram18_left.bind (run row29713Orientation.signs 8 0x86b5b8a5b6a5a864854343a1a851a451))).map Grid.toRows)
private def box29713_5_gram19_run0 : Option (Grid 12) := box29713_5_gram19_run0Rows.map Grid.ofRows
private theorem box29713_5_gram19_run0_eq : (box29713_5_gram18_left.bind (run row29713Orientation.signs 8 0x86b5b8a5b6a5a864854343a1a851a451)) = box29713_5_gram19_run0 := by decide +kernel

private theorem box29713_5_gram19_run : box29713_5_gram18_left.bind (run row29713Orientation.signs 8 0x86b5b8a5b6a5a864854343a1a851a451) = box29713_5_gram19_run0 :=
  box29713_5_gram19_run0_eq

def box29713_5_gram19 : Tree 12 := .close 8 0x86b5b8a5b6a5a864854343a1a851a451
private theorem box29713_5_gram19_checked : box29713_5_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box29713_5_gram19_run (by decide +kernel)

private def box29713_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram18_right.bind (run row29713Orientation.signs 19 0x70647682876287b186b1b891b6818196b186816496b186b1b891b86161b8b186b6a576a561a5))).map Grid.toRows)
private def box29713_5_gram20_run0 : Option (Grid 12) := box29713_5_gram20_run0Rows.map Grid.ofRows
private theorem box29713_5_gram20_run0_eq : (box29713_5_gram18_right.bind (run row29713Orientation.signs 19 0x70647682876287b186b1b891b6818196b186816496b186b1b891b86161b8b186b6a576a561a5)) = box29713_5_gram20_run0 := by decide +kernel

private theorem box29713_5_gram20_run : box29713_5_gram18_right.bind (run row29713Orientation.signs 19 0x70647682876287b186b1b891b6818196b186816496b186b1b891b86161b8b186b6a576a561a5) = box29713_5_gram20_run0 :=
  box29713_5_gram20_run0_eq

def box29713_5_gram20 : Tree 12 := .close 19 0x70647682876287b186b1b891b6818196b186816496b186b1b891b86161b8b186b6a576a561a5
private theorem box29713_5_gram20_checked : box29713_5_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram20_run (by decide +kernel)

def box29713_5_gram18 : Tree 12 := .split 11 0x43868563839676b596b1b6819681b86171a061a5a541 5 10 (-94729749720878) box29713_5_gram19 box29713_5_gram20
private theorem box29713_5_gram18_checked : box29713_5_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram18_run box29713_5_gram18_left_eq box29713_5_gram18_right_eq box29713_5_gram19_checked box29713_5_gram20_checked

private def box29713_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram17_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_5_gram21_run0 : Option (Grid 12) := box29713_5_gram21_run0Rows.map Grid.ofRows
private theorem box29713_5_gram21_run0_eq : (box29713_5_gram17_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_5_gram21_run0 := by decide +kernel

private theorem box29713_5_gram21_run : box29713_5_gram17_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_5_gram21_run0 :=
  box29713_5_gram21_run0_eq

def box29713_5_gram21 : Tree 12 := .close 1 0xa051
private theorem box29713_5_gram21_checked : box29713_5_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram21_run (by decide +kernel)

def box29713_5_gram17 : Tree 12 := .split 1 0x61b8 1 10 (138747645301590) box29713_5_gram18 box29713_5_gram21
private theorem box29713_5_gram17_checked : box29713_5_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram17_run box29713_5_gram17_left_eq box29713_5_gram17_right_eq box29713_5_gram18_checked box29713_5_gram21_checked

private def box29713_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram16_right.bind (run row29713Orientation.signs 6 0xa8b961b8a5b6b36576b5b6a5))).map Grid.toRows)
private def box29713_5_gram22_run0 : Option (Grid 12) := box29713_5_gram22_run0Rows.map Grid.ofRows
private theorem box29713_5_gram22_run0_eq : (box29713_5_gram16_right.bind (run row29713Orientation.signs 6 0xa8b961b8a5b6b36576b5b6a5)) = box29713_5_gram22_run0 := by decide +kernel

private theorem box29713_5_gram22_run : box29713_5_gram16_right.bind (run row29713Orientation.signs 6 0xa8b961b8a5b6b36576b5b6a5) = box29713_5_gram22_run0 :=
  box29713_5_gram22_run0_eq

private def box29713_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram22_run0 0 0 1 10 (150980730214808) false).map Grid.toRows)
private def box29713_5_gram22_left : Option (Grid 12) := box29713_5_gram22_leftRows.map Grid.ofRows
private theorem box29713_5_gram22_left_eq : splitChild? row29713Orientation.signs box29713_5_gram22_run0 0 0 1 10 (150980730214808) false = box29713_5_gram22_left := by decide +kernel

private def box29713_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram22_run0 0 0 1 10 (150980730214808) true).map Grid.toRows)
private def box29713_5_gram22_right : Option (Grid 12) := box29713_5_gram22_rightRows.map Grid.ofRows
private theorem box29713_5_gram22_right_eq : splitChild? row29713Orientation.signs box29713_5_gram22_run0 0 0 1 10 (150980730214808) true = box29713_5_gram22_right := by decide +kernel

private def box29713_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram22_left.bind (run row29713Orientation.signs 2 0xa470a031))).map Grid.toRows)
private def box29713_5_gram23_run0 : Option (Grid 12) := box29713_5_gram23_run0Rows.map Grid.ofRows
private theorem box29713_5_gram23_run0_eq : (box29713_5_gram22_left.bind (run row29713Orientation.signs 2 0xa470a031)) = box29713_5_gram23_run0 := by decide +kernel

private theorem box29713_5_gram23_run : box29713_5_gram22_left.bind (run row29713Orientation.signs 2 0xa470a031) = box29713_5_gram23_run0 :=
  box29713_5_gram23_run0_eq

private def box29713_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram23_run0 0 0 5 10 (-53664637112879) false).map Grid.toRows)
private def box29713_5_gram23_left : Option (Grid 12) := box29713_5_gram23_leftRows.map Grid.ofRows
private theorem box29713_5_gram23_left_eq : splitChild? row29713Orientation.signs box29713_5_gram23_run0 0 0 5 10 (-53664637112879) false = box29713_5_gram23_left := by decide +kernel

private def box29713_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram23_run0 0 0 5 10 (-53664637112879) true).map Grid.toRows)
private def box29713_5_gram23_right : Option (Grid 12) := box29713_5_gram23_rightRows.map Grid.ofRows
private theorem box29713_5_gram23_right_eq : splitChild? row29713Orientation.signs box29713_5_gram23_run0 0 0 5 10 (-53664637112879) true = box29713_5_gram23_right := by decide +kernel

private def box29713_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram23_left.bind (run row29713Orientation.signs 16 0x87a643868563a831839696b161b8a87487b19681b861b6a576a5b3a573a561a5))).map Grid.toRows)
private def box29713_5_gram24_run0 : Option (Grid 12) := box29713_5_gram24_run0Rows.map Grid.ofRows
private theorem box29713_5_gram24_run0_eq : (box29713_5_gram23_left.bind (run row29713Orientation.signs 16 0x87a643868563a831839696b161b8a87487b19681b861b6a576a5b3a573a561a5)) = box29713_5_gram24_run0 := by decide +kernel

private theorem box29713_5_gram24_run : box29713_5_gram23_left.bind (run row29713Orientation.signs 16 0x87a643868563a831839696b161b8a87487b19681b861b6a576a5b3a573a561a5) = box29713_5_gram24_run0 :=
  box29713_5_gram24_run0_eq

private def box29713_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram24_run0 0 0 1 10 (129850087167758) false).map Grid.toRows)
private def box29713_5_gram24_left : Option (Grid 12) := box29713_5_gram24_leftRows.map Grid.ofRows
private theorem box29713_5_gram24_left_eq : splitChild? row29713Orientation.signs box29713_5_gram24_run0 0 0 1 10 (129850087167758) false = box29713_5_gram24_left := by decide +kernel

private def box29713_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_5_gram24_run0 0 0 1 10 (129850087167758) true).map Grid.toRows)
private def box29713_5_gram24_right : Option (Grid 12) := box29713_5_gram24_rightRows.map Grid.ofRows
private theorem box29713_5_gram24_right_eq : splitChild? row29713Orientation.signs box29713_5_gram24_run0 0 0 1 10 (129850087167758) true = box29713_5_gram24_right := by decide +kernel

private def box29713_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram24_left.bind (run row29713Orientation.signs 29 0x518481a38563538163ba83b9b39885b6b8a686b5a875856387538543b89183b9b8a686b5a875817483648753854343a171a0a470837443a1a031))).map Grid.toRows)
private def box29713_5_gram25_run0 : Option (Grid 12) := box29713_5_gram25_run0Rows.map Grid.ofRows
private theorem box29713_5_gram25_run0_eq : (box29713_5_gram24_left.bind (run row29713Orientation.signs 29 0x518481a38563538163ba83b9b39885b6b8a686b5a875856387538543b89183b9b8a686b5a875817483648753854343a171a0a470837443a1a031)) = box29713_5_gram25_run0 := by decide +kernel

private theorem box29713_5_gram25_run : box29713_5_gram24_left.bind (run row29713Orientation.signs 29 0x518481a38563538163ba83b9b39885b6b8a686b5a875856387538543b89183b9b8a686b5a875817483648753854343a171a0a470837443a1a031) = box29713_5_gram25_run0 :=
  box29713_5_gram25_run0_eq

def box29713_5_gram25 : Tree 12 := .close 29 0x518481a38563538163ba83b9b39885b6b8a686b5a875856387538543b89183b9b8a686b5a875817483648753854343a171a0a470837443a1a031
private theorem box29713_5_gram25_checked : box29713_5_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box29713_5_gram25_run (by decide +kernel)

private def box29713_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram24_right.bind (run row29713Orientation.signs 15 0x854181b9b8a685a6b18686b561a5a87591a387538543a9b143a1a831a431))).map Grid.toRows)
private def box29713_5_gram26_run0 : Option (Grid 12) := box29713_5_gram26_run0Rows.map Grid.ofRows
private theorem box29713_5_gram26_run0_eq : (box29713_5_gram24_right.bind (run row29713Orientation.signs 15 0x854181b9b8a685a6b18686b561a5a87591a387538543a9b143a1a831a431)) = box29713_5_gram26_run0 := by decide +kernel

private theorem box29713_5_gram26_run : box29713_5_gram24_right.bind (run row29713Orientation.signs 15 0x854181b9b8a685a6b18686b561a5a87591a387538543a9b143a1a831a431) = box29713_5_gram26_run0 :=
  box29713_5_gram26_run0_eq

def box29713_5_gram26 : Tree 12 := .close 15 0x854181b9b8a685a6b18686b561a5a87591a387538543a9b143a1a831a431
private theorem box29713_5_gram26_checked : box29713_5_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram26_run (by decide +kernel)

def box29713_5_gram24 : Tree 12 := .split 16 0x87a643868563a831839696b161b8a87487b19681b861b6a576a5b3a573a561a5 1 10 (129850087167758) box29713_5_gram25 box29713_5_gram26
private theorem box29713_5_gram24_checked : box29713_5_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram24_run box29713_5_gram24_left_eq box29713_5_gram24_right_eq box29713_5_gram25_checked box29713_5_gram26_checked

private def box29713_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram23_right.bind (run row29713Orientation.signs 1 0xba65))).map Grid.toRows)
private def box29713_5_gram27_run0 : Option (Grid 12) := box29713_5_gram27_run0Rows.map Grid.ofRows
private theorem box29713_5_gram27_run0_eq : (box29713_5_gram23_right.bind (run row29713Orientation.signs 1 0xba65)) = box29713_5_gram27_run0 := by decide +kernel

private theorem box29713_5_gram27_run : box29713_5_gram23_right.bind (run row29713Orientation.signs 1 0xba65) = box29713_5_gram27_run0 :=
  box29713_5_gram27_run0_eq

def box29713_5_gram27 : Tree 12 := .close 1 0xba65
private theorem box29713_5_gram27_checked : box29713_5_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram27_run (by decide +kernel)

def box29713_5_gram23 : Tree 12 := .split 2 0xa470a031 5 10 (-53664637112879) box29713_5_gram24 box29713_5_gram27
private theorem box29713_5_gram23_checked : box29713_5_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box29713_5_gram23_run box29713_5_gram23_left_eq box29713_5_gram23_right_eq box29713_5_gram24_checked box29713_5_gram27_checked

private def box29713_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_5_gram22_right.bind (run row29713Orientation.signs 1 0xb6a1))).map Grid.toRows)
private def box29713_5_gram28_run0 : Option (Grid 12) := box29713_5_gram28_run0Rows.map Grid.ofRows
private theorem box29713_5_gram28_run0_eq : (box29713_5_gram22_right.bind (run row29713Orientation.signs 1 0xb6a1)) = box29713_5_gram28_run0 := by decide +kernel

private theorem box29713_5_gram28_run : box29713_5_gram22_right.bind (run row29713Orientation.signs 1 0xb6a1) = box29713_5_gram28_run0 :=
  box29713_5_gram28_run0_eq

def box29713_5_gram28 : Tree 12 := .close 1 0xb6a1
private theorem box29713_5_gram28_checked : box29713_5_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box29713_5_gram28_run (by decide +kernel)

def box29713_5_gram22 : Tree 12 := .split 6 0xa8b961b8a5b6b36576b5b6a5 1 10 (150980730214808) box29713_5_gram23 box29713_5_gram28
private theorem box29713_5_gram22_checked : box29713_5_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box29713_5_gram22_run box29713_5_gram22_left_eq box29713_5_gram22_right_eq box29713_5_gram23_checked box29713_5_gram28_checked

def box29713_5_gram16 : Tree 12 := .split 3 0x96baa9b1b6a1 5 10 (-75222380500807) box29713_5_gram17 box29713_5_gram22
private theorem box29713_5_gram16_checked : box29713_5_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_5_gram16_run box29713_5_gram16_left_eq box29713_5_gram16_right_eq box29713_5_gram17_checked box29713_5_gram22_checked

def box29713_5_gram0 : Tree 12 := .split 4 0x83649653b891a470 1 10 (108719444120708) box29713_5_gram1 box29713_5_gram16
private theorem box29713_5_gram0_checked : box29713_5_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_5_start = true :=
  Tree.checkToFrom_split_eq box29713_5_gram0_run box29713_5_gram0_left_eq box29713_5_gram0_right_eq box29713_5_gram1_checked box29713_5_gram16_checked

def box29713_5 : CoherenceTree 12 := .box box29713_5_gram0

theorem box29713_5_checked : box29713_5.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box29713_5_gram0)
    box29713_5_start_eq box29713_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
