module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box29713_2_start : Option (Grid 12) := box29713_2_startRows.map Grid.ofRows
private theorem box29713_2_start_eq : (some (angleStart row29713Pattern row29713Cuts (204526754952379, 204896190859312))) = box29713_2_start := by decide +kernel

private def box29713_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_start.bind (run row29713Orientation.signs 7 0x963161b8a874a86487b1b891a470))).map Grid.toRows)
private def box29713_2_gram0_run0 : Option (Grid 12) := box29713_2_gram0_run0Rows.map Grid.ofRows
private theorem box29713_2_gram0_run0_eq : (box29713_2_start.bind (run row29713Orientation.signs 7 0x963161b8a874a86487b1b891a470)) = box29713_2_gram0_run0 := by decide +kernel

private theorem box29713_2_gram0_run : box29713_2_start.bind (run row29713Orientation.signs 7 0x963161b8a874a86487b1b891a470) = box29713_2_gram0_run0 :=
  box29713_2_gram0_run0_eq

private def box29713_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram0_run0 0 0 5 10 (-100948632688138) false).map Grid.toRows)
private def box29713_2_gram0_left : Option (Grid 12) := box29713_2_gram0_leftRows.map Grid.ofRows
private theorem box29713_2_gram0_left_eq : splitChild? row29713Orientation.signs box29713_2_gram0_run0 0 0 5 10 (-100948632688138) false = box29713_2_gram0_left := by decide +kernel

private def box29713_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram0_run0 0 0 5 10 (-100948632688138) true).map Grid.toRows)
private def box29713_2_gram0_right : Option (Grid 12) := box29713_2_gram0_rightRows.map Grid.ofRows
private theorem box29713_2_gram0_right_eq : splitChild? row29713Orientation.signs box29713_2_gram0_run0 0 0 5 10 (-100948632688138) true = box29713_2_gram0_right := by decide +kernel

private def box29713_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram0_left.bind (run row29713Orientation.signs 1 0xa165))).map Grid.toRows)
private def box29713_2_gram1_run0 : Option (Grid 12) := box29713_2_gram1_run0Rows.map Grid.ofRows
private theorem box29713_2_gram1_run0_eq : (box29713_2_gram0_left.bind (run row29713Orientation.signs 1 0xa165)) = box29713_2_gram1_run0 := by decide +kernel

private theorem box29713_2_gram1_run : box29713_2_gram0_left.bind (run row29713Orientation.signs 1 0xa165) = box29713_2_gram1_run0 :=
  box29713_2_gram1_run0_eq

private def box29713_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram1_run0 0 0 1 10 (78347782586230) false).map Grid.toRows)
private def box29713_2_gram1_left : Option (Grid 12) := box29713_2_gram1_leftRows.map Grid.ofRows
private theorem box29713_2_gram1_left_eq : splitChild? row29713Orientation.signs box29713_2_gram1_run0 0 0 1 10 (78347782586230) false = box29713_2_gram1_left := by decide +kernel

private def box29713_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram1_run0 0 0 1 10 (78347782586230) true).map Grid.toRows)
private def box29713_2_gram1_right : Option (Grid 12) := box29713_2_gram1_rightRows.map Grid.ofRows
private theorem box29713_2_gram1_right_eq : splitChild? row29713Orientation.signs box29713_2_gram1_run0 0 0 1 10 (78347782586230) true = box29713_2_gram1_right := by decide +kernel

private def box29713_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram1_left.bind (run row29713Orientation.signs 12 0xa9659684958494a1a45185a696a395a3a593a193a9b1a8b1))).map Grid.toRows)
private def box29713_2_gram2_run0 : Option (Grid 12) := box29713_2_gram2_run0Rows.map Grid.ofRows
private theorem box29713_2_gram2_run0_eq : (box29713_2_gram1_left.bind (run row29713Orientation.signs 12 0xa9659684958494a1a45185a696a395a3a593a193a9b1a8b1)) = box29713_2_gram2_run0 := by decide +kernel

private theorem box29713_2_gram2_run : box29713_2_gram1_left.bind (run row29713Orientation.signs 12 0xa9659684958494a1a45185a696a395a3a593a193a9b1a8b1) = box29713_2_gram2_run0 :=
  box29713_2_gram2_run0_eq

def box29713_2_gram2 : Tree 12 := .close 12 0xa9659684958494a1a45185a696a395a3a593a193a9b1a8b1
private theorem box29713_2_gram2_checked : box29713_2_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box29713_2_gram2_run (by decide +kernel)

private def box29713_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram1_right.bind (run row29713Orientation.signs 14 0xb8a6a864a8b186b1b891b681b861a861645161b8b186b6a561a5a541))).map Grid.toRows)
private def box29713_2_gram3_run0 : Option (Grid 12) := box29713_2_gram3_run0Rows.map Grid.ofRows
private theorem box29713_2_gram3_run0_eq : (box29713_2_gram1_right.bind (run row29713Orientation.signs 14 0xb8a6a864a8b186b1b891b681b861a861645161b8b186b6a561a5a541)) = box29713_2_gram3_run0 := by decide +kernel

private theorem box29713_2_gram3_run : box29713_2_gram1_right.bind (run row29713Orientation.signs 14 0xb8a6a864a8b186b1b891b681b861a861645161b8b186b6a561a5a541) = box29713_2_gram3_run0 :=
  box29713_2_gram3_run0_eq

def box29713_2_gram3 : Tree 12 := .close 14 0xb8a6a864a8b186b1b891b681b861a861645161b8b186b6a561a5a541
private theorem box29713_2_gram3_checked : box29713_2_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box29713_2_gram3_run (by decide +kernel)

def box29713_2_gram1 : Tree 12 := .split 1 0xa165 1 10 (78347782586230) box29713_2_gram2 box29713_2_gram3
private theorem box29713_2_gram1_checked : box29713_2_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_2_gram1_run box29713_2_gram1_left_eq box29713_2_gram1_right_eq box29713_2_gram2_checked box29713_2_gram3_checked

private def box29713_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_2_gram4_run0 : Option (Grid 12) := box29713_2_gram4_run0Rows.map Grid.ofRows
private theorem box29713_2_gram4_run0_eq : (box29713_2_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_2_gram4_run0 := by decide +kernel

private theorem box29713_2_gram4_run : box29713_2_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_2_gram4_run0 :=
  box29713_2_gram4_run0_eq

private def box29713_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram4_run0 0 0 1 10 (96045088706966) false).map Grid.toRows)
private def box29713_2_gram4_left : Option (Grid 12) := box29713_2_gram4_leftRows.map Grid.ofRows
private theorem box29713_2_gram4_left_eq : splitChild? row29713Orientation.signs box29713_2_gram4_run0 0 0 1 10 (96045088706966) false = box29713_2_gram4_left := by decide +kernel

private def box29713_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram4_run0 0 0 1 10 (96045088706966) true).map Grid.toRows)
private def box29713_2_gram4_right : Option (Grid 12) := box29713_2_gram4_rightRows.map Grid.ofRows
private theorem box29713_2_gram4_right_eq : splitChild? row29713Orientation.signs box29713_2_gram4_run0 0 0 1 10 (96045088706966) true = box29713_2_gram4_right := by decide +kernel

private def box29713_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram4_left.bind (run row29713Orientation.signs 15 0x5491954195b7978494a1a470948697a395a39681a03196baa193a9b1a931))).map Grid.toRows)
private def box29713_2_gram5_run0 : Option (Grid 12) := box29713_2_gram5_run0Rows.map Grid.ofRows
private theorem box29713_2_gram5_run0_eq : (box29713_2_gram4_left.bind (run row29713Orientation.signs 15 0x5491954195b7978494a1a470948697a395a39681a03196baa193a9b1a931)) = box29713_2_gram5_run0 := by decide +kernel

private theorem box29713_2_gram5_run : box29713_2_gram4_left.bind (run row29713Orientation.signs 15 0x5491954195b7978494a1a470948697a395a39681a03196baa193a9b1a931) = box29713_2_gram5_run0 :=
  box29713_2_gram5_run0_eq

def box29713_2_gram5 : Tree 12 := .close 15 0x5491954195b7978494a1a470948697a395a39681a03196baa193a9b1a931
private theorem box29713_2_gram5_checked : box29713_2_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box29713_2_gram5_run (by decide +kernel)

private def box29713_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram4_right.bind (run row29713Orientation.signs 32 0x61ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a16361b8b89196bab16561a3a9b1))).map Grid.toRows)
private def box29713_2_gram6_run0 : Option (Grid 12) := box29713_2_gram6_run0Rows.map Grid.ofRows
private theorem box29713_2_gram6_run0_eq : (box29713_2_gram4_right.bind (run row29713Orientation.signs 32 0x61ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a16361b8b89196bab16561a3a9b1)) = box29713_2_gram6_run0 := by decide +kernel

private def box29713_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram6_run0.bind (run row29713Orientation.signs 26 0x61ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163))).map Grid.toRows)
private def box29713_2_gram6_run32 : Option (Grid 12) := box29713_2_gram6_run32Rows.map Grid.ofRows
private theorem box29713_2_gram6_run32_eq : (box29713_2_gram6_run0.bind (run row29713Orientation.signs 26 0x61ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163)) = box29713_2_gram6_run32 := by decide +kernel

private theorem box29713_2_gram6_run : box29713_2_gram4_right.bind (run row29713Orientation.signs 58 0x61ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a16361b8b89196bab16561a3a9b1) = box29713_2_gram6_run32 :=
  run_from_eq row29713Orientation.signs 32 26 0x61ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a16361b8b89196bab16561a3a9b1 box29713_2_gram6_run0_eq (box29713_2_gram6_run32_eq)

private def box29713_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram6_run32 0 0 5 10 (-58351081306012) false).map Grid.toRows)
private def box29713_2_gram6_left : Option (Grid 12) := box29713_2_gram6_leftRows.map Grid.ofRows
private theorem box29713_2_gram6_left_eq : splitChild? row29713Orientation.signs box29713_2_gram6_run32 0 0 5 10 (-58351081306012) false = box29713_2_gram6_left := by decide +kernel

private def box29713_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_2_gram6_run32 0 0 5 10 (-58351081306012) true).map Grid.toRows)
private def box29713_2_gram6_right : Option (Grid 12) := box29713_2_gram6_rightRows.map Grid.ofRows
private theorem box29713_2_gram6_right_eq : splitChild? row29713Orientation.signs box29713_2_gram6_run32 0 0 5 10 (-58351081306012) true = box29713_2_gram6_right := by decide +kernel

private def box29713_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram6_left.bind (run row29713Orientation.signs 32 0xba86a8b586b5b8a5b685b87587a4a8748563854343a1b8915341a831a431a470839643969486b165a1658563946387b196b186b143a1b891b6819681b8616451a031a47061b861a5b165a165b891b861a031))).map Grid.toRows)
private def box29713_2_gram7_run0 : Option (Grid 12) := box29713_2_gram7_run0Rows.map Grid.ofRows
private theorem box29713_2_gram7_run0_eq : (box29713_2_gram6_left.bind (run row29713Orientation.signs 32 0xba86a8b586b5b8a5b685b87587a4a8748563854343a1b8915341a831a431a470839643969486b165a1658563946387b196b186b143a1b891b6819681b8616451a031a47061b861a5b165a165b891b861a031)) = box29713_2_gram7_run0 := by decide +kernel

private def box29713_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram7_run0.bind (run row29713Orientation.signs 9 0xba86a8b586b5b8a5b685b87587a4a8748563))).map Grid.toRows)
private def box29713_2_gram7_run32 : Option (Grid 12) := box29713_2_gram7_run32Rows.map Grid.ofRows
private theorem box29713_2_gram7_run32_eq : (box29713_2_gram7_run0.bind (run row29713Orientation.signs 9 0xba86a8b586b5b8a5b685b87587a4a8748563)) = box29713_2_gram7_run32 := by decide +kernel

private theorem box29713_2_gram7_run : box29713_2_gram6_left.bind (run row29713Orientation.signs 41 0xba86a8b586b5b8a5b685b87587a4a8748563854343a1b8915341a831a431a470839643969486b165a1658563946387b196b186b143a1b891b6819681b8616451a031a47061b861a5b165a165b891b861a031) = box29713_2_gram7_run32 :=
  run_from_eq row29713Orientation.signs 32 9 0xba86a8b586b5b8a5b685b87587a4a8748563854343a1b8915341a831a431a470839643969486b165a1658563946387b196b186b143a1b891b6819681b8616451a031a47061b861a5b165a165b891b861a031 box29713_2_gram7_run0_eq (box29713_2_gram7_run32_eq)

def box29713_2_gram7 : Tree 12 := .close 41 0xba86a8b586b5b8a5b685b87587a4a8748563854343a1b8915341a831a431a470839643969486b165a1658563946387b196b186b143a1b891b6819681b8616451a031a47061b861a5b165a165b891b861a031
private theorem box29713_2_gram7_checked : box29713_2_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box29713_2_gram7_run (by decide +kernel)

private def box29713_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_2_gram6_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5))).map Grid.toRows)
private def box29713_2_gram8_run0 : Option (Grid 12) := box29713_2_gram8_run0Rows.map Grid.ofRows
private theorem box29713_2_gram8_run0_eq : (box29713_2_gram6_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5)) = box29713_2_gram8_run0 := by decide +kernel

private theorem box29713_2_gram8_run : box29713_2_gram6_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5) = box29713_2_gram8_run0 :=
  box29713_2_gram8_run0_eq

def box29713_2_gram8 : Tree 12 := .close 2 0xb5a6b6a5
private theorem box29713_2_gram8_checked : box29713_2_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box29713_2_gram8_run (by decide +kernel)

def box29713_2_gram6 : Tree 12 := .split 58 0x61ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a16361b8b89196bab16561a3a9b1 5 10 (-58351081306012) box29713_2_gram7 box29713_2_gram8
private theorem box29713_2_gram6_checked : box29713_2_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box29713_2_gram6_run box29713_2_gram6_left_eq box29713_2_gram6_right_eq box29713_2_gram7_checked box29713_2_gram8_checked

def box29713_2_gram4 : Tree 12 := .split 1 0xb6a5 1 10 (96045088706966) box29713_2_gram5 box29713_2_gram6
private theorem box29713_2_gram4_checked : box29713_2_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_2_gram4_run box29713_2_gram4_left_eq box29713_2_gram4_right_eq box29713_2_gram5_checked box29713_2_gram6_checked

def box29713_2_gram0 : Tree 12 := .split 7 0x963161b8a874a86487b1b891a470 5 10 (-100948632688138) box29713_2_gram1 box29713_2_gram4
private theorem box29713_2_gram0_checked : box29713_2_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_2_start = true :=
  Tree.checkToFrom_split_eq box29713_2_gram0_run box29713_2_gram0_left_eq box29713_2_gram0_right_eq box29713_2_gram1_checked box29713_2_gram4_checked

def box29713_2 : CoherenceTree 12 := .box box29713_2_gram0

theorem box29713_2_checked : box29713_2.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box29713_2_gram0)
    box29713_2_start_eq box29713_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
