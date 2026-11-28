module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box29713_0_start : Option (Grid 12) := box29713_0_startRows.map Grid.ofRows
private theorem box29713_0_start_eq : (some (angleStart row29713Pattern row29713Cuts (203787883138514, 204157319045446))) = box29713_0_start := by decide +kernel

private def box29713_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_start.bind (run row29713Orientation.signs 7 0xb365a163b68161b88364b891a470))).map Grid.toRows)
private def box29713_0_gram0_run0 : Option (Grid 12) := box29713_0_gram0_run0Rows.map Grid.ofRows
private theorem box29713_0_gram0_run0_eq : (box29713_0_start.bind (run row29713Orientation.signs 7 0xb365a163b68161b88364b891a470)) = box29713_0_gram0_run0 := by decide +kernel

private theorem box29713_0_gram0_run : box29713_0_start.bind (run row29713Orientation.signs 7 0xb365a163b68161b88364b891a470) = box29713_0_gram0_run0 :=
  box29713_0_gram0_run0_eq

private def box29713_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_0_gram0_run0 0 0 5 10 (-101487760436968) false).map Grid.toRows)
private def box29713_0_gram0_left : Option (Grid 12) := box29713_0_gram0_leftRows.map Grid.ofRows
private theorem box29713_0_gram0_left_eq : splitChild? row29713Orientation.signs box29713_0_gram0_run0 0 0 5 10 (-101487760436968) false = box29713_0_gram0_left := by decide +kernel

private def box29713_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_0_gram0_run0 0 0 5 10 (-101487760436968) true).map Grid.toRows)
private def box29713_0_gram0_right : Option (Grid 12) := box29713_0_gram0_rightRows.map Grid.ofRows
private theorem box29713_0_gram0_right_eq : splitChild? row29713Orientation.signs box29713_0_gram0_run0 0 0 5 10 (-101487760436968) true = box29713_0_gram0_right := by decide +kernel

private def box29713_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_gram0_left.bind (run row29713Orientation.signs 1 0xa165))).map Grid.toRows)
private def box29713_0_gram1_run0 : Option (Grid 12) := box29713_0_gram1_run0Rows.map Grid.ofRows
private theorem box29713_0_gram1_run0_eq : (box29713_0_gram0_left.bind (run row29713Orientation.signs 1 0xa165)) = box29713_0_gram1_run0 := by decide +kernel

private theorem box29713_0_gram1_run : box29713_0_gram0_left.bind (run row29713Orientation.signs 1 0xa165) = box29713_0_gram1_run0 :=
  box29713_0_gram1_run0_eq

private def box29713_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_0_gram1_run0 0 0 1 10 (69067830426686) false).map Grid.toRows)
private def box29713_0_gram1_left : Option (Grid 12) := box29713_0_gram1_leftRows.map Grid.ofRows
private theorem box29713_0_gram1_left_eq : splitChild? row29713Orientation.signs box29713_0_gram1_run0 0 0 1 10 (69067830426686) false = box29713_0_gram1_left := by decide +kernel

private def box29713_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_0_gram1_run0 0 0 1 10 (69067830426686) true).map Grid.toRows)
private def box29713_0_gram1_right : Option (Grid 12) := box29713_0_gram1_rightRows.map Grid.ofRows
private theorem box29713_0_gram1_right_eq : splitChild? row29713Orientation.signs box29713_0_gram1_run0 0 0 1 10 (69067830426686) true = box29713_0_gram1_right := by decide +kernel

private def box29713_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_gram1_left.bind (run row29713Orientation.signs 2 0xa193a9b1))).map Grid.toRows)
private def box29713_0_gram2_run0 : Option (Grid 12) := box29713_0_gram2_run0Rows.map Grid.ofRows
private theorem box29713_0_gram2_run0_eq : (box29713_0_gram1_left.bind (run row29713Orientation.signs 2 0xa193a9b1)) = box29713_0_gram2_run0 := by decide +kernel

private theorem box29713_0_gram2_run : box29713_0_gram1_left.bind (run row29713Orientation.signs 2 0xa193a9b1) = box29713_0_gram2_run0 :=
  box29713_0_gram2_run0_eq

def box29713_0_gram2 : Tree 12 := .close 2 0xa193a9b1
private theorem box29713_0_gram2_checked : box29713_0_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box29713_0_gram2_run (by decide +kernel)

private def box29713_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_gram1_right.bind (run row29713Orientation.signs 23 0xb491b470b4989486b165b093946396b190a1b891b68196816451963196ba61b8b386b186b6a561a5a9b143a1a541))).map Grid.toRows)
private def box29713_0_gram3_run0 : Option (Grid 12) := box29713_0_gram3_run0Rows.map Grid.ofRows
private theorem box29713_0_gram3_run0_eq : (box29713_0_gram1_right.bind (run row29713Orientation.signs 23 0xb491b470b4989486b165b093946396b190a1b891b68196816451963196ba61b8b386b186b6a561a5a9b143a1a541)) = box29713_0_gram3_run0 := by decide +kernel

private theorem box29713_0_gram3_run : box29713_0_gram1_right.bind (run row29713Orientation.signs 23 0xb491b470b4989486b165b093946396b190a1b891b68196816451963196ba61b8b386b186b6a561a5a9b143a1a541) = box29713_0_gram3_run0 :=
  box29713_0_gram3_run0_eq

def box29713_0_gram3 : Tree 12 := .close 23 0xb491b470b4989486b165b093946396b190a1b891b68196816451963196ba61b8b386b186b6a561a5a9b143a1a541
private theorem box29713_0_gram3_checked : box29713_0_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box29713_0_gram3_run (by decide +kernel)

def box29713_0_gram1 : Tree 12 := .split 1 0xa165 1 10 (69067830426686) box29713_0_gram2 box29713_0_gram3
private theorem box29713_0_gram1_checked : box29713_0_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_0_gram1_run box29713_0_gram1_left_eq box29713_0_gram1_right_eq box29713_0_gram2_checked box29713_0_gram3_checked

private def box29713_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_0_gram4_run0 : Option (Grid 12) := box29713_0_gram4_run0Rows.map Grid.ofRows
private theorem box29713_0_gram4_run0_eq : (box29713_0_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_0_gram4_run0 := by decide +kernel

private theorem box29713_0_gram4_run : box29713_0_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_0_gram4_run0 :=
  box29713_0_gram4_run0_eq

private def box29713_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_0_gram4_run0 0 0 1 10 (88896250157099) false).map Grid.toRows)
private def box29713_0_gram4_left : Option (Grid 12) := box29713_0_gram4_leftRows.map Grid.ofRows
private theorem box29713_0_gram4_left_eq : splitChild? row29713Orientation.signs box29713_0_gram4_run0 0 0 1 10 (88896250157099) false = box29713_0_gram4_left := by decide +kernel

private def box29713_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_0_gram4_run0 0 0 1 10 (88896250157099) true).map Grid.toRows)
private def box29713_0_gram4_right : Option (Grid 12) := box29713_0_gram4_rightRows.map Grid.ofRows
private theorem box29713_0_gram4_right_eq : splitChild? row29713Orientation.signs box29713_0_gram4_run0 0 0 1 10 (88896250157099) true = box29713_0_gram4_right := by decide +kernel

private def box29713_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_gram4_left.bind (run row29713Orientation.signs 14 0x40a7a4969486968494a140a1a451a031a47096baa193a9b140a1a931))).map Grid.toRows)
private def box29713_0_gram5_run0 : Option (Grid 12) := box29713_0_gram5_run0Rows.map Grid.ofRows
private theorem box29713_0_gram5_run0_eq : (box29713_0_gram4_left.bind (run row29713Orientation.signs 14 0x40a7a4969486968494a140a1a451a031a47096baa193a9b140a1a931)) = box29713_0_gram5_run0 := by decide +kernel

private theorem box29713_0_gram5_run : box29713_0_gram4_left.bind (run row29713Orientation.signs 14 0x40a7a4969486968494a140a1a451a031a47096baa193a9b140a1a931) = box29713_0_gram5_run0 :=
  box29713_0_gram5_run0_eq

def box29713_0_gram5 : Tree 12 := .close 14 0x40a7a4969486968494a140a1a451a031a47096baa193a9b140a1a931
private theorem box29713_0_gram5_checked : box29713_0_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box29713_0_gram5_run (by decide +kernel)

private def box29713_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_gram4_right.bind (run row29713Orientation.signs 32 0xb8a6a874a8b1b891b681a4616451a47061b861a8b8a6a186b165a874b891b681a861a4616451a031a47061ba61b8b165a16387b1b891b681a03161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b165b89161bab16561a3))).map Grid.toRows)
private def box29713_0_gram6_run0 : Option (Grid 12) := box29713_0_gram6_run0Rows.map Grid.ofRows
private theorem box29713_0_gram6_run0_eq : (box29713_0_gram4_right.bind (run row29713Orientation.signs 32 0xb8a6a874a8b1b891b681a4616451a47061b861a8b8a6a186b165a874b891b681a861a4616451a031a47061ba61b8b165a16387b1b891b681a03161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b165b89161bab16561a3)) = box29713_0_gram6_run0 := by decide +kernel

private def box29713_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_0_gram6_run0.bind (run row29713Orientation.signs 18 0xb8a6a874a8b1b891b681a4616451a47061b861a8b8a6a186b165a874b891b681a861a461))).map Grid.toRows)
private def box29713_0_gram6_run32 : Option (Grid 12) := box29713_0_gram6_run32Rows.map Grid.ofRows
private theorem box29713_0_gram6_run32_eq : (box29713_0_gram6_run0.bind (run row29713Orientation.signs 18 0xb8a6a874a8b1b891b681a4616451a47061b861a8b8a6a186b165a874b891b681a861a461)) = box29713_0_gram6_run32 := by decide +kernel

private theorem box29713_0_gram6_run : box29713_0_gram4_right.bind (run row29713Orientation.signs 50 0xb8a6a874a8b1b891b681a4616451a47061b861a8b8a6a186b165a874b891b681a861a4616451a031a47061ba61b8b165a16387b1b891b681a03161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b165b89161bab16561a3) = box29713_0_gram6_run32 :=
  run_from_eq row29713Orientation.signs 32 18 0xb8a6a874a8b1b891b681a4616451a47061b861a8b8a6a186b165a874b891b681a861a4616451a031a47061ba61b8b165a16387b1b891b681a03161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b165b89161bab16561a3 box29713_0_gram6_run0_eq (box29713_0_gram6_run32_eq)

def box29713_0_gram6 : Tree 12 := .close 50 0xb8a6a874a8b1b891b681a4616451a47061b861a8b8a6a186b165a874b891b681a861a4616451a031a47061ba61b8b165a16387b1b891b681a03161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b165b89161bab16561a3
private theorem box29713_0_gram6_checked : box29713_0_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_0_gram6_run (by decide +kernel)

def box29713_0_gram4 : Tree 12 := .split 1 0xb6a5 1 10 (88896250157099) box29713_0_gram5 box29713_0_gram6
private theorem box29713_0_gram4_checked : box29713_0_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_0_gram4_run box29713_0_gram4_left_eq box29713_0_gram4_right_eq box29713_0_gram5_checked box29713_0_gram6_checked

def box29713_0_gram0 : Tree 12 := .split 7 0xb365a163b68161b88364b891a470 5 10 (-101487760436968) box29713_0_gram1 box29713_0_gram4
private theorem box29713_0_gram0_checked : box29713_0_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_0_start = true :=
  Tree.checkToFrom_split_eq box29713_0_gram0_run box29713_0_gram0_left_eq box29713_0_gram0_right_eq box29713_0_gram1_checked box29713_0_gram4_checked

def box29713_0 : CoherenceTree 12 := .box box29713_0_gram0

theorem box29713_0_checked : box29713_0.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box29713_0_gram0)
    box29713_0_start_eq box29713_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
