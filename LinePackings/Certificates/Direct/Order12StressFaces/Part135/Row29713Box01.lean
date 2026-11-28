module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box29713_1_start : Option (Grid 12) := box29713_1_startRows.map Grid.ofRows
private theorem box29713_1_start_eq : (some (angleStart row29713Pattern row29713Cuts (204157319045446, 204526754952379))) = box29713_1_start := by decide +kernel

private def box29713_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_start.bind (run row29713Orientation.signs 6 0x61b8a874a86487b1b891a470))).map Grid.toRows)
private def box29713_1_gram0_run0 : Option (Grid 12) := box29713_1_gram0_run0Rows.map Grid.ofRows
private theorem box29713_1_gram0_run0_eq : (box29713_1_start.bind (run row29713Orientation.signs 6 0x61b8a874a86487b1b891a470)) = box29713_1_gram0_run0 := by decide +kernel

private theorem box29713_1_gram0_run : box29713_1_start.bind (run row29713Orientation.signs 6 0x61b8a874a86487b1b891a470) = box29713_1_gram0_run0 :=
  box29713_1_gram0_run0_eq

private def box29713_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_1_gram0_run0 0 0 5 10 (-101231396665964) false).map Grid.toRows)
private def box29713_1_gram0_left : Option (Grid 12) := box29713_1_gram0_leftRows.map Grid.ofRows
private theorem box29713_1_gram0_left_eq : splitChild? row29713Orientation.signs box29713_1_gram0_run0 0 0 5 10 (-101231396665964) false = box29713_1_gram0_left := by decide +kernel

private def box29713_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_1_gram0_run0 0 0 5 10 (-101231396665964) true).map Grid.toRows)
private def box29713_1_gram0_right : Option (Grid 12) := box29713_1_gram0_rightRows.map Grid.ofRows
private theorem box29713_1_gram0_right_eq : splitChild? row29713Orientation.signs box29713_1_gram0_run0 0 0 5 10 (-101231396665964) true = box29713_1_gram0_right := by decide +kernel

private def box29713_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram0_left.bind (run row29713Orientation.signs 2 0xa165a953))).map Grid.toRows)
private def box29713_1_gram1_run0 : Option (Grid 12) := box29713_1_gram1_run0Rows.map Grid.ofRows
private theorem box29713_1_gram1_run0_eq : (box29713_1_gram0_left.bind (run row29713Orientation.signs 2 0xa165a953)) = box29713_1_gram1_run0 := by decide +kernel

private theorem box29713_1_gram1_run : box29713_1_gram0_left.bind (run row29713Orientation.signs 2 0xa165a953) = box29713_1_gram1_run0 :=
  box29713_1_gram1_run0_eq

private def box29713_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_1_gram1_run0 0 0 1 10 (73505523530967) false).map Grid.toRows)
private def box29713_1_gram1_left : Option (Grid 12) := box29713_1_gram1_leftRows.map Grid.ofRows
private theorem box29713_1_gram1_left_eq : splitChild? row29713Orientation.signs box29713_1_gram1_run0 0 0 1 10 (73505523530967) false = box29713_1_gram1_left := by decide +kernel

private def box29713_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_1_gram1_run0 0 0 1 10 (73505523530967) true).map Grid.toRows)
private def box29713_1_gram1_right : Option (Grid 12) := box29713_1_gram1_rightRows.map Grid.ofRows
private theorem box29713_1_gram1_right_eq : splitChild? row29713Orientation.signs box29713_1_gram1_run0 0 0 1 10 (73505523530967) true = box29713_1_gram1_right := by decide +kernel

private def box29713_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram1_left.bind (run row29713Orientation.signs 11 0x85a1a891859195ba85a691a3a593a193a9b1a8b1a931))).map Grid.toRows)
private def box29713_1_gram2_run0 : Option (Grid 12) := box29713_1_gram2_run0Rows.map Grid.ofRows
private theorem box29713_1_gram2_run0_eq : (box29713_1_gram1_left.bind (run row29713Orientation.signs 11 0x85a1a891859195ba85a691a3a593a193a9b1a8b1a931)) = box29713_1_gram2_run0 := by decide +kernel

private theorem box29713_1_gram2_run : box29713_1_gram1_left.bind (run row29713Orientation.signs 11 0x85a1a891859195ba85a691a3a593a193a9b1a8b1a931) = box29713_1_gram2_run0 :=
  box29713_1_gram2_run0_eq

def box29713_1_gram2 : Tree 12 := .close 11 0x85a1a891859195ba85a691a3a593a193a9b1a8b1a931
private theorem box29713_1_gram2_checked : box29713_1_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box29713_1_gram2_run (by decide +kernel)

private def box29713_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram1_right.bind (run row29713Orientation.signs 24 0xa741a43171a071b881b643969486b165a16596b1b891b6819681b86164519631a47096ba61b8b186b6a561a5a541a031))).map Grid.toRows)
private def box29713_1_gram3_run0 : Option (Grid 12) := box29713_1_gram3_run0Rows.map Grid.ofRows
private theorem box29713_1_gram3_run0_eq : (box29713_1_gram1_right.bind (run row29713Orientation.signs 24 0xa741a43171a071b881b643969486b165a16596b1b891b6819681b86164519631a47096ba61b8b186b6a561a5a541a031)) = box29713_1_gram3_run0 := by decide +kernel

private theorem box29713_1_gram3_run : box29713_1_gram1_right.bind (run row29713Orientation.signs 24 0xa741a43171a071b881b643969486b165a16596b1b891b6819681b86164519631a47096ba61b8b186b6a561a5a541a031) = box29713_1_gram3_run0 :=
  box29713_1_gram3_run0_eq

def box29713_1_gram3 : Tree 12 := .close 24 0xa741a43171a071b881b643969486b165a16596b1b891b6819681b86164519631a47096ba61b8b186b6a561a5a541a031
private theorem box29713_1_gram3_checked : box29713_1_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box29713_1_gram3_run (by decide +kernel)

def box29713_1_gram1 : Tree 12 := .split 2 0xa165a953 1 10 (73505523530967) box29713_1_gram2 box29713_1_gram3
private theorem box29713_1_gram1_checked : box29713_1_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_1_gram1_run box29713_1_gram1_left_eq box29713_1_gram1_right_eq box29713_1_gram2_checked box29713_1_gram3_checked

private def box29713_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_1_gram4_run0 : Option (Grid 12) := box29713_1_gram4_run0Rows.map Grid.ofRows
private theorem box29713_1_gram4_run0_eq : (box29713_1_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_1_gram4_run0 := by decide +kernel

private theorem box29713_1_gram4_run : box29713_1_gram0_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_1_gram4_run0 :=
  box29713_1_gram4_run0_eq

private def box29713_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_1_gram4_run0 0 0 1 10 (92375245246894) false).map Grid.toRows)
private def box29713_1_gram4_left : Option (Grid 12) := box29713_1_gram4_leftRows.map Grid.ofRows
private theorem box29713_1_gram4_left_eq : splitChild? row29713Orientation.signs box29713_1_gram4_run0 0 0 1 10 (92375245246894) false = box29713_1_gram4_left := by decide +kernel

private def box29713_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_1_gram4_run0 0 0 1 10 (92375245246894) true).map Grid.toRows)
private def box29713_1_gram4_right : Option (Grid 12) := box29713_1_gram4_rightRows.map Grid.ofRows
private theorem box29713_1_gram4_right_eq : splitChild? row29713Orientation.signs box29713_1_gram4_run0 0 0 1 10 (92375245246894) true = box29713_1_gram4_right := by decide +kernel

private def box29713_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram4_left.bind (run row29713Orientation.signs 16 0xa074a09340a1a491a941a47094869681a031903196ba91a3a193a9b190a1a931))).map Grid.toRows)
private def box29713_1_gram5_run0 : Option (Grid 12) := box29713_1_gram5_run0Rows.map Grid.ofRows
private theorem box29713_1_gram5_run0_eq : (box29713_1_gram4_left.bind (run row29713Orientation.signs 16 0xa074a09340a1a491a941a47094869681a031903196ba91a3a193a9b190a1a931)) = box29713_1_gram5_run0 := by decide +kernel

private theorem box29713_1_gram5_run : box29713_1_gram4_left.bind (run row29713Orientation.signs 16 0xa074a09340a1a491a941a47094869681a031903196ba91a3a193a9b190a1a931) = box29713_1_gram5_run0 :=
  box29713_1_gram5_run0_eq

def box29713_1_gram5 : Tree 12 := .close 16 0xa074a09340a1a491a941a47094869681a031903196ba91a3a193a9b190a1a931
private theorem box29713_1_gram5_checked : box29713_1_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box29713_1_gram5_run (by decide +kernel)

private def box29713_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram4_right.bind (run row29713Orientation.signs 32 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b16561a3))).map Grid.toRows)
private def box29713_1_gram6_run0 : Option (Grid 12) := box29713_1_gram6_run0Rows.map Grid.ofRows
private theorem box29713_1_gram6_run0_eq : (box29713_1_gram4_right.bind (run row29713Orientation.signs 32 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b16561a3)) = box29713_1_gram6_run0 := by decide +kernel

private def box29713_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram6_run0.bind (run row29713Orientation.signs 32 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165))).map Grid.toRows)
private def box29713_1_gram6_run32 : Option (Grid 12) := box29713_1_gram6_run32Rows.map Grid.ofRows
private theorem box29713_1_gram6_run32_eq : (box29713_1_gram6_run0.bind (run row29713Orientation.signs 32 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165)) = box29713_1_gram6_run32 := by decide +kernel

private def box29713_1_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_1_gram6_run32.bind (run row29713Orientation.signs 14 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a461))).map Grid.toRows)
private def box29713_1_gram6_run64 : Option (Grid 12) := box29713_1_gram6_run64Rows.map Grid.ofRows
private theorem box29713_1_gram6_run64_eq : (box29713_1_gram6_run32.bind (run row29713Orientation.signs 14 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a461)) = box29713_1_gram6_run64 := by decide +kernel

private theorem box29713_1_gram6_run : box29713_1_gram4_right.bind (run row29713Orientation.signs 78 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b16561a3) = box29713_1_gram6_run64 :=
  run_from_eq row29713Orientation.signs 32 46 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b16561a3 box29713_1_gram6_run0_eq (run_from_eq row29713Orientation.signs 32 14 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165 box29713_1_gram6_run32_eq (box29713_1_gram6_run64_eq))

def box29713_1_gram6 : Tree 12 := .close 78 0xb8a6a874a8b186b1b891b681a46161b861a8b8a6b165a864a861a4616451a47061ba61b8b8a6b165a874a163b891b681a861a4616451a031a47061ba61b8b165a163b891b681b861a03161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b891b68161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161ba61b8b165a163b89161b8b16561a3
private theorem box29713_1_gram6_checked : box29713_1_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_1_gram6_run (by decide +kernel)

def box29713_1_gram4 : Tree 12 := .split 1 0xb6a5 1 10 (92375245246894) box29713_1_gram5 box29713_1_gram6
private theorem box29713_1_gram4_checked : box29713_1_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_1_gram4_run box29713_1_gram4_left_eq box29713_1_gram4_right_eq box29713_1_gram5_checked box29713_1_gram6_checked

def box29713_1_gram0 : Tree 12 := .split 6 0x61b8a874a86487b1b891a470 5 10 (-101231396665964) box29713_1_gram1 box29713_1_gram4
private theorem box29713_1_gram0_checked : box29713_1_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_1_start = true :=
  Tree.checkToFrom_split_eq box29713_1_gram0_run box29713_1_gram0_left_eq box29713_1_gram0_right_eq box29713_1_gram1_checked box29713_1_gram4_checked

def box29713_1 : CoherenceTree 12 := .box box29713_1_gram0

theorem box29713_1_checked : box29713_1.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box29713_1_gram0)
    box29713_1_start_eq box29713_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
