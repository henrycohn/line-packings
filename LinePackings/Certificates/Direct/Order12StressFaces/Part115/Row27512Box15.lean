module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27512Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27512_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27512Pattern row27512Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27512_15_start : Option (Grid 12) := box27512_15_startRows.map Grid.ofRows
private theorem box27512_15_start_eq : (some (angleStart row27512Pattern row27512Cuts (209329421742506, 209698857649439))) = box27512_15_start := by decide +kernel

private def box27512_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_start.bind (run row27512Orientation.signs 4 0x65b1b18696b186b1))).map Grid.toRows)
private def box27512_15_gram0_run0 : Option (Grid 12) := box27512_15_gram0_run0Rows.map Grid.ofRows
private theorem box27512_15_gram0_run0_eq : (box27512_15_start.bind (run row27512Orientation.signs 4 0x65b1b18696b186b1)) = box27512_15_gram0_run0 := by decide +kernel

private theorem box27512_15_gram0_run : box27512_15_start.bind (run row27512Orientation.signs 4 0x65b1b18696b186b1) = box27512_15_gram0_run0 :=
  box27512_15_gram0_run0_eq

private def box27512_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram0_run0 0 0 3 11 (-119787614801521) false).map Grid.toRows)
private def box27512_15_gram0_left : Option (Grid 12) := box27512_15_gram0_leftRows.map Grid.ofRows
private theorem box27512_15_gram0_left_eq : splitChild? row27512Orientation.signs box27512_15_gram0_run0 0 0 3 11 (-119787614801521) false = box27512_15_gram0_left := by decide +kernel

private def box27512_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram0_run0 0 0 3 11 (-119787614801521) true).map Grid.toRows)
private def box27512_15_gram0_right : Option (Grid 12) := box27512_15_gram0_rightRows.map Grid.ofRows
private theorem box27512_15_gram0_right_eq : splitChild? row27512Orientation.signs box27512_15_gram0_run0 0 0 3 11 (-119787614801521) true = box27512_15_gram0_right := by decide +kernel

private def box27512_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram0_left.bind (run row27512Orientation.signs 18 0x93b898b6b39698b396b3b36163b99653b3616394968398b196b19140639443b963b143b1))).map Grid.toRows)
private def box27512_15_gram1_run0 : Option (Grid 12) := box27512_15_gram1_run0Rows.map Grid.ofRows
private theorem box27512_15_gram1_run0_eq : (box27512_15_gram0_left.bind (run row27512Orientation.signs 18 0x93b898b6b39698b396b3b36163b99653b3616394968398b196b19140639443b963b143b1)) = box27512_15_gram1_run0 := by decide +kernel

private theorem box27512_15_gram1_run : box27512_15_gram0_left.bind (run row27512Orientation.signs 18 0x93b898b6b39698b396b3b36163b99653b3616394968398b196b19140639443b963b143b1) = box27512_15_gram1_run0 :=
  box27512_15_gram1_run0_eq

def box27512_15_gram1 : Tree 12 := .close 18 0x93b898b6b39698b396b3b36163b99653b3616394968398b196b19140639443b963b143b1
private theorem box27512_15_gram1_checked : box27512_15_gram1.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box27512_15_gram1_run (by decide +kernel)

private def box27512_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3))).map Grid.toRows)
private def box27512_15_gram2_run0 : Option (Grid 12) := box27512_15_gram2_run0Rows.map Grid.ofRows
private theorem box27512_15_gram2_run0_eq : (box27512_15_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3)) = box27512_15_gram2_run0 := by decide +kernel

private theorem box27512_15_gram2_run : box27512_15_gram0_right.bind (run row27512Orientation.signs 2 0x63b898b3) = box27512_15_gram2_run0 :=
  box27512_15_gram2_run0_eq

private def box27512_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram2_run0 0 0 3 11 (-74831993377562) false).map Grid.toRows)
private def box27512_15_gram2_left : Option (Grid 12) := box27512_15_gram2_leftRows.map Grid.ofRows
private theorem box27512_15_gram2_left_eq : splitChild? row27512Orientation.signs box27512_15_gram2_run0 0 0 3 11 (-74831993377562) false = box27512_15_gram2_left := by decide +kernel

private def box27512_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram2_run0 0 0 3 11 (-74831993377562) true).map Grid.toRows)
private def box27512_15_gram2_right : Option (Grid 12) := box27512_15_gram2_rightRows.map Grid.ofRows
private theorem box27512_15_gram2_right_eq : splitChild? row27512Orientation.signs box27512_15_gram2_run0 0 0 3 11 (-74831993377562) true = box27512_15_gram2_right := by decide +kernel

private def box27512_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram2_left.bind (run row27512Orientation.signs 3 0x63b9968363b1))).map Grid.toRows)
private def box27512_15_gram3_run0 : Option (Grid 12) := box27512_15_gram3_run0Rows.map Grid.ofRows
private theorem box27512_15_gram3_run0_eq : (box27512_15_gram2_left.bind (run row27512Orientation.signs 3 0x63b9968363b1)) = box27512_15_gram3_run0 := by decide +kernel

private theorem box27512_15_gram3_run : box27512_15_gram2_left.bind (run row27512Orientation.signs 3 0x63b9968363b1) = box27512_15_gram3_run0 :=
  box27512_15_gram3_run0_eq

private def box27512_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram3_run0 0 0 1 11 (56070921011591) false).map Grid.toRows)
private def box27512_15_gram3_left : Option (Grid 12) := box27512_15_gram3_leftRows.map Grid.ofRows
private theorem box27512_15_gram3_left_eq : splitChild? row27512Orientation.signs box27512_15_gram3_run0 0 0 1 11 (56070921011591) false = box27512_15_gram3_left := by decide +kernel

private def box27512_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram3_run0 0 0 1 11 (56070921011591) true).map Grid.toRows)
private def box27512_15_gram3_right : Option (Grid 12) := box27512_15_gram3_rightRows.map Grid.ofRows
private theorem box27512_15_gram3_right_eq : splitChild? row27512Orientation.signs box27512_15_gram3_run0 0 0 1 11 (56070921011591) true = box27512_15_gram3_right := by decide +kernel

private def box27512_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram3_left.bind (run row27512Orientation.signs 1 0x63b1))).map Grid.toRows)
private def box27512_15_gram4_run0 : Option (Grid 12) := box27512_15_gram4_run0Rows.map Grid.ofRows
private theorem box27512_15_gram4_run0_eq : (box27512_15_gram3_left.bind (run row27512Orientation.signs 1 0x63b1)) = box27512_15_gram4_run0 := by decide +kernel

private theorem box27512_15_gram4_run : box27512_15_gram3_left.bind (run row27512Orientation.signs 1 0x63b1) = box27512_15_gram4_run0 :=
  box27512_15_gram4_run0_eq

private def box27512_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram4_run0 0 0 3 11 (-97309804089542) false).map Grid.toRows)
private def box27512_15_gram4_left : Option (Grid 12) := box27512_15_gram4_leftRows.map Grid.ofRows
private theorem box27512_15_gram4_left_eq : splitChild? row27512Orientation.signs box27512_15_gram4_run0 0 0 3 11 (-97309804089542) false = box27512_15_gram4_left := by decide +kernel

private def box27512_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27512Orientation.signs box27512_15_gram4_run0 0 0 3 11 (-97309804089542) true).map Grid.toRows)
private def box27512_15_gram4_right : Option (Grid 12) := box27512_15_gram4_rightRows.map Grid.ofRows
private theorem box27512_15_gram4_right_eq : splitChild? row27512Orientation.signs box27512_15_gram4_run0 0 0 3 11 (-97309804089542) true = box27512_15_gram4_right := by decide +kernel

private def box27512_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram4_left.bind (run row27512Orientation.signs 15 0x3120326121b0b260612063b9b361b261b061b031603161b3b16363b963b1))).map Grid.toRows)
private def box27512_15_gram5_run0 : Option (Grid 12) := box27512_15_gram5_run0Rows.map Grid.ofRows
private theorem box27512_15_gram5_run0_eq : (box27512_15_gram4_left.bind (run row27512Orientation.signs 15 0x3120326121b0b260612063b9b361b261b061b031603161b3b16363b963b1)) = box27512_15_gram5_run0 := by decide +kernel

private theorem box27512_15_gram5_run : box27512_15_gram4_left.bind (run row27512Orientation.signs 15 0x3120326121b0b260612063b9b361b261b061b031603161b3b16363b963b1) = box27512_15_gram5_run0 :=
  box27512_15_gram5_run0_eq

def box27512_15_gram5 : Tree 12 := .close 15 0x3120326121b0b260612063b9b361b261b061b031603161b3b16363b963b1
private theorem box27512_15_gram5_checked : box27512_15_gram5.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27512_15_gram5_run (by decide +kernel)

private def box27512_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram4_right.bind (run row27512Orientation.signs 32 0x206332616031632160212130321032612130612032b6b261603121306120321032b6b26160312160612060316120603161206031619491b363b991b898b381b3))).map Grid.toRows)
private def box27512_15_gram6_run0 : Option (Grid 12) := box27512_15_gram6_run0Rows.map Grid.ofRows
private theorem box27512_15_gram6_run0_eq : (box27512_15_gram4_right.bind (run row27512Orientation.signs 32 0x206332616031632160212130321032612130612032b6b261603121306120321032b6b26160312160612060316120603161206031619491b363b991b898b381b3)) = box27512_15_gram6_run0 := by decide +kernel

private theorem box27512_15_gram6_run : box27512_15_gram4_right.bind (run row27512Orientation.signs 32 0x206332616031632160212130321032612130612032b6b261603121306120321032b6b26160312160612060316120603161206031619491b363b991b898b381b3) = box27512_15_gram6_run0 :=
  box27512_15_gram6_run0_eq

def box27512_15_gram6 : Tree 12 := .close 32 0x206332616031632160212130321032612130612032b6b261603121306120321032b6b26160312160612060316120603161206031619491b363b991b898b381b3
private theorem box27512_15_gram6_checked : box27512_15_gram6.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27512_15_gram6_run (by decide +kernel)

def box27512_15_gram4 : Tree 12 := .split 1 0x63b1 3 11 (-97309804089542) box27512_15_gram5 box27512_15_gram6
private theorem box27512_15_gram4_checked : box27512_15_gram4.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27512_15_gram4_run box27512_15_gram4_left_eq box27512_15_gram4_right_eq box27512_15_gram5_checked box27512_15_gram6_checked

private def box27512_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram3_right.bind (run row27512Orientation.signs 13 0x61206031612063b9b361603163b961b881b6b38661b386b163b1))).map Grid.toRows)
private def box27512_15_gram7_run0 : Option (Grid 12) := box27512_15_gram7_run0Rows.map Grid.ofRows
private theorem box27512_15_gram7_run0_eq : (box27512_15_gram3_right.bind (run row27512Orientation.signs 13 0x61206031612063b9b361603163b961b881b6b38661b386b163b1)) = box27512_15_gram7_run0 := by decide +kernel

private theorem box27512_15_gram7_run : box27512_15_gram3_right.bind (run row27512Orientation.signs 13 0x61206031612063b9b361603163b961b881b6b38661b386b163b1) = box27512_15_gram7_run0 :=
  box27512_15_gram7_run0_eq

def box27512_15_gram7 : Tree 12 := .close 13 0x61206031612063b9b361603163b961b881b6b38661b386b163b1
private theorem box27512_15_gram7_checked : box27512_15_gram7.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27512_15_gram7_run (by decide +kernel)

def box27512_15_gram3 : Tree 12 := .split 3 0x63b9968363b1 1 11 (56070921011591) box27512_15_gram4 box27512_15_gram7
private theorem box27512_15_gram3_checked : box27512_15_gram3.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27512_15_gram3_run box27512_15_gram3_left_eq box27512_15_gram3_right_eq box27512_15_gram4_checked box27512_15_gram7_checked

private def box27512_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27512_15_gram2_right.bind (run row27512Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27512_15_gram8_run0 : Option (Grid 12) := box27512_15_gram8_run0Rows.map Grid.ofRows
private theorem box27512_15_gram8_run0_eq : (box27512_15_gram2_right.bind (run row27512Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3)) = box27512_15_gram8_run0 := by decide +kernel

private theorem box27512_15_gram8_run : box27512_15_gram2_right.bind (run row27512Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3) = box27512_15_gram8_run0 :=
  box27512_15_gram8_run0_eq

def box27512_15_gram8 : Tree 12 := .close 9 0x98b3b39898b3b39898b3b39898b3b39898b3
private theorem box27512_15_gram8_checked : box27512_15_gram8.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box27512_15_gram8_run (by decide +kernel)

def box27512_15_gram2 : Tree 12 := .split 2 0x63b898b3 3 11 (-74831993377562) box27512_15_gram3 box27512_15_gram8
private theorem box27512_15_gram2_checked : box27512_15_gram2.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27512_15_gram2_run box27512_15_gram2_left_eq box27512_15_gram2_right_eq box27512_15_gram3_checked box27512_15_gram8_checked

def box27512_15_gram0 : Tree 12 := .split 4 0x65b1b18696b186b1 3 11 (-119787614801521) box27512_15_gram1 box27512_15_gram2
private theorem box27512_15_gram0_checked : box27512_15_gram0.checkToFrom row27512Orientation.signs (fun _ => false) box27512_15_start = true :=
  Tree.checkToFrom_split_eq box27512_15_gram0_run box27512_15_gram0_left_eq box27512_15_gram0_right_eq box27512_15_gram1_checked box27512_15_gram2_checked

def box27512_15 : CoherenceTree 12 := .box box27512_15_gram0

theorem box27512_15_checked : box27512_15.withAngles row27512Pattern row27512Orientation.signs row27512Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27512Pattern) (s := row27512Orientation.signs) (cuts := row27512Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27512_15_gram0)
    box27512_15_start_eq box27512_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
