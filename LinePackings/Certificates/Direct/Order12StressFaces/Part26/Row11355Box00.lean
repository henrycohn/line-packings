module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11355_0_start : Option (Grid 12) := box11355_0_startRows.map Grid.ofRows
private theorem box11355_0_start_eq : (some (angleStart row11355Pattern row11355Cuts (203787883138514, 204157319045446))) = box11355_0_start := by decide +kernel

private def box11355_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_0_start.bind (run row11355Orientation.signs 6 0x97a1a3b797a663b476a1b361))).map Grid.toRows)
private def box11355_0_gram0_run0 : Option (Grid 12) := box11355_0_gram0_run0Rows.map Grid.ofRows
private theorem box11355_0_gram0_run0_eq : (box11355_0_start.bind (run row11355Orientation.signs 6 0x97a1a3b797a663b476a1b361)) = box11355_0_gram0_run0 := by decide +kernel

private theorem box11355_0_gram0_run : box11355_0_start.bind (run row11355Orientation.signs 6 0x97a1a3b797a663b476a1b361) = box11355_0_gram0_run0 :=
  box11355_0_gram0_run0_eq

private def box11355_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_0_gram0_run0 0 0 3 4 (98629372087334) false).map Grid.toRows)
private def box11355_0_gram0_left : Option (Grid 12) := box11355_0_gram0_leftRows.map Grid.ofRows
private theorem box11355_0_gram0_left_eq : splitChild? row11355Orientation.signs box11355_0_gram0_run0 0 0 3 4 (98629372087334) false = box11355_0_gram0_left := by decide +kernel

private def box11355_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_0_gram0_run0 0 0 3 4 (98629372087334) true).map Grid.toRows)
private def box11355_0_gram0_right : Option (Grid 12) := box11355_0_gram0_rightRows.map Grid.ofRows
private theorem box11355_0_gram0_right_eq : splitChild? row11355Orientation.signs box11355_0_gram0_run0 0 0 3 4 (98629372087334) true = box11355_0_gram0_right := by decide +kernel

private def box11355_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_0_gram0_left.bind (run row11355Orientation.signs 2 0xb3766341))).map Grid.toRows)
private def box11355_0_gram1_run0 : Option (Grid 12) := box11355_0_gram1_run0Rows.map Grid.ofRows
private theorem box11355_0_gram1_run0_eq : (box11355_0_gram0_left.bind (run row11355Orientation.signs 2 0xb3766341)) = box11355_0_gram1_run0 := by decide +kernel

private theorem box11355_0_gram1_run : box11355_0_gram0_left.bind (run row11355Orientation.signs 2 0xb3766341) = box11355_0_gram1_run0 :=
  box11355_0_gram1_run0_eq

private def box11355_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_0_gram1_run0 0 0 3 10 (-112876271813439) false).map Grid.toRows)
private def box11355_0_gram1_left : Option (Grid 12) := box11355_0_gram1_leftRows.map Grid.ofRows
private theorem box11355_0_gram1_left_eq : splitChild? row11355Orientation.signs box11355_0_gram1_run0 0 0 3 10 (-112876271813439) false = box11355_0_gram1_left := by decide +kernel

private def box11355_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_0_gram1_run0 0 0 3 10 (-112876271813439) true).map Grid.toRows)
private def box11355_0_gram1_right : Option (Grid 12) := box11355_0_gram1_rightRows.map Grid.ofRows
private theorem box11355_0_gram1_right_eq : splitChild? row11355Orientation.signs box11355_0_gram1_run0 0 0 3 10 (-112876271813439) true = box11355_0_gram1_right := by decide +kernel

private def box11355_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_0_gram1_left.bind (run row11355Orientation.signs 25 0xa197978393a793b6978387b3b8a9b3a793b6a8b3ba73a873b8a9b3a7a8b387b3b8a9ba73a873b3a7a8b387b3ba73b3a763a7))).map Grid.toRows)
private def box11355_0_gram2_run0 : Option (Grid 12) := box11355_0_gram2_run0Rows.map Grid.ofRows
private theorem box11355_0_gram2_run0_eq : (box11355_0_gram1_left.bind (run row11355Orientation.signs 25 0xa197978393a793b6978387b3b8a9b3a793b6a8b3ba73a873b8a9b3a7a8b387b3b8a9ba73a873b3a7a8b387b3ba73b3a763a7)) = box11355_0_gram2_run0 := by decide +kernel

private theorem box11355_0_gram2_run : box11355_0_gram1_left.bind (run row11355Orientation.signs 25 0xa197978393a793b6978387b3b8a9b3a793b6a8b3ba73a873b8a9b3a7a8b387b3b8a9ba73a873b3a7a8b387b3ba73b3a763a7) = box11355_0_gram2_run0 :=
  box11355_0_gram2_run0_eq

def box11355_0_gram2 : Tree 12 := .close 25 0xa197978393a793b6978387b3b8a9b3a793b6a8b3ba73a873b8a9b3a7a8b387b3b8a9ba73a873b3a7a8b387b3ba73b3a763a7
private theorem box11355_0_gram2_checked : box11355_0_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11355_0_gram2_run (by decide +kernel)

private def box11355_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_0_gram1_right.bind (run row11355Orientation.signs 17 0xb3a7a3b963a9b3a7a3b9b3a7a3b9b3a7a3b9b3a79031a3b9b3a793a193baa3b993b6))).map Grid.toRows)
private def box11355_0_gram3_run0 : Option (Grid 12) := box11355_0_gram3_run0Rows.map Grid.ofRows
private theorem box11355_0_gram3_run0_eq : (box11355_0_gram1_right.bind (run row11355Orientation.signs 17 0xb3a7a3b963a9b3a7a3b9b3a7a3b9b3a7a3b9b3a79031a3b9b3a793a193baa3b993b6)) = box11355_0_gram3_run0 := by decide +kernel

private theorem box11355_0_gram3_run : box11355_0_gram1_right.bind (run row11355Orientation.signs 17 0xb3a7a3b963a9b3a7a3b9b3a7a3b9b3a7a3b9b3a79031a3b9b3a793a193baa3b993b6) = box11355_0_gram3_run0 :=
  box11355_0_gram3_run0_eq

private def box11355_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_0_gram3_run0 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11355_0_gram3_left : Option (Grid 12) := box11355_0_gram3_leftRows.map Grid.ofRows
private theorem box11355_0_gram3_left_eq : splitChild? row11355Orientation.signs box11355_0_gram3_run0 0 0 3 4 (56119625080622) false = box11355_0_gram3_left := by decide +kernel

private def box11355_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_0_gram3_run0 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11355_0_gram3_right : Option (Grid 12) := box11355_0_gram3_rightRows.map Grid.ofRows
private theorem box11355_0_gram3_right_eq : splitChild? row11355Orientation.signs box11355_0_gram3_run0 0 0 3 4 (56119625080622) true = box11355_0_gram3_right := by decide +kernel

private def box11355_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_0_gram3_left.bind (run row11355Orientation.signs 3 0xb6a3ba436341))).map Grid.toRows)
private def box11355_0_gram4_run0 : Option (Grid 12) := box11355_0_gram4_run0Rows.map Grid.ofRows
private theorem box11355_0_gram4_run0_eq : (box11355_0_gram3_left.bind (run row11355Orientation.signs 3 0xb6a3ba436341)) = box11355_0_gram4_run0 := by decide +kernel

private theorem box11355_0_gram4_run : box11355_0_gram3_left.bind (run row11355Orientation.signs 3 0xb6a3ba436341) = box11355_0_gram4_run0 :=
  box11355_0_gram4_run0_eq

def box11355_0_gram4 : Tree 12 := .close 3 0xb6a3ba436341
private theorem box11355_0_gram4_checked : box11355_0_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_0_gram4_run (by decide +kernel)

private def box11355_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_0_gram3_right.bind (run row11355Orientation.signs 21 0xa983a873a342a8618761a261a231213081a9a8948694a873a26381438490324087b38493904390414031))).map Grid.toRows)
private def box11355_0_gram5_run0 : Option (Grid 12) := box11355_0_gram5_run0Rows.map Grid.ofRows
private theorem box11355_0_gram5_run0_eq : (box11355_0_gram3_right.bind (run row11355Orientation.signs 21 0xa983a873a342a8618761a261a231213081a9a8948694a873a26381438490324087b38493904390414031)) = box11355_0_gram5_run0 := by decide +kernel

private theorem box11355_0_gram5_run : box11355_0_gram3_right.bind (run row11355Orientation.signs 21 0xa983a873a342a8618761a261a231213081a9a8948694a873a26381438490324087b38493904390414031) = box11355_0_gram5_run0 :=
  box11355_0_gram5_run0_eq

def box11355_0_gram5 : Tree 12 := .close 21 0xa983a873a342a8618761a261a231213081a9a8948694a873a26381438490324087b38493904390414031
private theorem box11355_0_gram5_checked : box11355_0_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11355_0_gram5_run (by decide +kernel)

def box11355_0_gram3 : Tree 12 := .split 17 0xb3a7a3b963a9b3a7a3b9b3a7a3b9b3a7a3b9b3a79031a3b9b3a793a193baa3b993b6 3 4 (56119625080622) box11355_0_gram4 box11355_0_gram5
private theorem box11355_0_gram3_checked : box11355_0_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_0_gram3_run box11355_0_gram3_left_eq box11355_0_gram3_right_eq box11355_0_gram4_checked box11355_0_gram5_checked

def box11355_0_gram1 : Tree 12 := .split 2 0xb3766341 3 10 (-112876271813439) box11355_0_gram2 box11355_0_gram3
private theorem box11355_0_gram1_checked : box11355_0_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_0_gram1_run box11355_0_gram1_left_eq box11355_0_gram1_right_eq box11355_0_gram2_checked box11355_0_gram3_checked

private def box11355_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_0_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_0_gram6_run0 : Option (Grid 12) := box11355_0_gram6_run0Rows.map Grid.ofRows
private theorem box11355_0_gram6_run0_eq : (box11355_0_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_0_gram6_run0 := by decide +kernel

private theorem box11355_0_gram6_run : box11355_0_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_0_gram6_run0 :=
  box11355_0_gram6_run0_eq

def box11355_0_gram6 : Tree 12 := .close 1 0x3041
private theorem box11355_0_gram6_checked : box11355_0_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_0_gram6_run (by decide +kernel)

def box11355_0_gram0 : Tree 12 := .split 6 0x97a1a3b797a663b476a1b361 3 4 (98629372087334) box11355_0_gram1 box11355_0_gram6
private theorem box11355_0_gram0_checked : box11355_0_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_0_start = true :=
  Tree.checkToFrom_split_eq box11355_0_gram0_run box11355_0_gram0_left_eq box11355_0_gram0_right_eq box11355_0_gram1_checked box11355_0_gram6_checked

def box11355_0 : CoherenceTree 12 := .box box11355_0_gram0

theorem box11355_0_checked : box11355_0.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11355_0_gram0)
    box11355_0_start_eq box11355_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
