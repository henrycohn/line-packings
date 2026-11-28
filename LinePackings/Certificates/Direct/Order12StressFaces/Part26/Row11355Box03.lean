module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11355_3_start : Option (Grid 12) := box11355_3_startRows.map Grid.ofRows
private theorem box11355_3_start_eq : (some (angleStart row11355Pattern row11355Cuts (204896190859312, 205265626766245))) = box11355_3_start := by decide +kernel

private def box11355_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_start.bind (run row11355Orientation.signs 5 0x97a1b361a3b797a676a1))).map Grid.toRows)
private def box11355_3_gram0_run0 : Option (Grid 12) := box11355_3_gram0_run0Rows.map Grid.ofRows
private theorem box11355_3_gram0_run0_eq : (box11355_3_start.bind (run row11355Orientation.signs 5 0x97a1b361a3b797a676a1)) = box11355_3_gram0_run0 := by decide +kernel

private theorem box11355_3_gram0_run : box11355_3_start.bind (run row11355Orientation.signs 5 0x97a1b361a3b797a676a1) = box11355_3_gram0_run0 :=
  box11355_3_gram0_run0_eq

private def box11355_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram0_run0 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11355_3_gram0_left : Option (Grid 12) := box11355_3_gram0_leftRows.map Grid.ofRows
private theorem box11355_3_gram0_left_eq : splitChild? row11355Orientation.signs box11355_3_gram0_run0 0 0 3 4 (100172743658291) false = box11355_3_gram0_left := by decide +kernel

private def box11355_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram0_run0 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11355_3_gram0_right : Option (Grid 12) := box11355_3_gram0_rightRows.map Grid.ofRows
private theorem box11355_3_gram0_right_eq : splitChild? row11355Orientation.signs box11355_3_gram0_run0 0 0 3 4 (100172743658291) true = box11355_3_gram0_right := by decide +kernel

private def box11355_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram0_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_3_gram1_run0 : Option (Grid 12) := box11355_3_gram1_run0Rows.map Grid.ofRows
private theorem box11355_3_gram1_run0_eq : (box11355_3_gram0_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_3_gram1_run0 := by decide +kernel

private theorem box11355_3_gram1_run : box11355_3_gram0_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_3_gram1_run0 :=
  box11355_3_gram1_run0_eq

private def box11355_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram1_run0 0 0 3 10 (-94723799903913) false).map Grid.toRows)
private def box11355_3_gram1_left : Option (Grid 12) := box11355_3_gram1_leftRows.map Grid.ofRows
private theorem box11355_3_gram1_left_eq : splitChild? row11355Orientation.signs box11355_3_gram1_run0 0 0 3 10 (-94723799903913) false = box11355_3_gram1_left := by decide +kernel

private def box11355_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram1_run0 0 0 3 10 (-94723799903913) true).map Grid.toRows)
private def box11355_3_gram1_right : Option (Grid 12) := box11355_3_gram1_rightRows.map Grid.ofRows
private theorem box11355_3_gram1_right_eq : splitChild? row11355Orientation.signs box11355_3_gram1_run0 0 0 3 10 (-94723799903913) true = box11355_3_gram1_right := by decide +kernel

private def box11355_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7))).map Grid.toRows)
private def box11355_3_gram2_run0 : Option (Grid 12) := box11355_3_gram2_run0Rows.map Grid.ofRows
private theorem box11355_3_gram2_run0_eq : (box11355_3_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7)) = box11355_3_gram2_run0 := by decide +kernel

private theorem box11355_3_gram2_run : box11355_3_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7) = box11355_3_gram2_run0 :=
  box11355_3_gram2_run0_eq

private def box11355_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram2_run0 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11355_3_gram2_left : Option (Grid 12) := box11355_3_gram2_leftRows.map Grid.ofRows
private theorem box11355_3_gram2_left_eq : splitChild? row11355Orientation.signs box11355_3_gram2_run0 0 0 3 4 (58500504407466) false = box11355_3_gram2_left := by decide +kernel

private def box11355_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram2_run0 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11355_3_gram2_right : Option (Grid 12) := box11355_3_gram2_rightRows.map Grid.ofRows
private theorem box11355_3_gram2_right_eq : splitChild? row11355Orientation.signs box11355_3_gram2_run0 0 0 3 4 (58500504407466) true = box11355_3_gram2_right := by decide +kernel

private def box11355_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram2_left.bind (run row11355Orientation.signs 1 0x8143))).map Grid.toRows)
private def box11355_3_gram3_run0 : Option (Grid 12) := box11355_3_gram3_run0Rows.map Grid.ofRows
private theorem box11355_3_gram3_run0_eq : (box11355_3_gram2_left.bind (run row11355Orientation.signs 1 0x8143)) = box11355_3_gram3_run0 := by decide +kernel

private theorem box11355_3_gram3_run : box11355_3_gram2_left.bind (run row11355Orientation.signs 1 0x8143) = box11355_3_gram3_run0 :=
  box11355_3_gram3_run0_eq

private def box11355_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram3_run0 0 0 3 10 (-133671567277548) false).map Grid.toRows)
private def box11355_3_gram3_left : Option (Grid 12) := box11355_3_gram3_leftRows.map Grid.ofRows
private theorem box11355_3_gram3_left_eq : splitChild? row11355Orientation.signs box11355_3_gram3_run0 0 0 3 10 (-133671567277548) false = box11355_3_gram3_left := by decide +kernel

private def box11355_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_3_gram3_run0 0 0 3 10 (-133671567277548) true).map Grid.toRows)
private def box11355_3_gram3_right : Option (Grid 12) := box11355_3_gram3_rightRows.map Grid.ofRows
private theorem box11355_3_gram3_right_eq : splitChild? row11355Orientation.signs box11355_3_gram3_run0 0 0 3 10 (-133671567277548) true = box11355_3_gram3_right := by decide +kernel

private def box11355_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram3_left.bind (run row11355Orientation.signs 9 0xa197978393b663b4b6a487b3ba73b3a7ba73))).map Grid.toRows)
private def box11355_3_gram4_run0 : Option (Grid 12) := box11355_3_gram4_run0Rows.map Grid.ofRows
private theorem box11355_3_gram4_run0_eq : (box11355_3_gram3_left.bind (run row11355Orientation.signs 9 0xa197978393b663b4b6a487b3ba73b3a7ba73)) = box11355_3_gram4_run0 := by decide +kernel

private theorem box11355_3_gram4_run : box11355_3_gram3_left.bind (run row11355Orientation.signs 9 0xa197978393b663b4b6a487b3ba73b3a7ba73) = box11355_3_gram4_run0 :=
  box11355_3_gram4_run0_eq

def box11355_3_gram4 : Tree 12 := .close 9 0xa197978393b663b4b6a487b3ba73b3a7ba73
private theorem box11355_3_gram4_checked : box11355_3_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_3_gram4_run (by decide +kernel)

private def box11355_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram3_right.bind (run row11355Orientation.signs 5 0xb9a3938181a9a8b3a873))).map Grid.toRows)
private def box11355_3_gram5_run0 : Option (Grid 12) := box11355_3_gram5_run0Rows.map Grid.ofRows
private theorem box11355_3_gram5_run0_eq : (box11355_3_gram3_right.bind (run row11355Orientation.signs 5 0xb9a3938181a9a8b3a873)) = box11355_3_gram5_run0 := by decide +kernel

private theorem box11355_3_gram5_run : box11355_3_gram3_right.bind (run row11355Orientation.signs 5 0xb9a3938181a9a8b3a873) = box11355_3_gram5_run0 :=
  box11355_3_gram5_run0_eq

def box11355_3_gram5 : Tree 12 := .close 5 0xb9a3938181a9a8b3a873
private theorem box11355_3_gram5_checked : box11355_3_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11355_3_gram5_run (by decide +kernel)

def box11355_3_gram3 : Tree 12 := .split 1 0x8143 3 10 (-133671567277548) box11355_3_gram4 box11355_3_gram5
private theorem box11355_3_gram3_checked : box11355_3_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_3_gram3_run box11355_3_gram3_left_eq box11355_3_gram3_right_eq box11355_3_gram4_checked box11355_3_gram5_checked

private def box11355_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram2_right.bind (run row11355Orientation.signs 16 0x978397a187a19341a83181a991a7a197a8b3978397a1934171a991a797839341))).map Grid.toRows)
private def box11355_3_gram6_run0 : Option (Grid 12) := box11355_3_gram6_run0Rows.map Grid.ofRows
private theorem box11355_3_gram6_run0_eq : (box11355_3_gram2_right.bind (run row11355Orientation.signs 16 0x978397a187a19341a83181a991a7a197a8b3978397a1934171a991a797839341)) = box11355_3_gram6_run0 := by decide +kernel

private theorem box11355_3_gram6_run : box11355_3_gram2_right.bind (run row11355Orientation.signs 16 0x978397a187a19341a83181a991a7a197a8b3978397a1934171a991a797839341) = box11355_3_gram6_run0 :=
  box11355_3_gram6_run0_eq

def box11355_3_gram6 : Tree 12 := .close 16 0x978397a187a19341a83181a991a7a197a8b3978397a1934171a991a797839341
private theorem box11355_3_gram6_checked : box11355_3_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box11355_3_gram6_run (by decide +kernel)

def box11355_3_gram2 : Tree 12 := .split 3 0xa87387b3b3a7 3 4 (58500504407466) box11355_3_gram3 box11355_3_gram6
private theorem box11355_3_gram2_checked : box11355_3_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_3_gram2_run box11355_3_gram2_left_eq box11355_3_gram2_right_eq box11355_3_gram3_checked box11355_3_gram6_checked

private def box11355_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram1_right.bind (run row11355Orientation.signs 11 0x31b6b694b194b9a3ba73a3b9b3a9b37693a193ba63a7))).map Grid.toRows)
private def box11355_3_gram7_run0 : Option (Grid 12) := box11355_3_gram7_run0Rows.map Grid.ofRows
private theorem box11355_3_gram7_run0_eq : (box11355_3_gram1_right.bind (run row11355Orientation.signs 11 0x31b6b694b194b9a3ba73a3b9b3a9b37693a193ba63a7)) = box11355_3_gram7_run0 := by decide +kernel

private theorem box11355_3_gram7_run : box11355_3_gram1_right.bind (run row11355Orientation.signs 11 0x31b6b694b194b9a3ba73a3b9b3a9b37693a193ba63a7) = box11355_3_gram7_run0 :=
  box11355_3_gram7_run0_eq

def box11355_3_gram7 : Tree 12 := .close 11 0x31b6b694b194b9a3ba73a3b9b3a9b37693a193ba63a7
private theorem box11355_3_gram7_checked : box11355_3_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11355_3_gram7_run (by decide +kernel)

def box11355_3_gram1 : Tree 12 := .split 1 0x6341 3 10 (-94723799903913) box11355_3_gram2 box11355_3_gram7
private theorem box11355_3_gram1_checked : box11355_3_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_3_gram1_run box11355_3_gram1_left_eq box11355_3_gram1_right_eq box11355_3_gram2_checked box11355_3_gram7_checked

private def box11355_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_3_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_3_gram8_run0 : Option (Grid 12) := box11355_3_gram8_run0Rows.map Grid.ofRows
private theorem box11355_3_gram8_run0_eq : (box11355_3_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_3_gram8_run0 := by decide +kernel

private theorem box11355_3_gram8_run : box11355_3_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_3_gram8_run0 :=
  box11355_3_gram8_run0_eq

def box11355_3_gram8 : Tree 12 := .close 1 0x3041
private theorem box11355_3_gram8_checked : box11355_3_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_3_gram8_run (by decide +kernel)

def box11355_3_gram0 : Tree 12 := .split 5 0x97a1b361a3b797a676a1 3 4 (100172743658291) box11355_3_gram1 box11355_3_gram8
private theorem box11355_3_gram0_checked : box11355_3_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_3_start = true :=
  Tree.checkToFrom_split_eq box11355_3_gram0_run box11355_3_gram0_left_eq box11355_3_gram0_right_eq box11355_3_gram1_checked box11355_3_gram8_checked

def box11355_3 : CoherenceTree 12 := .box box11355_3_gram0

theorem box11355_3_checked : box11355_3.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11355_3_gram0)
    box11355_3_start_eq box11355_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
