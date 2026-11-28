module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box25296_12_start : Option (Grid 12) := box25296_12_startRows.map Grid.ofRows
private theorem box25296_12_start_eq : (some (angleStart row25296Pattern row25296Cuts (208590549928640, 208959985835573))) = box25296_12_start := by decide +kernel

private def box25296_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_start.bind (run row25296Orientation.signs 24 0x213032103271213032103271213032103271754121303210b18474833271213084935493509390433271763175312160))).map Grid.toRows)
private def box25296_12_gram0_run0 : Option (Grid 12) := box25296_12_gram0_run0Rows.map Grid.ofRows
private theorem box25296_12_gram0_run0_eq : (box25296_12_start.bind (run row25296Orientation.signs 24 0x213032103271213032103271213032103271754121303210b18474833271213084935493509390433271763175312160)) = box25296_12_gram0_run0 := by decide +kernel

private theorem box25296_12_gram0_run : box25296_12_start.bind (run row25296Orientation.signs 24 0x213032103271213032103271213032103271754121303210b18474833271213084935493509390433271763175312160) = box25296_12_gram0_run0 :=
  box25296_12_gram0_run0_eq

private def box25296_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram0_run0 0 0 3 11 (118321138968950) false).map Grid.toRows)
private def box25296_12_gram0_left : Option (Grid 12) := box25296_12_gram0_leftRows.map Grid.ofRows
private theorem box25296_12_gram0_left_eq : splitChild? row25296Orientation.signs box25296_12_gram0_run0 0 0 3 11 (118321138968950) false = box25296_12_gram0_left := by decide +kernel

private def box25296_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram0_run0 0 0 3 11 (118321138968950) true).map Grid.toRows)
private def box25296_12_gram0_right : Option (Grid 12) := box25296_12_gram0_rightRows.map Grid.ofRows
private theorem box25296_12_gram0_right_eq : splitChild? row25296Orientation.signs box25296_12_gram0_run0 0 0 3 11 (118321138968950) true = box25296_12_gram0_right := by decide +kernel

private def box25296_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram0_left.bind (run row25296Orientation.signs 20 0x76212130321054763271213032103271762121303210327121303210327121303210327121303210))).map Grid.toRows)
private def box25296_12_gram1_run0 : Option (Grid 12) := box25296_12_gram1_run0Rows.map Grid.ofRows
private theorem box25296_12_gram1_run0_eq : (box25296_12_gram0_left.bind (run row25296Orientation.signs 20 0x76212130321054763271213032103271762121303210327121303210327121303210327121303210)) = box25296_12_gram1_run0 := by decide +kernel

private theorem box25296_12_gram1_run : box25296_12_gram0_left.bind (run row25296Orientation.signs 20 0x76212130321054763271213032103271762121303210327121303210327121303210327121303210) = box25296_12_gram1_run0 :=
  box25296_12_gram1_run0_eq

private def box25296_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram1_run0 0 0 4 11 (-75875448816045) false).map Grid.toRows)
private def box25296_12_gram1_left : Option (Grid 12) := box25296_12_gram1_leftRows.map Grid.ofRows
private theorem box25296_12_gram1_left_eq : splitChild? row25296Orientation.signs box25296_12_gram1_run0 0 0 4 11 (-75875448816045) false = box25296_12_gram1_left := by decide +kernel

private def box25296_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram1_run0 0 0 4 11 (-75875448816045) true).map Grid.toRows)
private def box25296_12_gram1_right : Option (Grid 12) := box25296_12_gram1_rightRows.map Grid.ofRows
private theorem box25296_12_gram1_right_eq : splitChild? row25296Orientation.signs box25296_12_gram1_run0 0 0 4 11 (-75875448816045) true = box25296_12_gram1_right := by decide +kernel

private def box25296_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram1_left.bind (run row25296Orientation.signs 1 0xb084))).map Grid.toRows)
private def box25296_12_gram2_run0 : Option (Grid 12) := box25296_12_gram2_run0Rows.map Grid.ofRows
private theorem box25296_12_gram2_run0_eq : (box25296_12_gram1_left.bind (run row25296Orientation.signs 1 0xb084)) = box25296_12_gram2_run0 := by decide +kernel

private theorem box25296_12_gram2_run : box25296_12_gram1_left.bind (run row25296Orientation.signs 1 0xb084) = box25296_12_gram2_run0 :=
  box25296_12_gram2_run0_eq

def box25296_12_gram2 : Tree 12 := .close 1 0xb084
private theorem box25296_12_gram2_checked : box25296_12_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_12_gram2_run (by decide +kernel)

private def box25296_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram1_right.bind (run row25296Orientation.signs 6 0xb041b174b176b194b674b074))).map Grid.toRows)
private def box25296_12_gram3_run0 : Option (Grid 12) := box25296_12_gram3_run0Rows.map Grid.ofRows
private theorem box25296_12_gram3_run0_eq : (box25296_12_gram1_right.bind (run row25296Orientation.signs 6 0xb041b174b176b194b674b074)) = box25296_12_gram3_run0 := by decide +kernel

private theorem box25296_12_gram3_run : box25296_12_gram1_right.bind (run row25296Orientation.signs 6 0xb041b174b176b194b674b074) = box25296_12_gram3_run0 :=
  box25296_12_gram3_run0_eq

private def box25296_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram3_run0 0 0 3 11 (73001715535639) false).map Grid.toRows)
private def box25296_12_gram3_left : Option (Grid 12) := box25296_12_gram3_leftRows.map Grid.ofRows
private theorem box25296_12_gram3_left_eq : splitChild? row25296Orientation.signs box25296_12_gram3_run0 0 0 3 11 (73001715535639) false = box25296_12_gram3_left := by decide +kernel

private def box25296_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram3_run0 0 0 3 11 (73001715535639) true).map Grid.toRows)
private def box25296_12_gram3_right : Option (Grid 12) := box25296_12_gram3_rightRows.map Grid.ofRows
private theorem box25296_12_gram3_right_eq : splitChild? row25296Orientation.signs box25296_12_gram3_run0 0 0 3 11 (73001715535639) true = box25296_12_gram3_right := by decide +kernel

private def box25296_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram3_left.bind (run row25296Orientation.signs 5 0x543153b9b543b540b083))).map Grid.toRows)
private def box25296_12_gram4_run0 : Option (Grid 12) := box25296_12_gram4_run0Rows.map Grid.ofRows
private theorem box25296_12_gram4_run0_eq : (box25296_12_gram3_left.bind (run row25296Orientation.signs 5 0x543153b9b543b540b083)) = box25296_12_gram4_run0 := by decide +kernel

private theorem box25296_12_gram4_run : box25296_12_gram3_left.bind (run row25296Orientation.signs 5 0x543153b9b543b540b083) = box25296_12_gram4_run0 :=
  box25296_12_gram4_run0_eq

def box25296_12_gram4 : Tree 12 := .close 5 0x543153b9b543b540b083
private theorem box25296_12_gram4_checked : box25296_12_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box25296_12_gram4_run (by decide +kernel)

private def box25296_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram3_right.bind (run row25296Orientation.signs 7 0x547670437541748384b0b073b043))).map Grid.toRows)
private def box25296_12_gram5_run0 : Option (Grid 12) := box25296_12_gram5_run0Rows.map Grid.ofRows
private theorem box25296_12_gram5_run0_eq : (box25296_12_gram3_right.bind (run row25296Orientation.signs 7 0x547670437541748384b0b073b043)) = box25296_12_gram5_run0 := by decide +kernel

private theorem box25296_12_gram5_run : box25296_12_gram3_right.bind (run row25296Orientation.signs 7 0x547670437541748384b0b073b043) = box25296_12_gram5_run0 :=
  box25296_12_gram5_run0_eq

private def box25296_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram5_run0 0 0 4 11 (-51778870459187) false).map Grid.toRows)
private def box25296_12_gram5_left : Option (Grid 12) := box25296_12_gram5_leftRows.map Grid.ofRows
private theorem box25296_12_gram5_left_eq : splitChild? row25296Orientation.signs box25296_12_gram5_run0 0 0 4 11 (-51778870459187) false = box25296_12_gram5_left := by decide +kernel

private def box25296_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_12_gram5_run0 0 0 4 11 (-51778870459187) true).map Grid.toRows)
private def box25296_12_gram5_right : Option (Grid 12) := box25296_12_gram5_rightRows.map Grid.ofRows
private theorem box25296_12_gram5_right_eq : splitChild? row25296Orientation.signs box25296_12_gram5_run0 0 0 4 11 (-51778870459187) true = box25296_12_gram5_right := by decide +kernel

private def box25296_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0))).map Grid.toRows)
private def box25296_12_gram6_run0 : Option (Grid 12) := box25296_12_gram6_run0Rows.map Grid.ofRows
private theorem box25296_12_gram6_run0_eq : (box25296_12_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0)) = box25296_12_gram6_run0 := by decide +kernel

private theorem box25296_12_gram6_run : box25296_12_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0) = box25296_12_gram6_run0 :=
  box25296_12_gram6_run0_eq

def box25296_12_gram6 : Tree 12 := .close 4 0xb1949184b17484b0
private theorem box25296_12_gram6_checked : box25296_12_gram6.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box25296_12_gram6_run (by decide +kernel)

private def box25296_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram5_right.bind (run row25296Orientation.signs 15 0xb195b574b17474b154b1b471b195b541b54075b997b491b4b194b174b074))).map Grid.toRows)
private def box25296_12_gram7_run0 : Option (Grid 12) := box25296_12_gram7_run0Rows.map Grid.ofRows
private theorem box25296_12_gram7_run0_eq : (box25296_12_gram5_right.bind (run row25296Orientation.signs 15 0xb195b574b17474b154b1b471b195b541b54075b997b491b4b194b174b074)) = box25296_12_gram7_run0 := by decide +kernel

private theorem box25296_12_gram7_run : box25296_12_gram5_right.bind (run row25296Orientation.signs 15 0xb195b574b17474b154b1b471b195b541b54075b997b491b4b194b174b074) = box25296_12_gram7_run0 :=
  box25296_12_gram7_run0_eq

def box25296_12_gram7 : Tree 12 := .close 15 0xb195b574b17474b154b1b471b195b541b54075b997b491b4b194b174b074
private theorem box25296_12_gram7_checked : box25296_12_gram7.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box25296_12_gram7_run (by decide +kernel)

def box25296_12_gram5 : Tree 12 := .split 7 0x547670437541748384b0b073b043 4 11 (-51778870459187) box25296_12_gram6 box25296_12_gram7
private theorem box25296_12_gram5_checked : box25296_12_gram5.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box25296_12_gram5_run box25296_12_gram5_left_eq box25296_12_gram5_right_eq box25296_12_gram6_checked box25296_12_gram7_checked

def box25296_12_gram3 : Tree 12 := .split 6 0xb041b174b176b194b674b074 3 11 (73001715535639) box25296_12_gram4 box25296_12_gram5
private theorem box25296_12_gram3_checked : box25296_12_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box25296_12_gram3_run box25296_12_gram3_left_eq box25296_12_gram3_right_eq box25296_12_gram4_checked box25296_12_gram5_checked

def box25296_12_gram1 : Tree 12 := .split 20 0x76212130321054763271213032103271762121303210327121303210327121303210327121303210 4 11 (-75875448816045) box25296_12_gram2 box25296_12_gram3
private theorem box25296_12_gram1_checked : box25296_12_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_12_gram1_run box25296_12_gram1_left_eq box25296_12_gram1_right_eq box25296_12_gram2_checked box25296_12_gram3_checked

private def box25296_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_12_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043))).map Grid.toRows)
private def box25296_12_gram8_run0 : Option (Grid 12) := box25296_12_gram8_run0Rows.map Grid.ofRows
private theorem box25296_12_gram8_run0_eq : (box25296_12_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043)) = box25296_12_gram8_run0 := by decide +kernel

private theorem box25296_12_gram8_run : box25296_12_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043) = box25296_12_gram8_run0 :=
  box25296_12_gram8_run0_eq

def box25296_12_gram8 : Tree 12 := .close 4 0x40b7b483b073b043
private theorem box25296_12_gram8_checked : box25296_12_gram8.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_12_gram8_run (by decide +kernel)

def box25296_12_gram0 : Tree 12 := .split 24 0x213032103271213032103271213032103271754121303210b18474833271213084935493509390433271763175312160 3 11 (118321138968950) box25296_12_gram1 box25296_12_gram8
private theorem box25296_12_gram0_checked : box25296_12_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_12_start = true :=
  Tree.checkToFrom_split_eq box25296_12_gram0_run box25296_12_gram0_left_eq box25296_12_gram0_right_eq box25296_12_gram1_checked box25296_12_gram8_checked

def box25296_12 : CoherenceTree 12 := .box box25296_12_gram0

theorem box25296_12_checked : box25296_12.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box25296_12_gram0)
    box25296_12_start_eq box25296_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
