module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12095 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12095_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12095Pattern row12095Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12095_2_start : Option (Grid 12) := box12095_2_startRows.map Grid.ofRows
private theorem box12095_2_start_eq : (some (angleStart row12095Pattern row12095Cuts (204526754952379, 204896190859312))) = box12095_2_start := by decide +kernel

private def box12095_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_start.bind (run row12095Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12095_2_gram0_run0 : Option (Grid 12) := box12095_2_gram0_run0Rows.map Grid.ofRows
private theorem box12095_2_gram0_run0_eq : (box12095_2_start.bind (run row12095Orientation.signs 1 0xb083)) = box12095_2_gram0_run0 := by decide +kernel

private theorem box12095_2_gram0_run : box12095_2_start.bind (run row12095Orientation.signs 1 0xb083) = box12095_2_gram0_run0 :=
  box12095_2_gram0_run0_eq

private def box12095_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram0_run0 0 0 3 4 (110324860391599) false).map Grid.toRows)
private def box12095_2_gram0_left : Option (Grid 12) := box12095_2_gram0_leftRows.map Grid.ofRows
private theorem box12095_2_gram0_left_eq : splitChild? row12095Orientation.signs box12095_2_gram0_run0 0 0 3 4 (110324860391599) false = box12095_2_gram0_left := by decide +kernel

private def box12095_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram0_run0 0 0 3 4 (110324860391599) true).map Grid.toRows)
private def box12095_2_gram0_right : Option (Grid 12) := box12095_2_gram0_rightRows.map Grid.ofRows
private theorem box12095_2_gram0_right_eq : splitChild? row12095Orientation.signs box12095_2_gram0_run0 0 0 3 4 (110324860391599) true = box12095_2_gram0_right := by decide +kernel

private theorem box12095_2_gram1_run : box12095_2_gram0_left.bind (run row12095Orientation.signs 0 0x0) = box12095_2_gram0_left :=
  run_from_zero row12095Orientation.signs 0 box12095_2_gram0_left

private def box12095_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram0_left 0 0 4 11 (-113440809084477) false).map Grid.toRows)
private def box12095_2_gram1_left : Option (Grid 12) := box12095_2_gram1_leftRows.map Grid.ofRows
private theorem box12095_2_gram1_left_eq : splitChild? row12095Orientation.signs box12095_2_gram0_left 0 0 4 11 (-113440809084477) false = box12095_2_gram1_left := by decide +kernel

private def box12095_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram0_left 0 0 4 11 (-113440809084477) true).map Grid.toRows)
private def box12095_2_gram1_right : Option (Grid 12) := box12095_2_gram1_rightRows.map Grid.ofRows
private theorem box12095_2_gram1_right_eq : splitChild? row12095Orientation.signs box12095_2_gram0_left 0 0 4 11 (-113440809084477) true = box12095_2_gram1_right := by decide +kernel

private theorem box12095_2_gram2_run : box12095_2_gram1_left.bind (run row12095Orientation.signs 0 0x0) = box12095_2_gram1_left :=
  run_from_zero row12095Orientation.signs 0 box12095_2_gram1_left

private def box12095_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram1_left 0 0 3 11 (76800161796252) false).map Grid.toRows)
private def box12095_2_gram2_left : Option (Grid 12) := box12095_2_gram2_leftRows.map Grid.ofRows
private theorem box12095_2_gram2_left_eq : splitChild? row12095Orientation.signs box12095_2_gram1_left 0 0 3 11 (76800161796252) false = box12095_2_gram2_left := by decide +kernel

private def box12095_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram1_left 0 0 3 11 (76800161796252) true).map Grid.toRows)
private def box12095_2_gram2_right : Option (Grid 12) := box12095_2_gram2_rightRows.map Grid.ofRows
private theorem box12095_2_gram2_right_eq : splitChild? row12095Orientation.signs box12095_2_gram1_left 0 0 3 11 (76800161796252) true = box12095_2_gram2_right := by decide +kernel

private def box12095_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073))).map Grid.toRows)
private def box12095_2_gram3_run0 : Option (Grid 12) := box12095_2_gram3_run0Rows.map Grid.ofRows
private theorem box12095_2_gram3_run0_eq : (box12095_2_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073)) = box12095_2_gram3_run0 := by decide +kernel

private theorem box12095_2_gram3_run : box12095_2_gram2_left.bind (run row12095Orientation.signs 3 0x708387b3b073) = box12095_2_gram3_run0 :=
  box12095_2_gram3_run0_eq

private def box12095_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram3_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12095_2_gram3_left : Option (Grid 12) := box12095_2_gram3_leftRows.map Grid.ofRows
private theorem box12095_2_gram3_left_eq : splitChild? row12095Orientation.signs box12095_2_gram3_run0 0 0 3 4 (63039195157742) false = box12095_2_gram3_left := by decide +kernel

private def box12095_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram3_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12095_2_gram3_right : Option (Grid 12) := box12095_2_gram3_rightRows.map Grid.ofRows
private theorem box12095_2_gram3_right_eq : splitChild? row12095Orientation.signs box12095_2_gram3_run0 0 0 3 4 (63039195157742) true = box12095_2_gram3_right := by decide +kernel

private def box12095_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram3_left.bind (run row12095Orientation.signs 2 0x93644031))).map Grid.toRows)
private def box12095_2_gram4_run0 : Option (Grid 12) := box12095_2_gram4_run0Rows.map Grid.ofRows
private theorem box12095_2_gram4_run0_eq : (box12095_2_gram3_left.bind (run row12095Orientation.signs 2 0x93644031)) = box12095_2_gram4_run0 := by decide +kernel

private theorem box12095_2_gram4_run : box12095_2_gram3_left.bind (run row12095Orientation.signs 2 0x93644031) = box12095_2_gram4_run0 :=
  box12095_2_gram4_run0_eq

private def box12095_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram4_run0 0 0 4 11 (-159168499971895) false).map Grid.toRows)
private def box12095_2_gram4_left : Option (Grid 12) := box12095_2_gram4_leftRows.map Grid.ofRows
private theorem box12095_2_gram4_left_eq : splitChild? row12095Orientation.signs box12095_2_gram4_run0 0 0 4 11 (-159168499971895) false = box12095_2_gram4_left := by decide +kernel

private def box12095_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram4_run0 0 0 4 11 (-159168499971895) true).map Grid.toRows)
private def box12095_2_gram4_right : Option (Grid 12) := box12095_2_gram4_rightRows.map Grid.ofRows
private theorem box12095_2_gram4_right_eq : splitChild? row12095Orientation.signs box12095_2_gram4_run0 0 0 4 11 (-159168499971895) true = box12095_2_gram4_right := by decide +kernel

private def box12095_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram4_left.bind (run row12095Orientation.signs 4 0x6394b194914393b4))).map Grid.toRows)
private def box12095_2_gram5_run0 : Option (Grid 12) := box12095_2_gram5_run0Rows.map Grid.ofRows
private theorem box12095_2_gram5_run0_eq : (box12095_2_gram4_left.bind (run row12095Orientation.signs 4 0x6394b194914393b4)) = box12095_2_gram5_run0 := by decide +kernel

private theorem box12095_2_gram5_run : box12095_2_gram4_left.bind (run row12095Orientation.signs 4 0x6394b194914393b4) = box12095_2_gram5_run0 :=
  box12095_2_gram5_run0_eq

private def box12095_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram5_run0 0 0 3 11 (46276845860069) false).map Grid.toRows)
private def box12095_2_gram5_left : Option (Grid 12) := box12095_2_gram5_leftRows.map Grid.ofRows
private theorem box12095_2_gram5_left_eq : splitChild? row12095Orientation.signs box12095_2_gram5_run0 0 0 3 11 (46276845860069) false = box12095_2_gram5_left := by decide +kernel

private def box12095_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram5_run0 0 0 3 11 (46276845860069) true).map Grid.toRows)
private def box12095_2_gram5_right : Option (Grid 12) := box12095_2_gram5_rightRows.map Grid.ofRows
private theorem box12095_2_gram5_right_eq : splitChild? row12095Orientation.signs box12095_2_gram5_run0 0 0 3 11 (46276845860069) true = box12095_2_gram5_right := by decide +kernel

private def box12095_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram5_left.bind (run row12095Orientation.signs 8 0xb08484b3403143b8843181b3b073b143))).map Grid.toRows)
private def box12095_2_gram6_run0 : Option (Grid 12) := box12095_2_gram6_run0Rows.map Grid.ofRows
private theorem box12095_2_gram6_run0_eq : (box12095_2_gram5_left.bind (run row12095Orientation.signs 8 0xb08484b3403143b8843181b3b073b143)) = box12095_2_gram6_run0 := by decide +kernel

private theorem box12095_2_gram6_run : box12095_2_gram5_left.bind (run row12095Orientation.signs 8 0xb08484b3403143b8843181b3b073b143) = box12095_2_gram6_run0 :=
  box12095_2_gram6_run0_eq

def box12095_2_gram6 : Tree 12 := .close 8 0xb08484b3403143b8843181b3b073b143
private theorem box12095_2_gram6_checked : box12095_2_gram6.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12095_2_gram6_run (by decide +kernel)

private def box12095_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram5_right.bind (run row12095Orientation.signs 28 0xb340b430431040b9439893b490b4b094906484b390b3b04360434031439863b793b484b3439884b3b073b64384b070b887b3b693b083b073))).map Grid.toRows)
private def box12095_2_gram7_run0 : Option (Grid 12) := box12095_2_gram7_run0Rows.map Grid.ofRows
private theorem box12095_2_gram7_run0_eq : (box12095_2_gram5_right.bind (run row12095Orientation.signs 28 0xb340b430431040b9439893b490b4b094906484b390b3b04360434031439863b793b484b3439884b3b073b64384b070b887b3b693b083b073)) = box12095_2_gram7_run0 := by decide +kernel

private theorem box12095_2_gram7_run : box12095_2_gram5_right.bind (run row12095Orientation.signs 28 0xb340b430431040b9439893b490b4b094906484b390b3b04360434031439863b793b484b3439884b3b073b64384b070b887b3b693b083b073) = box12095_2_gram7_run0 :=
  box12095_2_gram7_run0_eq

def box12095_2_gram7 : Tree 12 := .close 28 0xb340b430431040b9439893b490b4b094906484b390b3b04360434031439863b793b484b3439884b3b073b64384b070b887b3b693b083b073
private theorem box12095_2_gram7_checked : box12095_2_gram7.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram7_run (by decide +kernel)

def box12095_2_gram5 : Tree 12 := .split 4 0x6394b194914393b4 3 11 (46276845860069) box12095_2_gram6 box12095_2_gram7
private theorem box12095_2_gram5_checked : box12095_2_gram5.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram5_run box12095_2_gram5_left_eq box12095_2_gram5_right_eq box12095_2_gram6_checked box12095_2_gram7_checked

private def box12095_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643))).map Grid.toRows)
private def box12095_2_gram8_run0 : Option (Grid 12) := box12095_2_gram8_run0Rows.map Grid.ofRows
private theorem box12095_2_gram8_run0_eq : (box12095_2_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643)) = box12095_2_gram8_run0 := by decide +kernel

private theorem box12095_2_gram8_run : box12095_2_gram4_right.bind (run row12095Orientation.signs 5 0xb394936464b963b4b643) = box12095_2_gram8_run0 :=
  box12095_2_gram8_run0_eq

def box12095_2_gram8 : Tree 12 := .close 5 0xb394936464b963b4b643
private theorem box12095_2_gram8_checked : box12095_2_gram8.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram8_run (by decide +kernel)

def box12095_2_gram4 : Tree 12 := .split 2 0x93644031 4 11 (-159168499971895) box12095_2_gram5 box12095_2_gram8
private theorem box12095_2_gram4_checked : box12095_2_gram4.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram4_run box12095_2_gram4_left_eq box12095_2_gram4_right_eq box12095_2_gram5_checked box12095_2_gram8_checked

private def box12095_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram3_right.bind (run row12095Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12095_2_gram9_run0 : Option (Grid 12) := box12095_2_gram9_run0Rows.map Grid.ofRows
private theorem box12095_2_gram9_run0_eq : (box12095_2_gram3_right.bind (run row12095Orientation.signs 1 0x4031)) = box12095_2_gram9_run0 := by decide +kernel

private theorem box12095_2_gram9_run : box12095_2_gram3_right.bind (run row12095Orientation.signs 1 0x4031) = box12095_2_gram9_run0 :=
  box12095_2_gram9_run0_eq

private def box12095_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram9_run0 0 0 4 11 (-159681345279076) false).map Grid.toRows)
private def box12095_2_gram9_left : Option (Grid 12) := box12095_2_gram9_leftRows.map Grid.ofRows
private theorem box12095_2_gram9_left_eq : splitChild? row12095Orientation.signs box12095_2_gram9_run0 0 0 4 11 (-159681345279076) false = box12095_2_gram9_left := by decide +kernel

private def box12095_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram9_run0 0 0 4 11 (-159681345279076) true).map Grid.toRows)
private def box12095_2_gram9_right : Option (Grid 12) := box12095_2_gram9_rightRows.map Grid.ofRows
private theorem box12095_2_gram9_right_eq : splitChild? row12095Orientation.signs box12095_2_gram9_run0 0 0 4 11 (-159681345279076) true = box12095_2_gram9_right := by decide +kernel

private theorem box12095_2_gram10_run : box12095_2_gram9_left.bind (run row12095Orientation.signs 0 0x0) = box12095_2_gram9_left :=
  run_from_zero row12095Orientation.signs 0 box12095_2_gram9_left

private def box12095_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram9_left 0 0 3 11 (46276845860069) false).map Grid.toRows)
private def box12095_2_gram10_left : Option (Grid 12) := box12095_2_gram10_leftRows.map Grid.ofRows
private theorem box12095_2_gram10_left_eq : splitChild? row12095Orientation.signs box12095_2_gram9_left 0 0 3 11 (46276845860069) false = box12095_2_gram10_left := by decide +kernel

private def box12095_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram9_left 0 0 3 11 (46276845860069) true).map Grid.toRows)
private def box12095_2_gram10_right : Option (Grid 12) := box12095_2_gram10_rightRows.map Grid.ofRows
private theorem box12095_2_gram10_right_eq : splitChild? row12095Orientation.signs box12095_2_gram9_left 0 0 3 11 (46276845860069) true = box12095_2_gram10_right := by decide +kernel

private def box12095_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram10_left.bind (run row12095Orientation.signs 6 0x3041439884b384b093b4b073))).map Grid.toRows)
private def box12095_2_gram11_run0 : Option (Grid 12) := box12095_2_gram11_run0Rows.map Grid.ofRows
private theorem box12095_2_gram11_run0_eq : (box12095_2_gram10_left.bind (run row12095Orientation.signs 6 0x3041439884b384b093b4b073)) = box12095_2_gram11_run0 := by decide +kernel

private theorem box12095_2_gram11_run : box12095_2_gram10_left.bind (run row12095Orientation.signs 6 0x3041439884b384b093b4b073) = box12095_2_gram11_run0 :=
  box12095_2_gram11_run0_eq

def box12095_2_gram11 : Tree 12 := .close 6 0x3041439884b384b093b4b073
private theorem box12095_2_gram11_checked : box12095_2_gram11.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12095_2_gram11_run (by decide +kernel)

private def box12095_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram10_right.bind (run row12095Orientation.signs 25 0x431040b990b8b09490b3b09393b0b480b84090b4b094908490b3b073904184b09384918470838173b04384b087b3b083b073))).map Grid.toRows)
private def box12095_2_gram12_run0 : Option (Grid 12) := box12095_2_gram12_run0Rows.map Grid.ofRows
private theorem box12095_2_gram12_run0_eq : (box12095_2_gram10_right.bind (run row12095Orientation.signs 25 0x431040b990b8b09490b3b09393b0b480b84090b4b094908490b3b073904184b09384918470838173b04384b087b3b083b073)) = box12095_2_gram12_run0 := by decide +kernel

private theorem box12095_2_gram12_run : box12095_2_gram10_right.bind (run row12095Orientation.signs 25 0x431040b990b8b09490b3b09393b0b480b84090b4b094908490b3b073904184b09384918470838173b04384b087b3b083b073) = box12095_2_gram12_run0 :=
  box12095_2_gram12_run0_eq

def box12095_2_gram12 : Tree 12 := .close 25 0x431040b990b8b09490b3b09393b0b480b84090b4b094908490b3b073904184b09384918470838173b04384b087b3b083b073
private theorem box12095_2_gram12_checked : box12095_2_gram12.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram12_run (by decide +kernel)

def box12095_2_gram10 : Tree 12 := .split 0 0x0 3 11 (46276845860069) box12095_2_gram11 box12095_2_gram12
private theorem box12095_2_gram10_checked : box12095_2_gram10.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram10_run box12095_2_gram10_left_eq box12095_2_gram10_right_eq box12095_2_gram11_checked box12095_2_gram12_checked

private def box12095_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram9_right.bind (run row12095Orientation.signs 10 0x438084ba439893b480b4a89484b384b0b480b840))).map Grid.toRows)
private def box12095_2_gram13_run0 : Option (Grid 12) := box12095_2_gram13_run0Rows.map Grid.ofRows
private theorem box12095_2_gram13_run0_eq : (box12095_2_gram9_right.bind (run row12095Orientation.signs 10 0x438084ba439893b480b4a89484b384b0b480b840)) = box12095_2_gram13_run0 := by decide +kernel

private theorem box12095_2_gram13_run : box12095_2_gram9_right.bind (run row12095Orientation.signs 10 0x438084ba439893b480b4a89484b384b0b480b840) = box12095_2_gram13_run0 :=
  box12095_2_gram13_run0_eq

def box12095_2_gram13 : Tree 12 := .close 10 0x438084ba439893b480b4a89484b384b0b480b840
private theorem box12095_2_gram13_checked : box12095_2_gram13.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram13_run (by decide +kernel)

def box12095_2_gram9 : Tree 12 := .split 1 0x4031 4 11 (-159681345279076) box12095_2_gram10 box12095_2_gram13
private theorem box12095_2_gram9_checked : box12095_2_gram9.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12095_2_gram9_run box12095_2_gram9_left_eq box12095_2_gram9_right_eq box12095_2_gram10_checked box12095_2_gram13_checked

def box12095_2_gram3 : Tree 12 := .split 3 0x708387b3b073 3 4 (63039195157742) box12095_2_gram4 box12095_2_gram9
private theorem box12095_2_gram3_checked : box12095_2_gram3.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram3_run box12095_2_gram3_left_eq box12095_2_gram3_right_eq box12095_2_gram4_checked box12095_2_gram9_checked

private def box12095_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram2_right.bind (run row12095Orientation.signs 8 0xb073b387708387b3b38787b3b693b083))).map Grid.toRows)
private def box12095_2_gram14_run0 : Option (Grid 12) := box12095_2_gram14_run0Rows.map Grid.ofRows
private theorem box12095_2_gram14_run0_eq : (box12095_2_gram2_right.bind (run row12095Orientation.signs 8 0xb073b387708387b3b38787b3b693b083)) = box12095_2_gram14_run0 := by decide +kernel

private theorem box12095_2_gram14_run : box12095_2_gram2_right.bind (run row12095Orientation.signs 8 0xb073b387708387b3b38787b3b693b083) = box12095_2_gram14_run0 :=
  box12095_2_gram14_run0_eq

private def box12095_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram14_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box12095_2_gram14_left : Option (Grid 12) := box12095_2_gram14_leftRows.map Grid.ofRows
private theorem box12095_2_gram14_left_eq : splitChild? row12095Orientation.signs box12095_2_gram14_run0 0 0 3 4 (63039195157742) false = box12095_2_gram14_left := by decide +kernel

private def box12095_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram14_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box12095_2_gram14_right : Option (Grid 12) := box12095_2_gram14_rightRows.map Grid.ofRows
private theorem box12095_2_gram14_right_eq : splitChild? row12095Orientation.signs box12095_2_gram14_run0 0 0 3 4 (63039195157742) true = box12095_2_gram14_right := by decide +kernel

private def box12095_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram14_left.bind (run row12095Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12095_2_gram15_run0 : Option (Grid 12) := box12095_2_gram15_run0Rows.map Grid.ofRows
private theorem box12095_2_gram15_run0_eq : (box12095_2_gram14_left.bind (run row12095Orientation.signs 1 0x4031)) = box12095_2_gram15_run0 := by decide +kernel

private theorem box12095_2_gram15_run : box12095_2_gram14_left.bind (run row12095Orientation.signs 1 0x4031) = box12095_2_gram15_run0 :=
  box12095_2_gram15_run0_eq

private def box12095_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram15_run0 0 0 4 11 (-159382221646689) false).map Grid.toRows)
private def box12095_2_gram15_left : Option (Grid 12) := box12095_2_gram15_leftRows.map Grid.ofRows
private theorem box12095_2_gram15_left_eq : splitChild? row12095Orientation.signs box12095_2_gram15_run0 0 0 4 11 (-159382221646689) false = box12095_2_gram15_left := by decide +kernel

private def box12095_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram15_run0 0 0 4 11 (-159382221646689) true).map Grid.toRows)
private def box12095_2_gram15_right : Option (Grid 12) := box12095_2_gram15_rightRows.map Grid.ofRows
private theorem box12095_2_gram15_right_eq : splitChild? row12095Orientation.signs box12095_2_gram15_run0 0 0 4 11 (-159382221646689) true = box12095_2_gram15_right := by decide +kernel

private theorem box12095_2_gram16_run : box12095_2_gram15_left.bind (run row12095Orientation.signs 0 0x0) = box12095_2_gram15_left :=
  run_from_zero row12095Orientation.signs 0 box12095_2_gram15_left

private def box12095_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram15_left 0 0 3 11 (105945688120580) false).map Grid.toRows)
private def box12095_2_gram16_left : Option (Grid 12) := box12095_2_gram16_leftRows.map Grid.ofRows
private theorem box12095_2_gram16_left_eq : splitChild? row12095Orientation.signs box12095_2_gram15_left 0 0 3 11 (105945688120580) false = box12095_2_gram16_left := by decide +kernel

private def box12095_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram15_left 0 0 3 11 (105945688120580) true).map Grid.toRows)
private def box12095_2_gram16_right : Option (Grid 12) := box12095_2_gram16_rightRows.map Grid.ofRows
private theorem box12095_2_gram16_right_eq : splitChild? row12095Orientation.signs box12095_2_gram15_left 0 0 3 11 (105945688120580) true = box12095_2_gram16_right := by decide +kernel

private def box12095_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram16_left.bind (run row12095Orientation.signs 1 0xb073))).map Grid.toRows)
private def box12095_2_gram17_run0 : Option (Grid 12) := box12095_2_gram17_run0Rows.map Grid.ofRows
private theorem box12095_2_gram17_run0_eq : (box12095_2_gram16_left.bind (run row12095Orientation.signs 1 0xb073)) = box12095_2_gram17_run0 := by decide +kernel

private theorem box12095_2_gram17_run : box12095_2_gram16_left.bind (run row12095Orientation.signs 1 0xb073) = box12095_2_gram17_run0 :=
  box12095_2_gram17_run0_eq

private def box12095_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram17_run0 0 0 3 4 (39396362540814) false).map Grid.toRows)
private def box12095_2_gram17_left : Option (Grid 12) := box12095_2_gram17_leftRows.map Grid.ofRows
private theorem box12095_2_gram17_left_eq : splitChild? row12095Orientation.signs box12095_2_gram17_run0 0 0 3 4 (39396362540814) false = box12095_2_gram17_left := by decide +kernel

private def box12095_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram17_run0 0 0 3 4 (39396362540814) true).map Grid.toRows)
private def box12095_2_gram17_right : Option (Grid 12) := box12095_2_gram17_rightRows.map Grid.ofRows
private theorem box12095_2_gram17_right_eq : splitChild? row12095Orientation.signs box12095_2_gram17_run0 0 0 3 4 (39396362540814) true = box12095_2_gram17_right := by decide +kernel

private def box12095_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram17_left.bind (run row12095Orientation.signs 4 0xb08440b3b0438431))).map Grid.toRows)
private def box12095_2_gram18_run0 : Option (Grid 12) := box12095_2_gram18_run0Rows.map Grid.ofRows
private theorem box12095_2_gram18_run0_eq : (box12095_2_gram17_left.bind (run row12095Orientation.signs 4 0xb08440b3b0438431)) = box12095_2_gram18_run0 := by decide +kernel

private theorem box12095_2_gram18_run : box12095_2_gram17_left.bind (run row12095Orientation.signs 4 0xb08440b3b0438431) = box12095_2_gram18_run0 :=
  box12095_2_gram18_run0_eq

def box12095_2_gram18 : Tree 12 := .close 4 0xb08440b3b0438431
private theorem box12095_2_gram18_checked : box12095_2_gram18.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box12095_2_gram18_run (by decide +kernel)

private def box12095_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram17_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031))).map Grid.toRows)
private def box12095_2_gram19_run0 : Option (Grid 12) := box12095_2_gram19_run0Rows.map Grid.ofRows
private theorem box12095_2_gram19_run0_eq : (box12095_2_gram17_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031)) = box12095_2_gram19_run0 := by decide +kernel

private theorem box12095_2_gram19_run : box12095_2_gram17_right.bind (run row12095Orientation.signs 5 0xb09490b3b04390414031) = box12095_2_gram19_run0 :=
  box12095_2_gram19_run0_eq

def box12095_2_gram19 : Tree 12 := .close 5 0xb09490b3b04390414031
private theorem box12095_2_gram19_checked : box12095_2_gram19.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram19_run (by decide +kernel)

def box12095_2_gram17 : Tree 12 := .split 1 0xb073 3 4 (39396362540814) box12095_2_gram18 box12095_2_gram19
private theorem box12095_2_gram17_checked : box12095_2_gram17.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram17_run box12095_2_gram17_left_eq box12095_2_gram17_right_eq box12095_2_gram18_checked box12095_2_gram19_checked

private def box12095_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram16_right.bind (run row12095Orientation.signs 10 0x7430431074b940b997b890b8b08787b3b083b873))).map Grid.toRows)
private def box12095_2_gram20_run0 : Option (Grid 12) := box12095_2_gram20_run0Rows.map Grid.ofRows
private theorem box12095_2_gram20_run0_eq : (box12095_2_gram16_right.bind (run row12095Orientation.signs 10 0x7430431074b940b997b890b8b08787b3b083b873)) = box12095_2_gram20_run0 := by decide +kernel

private theorem box12095_2_gram20_run : box12095_2_gram16_right.bind (run row12095Orientation.signs 10 0x7430431074b940b997b890b8b08787b3b083b873) = box12095_2_gram20_run0 :=
  box12095_2_gram20_run0_eq

def box12095_2_gram20 : Tree 12 := .close 10 0x7430431074b940b997b890b8b08787b3b083b873
private theorem box12095_2_gram20_checked : box12095_2_gram20.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram20_run (by decide +kernel)

def box12095_2_gram16 : Tree 12 := .split 0 0x0 3 11 (105945688120580) box12095_2_gram17 box12095_2_gram20
private theorem box12095_2_gram16_checked : box12095_2_gram16.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram16_run box12095_2_gram16_left_eq box12095_2_gram16_right_eq box12095_2_gram17_checked box12095_2_gram20_checked

private def box12095_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram15_right.bind (run row12095Orientation.signs 4 0x80b44083b04384b0))).map Grid.toRows)
private def box12095_2_gram21_run0 : Option (Grid 12) := box12095_2_gram21_run0Rows.map Grid.ofRows
private theorem box12095_2_gram21_run0_eq : (box12095_2_gram15_right.bind (run row12095Orientation.signs 4 0x80b44083b04384b0)) = box12095_2_gram21_run0 := by decide +kernel

private theorem box12095_2_gram21_run : box12095_2_gram15_right.bind (run row12095Orientation.signs 4 0x80b44083b04384b0) = box12095_2_gram21_run0 :=
  box12095_2_gram21_run0_eq

def box12095_2_gram21 : Tree 12 := .close 4 0x80b44083b04384b0
private theorem box12095_2_gram21_checked : box12095_2_gram21.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram21_run (by decide +kernel)

def box12095_2_gram15 : Tree 12 := .split 1 0x4031 4 11 (-159382221646689) box12095_2_gram16 box12095_2_gram21
private theorem box12095_2_gram15_checked : box12095_2_gram15.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram15_run box12095_2_gram15_left_eq box12095_2_gram15_right_eq box12095_2_gram16_checked box12095_2_gram21_checked

private def box12095_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram14_right.bind (run row12095Orientation.signs 10 0x604360326341634061406173604363b7b6404031))).map Grid.toRows)
private def box12095_2_gram22_run0 : Option (Grid 12) := box12095_2_gram22_run0Rows.map Grid.ofRows
private theorem box12095_2_gram22_run0_eq : (box12095_2_gram14_right.bind (run row12095Orientation.signs 10 0x604360326341634061406173604363b7b6404031)) = box12095_2_gram22_run0 := by decide +kernel

private theorem box12095_2_gram22_run : box12095_2_gram14_right.bind (run row12095Orientation.signs 10 0x604360326341634061406173604363b7b6404031) = box12095_2_gram22_run0 :=
  box12095_2_gram22_run0_eq

def box12095_2_gram22 : Tree 12 := .close 10 0x604360326341634061406173604363b7b6404031
private theorem box12095_2_gram22_checked : box12095_2_gram22.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram22_run (by decide +kernel)

def box12095_2_gram14 : Tree 12 := .split 8 0xb073b387708387b3b38787b3b693b083 3 4 (63039195157742) box12095_2_gram15 box12095_2_gram22
private theorem box12095_2_gram14_checked : box12095_2_gram14.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12095_2_gram14_run box12095_2_gram14_left_eq box12095_2_gram14_right_eq box12095_2_gram15_checked box12095_2_gram22_checked

def box12095_2_gram2 : Tree 12 := .split 0 0x0 3 11 (76800161796252) box12095_2_gram3 box12095_2_gram14
private theorem box12095_2_gram2_checked : box12095_2_gram2.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram2_run box12095_2_gram2_left_eq box12095_2_gram2_right_eq box12095_2_gram3_checked box12095_2_gram14_checked

private def box12095_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram1_right.bind (run row12095Orientation.signs 12 0xb08470834031431040b887b3b0734031b38787b384ba84b9))).map Grid.toRows)
private def box12095_2_gram23_run0 : Option (Grid 12) := box12095_2_gram23_run0Rows.map Grid.ofRows
private theorem box12095_2_gram23_run0_eq : (box12095_2_gram1_right.bind (run row12095Orientation.signs 12 0xb08470834031431040b887b3b0734031b38787b384ba84b9)) = box12095_2_gram23_run0 := by decide +kernel

private theorem box12095_2_gram23_run : box12095_2_gram1_right.bind (run row12095Orientation.signs 12 0xb08470834031431040b887b3b0734031b38787b384ba84b9) = box12095_2_gram23_run0 :=
  box12095_2_gram23_run0_eq

private def box12095_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram23_run0 0 0 3 11 (77000880256492) false).map Grid.toRows)
private def box12095_2_gram23_left : Option (Grid 12) := box12095_2_gram23_leftRows.map Grid.ofRows
private theorem box12095_2_gram23_left_eq : splitChild? row12095Orientation.signs box12095_2_gram23_run0 0 0 3 11 (77000880256492) false = box12095_2_gram23_left := by decide +kernel

private def box12095_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12095Orientation.signs box12095_2_gram23_run0 0 0 3 11 (77000880256492) true).map Grid.toRows)
private def box12095_2_gram23_right : Option (Grid 12) := box12095_2_gram23_rightRows.map Grid.ofRows
private theorem box12095_2_gram23_right_eq : splitChild? row12095Orientation.signs box12095_2_gram23_run0 0 0 3 11 (77000880256492) true = box12095_2_gram23_right := by decide +kernel

private def box12095_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram23_left.bind (run row12095Orientation.signs 2 0x80b4b073))).map Grid.toRows)
private def box12095_2_gram24_run0 : Option (Grid 12) := box12095_2_gram24_run0Rows.map Grid.ofRows
private theorem box12095_2_gram24_run0_eq : (box12095_2_gram23_left.bind (run row12095Orientation.signs 2 0x80b4b073)) = box12095_2_gram24_run0 := by decide +kernel

private theorem box12095_2_gram24_run : box12095_2_gram23_left.bind (run row12095Orientation.signs 2 0x80b4b073) = box12095_2_gram24_run0 :=
  box12095_2_gram24_run0_eq

def box12095_2_gram24 : Tree 12 := .close 2 0x80b4b073
private theorem box12095_2_gram24_checked : box12095_2_gram24.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box12095_2_gram24_run (by decide +kernel)

private def box12095_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram23_right.bind (run row12095Orientation.signs 4 0xb073b04340314310))).map Grid.toRows)
private def box12095_2_gram25_run0 : Option (Grid 12) := box12095_2_gram25_run0Rows.map Grid.ofRows
private theorem box12095_2_gram25_run0_eq : (box12095_2_gram23_right.bind (run row12095Orientation.signs 4 0xb073b04340314310)) = box12095_2_gram25_run0 := by decide +kernel

private theorem box12095_2_gram25_run : box12095_2_gram23_right.bind (run row12095Orientation.signs 4 0xb073b04340314310) = box12095_2_gram25_run0 :=
  box12095_2_gram25_run0_eq

def box12095_2_gram25 : Tree 12 := .close 4 0xb073b04340314310
private theorem box12095_2_gram25_checked : box12095_2_gram25.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram25_run (by decide +kernel)

def box12095_2_gram23 : Tree 12 := .split 12 0xb08470834031431040b887b3b0734031b38787b384ba84b9 3 11 (77000880256492) box12095_2_gram24 box12095_2_gram25
private theorem box12095_2_gram23_checked : box12095_2_gram23.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12095_2_gram23_run box12095_2_gram23_left_eq box12095_2_gram23_right_eq box12095_2_gram24_checked box12095_2_gram25_checked

def box12095_2_gram1 : Tree 12 := .split 0 0x0 4 11 (-113440809084477) box12095_2_gram2 box12095_2_gram23
private theorem box12095_2_gram1_checked : box12095_2_gram1.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12095_2_gram1_run box12095_2_gram1_left_eq box12095_2_gram1_right_eq box12095_2_gram2_checked box12095_2_gram23_checked

private def box12095_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12095_2_gram0_right.bind (run row12095Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12095_2_gram26_run0 : Option (Grid 12) := box12095_2_gram26_run0Rows.map Grid.ofRows
private theorem box12095_2_gram26_run0_eq : (box12095_2_gram0_right.bind (run row12095Orientation.signs 1 0x3041)) = box12095_2_gram26_run0 := by decide +kernel

private theorem box12095_2_gram26_run : box12095_2_gram0_right.bind (run row12095Orientation.signs 1 0x3041) = box12095_2_gram26_run0 :=
  box12095_2_gram26_run0_eq

def box12095_2_gram26 : Tree 12 := .close 1 0x3041
private theorem box12095_2_gram26_checked : box12095_2_gram26.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12095_2_gram26_run (by decide +kernel)

def box12095_2_gram0 : Tree 12 := .split 1 0xb083 3 4 (110324860391599) box12095_2_gram1 box12095_2_gram26
private theorem box12095_2_gram0_checked : box12095_2_gram0.checkToFrom row12095Orientation.signs (fun _ => false) box12095_2_start = true :=
  Tree.checkToFrom_split_eq box12095_2_gram0_run box12095_2_gram0_left_eq box12095_2_gram0_right_eq box12095_2_gram1_checked box12095_2_gram26_checked

def box12095_2 : CoherenceTree 12 := .box box12095_2_gram0

theorem box12095_2_checked : box12095_2.withAngles row12095Pattern row12095Orientation.signs row12095Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12095Pattern) (s := row12095Orientation.signs) (cuts := row12095Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12095_2_gram0)
    box12095_2_start_eq box12095_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
