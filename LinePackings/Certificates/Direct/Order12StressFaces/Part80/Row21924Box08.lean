module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box21924_8_start : Option (Grid 12) := box21924_8_startRows.map Grid.ofRows
private theorem box21924_8_start_eq : (some (angleStart row21924Pattern row21924Cuts (208590549928640, 208959985835573))) = box21924_8_start := by decide +kernel

private def box21924_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_start.bind (run row21924Orientation.signs 20 0xa532b4a1a37153719510b17571a4a1845031502121303210a18786a4215353717351325185312130))).map Grid.toRows)
private def box21924_8_gram0_run0 : Option (Grid 12) := box21924_8_gram0_run0Rows.map Grid.ofRows
private theorem box21924_8_gram0_run0_eq : (box21924_8_start.bind (run row21924Orientation.signs 20 0xa532b4a1a37153719510b17571a4a1845031502121303210a18786a4215353717351325185312130)) = box21924_8_gram0_run0 := by decide +kernel

private theorem box21924_8_gram0_run : box21924_8_start.bind (run row21924Orientation.signs 20 0xa532b4a1a37153719510b17571a4a1845031502121303210a18786a4215353717351325185312130) = box21924_8_gram0_run0 :=
  box21924_8_gram0_run0_eq

private def box21924_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram0_run0 0 0 3 4 (118204535374184) false).map Grid.toRows)
private def box21924_8_gram0_left : Option (Grid 12) := box21924_8_gram0_leftRows.map Grid.ofRows
private theorem box21924_8_gram0_left_eq : splitChild? row21924Orientation.signs box21924_8_gram0_run0 0 0 3 4 (118204535374184) false = box21924_8_gram0_left := by decide +kernel

private def box21924_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram0_run0 0 0 3 4 (118204535374184) true).map Grid.toRows)
private def box21924_8_gram0_right : Option (Grid 12) := box21924_8_gram0_rightRows.map Grid.ofRows
private theorem box21924_8_gram0_right_eq : splitChild? row21924Orientation.signs box21924_8_gram0_run0 0 0 3 4 (118204535374184) true = box21924_8_gram0_right := by decide +kernel

private def box21924_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram0_left.bind (run row21924Orientation.signs 20 0xb4a8b871b17575328051503140313210857421534351b051321054872153a5418541543121303210))).map Grid.toRows)
private def box21924_8_gram1_run0 : Option (Grid 12) := box21924_8_gram1_run0Rows.map Grid.ofRows
private theorem box21924_8_gram1_run0_eq : (box21924_8_gram0_left.bind (run row21924Orientation.signs 20 0xb4a8b871b17575328051503140313210857421534351b051321054872153a5418541543121303210)) = box21924_8_gram1_run0 := by decide +kernel

private theorem box21924_8_gram1_run : box21924_8_gram0_left.bind (run row21924Orientation.signs 20 0xb4a8b871b17575328051503140313210857421534351b051321054872153a5418541543121303210) = box21924_8_gram1_run0 :=
  box21924_8_gram1_run0_eq

private def box21924_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram1_run0 0 0 3 4 (95735722529817) false).map Grid.toRows)
private def box21924_8_gram1_left : Option (Grid 12) := box21924_8_gram1_leftRows.map Grid.ofRows
private theorem box21924_8_gram1_left_eq : splitChild? row21924Orientation.signs box21924_8_gram1_run0 0 0 3 4 (95735722529817) false = box21924_8_gram1_left := by decide +kernel

private def box21924_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram1_run0 0 0 3 4 (95735722529817) true).map Grid.toRows)
private def box21924_8_gram1_right : Option (Grid 12) := box21924_8_gram1_rightRows.map Grid.ofRows
private theorem box21924_8_gram1_right_eq : splitChild? row21924Orientation.signs box21924_8_gram1_run0 0 0 3 4 (95735722529817) true = box21924_8_gram1_right := by decide +kernel

private def box21924_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram1_left.bind (run row21924Orientation.signs 1 0x8543))).map Grid.toRows)
private def box21924_8_gram2_run0 : Option (Grid 12) := box21924_8_gram2_run0Rows.map Grid.ofRows
private theorem box21924_8_gram2_run0_eq : (box21924_8_gram1_left.bind (run row21924Orientation.signs 1 0x8543)) = box21924_8_gram2_run0 := by decide +kernel

private theorem box21924_8_gram2_run : box21924_8_gram1_left.bind (run row21924Orientation.signs 1 0x8543) = box21924_8_gram2_run0 :=
  box21924_8_gram2_run0_eq

def box21924_8_gram2 : Tree 12 := .close 1 0x8543
private theorem box21924_8_gram2_checked : box21924_8_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box21924_8_gram2_run (by decide +kernel)

private def box21924_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram1_right.bind (run row21924Orientation.signs 32 0x906490839853805395438543804360a2a0424351a05153415031403194b09460b4a8548742874385a27582754275a58475845384b084a5748574b854b054548385439043548185418031b4a09460a184a084b05481439043a05140319460))).map Grid.toRows)
private def box21924_8_gram3_run0 : Option (Grid 12) := box21924_8_gram3_run0Rows.map Grid.ofRows
private theorem box21924_8_gram3_run0_eq : (box21924_8_gram1_right.bind (run row21924Orientation.signs 32 0x906490839853805395438543804360a2a0424351a05153415031403194b09460b4a8548742874385a27582754275a58475845384b084a5748574b854b054548385439043548185418031b4a09460a184a084b05481439043a05140319460)) = box21924_8_gram3_run0 := by decide +kernel

private def box21924_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram3_run0.bind (run row21924Orientation.signs 15 0x906490839853805395438543804360a2a0424351a05153415031403194b0))).map Grid.toRows)
private def box21924_8_gram3_run32 : Option (Grid 12) := box21924_8_gram3_run32Rows.map Grid.ofRows
private theorem box21924_8_gram3_run32_eq : (box21924_8_gram3_run0.bind (run row21924Orientation.signs 15 0x906490839853805395438543804360a2a0424351a05153415031403194b0)) = box21924_8_gram3_run32 := by decide +kernel

private theorem box21924_8_gram3_run : box21924_8_gram1_right.bind (run row21924Orientation.signs 47 0x906490839853805395438543804360a2a0424351a05153415031403194b09460b4a8548742874385a27582754275a58475845384b084a5748574b854b054548385439043548185418031b4a09460a184a084b05481439043a05140319460) = box21924_8_gram3_run32 :=
  run_from_eq row21924Orientation.signs 32 15 0x906490839853805395438543804360a2a0424351a05153415031403194b09460b4a8548742874385a27582754275a58475845384b084a5748574b854b054548385439043548185418031b4a09460a184a084b05481439043a05140319460 box21924_8_gram3_run0_eq (box21924_8_gram3_run32_eq)

def box21924_8_gram3 : Tree 12 := .close 47 0x906490839853805395438543804360a2a0424351a05153415031403194b09460b4a8548742874385a27582754275a58475845384b084a5748574b854b054548385439043548185418031b4a09460a184a084b05481439043a05140319460
private theorem box21924_8_gram3_checked : box21924_8_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box21924_8_gram3_run (by decide +kernel)

def box21924_8_gram1 : Tree 12 := .split 20 0xb4a8b871b17575328051503140313210857421534351b051321054872153a5418541543121303210 3 4 (95735722529817) box21924_8_gram2 box21924_8_gram3
private theorem box21924_8_gram1_checked : box21924_8_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21924_8_gram1_run box21924_8_gram1_left_eq box21924_8_gram1_right_eq box21924_8_gram2_checked box21924_8_gram3_checked

private def box21924_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram0_right.bind (run row21924Orientation.signs 16 0x3210213032102153213032102153213032102153213032102153a05121303210))).map Grid.toRows)
private def box21924_8_gram4_run0 : Option (Grid 12) := box21924_8_gram4_run0Rows.map Grid.ofRows
private theorem box21924_8_gram4_run0_eq : (box21924_8_gram0_right.bind (run row21924Orientation.signs 16 0x3210213032102153213032102153213032102153213032102153a05121303210)) = box21924_8_gram4_run0 := by decide +kernel

private theorem box21924_8_gram4_run : box21924_8_gram0_right.bind (run row21924Orientation.signs 16 0x3210213032102153213032102153213032102153213032102153a05121303210) = box21924_8_gram4_run0 :=
  box21924_8_gram4_run0_eq

private def box21924_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram4_run0 0 0 3 4 (141915656334738) false).map Grid.toRows)
private def box21924_8_gram4_left : Option (Grid 12) := box21924_8_gram4_leftRows.map Grid.ofRows
private theorem box21924_8_gram4_left_eq : splitChild? row21924Orientation.signs box21924_8_gram4_run0 0 0 3 4 (141915656334738) false = box21924_8_gram4_left := by decide +kernel

private def box21924_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram4_run0 0 0 3 4 (141915656334738) true).map Grid.toRows)
private def box21924_8_gram4_right : Option (Grid 12) := box21924_8_gram4_rightRows.map Grid.ofRows
private theorem box21924_8_gram4_right_eq : splitChild? row21924Orientation.signs box21924_8_gram4_run0 0 0 3 4 (141915656334738) true = box21924_8_gram4_right := by decide +kernel

private def box21924_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram4_left.bind (run row21924Orientation.signs 26 0x95b79784984097b595439781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a34154314031))).map Grid.toRows)
private def box21924_8_gram5_run0 : Option (Grid 12) := box21924_8_gram5_run0Rows.map Grid.ofRows
private theorem box21924_8_gram5_run0_eq : (box21924_8_gram4_left.bind (run row21924Orientation.signs 26 0x95b79784984097b595439781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a34154314031)) = box21924_8_gram5_run0 := by decide +kernel

private theorem box21924_8_gram5_run : box21924_8_gram4_left.bind (run row21924Orientation.signs 26 0x95b79784984097b595439781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a34154314031) = box21924_8_gram5_run0 :=
  box21924_8_gram5_run0_eq

private def box21924_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram5_run0 0 0 3 4 (130060095854461) false).map Grid.toRows)
private def box21924_8_gram5_left : Option (Grid 12) := box21924_8_gram5_leftRows.map Grid.ofRows
private theorem box21924_8_gram5_left_eq : splitChild? row21924Orientation.signs box21924_8_gram5_run0 0 0 3 4 (130060095854461) false = box21924_8_gram5_left := by decide +kernel

private def box21924_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_8_gram5_run0 0 0 3 4 (130060095854461) true).map Grid.toRows)
private def box21924_8_gram5_right : Option (Grid 12) := box21924_8_gram5_rightRows.map Grid.ofRows
private theorem box21924_8_gram5_right_eq : splitChild? row21924Orientation.signs box21924_8_gram5_run0 0 0 3 4 (130060095854461) true = box21924_8_gram5_right := by decide +kernel

private def box21924_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram5_left.bind (run row21924Orientation.signs 32 0xa396a9b5a674954354819460a640634095ba85baa5b9a3b995b7a9b5b8a497847684b893b4939543a04360a2b4a09460a9409840a6408640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a0a960946098407384a084b054a273b04390438043a541a34154314031))).map Grid.toRows)
private def box21924_8_gram6_run0 : Option (Grid 12) := box21924_8_gram6_run0Rows.map Grid.ofRows
private theorem box21924_8_gram6_run0_eq : (box21924_8_gram5_left.bind (run row21924Orientation.signs 32 0xa396a9b5a674954354819460a640634095ba85baa5b9a3b995b7a9b5b8a497847684b893b4939543a04360a2b4a09460a9409840a6408640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a0a960946098407384a084b054a273b04390438043a541a34154314031)) = box21924_8_gram6_run0 := by decide +kernel

private def box21924_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram6_run0.bind (run row21924Orientation.signs 24 0xa396a9b5a674954354819460a640634095ba85baa5b9a3b995b7a9b5b8a497847684b893b4939543a04360a2b4a09460))).map Grid.toRows)
private def box21924_8_gram6_run32 : Option (Grid 12) := box21924_8_gram6_run32Rows.map Grid.ofRows
private theorem box21924_8_gram6_run32_eq : (box21924_8_gram6_run0.bind (run row21924Orientation.signs 24 0xa396a9b5a674954354819460a640634095ba85baa5b9a3b995b7a9b5b8a497847684b893b4939543a04360a2b4a09460)) = box21924_8_gram6_run32 := by decide +kernel

private theorem box21924_8_gram6_run : box21924_8_gram5_left.bind (run row21924Orientation.signs 56 0xa396a9b5a674954354819460a640634095ba85baa5b9a3b995b7a9b5b8a497847684b893b4939543a04360a2b4a09460a9409840a6408640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a0a960946098407384a084b054a273b04390438043a541a34154314031) = box21924_8_gram6_run32 :=
  run_from_eq row21924Orientation.signs 32 24 0xa396a9b5a674954354819460a640634095ba85baa5b9a3b995b7a9b5b8a497847684b893b4939543a04360a2b4a09460a9409840a6408640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a0a960946098407384a084b054a273b04390438043a541a34154314031 box21924_8_gram6_run0_eq (box21924_8_gram6_run32_eq)

def box21924_8_gram6 : Tree 12 := .close 56 0xa396a9b5a674954354819460a640634095ba85baa5b9a3b995b7a9b5b8a497847684b893b4939543a04360a2b4a09460a9409840a6408640a5b9a3b9b3a995b7a9b5b3759784b054a273954360a2a5327532b4a0a960946098407384a084b054a273b04390438043a541a34154314031
private theorem box21924_8_gram6_checked : box21924_8_gram6.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21924_8_gram6_run (by decide +kernel)

private def box21924_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram5_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_8_gram7_run0 : Option (Grid 12) := box21924_8_gram7_run0Rows.map Grid.ofRows
private theorem box21924_8_gram7_run0_eq : (box21924_8_gram5_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_8_gram7_run0 := by decide +kernel

private theorem box21924_8_gram7_run : box21924_8_gram5_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_8_gram7_run0 :=
  box21924_8_gram7_run0_eq

def box21924_8_gram7 : Tree 12 := .close 1 0x8043
private theorem box21924_8_gram7_checked : box21924_8_gram7.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21924_8_gram7_run (by decide +kernel)

def box21924_8_gram5 : Tree 12 := .split 26 0x95b79784984097b595439781946098409764914360a29460b3757684a27360a275328640764070a47384a0848043a34154314031 3 4 (130060095854461) box21924_8_gram6 box21924_8_gram7
private theorem box21924_8_gram5_checked : box21924_8_gram5.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21924_8_gram5_run box21924_8_gram5_left_eq box21924_8_gram5_right_eq box21924_8_gram6_checked box21924_8_gram7_checked

private def box21924_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_8_gram4_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_8_gram8_run0 : Option (Grid 12) := box21924_8_gram8_run0Rows.map Grid.ofRows
private theorem box21924_8_gram8_run0_eq : (box21924_8_gram4_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_8_gram8_run0 := by decide +kernel

private theorem box21924_8_gram8_run : box21924_8_gram4_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_8_gram8_run0 :=
  box21924_8_gram8_run0_eq

def box21924_8_gram8 : Tree 12 := .close 1 0x8043
private theorem box21924_8_gram8_checked : box21924_8_gram8.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box21924_8_gram8_run (by decide +kernel)

def box21924_8_gram4 : Tree 12 := .split 16 0x3210213032102153213032102153213032102153213032102153a05121303210 3 4 (141915656334738) box21924_8_gram5 box21924_8_gram8
private theorem box21924_8_gram4_checked : box21924_8_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_8_gram4_run box21924_8_gram4_left_eq box21924_8_gram4_right_eq box21924_8_gram5_checked box21924_8_gram8_checked

def box21924_8_gram0 : Tree 12 := .split 20 0xa532b4a1a37153719510b17571a4a1845031502121303210a18786a4215353717351325185312130 3 4 (118204535374184) box21924_8_gram1 box21924_8_gram4
private theorem box21924_8_gram0_checked : box21924_8_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_8_start = true :=
  Tree.checkToFrom_split_eq box21924_8_gram0_run box21924_8_gram0_left_eq box21924_8_gram0_right_eq box21924_8_gram1_checked box21924_8_gram4_checked

def box21924_8 : CoherenceTree 12 := .box box21924_8_gram0

theorem box21924_8_checked : box21924_8.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21924_8_gram0)
    box21924_8_start_eq box21924_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
