module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

/-! # Gram checks for row 30597 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651))).map Grid.toRows)
private def box30597_13_gram4_run0 : Option (Grid 12) := box30597_13_gram4_run0Rows.map Grid.ofRows
private theorem box30597_13_gram4_run0_eq : (box30597_13_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651)) = box30597_13_gram4_run0 := by decide +kernel

private theorem box30597_13_gram4_run : box30597_13_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a651) = box30597_13_gram4_run0 :=
  box30597_13_gram4_run0_eq

private def box30597_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram4_run0 0 0 1 2 (148156570622794) false).map Grid.toRows)
private def box30597_13_gram4_left : Option (Grid 12) := box30597_13_gram4_leftRows.map Grid.ofRows
private theorem box30597_13_gram4_left_eq : splitChild? row30597Orientation.signs box30597_13_gram4_run0 0 0 1 2 (148156570622794) false = box30597_13_gram4_left := by decide +kernel

private def box30597_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram4_run0 0 0 1 2 (148156570622794) true).map Grid.toRows)
private def box30597_13_gram4_right : Option (Grid 12) := box30597_13_gram4_rightRows.map Grid.ofRows
private theorem box30597_13_gram4_right_eq : splitChild? row30597Orientation.signs box30597_13_gram4_run0 0 0 1 2 (148156570622794) true = box30597_13_gram4_right := by decide +kernel

private def box30597_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram4_left.bind (run row30597Orientation.signs 19 0x735453707354537073545320a675a47564754275a26564525471a751a6213270715270525021))).map Grid.toRows)
private def box30597_13_gram5_run0 : Option (Grid 12) := box30597_13_gram5_run0Rows.map Grid.ofRows
private theorem box30597_13_gram5_run0_eq : (box30597_13_gram4_left.bind (run row30597Orientation.signs 19 0x735453707354537073545320a675a47564754275a26564525471a751a6213270715270525021)) = box30597_13_gram5_run0 := by decide +kernel

private theorem box30597_13_gram5_run : box30597_13_gram4_left.bind (run row30597Orientation.signs 19 0x735453707354537073545320a675a47564754275a26564525471a751a6213270715270525021) = box30597_13_gram5_run0 :=
  box30597_13_gram5_run0_eq

private def box30597_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram5_run0 0 0 1 2 (137938525112223) false).map Grid.toRows)
private def box30597_13_gram5_left : Option (Grid 12) := box30597_13_gram5_leftRows.map Grid.ofRows
private theorem box30597_13_gram5_left_eq : splitChild? row30597Orientation.signs box30597_13_gram5_run0 0 0 1 2 (137938525112223) false = box30597_13_gram5_left := by decide +kernel

private def box30597_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram5_run0 0 0 1 2 (137938525112223) true).map Grid.toRows)
private def box30597_13_gram5_right : Option (Grid 12) := box30597_13_gram5_rightRows.map Grid.ofRows
private theorem box30597_13_gram5_right_eq : splitChild? row30597Orientation.signs box30597_13_gram5_run0 0 0 1 2 (137938525112223) true = box30597_13_gram5_right := by decide +kernel

private def box30597_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram5_left.bind (run row30597Orientation.signs 18 0xa0b6b0a6a675b094b4a2a4714071a061a751a251a1754075a26571526152705260525021))).map Grid.toRows)
private def box30597_13_gram6_run0 : Option (Grid 12) := box30597_13_gram6_run0Rows.map Grid.ofRows
private theorem box30597_13_gram6_run0_eq : (box30597_13_gram5_left.bind (run row30597Orientation.signs 18 0xa0b6b0a6a675b094b4a2a4714071a061a751a251a1754075a26571526152705260525021)) = box30597_13_gram6_run0 := by decide +kernel

private theorem box30597_13_gram6_run : box30597_13_gram5_left.bind (run row30597Orientation.signs 18 0xa0b6b0a6a675b094b4a2a4714071a061a751a251a1754075a26571526152705260525021) = box30597_13_gram6_run0 :=
  box30597_13_gram6_run0_eq

def box30597_13_gram6 : Tree 12 := .close 18 0xa0b6b0a6a675b094b4a2a4714071a061a751a251a1754075a26571526152705260525021
private theorem box30597_13_gram6_checked : box30597_13_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram6_run (by decide +kernel)

private def box30597_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram5_right.bind (run row30597Orientation.signs 32 0xa0b6b093b36190416370316063ba91b797647354b371b7616321a37053706350534031204076a67564754375917497647354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370))).map Grid.toRows)
private def box30597_13_gram7_run0 : Option (Grid 12) := box30597_13_gram7_run0Rows.map Grid.ofRows
private theorem box30597_13_gram7_run0_eq : (box30597_13_gram5_right.bind (run row30597Orientation.signs 32 0xa0b6b093b36190416370316063ba91b797647354b371b7616321a37053706350534031204076a67564754375917497647354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370)) = box30597_13_gram7_run0 := by decide +kernel

private def box30597_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram7_run0.bind (run row30597Orientation.signs 11 0xa0b6b093b36190416370316063ba91b797647354b371))).map Grid.toRows)
private def box30597_13_gram7_run32 : Option (Grid 12) := box30597_13_gram7_run32Rows.map Grid.ofRows
private theorem box30597_13_gram7_run32_eq : (box30597_13_gram7_run0.bind (run row30597Orientation.signs 11 0xa0b6b093b36190416370316063ba91b797647354b371)) = box30597_13_gram7_run32 := by decide +kernel

private theorem box30597_13_gram7_run : box30597_13_gram5_right.bind (run row30597Orientation.signs 43 0xa0b6b093b36190416370316063ba91b797647354b371b7616321a37053706350534031204076a67564754375917497647354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370) = box30597_13_gram7_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0xa0b6b093b36190416370316063ba91b797647354b371b7616321a37053706350534031204076a67564754375917497647354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370 box30597_13_gram7_run0_eq (box30597_13_gram7_run32_eq)

def box30597_13_gram7 : Tree 12 := .close 43 0xa0b6b093b36190416370316063ba91b797647354b371b7616321a37053706350534031204076a67564754375917497647354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370
private theorem box30597_13_gram7_checked : box30597_13_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram7_run (by decide +kernel)

def box30597_13_gram5 : Tree 12 := .split 19 0x735453707354537073545320a675a47564754275a26564525471a751a6213270715270525021 1 2 (137938525112223) box30597_13_gram6 box30597_13_gram7
private theorem box30597_13_gram5_checked : box30597_13_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram5_run box30597_13_gram5_left_eq box30597_13_gram5_right_eq box30597_13_gram6_checked box30597_13_gram7_checked

private def box30597_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram4_right.bind (run row30597Orientation.signs 12 0xa265a4515310a6755471a751b06271526052502131203210))).map Grid.toRows)
private def box30597_13_gram8_run0 : Option (Grid 12) := box30597_13_gram8_run0Rows.map Grid.ofRows
private theorem box30597_13_gram8_run0_eq : (box30597_13_gram4_right.bind (run row30597Orientation.signs 12 0xa265a4515310a6755471a751b06271526052502131203210)) = box30597_13_gram8_run0 := by decide +kernel

private theorem box30597_13_gram8_run : box30597_13_gram4_right.bind (run row30597Orientation.signs 12 0xa265a4515310a6755471a751b06271526052502131203210) = box30597_13_gram8_run0 :=
  box30597_13_gram8_run0_eq

private def box30597_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram8_run0 0 0 1 10 (95384911448732) false).map Grid.toRows)
private def box30597_13_gram8_left : Option (Grid 12) := box30597_13_gram8_leftRows.map Grid.ofRows
private theorem box30597_13_gram8_left_eq : splitChild? row30597Orientation.signs box30597_13_gram8_run0 0 0 1 10 (95384911448732) false = box30597_13_gram8_left := by decide +kernel

private def box30597_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram8_run0 0 0 1 10 (95384911448732) true).map Grid.toRows)
private def box30597_13_gram8_right : Option (Grid 12) := box30597_13_gram8_rightRows.map Grid.ofRows
private theorem box30597_13_gram8_right_eq : splitChild? row30597Orientation.signs box30597_13_gram8_run0 0 0 1 10 (95384911448732) true = box30597_13_gram8_right := by decide +kernel

private def box30597_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram8_left.bind (run row30597Orientation.signs 5 0xa26571a5a675a751a451))).map Grid.toRows)
private def box30597_13_gram9_run0 : Option (Grid 12) := box30597_13_gram9_run0Rows.map Grid.ofRows
private theorem box30597_13_gram9_run0_eq : (box30597_13_gram8_left.bind (run row30597Orientation.signs 5 0xa26571a5a675a751a451)) = box30597_13_gram9_run0 := by decide +kernel

private theorem box30597_13_gram9_run : box30597_13_gram8_left.bind (run row30597Orientation.signs 5 0xa26571a5a675a751a451) = box30597_13_gram9_run0 :=
  box30597_13_gram9_run0_eq

private def box30597_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram9_run0 0 0 1 2 (158374616133365) false).map Grid.toRows)
private def box30597_13_gram9_left : Option (Grid 12) := box30597_13_gram9_leftRows.map Grid.ofRows
private theorem box30597_13_gram9_left_eq : splitChild? row30597Orientation.signs box30597_13_gram9_run0 0 0 1 2 (158374616133365) false = box30597_13_gram9_left := by decide +kernel

private def box30597_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram9_run0 0 0 1 2 (158374616133365) true).map Grid.toRows)
private def box30597_13_gram9_right : Option (Grid 12) := box30597_13_gram9_rightRows.map Grid.ofRows
private theorem box30597_13_gram9_right_eq : splitChild? row30597Orientation.signs box30597_13_gram9_run0 0 0 1 2 (158374616133365) true = box30597_13_gram9_right := by decide +kernel

private def box30597_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram9_left.bind (run row30597Orientation.signs 32 0xa03232a1a3213120321032ba31a77385b375a2657354b761a061a370537085a7b5a6b2a6a6757354b1a25471a061a7515370732061a5a17571526152705260525021))).map Grid.toRows)
private def box30597_13_gram10_run0 : Option (Grid 12) := box30597_13_gram10_run0Rows.map Grid.ofRows
private theorem box30597_13_gram10_run0_eq : (box30597_13_gram9_left.bind (run row30597Orientation.signs 32 0xa03232a1a3213120321032ba31a77385b375a2657354b761a061a370537085a7b5a6b2a6a6757354b1a25471a061a7515370732061a5a17571526152705260525021)) = box30597_13_gram10_run0 := by decide +kernel

private def box30597_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram10_run0.bind (run row30597Orientation.signs 1 0xa032))).map Grid.toRows)
private def box30597_13_gram10_run32 : Option (Grid 12) := box30597_13_gram10_run32Rows.map Grid.ofRows
private theorem box30597_13_gram10_run32_eq : (box30597_13_gram10_run0.bind (run row30597Orientation.signs 1 0xa032)) = box30597_13_gram10_run32 := by decide +kernel

private theorem box30597_13_gram10_run : box30597_13_gram9_left.bind (run row30597Orientation.signs 33 0xa03232a1a3213120321032ba31a77385b375a2657354b761a061a370537085a7b5a6b2a6a6757354b1a25471a061a7515370732061a5a17571526152705260525021) = box30597_13_gram10_run32 :=
  run_from_eq row30597Orientation.signs 32 1 0xa03232a1a3213120321032ba31a77385b375a2657354b761a061a370537085a7b5a6b2a6a6757354b1a25471a061a7515370732061a5a17571526152705260525021 box30597_13_gram10_run0_eq (box30597_13_gram10_run32_eq)

def box30597_13_gram10 : Tree 12 := .close 33 0xa03232a1a3213120321032ba31a77385b375a2657354b761a061a370537085a7b5a6b2a6a6757354b1a25471a061a7515370732061a5a17571526152705260525021
private theorem box30597_13_gram10_checked : box30597_13_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram10_run (by decide +kernel)

private def box30597_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram9_right.bind (run row30597Orientation.signs 32 0xa07373a273a132a1a0617341a321316063406320321063ba31a7a67564757354b34254714371a751a370537031707152615270526052734242a14051a0215021402131203210))).map Grid.toRows)
private def box30597_13_gram11_run0 : Option (Grid 12) := box30597_13_gram11_run0Rows.map Grid.ofRows
private theorem box30597_13_gram11_run0_eq : (box30597_13_gram9_right.bind (run row30597Orientation.signs 32 0xa07373a273a132a1a0617341a321316063406320321063ba31a7a67564757354b34254714371a751a370537031707152615270526052734242a14051a0215021402131203210)) = box30597_13_gram11_run0 := by decide +kernel

private def box30597_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram11_run0.bind (run row30597Orientation.signs 3 0xa07373a273a1))).map Grid.toRows)
private def box30597_13_gram11_run32 : Option (Grid 12) := box30597_13_gram11_run32Rows.map Grid.ofRows
private theorem box30597_13_gram11_run32_eq : (box30597_13_gram11_run0.bind (run row30597Orientation.signs 3 0xa07373a273a1)) = box30597_13_gram11_run32 := by decide +kernel

private theorem box30597_13_gram11_run : box30597_13_gram9_right.bind (run row30597Orientation.signs 35 0xa07373a273a132a1a0617341a321316063406320321063ba31a7a67564757354b34254714371a751a370537031707152615270526052734242a14051a0215021402131203210) = box30597_13_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 3 0xa07373a273a132a1a0617341a321316063406320321063ba31a7a67564757354b34254714371a751a370537031707152615270526052734242a14051a0215021402131203210 box30597_13_gram11_run0_eq (box30597_13_gram11_run32_eq)

def box30597_13_gram11 : Tree 12 := .close 35 0xa07373a273a132a1a0617341a321316063406320321063ba31a7a67564757354b34254714371a751a370537031707152615270526052734242a14051a0215021402131203210
private theorem box30597_13_gram11_checked : box30597_13_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram11_run (by decide +kernel)

def box30597_13_gram9 : Tree 12 := .split 5 0xa26571a5a675a751a451 1 2 (158374616133365) box30597_13_gram10 box30597_13_gram11
private theorem box30597_13_gram9_checked : box30597_13_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram9_run box30597_13_gram9_left_eq box30597_13_gram9_right_eq box30597_13_gram10_checked box30597_13_gram11_checked

private theorem box30597_13_gram12_run : box30597_13_gram8_right.bind (run row30597Orientation.signs 0 0x0) = box30597_13_gram8_right :=
  run_from_zero row30597Orientation.signs 0 box30597_13_gram8_right

private def box30597_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram8_right 0 0 1 2 (158374616133365) false).map Grid.toRows)
private def box30597_13_gram12_left : Option (Grid 12) := box30597_13_gram12_leftRows.map Grid.ofRows
private theorem box30597_13_gram12_left_eq : splitChild? row30597Orientation.signs box30597_13_gram8_right 0 0 1 2 (158374616133365) false = box30597_13_gram12_left := by decide +kernel

private def box30597_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram8_right 0 0 1 2 (158374616133365) true).map Grid.toRows)
private def box30597_13_gram12_right : Option (Grid 12) := box30597_13_gram12_rightRows.map Grid.ofRows
private theorem box30597_13_gram12_right_eq : splitChild? row30597Orientation.signs box30597_13_gram8_right 0 0 1 2 (158374616133365) true = box30597_13_gram12_right := by decide +kernel

private def box30597_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a2b371b761a021a37063705370a2657354b1a242a1a4716371a061a4516351405153703170a67573545471a7515370732071526152705260525021))).map Grid.toRows)
private def box30597_13_gram13_run0 : Option (Grid 12) := box30597_13_gram13_run0Rows.map Grid.ofRows
private theorem box30597_13_gram13_run0_eq : (box30597_13_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a2b371b761a021a37063705370a2657354b1a242a1a4716371a061a4516351405153703170a67573545471a7515370732071526152705260525021)) = box30597_13_gram13_run0 := by decide +kernel

private def box30597_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram13_run0.bind (run row30597Orientation.signs 9 0xa0b6b093904343b9b371b761b061316063ba))).map Grid.toRows)
private def box30597_13_gram13_run32 : Option (Grid 12) := box30597_13_gram13_run32Rows.map Grid.ofRows
private theorem box30597_13_gram13_run32_eq : (box30597_13_gram13_run0.bind (run row30597Orientation.signs 9 0xa0b6b093904343b9b371b761b061316063ba)) = box30597_13_gram13_run32 := by decide +kernel

private theorem box30597_13_gram13_run : box30597_13_gram12_left.bind (run row30597Orientation.signs 41 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a2b371b761a021a37063705370a2657354b1a242a1a4716371a061a4516351405153703170a67573545471a7515370732071526152705260525021) = box30597_13_gram13_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a2b371b761a021a37063705370a2657354b1a242a1a4716371a061a4516351405153703170a67573545471a7515370732071526152705260525021 box30597_13_gram13_run0_eq (box30597_13_gram13_run32_eq)

def box30597_13_gram13 : Tree 12 := .close 41 0xa0b6b093904343b9b371b761b061316063ba7354b4a2b1a2b371b761a021a37063705370a2657354b1a242a1a4716371a061a4516351405153703170a67573545471a7515370732071526152705260525021
private theorem box30597_13_gram13_checked : box30597_13_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram13_run (by decide +kernel)

private def box30597_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram12_right.bind (run row30597Orientation.signs 32 0xa210a0b6b0939043b0a2b3714371b7613160634063ba31a743757354b1a273b1b371a3705370316063baa2657354b3716371a06163514051a37053703170a6757354647154714071b761a061a75153706175b1a27152615270526052734242a1a05150213210))).map Grid.toRows)
private def box30597_13_gram14_run0 : Option (Grid 12) := box30597_13_gram14_run0Rows.map Grid.ofRows
private theorem box30597_13_gram14_run0_eq : (box30597_13_gram12_right.bind (run row30597Orientation.signs 32 0xa210a0b6b0939043b0a2b3714371b7613160634063ba31a743757354b1a273b1b371a3705370316063baa2657354b3716371a06163514051a37053703170a6757354647154714071b761a061a75153706175b1a27152615270526052734242a1a05150213210)) = box30597_13_gram14_run0 := by decide +kernel

private def box30597_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram14_run0.bind (run row30597Orientation.signs 19 0xa210a0b6b0939043b0a2b3714371b7613160634063ba31a743757354b1a273b1b371a3705370))).map Grid.toRows)
private def box30597_13_gram14_run32 : Option (Grid 12) := box30597_13_gram14_run32Rows.map Grid.ofRows
private theorem box30597_13_gram14_run32_eq : (box30597_13_gram14_run0.bind (run row30597Orientation.signs 19 0xa210a0b6b0939043b0a2b3714371b7613160634063ba31a743757354b1a273b1b371a3705370)) = box30597_13_gram14_run32 := by decide +kernel

private theorem box30597_13_gram14_run : box30597_13_gram12_right.bind (run row30597Orientation.signs 51 0xa210a0b6b0939043b0a2b3714371b7613160634063ba31a743757354b1a273b1b371a3705370316063baa2657354b3716371a06163514051a37053703170a6757354647154714071b761a061a75153706175b1a27152615270526052734242a1a05150213210) = box30597_13_gram14_run32 :=
  run_from_eq row30597Orientation.signs 32 19 0xa210a0b6b0939043b0a2b3714371b7613160634063ba31a743757354b1a273b1b371a3705370316063baa2657354b3716371a06163514051a37053703170a6757354647154714071b761a061a75153706175b1a27152615270526052734242a1a05150213210 box30597_13_gram14_run0_eq (box30597_13_gram14_run32_eq)

def box30597_13_gram14 : Tree 12 := .close 51 0xa210a0b6b0939043b0a2b3714371b7613160634063ba31a743757354b1a273b1b371a3705370316063baa2657354b3716371a06163514051a37053703170a6757354647154714071b761a061a75153706175b1a27152615270526052734242a1a05150213210
private theorem box30597_13_gram14_checked : box30597_13_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram14_run (by decide +kernel)

def box30597_13_gram12 : Tree 12 := .split 0 0x0 1 2 (158374616133365) box30597_13_gram13 box30597_13_gram14
private theorem box30597_13_gram12_checked : box30597_13_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram12_run box30597_13_gram12_left_eq box30597_13_gram12_right_eq box30597_13_gram13_checked box30597_13_gram14_checked

def box30597_13_gram8 : Tree 12 := .split 12 0xa265a4515310a6755471a751b06271526052502131203210 1 10 (95384911448732) box30597_13_gram9 box30597_13_gram12
private theorem box30597_13_gram8_checked : box30597_13_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram8_run box30597_13_gram8_left_eq box30597_13_gram8_right_eq box30597_13_gram9_checked box30597_13_gram12_checked

def box30597_13_gram4 : Tree 12 := .split 3 0x217571a5a651 1 2 (148156570622794) box30597_13_gram5 box30597_13_gram8
theorem box30597_13_gram4_checked : box30597_13_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram4_run box30597_13_gram4_left_eq box30597_13_gram4_right_eq box30597_13_gram5_checked box30597_13_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
