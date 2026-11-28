module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12.Bounds

/-! # Gram checks for row 30597 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram3_left.bind (run row30597Orientation.signs 4 0x3210217571a5a651))).map Grid.toRows)
private def box30597_12_gram4_run0 : Option (Grid 12) := box30597_12_gram4_run0Rows.map Grid.ofRows
private theorem box30597_12_gram4_run0_eq : (box30597_12_gram3_left.bind (run row30597Orientation.signs 4 0x3210217571a5a651)) = box30597_12_gram4_run0 := by decide +kernel

private theorem box30597_12_gram4_run : box30597_12_gram3_left.bind (run row30597Orientation.signs 4 0x3210217571a5a651) = box30597_12_gram4_run0 :=
  box30597_12_gram4_run0_eq

private def box30597_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram4_run0 0 0 1 2 (148700266300261) false).map Grid.toRows)
private def box30597_12_gram4_left : Option (Grid 12) := box30597_12_gram4_leftRows.map Grid.ofRows
private theorem box30597_12_gram4_left_eq : splitChild? row30597Orientation.signs box30597_12_gram4_run0 0 0 1 2 (148700266300261) false = box30597_12_gram4_left := by decide +kernel

private def box30597_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram4_run0 0 0 1 2 (148700266300261) true).map Grid.toRows)
private def box30597_12_gram4_right : Option (Grid 12) := box30597_12_gram4_rightRows.map Grid.ofRows
private theorem box30597_12_gram4_right_eq : splitChild? row30597Orientation.signs box30597_12_gram4_run0 0 0 1 2 (148700266300261) true = box30597_12_gram4_right := by decide +kernel

private def box30597_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram4_left.bind (run row30597Orientation.signs 24 0x735453707354537073545370735453705320a4756475a26564525471a751a6513270a175b06271526152705260525021))).map Grid.toRows)
private def box30597_12_gram5_run0 : Option (Grid 12) := box30597_12_gram5_run0Rows.map Grid.ofRows
private theorem box30597_12_gram5_run0_eq : (box30597_12_gram4_left.bind (run row30597Orientation.signs 24 0x735453707354537073545370735453705320a4756475a26564525471a751a6513270a175b06271526152705260525021)) = box30597_12_gram5_run0 := by decide +kernel

private theorem box30597_12_gram5_run : box30597_12_gram4_left.bind (run row30597Orientation.signs 24 0x735453707354537073545370735453705320a4756475a26564525471a751a6513270a175b06271526152705260525021) = box30597_12_gram5_run0 :=
  box30597_12_gram5_run0_eq

private def box30597_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram5_run0 0 0 1 2 (138143496809577) false).map Grid.toRows)
private def box30597_12_gram5_left : Option (Grid 12) := box30597_12_gram5_leftRows.map Grid.ofRows
private theorem box30597_12_gram5_left_eq : splitChild? row30597Orientation.signs box30597_12_gram5_run0 0 0 1 2 (138143496809577) false = box30597_12_gram5_left := by decide +kernel

private def box30597_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram5_run0 0 0 1 2 (138143496809577) true).map Grid.toRows)
private def box30597_12_gram5_right : Option (Grid 12) := box30597_12_gram5_rightRows.map Grid.ofRows
private theorem box30597_12_gram5_right_eq : splitChild? row30597Orientation.signs box30597_12_gram5_run0 0 0 1 2 (138143496809577) true = box30597_12_gram5_right := by decide +kernel

private def box30597_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram5_left.bind (run row30597Orientation.signs 15 0xa0b6a675b094b4a2b0a2a4714071a061a7514076a0657152705260525021))).map Grid.toRows)
private def box30597_12_gram6_run0 : Option (Grid 12) := box30597_12_gram6_run0Rows.map Grid.ofRows
private theorem box30597_12_gram6_run0_eq : (box30597_12_gram5_left.bind (run row30597Orientation.signs 15 0xa0b6a675b094b4a2b0a2a4714071a061a7514076a0657152705260525021)) = box30597_12_gram6_run0 := by decide +kernel

private theorem box30597_12_gram6_run : box30597_12_gram5_left.bind (run row30597Orientation.signs 15 0xa0b6a675b094b4a2b0a2a4714071a061a7514076a0657152705260525021) = box30597_12_gram6_run0 :=
  box30597_12_gram6_run0_eq

def box30597_12_gram6 : Tree 12 := .close 15 0xa0b6a675b094b4a2b0a2a4714071a061a7514076a0657152705260525021
private theorem box30597_12_gram6_checked : box30597_12_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram6_run (by decide +kernel)

private def box30597_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram5_right.bind (run row30597Orientation.signs 32 0xa0b6b093b3719041316063ba91b7738597b47354b4a2b371b761b0616321a370537063505340312085a7a67543754275917497647354b1a2a47154714071a061a75153703270a1754075a06573547152615270526052502153703210))).map Grid.toRows)
private def box30597_12_gram7_run0 : Option (Grid 12) := box30597_12_gram7_run0Rows.map Grid.ofRows
private theorem box30597_12_gram7_run0_eq : (box30597_12_gram5_right.bind (run row30597Orientation.signs 32 0xa0b6b093b3719041316063ba91b7738597b47354b4a2b371b761b0616321a370537063505340312085a7a67543754275917497647354b1a2a47154714071a061a75153703270a1754075a06573547152615270526052502153703210)) = box30597_12_gram7_run0 := by decide +kernel

private def box30597_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram7_run0.bind (run row30597Orientation.signs 14 0xa0b6b093b3719041316063ba91b7738597b47354b4a2b371b761b061))).map Grid.toRows)
private def box30597_12_gram7_run32 : Option (Grid 12) := box30597_12_gram7_run32Rows.map Grid.ofRows
private theorem box30597_12_gram7_run32_eq : (box30597_12_gram7_run0.bind (run row30597Orientation.signs 14 0xa0b6b093b3719041316063ba91b7738597b47354b4a2b371b761b061)) = box30597_12_gram7_run32 := by decide +kernel

private theorem box30597_12_gram7_run : box30597_12_gram5_right.bind (run row30597Orientation.signs 46 0xa0b6b093b3719041316063ba91b7738597b47354b4a2b371b761b0616321a370537063505340312085a7a67543754275917497647354b1a2a47154714071a061a75153703270a1754075a06573547152615270526052502153703210) = box30597_12_gram7_run32 :=
  run_from_eq row30597Orientation.signs 32 14 0xa0b6b093b3719041316063ba91b7738597b47354b4a2b371b761b0616321a370537063505340312085a7a67543754275917497647354b1a2a47154714071a061a75153703270a1754075a06573547152615270526052502153703210 box30597_12_gram7_run0_eq (box30597_12_gram7_run32_eq)

def box30597_12_gram7 : Tree 12 := .close 46 0xa0b6b093b3719041316063ba91b7738597b47354b4a2b371b761b0616321a370537063505340312085a7a67543754275917497647354b1a2a47154714071a061a75153703270a1754075a06573547152615270526052502153703210
private theorem box30597_12_gram7_checked : box30597_12_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram7_run (by decide +kernel)

def box30597_12_gram5 : Tree 12 := .split 24 0x735453707354537073545370735453705320a4756475a26564525471a751a6513270a175b06271526152705260525021 1 2 (138143496809577) box30597_12_gram6 box30597_12_gram7
private theorem box30597_12_gram5_checked : box30597_12_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram5_run box30597_12_gram5_left_eq box30597_12_gram5_right_eq box30597_12_gram6_checked box30597_12_gram7_checked

private def box30597_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram4_right.bind (run row30597Orientation.signs 12 0xa265a451a6755471a7515310b06271526052502131203210))).map Grid.toRows)
private def box30597_12_gram8_run0 : Option (Grid 12) := box30597_12_gram8_run0Rows.map Grid.ofRows
private theorem box30597_12_gram8_run0_eq : (box30597_12_gram4_right.bind (run row30597Orientation.signs 12 0xa265a451a6755471a7515310b06271526052502131203210)) = box30597_12_gram8_run0 := by decide +kernel

private theorem box30597_12_gram8_run : box30597_12_gram4_right.bind (run row30597Orientation.signs 12 0xa265a451a6755471a7515310b06271526052502131203210) = box30597_12_gram8_run0 :=
  box30597_12_gram8_run0_eq

private def box30597_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram8_run0 0 0 1 10 (92206641574230) false).map Grid.toRows)
private def box30597_12_gram8_left : Option (Grid 12) := box30597_12_gram8_leftRows.map Grid.ofRows
private theorem box30597_12_gram8_left_eq : splitChild? row30597Orientation.signs box30597_12_gram8_run0 0 0 1 10 (92206641574230) false = box30597_12_gram8_left := by decide +kernel

private def box30597_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram8_run0 0 0 1 10 (92206641574230) true).map Grid.toRows)
private def box30597_12_gram8_right : Option (Grid 12) := box30597_12_gram8_rightRows.map Grid.ofRows
private theorem box30597_12_gram8_right_eq : splitChild? row30597Orientation.signs box30597_12_gram8_run0 0 0 1 10 (92206641574230) true = box30597_12_gram8_right := by decide +kernel

private def box30597_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram8_left.bind (run row30597Orientation.signs 5 0xa26571a5a675a751a451))).map Grid.toRows)
private def box30597_12_gram9_run0 : Option (Grid 12) := box30597_12_gram9_run0Rows.map Grid.ofRows
private theorem box30597_12_gram9_run0_eq : (box30597_12_gram8_left.bind (run row30597Orientation.signs 5 0xa26571a5a675a751a451)) = box30597_12_gram9_run0 := by decide +kernel

private theorem box30597_12_gram9_run : box30597_12_gram8_left.bind (run row30597Orientation.signs 5 0xa26571a5a675a751a451) = box30597_12_gram9_run0 :=
  box30597_12_gram9_run0_eq

private def box30597_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram9_run0 0 0 1 2 (159257035790945) false).map Grid.toRows)
private def box30597_12_gram9_left : Option (Grid 12) := box30597_12_gram9_leftRows.map Grid.ofRows
private theorem box30597_12_gram9_left_eq : splitChild? row30597Orientation.signs box30597_12_gram9_run0 0 0 1 2 (159257035790945) false = box30597_12_gram9_left := by decide +kernel

private def box30597_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram9_run0 0 0 1 2 (159257035790945) true).map Grid.toRows)
private def box30597_12_gram9_right : Option (Grid 12) := box30597_12_gram9_rightRows.map Grid.ofRows
private theorem box30597_12_gram9_right_eq : splitChild? row30597Orientation.signs box30597_12_gram9_run0 0 0 1 2 (159257035790945) true = box30597_12_gram9_right := by decide +kernel

private def box30597_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram9_left.bind (run row30597Orientation.signs 32 0xa2313120321032ba31a7b2767385a2657354b371b761a3705370317073a885a7a6757354b7a2b1a25471a061a75153707320a175a06571526152705260525021))).map Grid.toRows)
private def box30597_12_gram10_run0 : Option (Grid 12) := box30597_12_gram10_run0Rows.map Grid.ofRows
private theorem box30597_12_gram10_run0_eq : (box30597_12_gram9_left.bind (run row30597Orientation.signs 32 0xa2313120321032ba31a7b2767385a2657354b371b761a3705370317073a885a7a6757354b7a2b1a25471a061a75153707320a175a06571526152705260525021)) = box30597_12_gram10_run0 := by decide +kernel

private theorem box30597_12_gram10_run : box30597_12_gram9_left.bind (run row30597Orientation.signs 32 0xa2313120321032ba31a7b2767385a2657354b371b761a3705370317073a885a7a6757354b7a2b1a25471a061a75153707320a175a06571526152705260525021) = box30597_12_gram10_run0 :=
  box30597_12_gram10_run0_eq

def box30597_12_gram10 : Tree 12 := .close 32 0xa2313120321032ba31a7b2767385a2657354b371b761a3705370317073a885a7a6757354b7a2b1a25471a061a75153707320a175a06571526152705260525021
private theorem box30597_12_gram10_checked : box30597_12_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram10_run (by decide +kernel)

private def box30597_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram9_right.bind (run row30597Orientation.signs 30 0xa07373a273a132a17341a32131606320321063ba31a7a6757354b34254714371a751a37053703170a0657152615270526052734242a1502131203210))).map Grid.toRows)
private def box30597_12_gram11_run0 : Option (Grid 12) := box30597_12_gram11_run0Rows.map Grid.ofRows
private theorem box30597_12_gram11_run0_eq : (box30597_12_gram9_right.bind (run row30597Orientation.signs 30 0xa07373a273a132a17341a32131606320321063ba31a7a6757354b34254714371a751a37053703170a0657152615270526052734242a1502131203210)) = box30597_12_gram11_run0 := by decide +kernel

private theorem box30597_12_gram11_run : box30597_12_gram9_right.bind (run row30597Orientation.signs 30 0xa07373a273a132a17341a32131606320321063ba31a7a6757354b34254714371a751a37053703170a0657152615270526052734242a1502131203210) = box30597_12_gram11_run0 :=
  box30597_12_gram11_run0_eq

def box30597_12_gram11 : Tree 12 := .close 30 0xa07373a273a132a17341a32131606320321063ba31a7a6757354b34254714371a751a37053703170a0657152615270526052734242a1502131203210
private theorem box30597_12_gram11_checked : box30597_12_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram11_run (by decide +kernel)

def box30597_12_gram9 : Tree 12 := .split 5 0xa26571a5a675a751a451 1 2 (159257035790945) box30597_12_gram10 box30597_12_gram11
private theorem box30597_12_gram9_checked : box30597_12_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram9_run box30597_12_gram9_left_eq box30597_12_gram9_right_eq box30597_12_gram10_checked box30597_12_gram11_checked

private theorem box30597_12_gram12_run : box30597_12_gram8_right.bind (run row30597Orientation.signs 0 0x0) = box30597_12_gram8_right :=
  run_from_zero row30597Orientation.signs 0 box30597_12_gram8_right

private def box30597_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram8_right 0 0 1 2 (159257035790945) false).map Grid.toRows)
private def box30597_12_gram12_left : Option (Grid 12) := box30597_12_gram12_leftRows.map Grid.ofRows
private theorem box30597_12_gram12_left_eq : splitChild? row30597Orientation.signs box30597_12_gram8_right 0 0 1 2 (159257035790945) false = box30597_12_gram12_left := by decide +kernel

private def box30597_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_12_gram8_right 0 0 1 2 (159257035790945) true).map Grid.toRows)
private def box30597_12_gram12_right : Option (Grid 12) := box30597_12_gram12_rightRows.map Grid.ofRows
private theorem box30597_12_gram12_right_eq : splitChild? row30597Orientation.signs box30597_12_gram8_right 0 0 1 2 (159257035790945) true = box30597_12_gram12_right := by decide +kernel

private def box30597_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093904343b9b371316063ba7354b4a2b1a242a1b371b761b061a021a37063705370a2657354b1a2a4716371a45163515370317031204076a6756475735464525471a7515370327073207152615270526052a0515021))).map Grid.toRows)
private def box30597_12_gram13_run0 : Option (Grid 12) := box30597_12_gram13_run0Rows.map Grid.ofRows
private theorem box30597_12_gram13_run0_eq : (box30597_12_gram12_left.bind (run row30597Orientation.signs 32 0xa0b6b093904343b9b371316063ba7354b4a2b1a242a1b371b761b061a021a37063705370a2657354b1a2a4716371a45163515370317031204076a6756475735464525471a7515370327073207152615270526052a0515021)) = box30597_12_gram13_run0 := by decide +kernel

private def box30597_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram13_run0.bind (run row30597Orientation.signs 12 0xa0b6b093904343b9b371316063ba7354b4a2b1a242a1b371))).map Grid.toRows)
private def box30597_12_gram13_run32 : Option (Grid 12) := box30597_12_gram13_run32Rows.map Grid.ofRows
private theorem box30597_12_gram13_run32_eq : (box30597_12_gram13_run0.bind (run row30597Orientation.signs 12 0xa0b6b093904343b9b371316063ba7354b4a2b1a242a1b371)) = box30597_12_gram13_run32 := by decide +kernel

private theorem box30597_12_gram13_run : box30597_12_gram12_left.bind (run row30597Orientation.signs 44 0xa0b6b093904343b9b371316063ba7354b4a2b1a242a1b371b761b061a021a37063705370a2657354b1a2a4716371a45163515370317031204076a6756475735464525471a7515370327073207152615270526052a0515021) = box30597_12_gram13_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0xa0b6b093904343b9b371316063ba7354b4a2b1a242a1b371b761b061a021a37063705370a2657354b1a2a4716371a45163515370317031204076a6756475735464525471a7515370327073207152615270526052a0515021 box30597_12_gram13_run0_eq (box30597_12_gram13_run32_eq)

def box30597_12_gram13 : Tree 12 := .close 44 0xa0b6b093904343b9b371316063ba7354b4a2b1a242a1b371b761b061a021a37063705370a2657354b1a2a4716371a45163515370317031204076a6756475735464525471a7515370327073207152615270526052a0515021
private theorem box30597_12_gram13_checked : box30597_12_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30597_12_gram13_run (by decide +kernel)

private def box30597_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram12_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093a073904373a1b3714371b7613120321032ba73a831a77354b1a273b1b371a37053703160634063ba73a8a265b37163714371a061a3703170a6757354647154714071b761a061a751537063206175b1a27152615270526052734242a1a051405150213210))).map Grid.toRows)
private def box30597_12_gram14_run0 : Option (Grid 12) := box30597_12_gram14_run0Rows.map Grid.ofRows
private theorem box30597_12_gram14_run0_eq : (box30597_12_gram12_right.bind (run row30597Orientation.signs 32 0xa210a0b6b093a073904373a1b3714371b7613120321032ba73a831a77354b1a273b1b371a37053703160634063ba73a8a265b37163714371a061a3703170a6757354647154714071b761a061a751537063206175b1a27152615270526052734242a1a051405150213210)) = box30597_12_gram14_run0 := by decide +kernel

private def box30597_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_12_gram14_run0.bind (run row30597Orientation.signs 21 0xa210a0b6b093a073904373a1b3714371b7613120321032ba73a831a77354b1a273b1b371a37053703160))).map Grid.toRows)
private def box30597_12_gram14_run32 : Option (Grid 12) := box30597_12_gram14_run32Rows.map Grid.ofRows
private theorem box30597_12_gram14_run32_eq : (box30597_12_gram14_run0.bind (run row30597Orientation.signs 21 0xa210a0b6b093a073904373a1b3714371b7613120321032ba73a831a77354b1a273b1b371a37053703160)) = box30597_12_gram14_run32 := by decide +kernel

private theorem box30597_12_gram14_run : box30597_12_gram12_right.bind (run row30597Orientation.signs 53 0xa210a0b6b093a073904373a1b3714371b7613120321032ba73a831a77354b1a273b1b371a37053703160634063ba73a8a265b37163714371a061a3703170a6757354647154714071b761a061a751537063206175b1a27152615270526052734242a1a051405150213210) = box30597_12_gram14_run32 :=
  run_from_eq row30597Orientation.signs 32 21 0xa210a0b6b093a073904373a1b3714371b7613120321032ba73a831a77354b1a273b1b371a37053703160634063ba73a8a265b37163714371a061a3703170a6757354647154714071b761a061a751537063206175b1a27152615270526052734242a1a051405150213210 box30597_12_gram14_run0_eq (box30597_12_gram14_run32_eq)

def box30597_12_gram14 : Tree 12 := .close 53 0xa210a0b6b093a073904373a1b3714371b7613120321032ba73a831a77354b1a273b1b371a37053703160634063ba73a8a265b37163714371a061a3703170a6757354647154714071b761a061a751537063206175b1a27152615270526052734242a1a051405150213210
private theorem box30597_12_gram14_checked : box30597_12_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box30597_12_gram14_run (by decide +kernel)

def box30597_12_gram12 : Tree 12 := .split 0 0x0 1 2 (159257035790945) box30597_12_gram13 box30597_12_gram14
private theorem box30597_12_gram12_checked : box30597_12_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram12_run box30597_12_gram12_left_eq box30597_12_gram12_right_eq box30597_12_gram13_checked box30597_12_gram14_checked

def box30597_12_gram8 : Tree 12 := .split 12 0xa265a451a6755471a7515310b06271526052502131203210 1 10 (92206641574230) box30597_12_gram9 box30597_12_gram12
private theorem box30597_12_gram8_checked : box30597_12_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_12_gram8_run box30597_12_gram8_left_eq box30597_12_gram8_right_eq box30597_12_gram9_checked box30597_12_gram12_checked

def box30597_12_gram4 : Tree 12 := .split 4 0x3210217571a5a651 1 2 (148700266300261) box30597_12_gram5 box30597_12_gram8
theorem box30597_12_gram4_checked : box30597_12_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_12_gram4_run box30597_12_gram4_left_eq box30597_12_gram4_right_eq box30597_12_gram5_checked box30597_12_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
