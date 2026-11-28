module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a621))).map Grid.toRows)
private def box30597_15_gram4_run0 : Option (Grid 12) := box30597_15_gram4_run0Rows.map Grid.ofRows
private theorem box30597_15_gram4_run0_eq : (box30597_15_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a621)) = box30597_15_gram4_run0 := by decide +kernel

private theorem box30597_15_gram4_run : box30597_15_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a621) = box30597_15_gram4_run0 :=
  box30597_15_gram4_run0_eq

private def box30597_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram4_run0 0 0 1 2 (147001077226554) false).map Grid.toRows)
private def box30597_15_gram4_left : Option (Grid 12) := box30597_15_gram4_leftRows.map Grid.ofRows
private theorem box30597_15_gram4_left_eq : splitChild? row30597Orientation.signs box30597_15_gram4_run0 0 0 1 2 (147001077226554) false = box30597_15_gram4_left := by decide +kernel

private def box30597_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram4_run0 0 0 1 2 (147001077226554) true).map Grid.toRows)
private def box30597_15_gram4_right : Option (Grid 12) := box30597_15_gram4_rightRows.map Grid.ofRows
private theorem box30597_15_gram4_right_eq : splitChild? row30597Orientation.signs box30597_15_gram4_run0 0 0 1 2 (147001077226554) true = box30597_15_gram4_right := by decide +kernel

private def box30597_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram4_left.bind (run row30597Orientation.signs 13 0xa26595415320a675a475427564525471a7513270715270525021))).map Grid.toRows)
private def box30597_15_gram5_run0 : Option (Grid 12) := box30597_15_gram5_run0Rows.map Grid.ofRows
private theorem box30597_15_gram5_run0_eq : (box30597_15_gram4_left.bind (run row30597Orientation.signs 13 0xa26595415320a675a475427564525471a7513270715270525021)) = box30597_15_gram5_run0 := by decide +kernel

private theorem box30597_15_gram5_run : box30597_15_gram4_left.bind (run row30597Orientation.signs 13 0xa26595415320a675a475427564525471a7513270715270525021) = box30597_15_gram5_run0 :=
  box30597_15_gram5_run0_eq

private def box30597_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram5_run0 0 0 1 10 (107685147332460) false).map Grid.toRows)
private def box30597_15_gram5_left : Option (Grid 12) := box30597_15_gram5_leftRows.map Grid.ofRows
private theorem box30597_15_gram5_left_eq : splitChild? row30597Orientation.signs box30597_15_gram5_run0 0 0 1 10 (107685147332460) false = box30597_15_gram5_left := by decide +kernel

private def box30597_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram5_run0 0 0 1 10 (107685147332460) true).map Grid.toRows)
private def box30597_15_gram5_right : Option (Grid 12) := box30597_15_gram5_rightRows.map Grid.ofRows
private theorem box30597_15_gram5_right_eq : splitChild? row30597Orientation.signs box30597_15_gram5_run0 0 0 1 10 (107685147332460) true = box30597_15_gram5_right := by decide +kernel

private def box30597_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram5_left.bind (run row30597Orientation.signs 32 0xa0b6b0a6a675b094b4a26052a4714071a061a7519041502191b742a7b2a6b1a661a5a675a475a17561752175b765a26597b4b7a2b5a2b4a2715270526052a4715471a751502142a740a7b5a6b2a671a521a5a675a275a471a751a051))).map Grid.toRows)
private def box30597_15_gram6_run0 : Option (Grid 12) := box30597_15_gram6_run0Rows.map Grid.ofRows
private theorem box30597_15_gram6_run0_eq : (box30597_15_gram5_left.bind (run row30597Orientation.signs 32 0xa0b6b0a6a675b094b4a26052a4714071a061a7519041502191b742a7b2a6b1a661a5a675a475a17561752175b765a26597b4b7a2b5a2b4a2715270526052a4715471a751502142a740a7b5a6b2a671a521a5a675a275a471a751a051)) = box30597_15_gram6_run0 := by decide +kernel

private def box30597_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram6_run0.bind (run row30597Orientation.signs 14 0xa0b6b0a6a675b094b4a26052a4714071a061a7519041502191b742a7))).map Grid.toRows)
private def box30597_15_gram6_run32 : Option (Grid 12) := box30597_15_gram6_run32Rows.map Grid.ofRows
private theorem box30597_15_gram6_run32_eq : (box30597_15_gram6_run0.bind (run row30597Orientation.signs 14 0xa0b6b0a6a675b094b4a26052a4714071a061a7519041502191b742a7)) = box30597_15_gram6_run32 := by decide +kernel

private theorem box30597_15_gram6_run : box30597_15_gram5_left.bind (run row30597Orientation.signs 46 0xa0b6b0a6a675b094b4a26052a4714071a061a7519041502191b742a7b2a6b1a661a5a675a475a17561752175b765a26597b4b7a2b5a2b4a2715270526052a4715471a751502142a740a7b5a6b2a671a521a5a675a275a471a751a051) = box30597_15_gram6_run32 :=
  run_from_eq row30597Orientation.signs 32 14 0xa0b6b0a6a675b094b4a26052a4714071a061a7519041502191b742a7b2a6b1a661a5a675a475a17561752175b765a26597b4b7a2b5a2b4a2715270526052a4715471a751502142a740a7b5a6b2a671a521a5a675a275a471a751a051 box30597_15_gram6_run0_eq (box30597_15_gram6_run32_eq)

def box30597_15_gram6 : Tree 12 := .close 46 0xa0b6b0a6a675b094b4a26052a4714071a061a7519041502191b742a7b2a6b1a661a5a675a475a17561752175b765a26597b4b7a2b5a2b4a2715270526052a4715471a751502142a740a7b5a6b2a671a521a5a675a275a471a751a051
private theorem box30597_15_gram6_checked : box30597_15_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram6_run (by decide +kernel)

private def box30597_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram5_right.bind (run row30597Orientation.signs 3 0xb4a2b1a2a471))).map Grid.toRows)
private def box30597_15_gram7_run0 : Option (Grid 12) := box30597_15_gram7_run0Rows.map Grid.ofRows
private theorem box30597_15_gram7_run0_eq : (box30597_15_gram5_right.bind (run row30597Orientation.signs 3 0xb4a2b1a2a471)) = box30597_15_gram7_run0 := by decide +kernel

private theorem box30597_15_gram7_run : box30597_15_gram5_right.bind (run row30597Orientation.signs 3 0xb4a2b1a2a471) = box30597_15_gram7_run0 :=
  box30597_15_gram7_run0_eq

private def box30597_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram7_run0 0 0 1 2 (137447893430638) false).map Grid.toRows)
private def box30597_15_gram7_left : Option (Grid 12) := box30597_15_gram7_leftRows.map Grid.ofRows
private theorem box30597_15_gram7_left_eq : splitChild? row30597Orientation.signs box30597_15_gram7_run0 0 0 1 2 (137447893430638) false = box30597_15_gram7_left := by decide +kernel

private def box30597_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram7_run0 0 0 1 2 (137447893430638) true).map Grid.toRows)
private def box30597_15_gram7_right : Option (Grid 12) := box30597_15_gram7_rightRows.map Grid.ofRows
private theorem box30597_15_gram7_right_eq : splitChild? row30597Orientation.signs box30597_15_gram7_run0 0 0 1 2 (137447893430638) true = box30597_15_gram7_right := by decide +kernel

private def box30597_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram7_left.bind (run row30597Orientation.signs 26 0x40b990b7b0a6a675907597b4b09495749764b7a2b4a2a47164714071b761b261a061a7514075b1a27152615270526052a2515021))).map Grid.toRows)
private def box30597_15_gram8_run0 : Option (Grid 12) := box30597_15_gram8_run0Rows.map Grid.ofRows
private theorem box30597_15_gram8_run0_eq : (box30597_15_gram7_left.bind (run row30597Orientation.signs 26 0x40b990b7b0a6a675907597b4b09495749764b7a2b4a2a47164714071b761b261a061a7514075b1a27152615270526052a2515021)) = box30597_15_gram8_run0 := by decide +kernel

private theorem box30597_15_gram8_run : box30597_15_gram7_left.bind (run row30597Orientation.signs 26 0x40b990b7b0a6a675907597b4b09495749764b7a2b4a2a47164714071b761b261a061a7514075b1a27152615270526052a2515021) = box30597_15_gram8_run0 :=
  box30597_15_gram8_run0_eq

def box30597_15_gram8 : Tree 12 := .close 26 0x40b990b7b0a6a675907597b4b09495749764b7a2b4a2a47164714071b761b261a061a7514075b1a27152615270526052a2515021
private theorem box30597_15_gram8_checked : box30597_15_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram8_run (by decide +kernel)

private def box30597_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram7_right.bind (run row30597Orientation.signs 32 0xa0b6b093b3619041637091b797647354b7615370312064757354b1a25471407132706350534043b940a7b0a671526152705260524052a051b321502131203210))).map Grid.toRows)
private def box30597_15_gram9_run0 : Option (Grid 12) := box30597_15_gram9_run0Rows.map Grid.ofRows
private theorem box30597_15_gram9_run0_eq : (box30597_15_gram7_right.bind (run row30597Orientation.signs 32 0xa0b6b093b3619041637091b797647354b7615370312064757354b1a25471407132706350534043b940a7b0a671526152705260524052a051b321502131203210)) = box30597_15_gram9_run0 := by decide +kernel

private theorem box30597_15_gram9_run : box30597_15_gram7_right.bind (run row30597Orientation.signs 32 0xa0b6b093b3619041637091b797647354b7615370312064757354b1a25471407132706350534043b940a7b0a671526152705260524052a051b321502131203210) = box30597_15_gram9_run0 :=
  box30597_15_gram9_run0_eq

def box30597_15_gram9 : Tree 12 := .close 32 0xa0b6b093b3619041637091b797647354b7615370312064757354b1a25471407132706350534043b940a7b0a671526152705260524052a051b321502131203210
private theorem box30597_15_gram9_checked : box30597_15_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram9_run (by decide +kernel)

def box30597_15_gram7 : Tree 12 := .split 3 0xb4a2b1a2a471 1 2 (137447893430638) box30597_15_gram8 box30597_15_gram9
private theorem box30597_15_gram7_checked : box30597_15_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram7_run box30597_15_gram7_left_eq box30597_15_gram7_right_eq box30597_15_gram8_checked box30597_15_gram9_checked

def box30597_15_gram5 : Tree 12 := .split 13 0xa26595415320a675a475427564525471a7513270715270525021 1 10 (107685147332460) box30597_15_gram6 box30597_15_gram7
private theorem box30597_15_gram5_checked : box30597_15_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram5_run box30597_15_gram5_left_eq box30597_15_gram5_right_eq box30597_15_gram6_checked box30597_15_gram7_checked

private def box30597_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram4_right.bind (run row30597Orientation.signs 12 0xa265a451a6755471a7515310b06271526052502131203210))).map Grid.toRows)
private def box30597_15_gram10_run0 : Option (Grid 12) := box30597_15_gram10_run0Rows.map Grid.ofRows
private theorem box30597_15_gram10_run0_eq : (box30597_15_gram4_right.bind (run row30597Orientation.signs 12 0xa265a451a6755471a7515310b06271526052502131203210)) = box30597_15_gram10_run0 := by decide +kernel

private theorem box30597_15_gram10_run : box30597_15_gram4_right.bind (run row30597Orientation.signs 12 0xa265a451a6755471a7515310b06271526052502131203210) = box30597_15_gram10_run0 :=
  box30597_15_gram10_run0_eq

private def box30597_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram10_run0 0 0 1 10 (101943579219565) false).map Grid.toRows)
private def box30597_15_gram10_left : Option (Grid 12) := box30597_15_gram10_leftRows.map Grid.ofRows
private theorem box30597_15_gram10_left_eq : splitChild? row30597Orientation.signs box30597_15_gram10_run0 0 0 1 10 (101943579219565) false = box30597_15_gram10_left := by decide +kernel

private def box30597_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram10_run0 0 0 1 10 (101943579219565) true).map Grid.toRows)
private def box30597_15_gram10_right : Option (Grid 12) := box30597_15_gram10_rightRows.map Grid.ofRows
private theorem box30597_15_gram10_right_eq : splitChild? row30597Orientation.signs box30597_15_gram10_run0 0 0 1 10 (101943579219565) true = box30597_15_gram10_right := by decide +kernel

private def box30597_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram10_left.bind (run row30597Orientation.signs 31 0x735453707354537073545370735453707354537073545370735453707354537073545370705250616175a2655471a75171a561a5a675734242a1a751a451))).map Grid.toRows)
private def box30597_15_gram11_run0 : Option (Grid 12) := box30597_15_gram11_run0Rows.map Grid.ofRows
private theorem box30597_15_gram11_run0_eq : (box30597_15_gram10_left.bind (run row30597Orientation.signs 31 0x735453707354537073545370735453707354537073545370735453707354537073545370705250616175a2655471a75171a561a5a675734242a1a751a451)) = box30597_15_gram11_run0 := by decide +kernel

private theorem box30597_15_gram11_run : box30597_15_gram10_left.bind (run row30597Orientation.signs 31 0x735453707354537073545370735453707354537073545370735453707354537073545370705250616175a2655471a75171a561a5a675734242a1a751a451) = box30597_15_gram11_run0 :=
  box30597_15_gram11_run0_eq

private def box30597_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram11_run0 0 0 1 2 (156554261022470) false).map Grid.toRows)
private def box30597_15_gram11_left : Option (Grid 12) := box30597_15_gram11_leftRows.map Grid.ofRows
private theorem box30597_15_gram11_left_eq : splitChild? row30597Orientation.signs box30597_15_gram11_run0 0 0 1 2 (156554261022470) false = box30597_15_gram11_left := by decide +kernel

private def box30597_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram11_run0 0 0 1 2 (156554261022470) true).map Grid.toRows)
private def box30597_15_gram11_right : Option (Grid 12) := box30597_15_gram11_rightRows.map Grid.ofRows
private theorem box30597_15_gram11_right_eq : splitChild? row30597Orientation.signs box30597_15_gram11_run0 0 0 1 2 (156554261022470) true = box30597_15_gram11_right := by decide +kernel

private def box30597_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram11_left.bind (run row30597Orientation.signs 32 0xa083806363a1867163718061312063ba32ba31a7b2a681a57385b3758175a265a370537073a885a7b5a6a67573545471b761a061a751537061a5a175b1a271526152705260525021))).map Grid.toRows)
private def box30597_15_gram12_run0 : Option (Grid 12) := box30597_15_gram12_run0Rows.map Grid.ofRows
private theorem box30597_15_gram12_run0_eq : (box30597_15_gram11_left.bind (run row30597Orientation.signs 32 0xa083806363a1867163718061312063ba32ba31a7b2a681a57385b3758175a265a370537073a885a7b5a6a67573545471b761a061a751537061a5a175b1a271526152705260525021)) = box30597_15_gram12_run0 := by decide +kernel

private def box30597_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram12_run0.bind (run row30597Orientation.signs 4 0xa083806363a18671))).map Grid.toRows)
private def box30597_15_gram12_run32 : Option (Grid 12) := box30597_15_gram12_run32Rows.map Grid.ofRows
private theorem box30597_15_gram12_run32_eq : (box30597_15_gram12_run0.bind (run row30597Orientation.signs 4 0xa083806363a18671)) = box30597_15_gram12_run32 := by decide +kernel

private theorem box30597_15_gram12_run : box30597_15_gram11_left.bind (run row30597Orientation.signs 36 0xa083806363a1867163718061312063ba32ba31a7b2a681a57385b3758175a265a370537073a885a7b5a6a67573545471b761a061a751537061a5a175b1a271526152705260525021) = box30597_15_gram12_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0xa083806363a1867163718061312063ba32ba31a7b2a681a57385b3758175a265a370537073a885a7b5a6a67573545471b761a061a751537061a5a175b1a271526152705260525021 box30597_15_gram12_run0_eq (box30597_15_gram12_run32_eq)

def box30597_15_gram12 : Tree 12 := .close 36 0xa083806363a1867163718061312063ba32ba31a7b2a681a57385b3758175a265a370537073a885a7b5a6a67573545471b761a061a751537061a5a175b1a271526152705260525021
private theorem box30597_15_gram12_checked : box30597_15_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram12_run (by decide +kernel)

private def box30597_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram11_right.bind (run row30597Orientation.signs 32 0xa7307320321031a7735473a1a37053703160634063baa675647573545471b371637143714071b761a061a7517341a37053703170a0657354b1a271526152705260524051a0215021537063203120))).map Grid.toRows)
private def box30597_15_gram13_run0 : Option (Grid 12) := box30597_15_gram13_run0Rows.map Grid.ofRows
private theorem box30597_15_gram13_run0_eq : (box30597_15_gram11_right.bind (run row30597Orientation.signs 32 0xa7307320321031a7735473a1a37053703160634063baa675647573545471b371637143714071b761a061a7517341a37053703170a0657354b1a271526152705260524051a0215021537063203120)) = box30597_15_gram13_run0 := by decide +kernel

private def box30597_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram13_run0.bind (run row30597Orientation.signs 7 0xa7307320321031a7735473a1a370))).map Grid.toRows)
private def box30597_15_gram13_run32 : Option (Grid 12) := box30597_15_gram13_run32Rows.map Grid.ofRows
private theorem box30597_15_gram13_run32_eq : (box30597_15_gram13_run0.bind (run row30597Orientation.signs 7 0xa7307320321031a7735473a1a370)) = box30597_15_gram13_run32 := by decide +kernel

private theorem box30597_15_gram13_run : box30597_15_gram11_right.bind (run row30597Orientation.signs 39 0xa7307320321031a7735473a1a37053703160634063baa675647573545471b371637143714071b761a061a7517341a37053703170a0657354b1a271526152705260524051a0215021537063203120) = box30597_15_gram13_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0xa7307320321031a7735473a1a37053703160634063baa675647573545471b371637143714071b761a061a7517341a37053703170a0657354b1a271526152705260524051a0215021537063203120 box30597_15_gram13_run0_eq (box30597_15_gram13_run32_eq)

def box30597_15_gram13 : Tree 12 := .close 39 0xa7307320321031a7735473a1a37053703160634063baa675647573545471b371637143714071b761a061a7517341a37053703170a0657354b1a271526152705260524051a0215021537063203120
private theorem box30597_15_gram13_checked : box30597_15_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram13_run (by decide +kernel)

def box30597_15_gram11 : Tree 12 := .split 31 0x735453707354537073545370735453707354537073545370735453707354537073545370705250616175a2655471a75171a561a5a675734242a1a751a451 1 2 (156554261022470) box30597_15_gram12 box30597_15_gram13
private theorem box30597_15_gram11_checked : box30597_15_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram11_run box30597_15_gram11_left_eq box30597_15_gram11_right_eq box30597_15_gram12_checked box30597_15_gram13_checked

private theorem box30597_15_gram14_run : box30597_15_gram10_right.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram10_right :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram10_right

private def box30597_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram10_right 0 0 1 2 (156554261022470) false).map Grid.toRows)
private def box30597_15_gram14_left : Option (Grid 12) := box30597_15_gram14_leftRows.map Grid.ofRows
private theorem box30597_15_gram14_left_eq : splitChild? row30597Orientation.signs box30597_15_gram10_right 0 0 1 2 (156554261022470) false = box30597_15_gram14_left := by decide +kernel

private def box30597_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram10_right 0 0 1 2 (156554261022470) true).map Grid.toRows)
private def box30597_15_gram14_right : Option (Grid 12) := box30597_15_gram14_rightRows.map Grid.ofRows
private theorem box30597_15_gram14_right_eq : splitChild? row30597Orientation.signs box30597_15_gram10_right 0 0 1 2 (156554261022470) true = box30597_15_gram14_right := by decide +kernel

private def box30597_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram14_left.bind (run row30597Orientation.signs 32 0xa210a0b6b093a0739043b3714371736173414031316063b1b371316063ba7354b371b761a370637053707354b1a25370a2657354a061635153703170a67573545471a7515370732071526152705260525021))).map Grid.toRows)
private def box30597_15_gram15_run0 : Option (Grid 12) := box30597_15_gram15_run0Rows.map Grid.ofRows
private theorem box30597_15_gram15_run0_eq : (box30597_15_gram14_left.bind (run row30597Orientation.signs 32 0xa210a0b6b093a0739043b3714371736173414031316063b1b371316063ba7354b371b761a370637053707354b1a25370a2657354a061635153703170a67573545471a7515370732071526152705260525021)) = box30597_15_gram15_run0 := by decide +kernel

private def box30597_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram15_run0.bind (run row30597Orientation.signs 9 0xa210a0b6b093a0739043b371437173617341))).map Grid.toRows)
private def box30597_15_gram15_run32 : Option (Grid 12) := box30597_15_gram15_run32Rows.map Grid.ofRows
private theorem box30597_15_gram15_run32_eq : (box30597_15_gram15_run0.bind (run row30597Orientation.signs 9 0xa210a0b6b093a0739043b371437173617341)) = box30597_15_gram15_run32 := by decide +kernel

private theorem box30597_15_gram15_run : box30597_15_gram14_left.bind (run row30597Orientation.signs 41 0xa210a0b6b093a0739043b3714371736173414031316063b1b371316063ba7354b371b761a370637053707354b1a25370a2657354a061635153703170a67573545471a7515370732071526152705260525021) = box30597_15_gram15_run32 :=
  run_from_eq row30597Orientation.signs 32 9 0xa210a0b6b093a0739043b3714371736173414031316063b1b371316063ba7354b371b761a370637053707354b1a25370a2657354a061635153703170a67573545471a7515370732071526152705260525021 box30597_15_gram15_run0_eq (box30597_15_gram15_run32_eq)

def box30597_15_gram15 : Tree 12 := .close 41 0xa210a0b6b093a0739043b3714371736173414031316063b1b371316063ba7354b371b761a370637053707354b1a25370a2657354a061635153703170a67573545471a7515370732071526152705260525021
private theorem box30597_15_gram15_checked : box30597_15_gram15.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram15_run (by decide +kernel)

private def box30597_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram14_right.bind (run row30597Orientation.signs 32 0x70b670a3b093904373a1b371a37143717361b06173414031316063b1b3613160634063bab3716371437163514051a3703170a6757354647154714071b761a061a7515370b1a27152615270526052734242a1a05150213210))).map Grid.toRows)
private def box30597_15_gram16_run0 : Option (Grid 12) := box30597_15_gram16_run0Rows.map Grid.ofRows
private theorem box30597_15_gram16_run0_eq : (box30597_15_gram14_right.bind (run row30597Orientation.signs 32 0x70b670a3b093904373a1b371a37143717361b06173414031316063b1b3613160634063bab3716371437163514051a3703170a6757354647154714071b761a061a7515370b1a27152615270526052734242a1a05150213210)) = box30597_15_gram16_run0 := by decide +kernel

private def box30597_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram16_run0.bind (run row30597Orientation.signs 12 0x70b670a3b093904373a1b371a37143717361b06173414031))).map Grid.toRows)
private def box30597_15_gram16_run32 : Option (Grid 12) := box30597_15_gram16_run32Rows.map Grid.ofRows
private theorem box30597_15_gram16_run32_eq : (box30597_15_gram16_run0.bind (run row30597Orientation.signs 12 0x70b670a3b093904373a1b371a37143717361b06173414031)) = box30597_15_gram16_run32 := by decide +kernel

private theorem box30597_15_gram16_run : box30597_15_gram14_right.bind (run row30597Orientation.signs 44 0x70b670a3b093904373a1b371a37143717361b06173414031316063b1b3613160634063bab3716371437163514051a3703170a6757354647154714071b761a061a7515370b1a27152615270526052734242a1a05150213210) = box30597_15_gram16_run32 :=
  run_from_eq row30597Orientation.signs 32 12 0x70b670a3b093904373a1b371a37143717361b06173414031316063b1b3613160634063bab3716371437163514051a3703170a6757354647154714071b761a061a7515370b1a27152615270526052734242a1a05150213210 box30597_15_gram16_run0_eq (box30597_15_gram16_run32_eq)

def box30597_15_gram16 : Tree 12 := .close 44 0x70b670a3b093904373a1b371a37143717361b06173414031316063b1b3613160634063bab3716371437163514051a3703170a6757354647154714071b761a061a7515370b1a27152615270526052734242a1a05150213210
private theorem box30597_15_gram16_checked : box30597_15_gram16.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram16_run (by decide +kernel)

def box30597_15_gram14 : Tree 12 := .split 0 0x0 1 2 (156554261022470) box30597_15_gram15 box30597_15_gram16
private theorem box30597_15_gram14_checked : box30597_15_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram14_run box30597_15_gram14_left_eq box30597_15_gram14_right_eq box30597_15_gram15_checked box30597_15_gram16_checked

def box30597_15_gram10 : Tree 12 := .split 12 0xa265a451a6755471a7515310b06271526052502131203210 1 10 (101943579219565) box30597_15_gram11 box30597_15_gram14
private theorem box30597_15_gram10_checked : box30597_15_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram10_run box30597_15_gram10_left_eq box30597_15_gram10_right_eq box30597_15_gram11_checked box30597_15_gram14_checked

def box30597_15_gram4 : Tree 12 := .split 3 0x217571a5a621 1 2 (147001077226554) box30597_15_gram5 box30597_15_gram10
theorem box30597_15_gram4_checked : box30597_15_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram4_run box30597_15_gram4_left_eq box30597_15_gram4_right_eq box30597_15_gram5_checked box30597_15_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
