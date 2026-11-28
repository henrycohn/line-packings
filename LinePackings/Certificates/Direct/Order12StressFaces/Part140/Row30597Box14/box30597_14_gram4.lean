module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

/-! # Gram checks for row 30597 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a621))).map Grid.toRows)
private def box30597_14_gram4_run0 : Option (Grid 12) := box30597_14_gram4_run0Rows.map Grid.ofRows
private theorem box30597_14_gram4_run0_eq : (box30597_14_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a621)) = box30597_14_gram4_run0 := by decide +kernel

private theorem box30597_14_gram4_run : box30597_14_gram3_left.bind (run row30597Orientation.signs 3 0x217571a5a621) = box30597_14_gram4_run0 :=
  box30597_14_gram4_run0_eq

private def box30597_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram4_run0 0 0 1 2 (147590213641519) false).map Grid.toRows)
private def box30597_14_gram4_left : Option (Grid 12) := box30597_14_gram4_leftRows.map Grid.ofRows
private theorem box30597_14_gram4_left_eq : splitChild? row30597Orientation.signs box30597_14_gram4_run0 0 0 1 2 (147590213641519) false = box30597_14_gram4_left := by decide +kernel

private def box30597_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram4_run0 0 0 1 2 (147590213641519) true).map Grid.toRows)
private def box30597_14_gram4_right : Option (Grid 12) := box30597_14_gram4_rightRows.map Grid.ofRows
private theorem box30597_14_gram4_right_eq : splitChild? row30597Orientation.signs box30597_14_gram4_run0 0 0 1 2 (147590213641519) true = box30597_14_gram4_right := by decide +kernel

private def box30597_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram4_left.bind (run row30597Orientation.signs 14 0x73545370a26573545320a675a47564525471a7513270715270525021))).map Grid.toRows)
private def box30597_14_gram5_run0 : Option (Grid 12) := box30597_14_gram5_run0Rows.map Grid.ofRows
private theorem box30597_14_gram5_run0_eq : (box30597_14_gram4_left.bind (run row30597Orientation.signs 14 0x73545370a26573545320a675a47564525471a7513270715270525021)) = box30597_14_gram5_run0 := by decide +kernel

private theorem box30597_14_gram5_run : box30597_14_gram4_left.bind (run row30597Orientation.signs 14 0x73545370a26573545320a675a47564525471a7513270715270525021) = box30597_14_gram5_run0 :=
  box30597_14_gram5_run0_eq

private def box30597_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram5_run0 0 0 1 2 (137706632113252) false).map Grid.toRows)
private def box30597_14_gram5_left : Option (Grid 12) := box30597_14_gram5_leftRows.map Grid.ofRows
private theorem box30597_14_gram5_left_eq : splitChild? row30597Orientation.signs box30597_14_gram5_run0 0 0 1 2 (137706632113252) false = box30597_14_gram5_left := by decide +kernel

private def box30597_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram5_run0 0 0 1 2 (137706632113252) true).map Grid.toRows)
private def box30597_14_gram5_right : Option (Grid 12) := box30597_14_gram5_rightRows.map Grid.ofRows
private theorem box30597_14_gram5_right_eq : splitChild? row30597Orientation.signs box30597_14_gram5_run0 0 0 1 2 (137706632113252) true = box30597_14_gram5_right := by decide +kernel

private def box30597_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram5_left.bind (run row30597Orientation.signs 32 0xb093b0619041b370b760b16073a891b7b1a6b0a6a67597b4b0947354b7a2b4a2b1a2a47154714071a061a751a251a0515370a17540757354715261527052605250215370))).map Grid.toRows)
private def box30597_14_gram6_run0 : Option (Grid 12) := box30597_14_gram6_run0Rows.map Grid.ofRows
private theorem box30597_14_gram6_run0_eq : (box30597_14_gram5_left.bind (run row30597Orientation.signs 32 0xb093b0619041b370b760b16073a891b7b1a6b0a6a67597b4b0947354b7a2b4a2b1a2a47154714071a061a751a251a0515370a17540757354715261527052605250215370)) = box30597_14_gram6_run0 := by decide +kernel

private def box30597_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram6_run0.bind (run row30597Orientation.signs 2 0xb093b061))).map Grid.toRows)
private def box30597_14_gram6_run32 : Option (Grid 12) := box30597_14_gram6_run32Rows.map Grid.ofRows
private theorem box30597_14_gram6_run32_eq : (box30597_14_gram6_run0.bind (run row30597Orientation.signs 2 0xb093b061)) = box30597_14_gram6_run32 := by decide +kernel

private theorem box30597_14_gram6_run : box30597_14_gram5_left.bind (run row30597Orientation.signs 34 0xb093b0619041b370b760b16073a891b7b1a6b0a6a67597b4b0947354b7a2b4a2b1a2a47154714071a061a751a251a0515370a17540757354715261527052605250215370) = box30597_14_gram6_run32 :=
  run_from_eq row30597Orientation.signs 32 2 0xb093b0619041b370b760b16073a891b7b1a6b0a6a67597b4b0947354b7a2b4a2b1a2a47154714071a061a751a251a0515370a17540757354715261527052605250215370 box30597_14_gram6_run0_eq (box30597_14_gram6_run32_eq)

def box30597_14_gram6 : Tree 12 := .close 34 0xb093b0619041b370b760b16073a891b7b1a6b0a6a67597b4b0947354b7a2b4a2b1a2a47154714071a061a751a251a0515370a17540757354715261527052605250215370
private theorem box30597_14_gram6_checked : box30597_14_gram6.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram6_run (by decide +kernel)

private def box30597_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram5_right.bind (run row30597Orientation.signs 32 0xa0b6b093b3619041637063ba91b797647354b371b761a37053706350534031204076a675647543757354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370))).map Grid.toRows)
private def box30597_14_gram7_run0 : Option (Grid 12) := box30597_14_gram7_run0Rows.map Grid.ofRows
private theorem box30597_14_gram7_run0_eq : (box30597_14_gram5_right.bind (run row30597Orientation.signs 32 0xa0b6b093b3619041637063ba91b797647354b371b761a37053706350534031204076a675647543757354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370)) = box30597_14_gram7_run0 := by decide +kernel

private def box30597_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram7_run0.bind (run row30597Orientation.signs 7 0xa0b6b093b3619041637063ba91b7))).map Grid.toRows)
private def box30597_14_gram7_run32 : Option (Grid 12) := box30597_14_gram7_run32Rows.map Grid.ofRows
private theorem box30597_14_gram7_run32_eq : (box30597_14_gram7_run0.bind (run row30597Orientation.signs 7 0xa0b6b093b3619041637063ba91b7)) = box30597_14_gram7_run32 := by decide +kernel

private theorem box30597_14_gram7_run : box30597_14_gram5_right.bind (run row30597Orientation.signs 39 0xa0b6b093b3619041637063ba91b797647354b371b761a37053706350534031204076a675647543757354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370) = box30597_14_gram7_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0xa0b6b093b3619041637063ba91b797647354b371b761a37053706350534031204076a675647543757354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370 box30597_14_gram7_run0_eq (box30597_14_gram7_run32_eq)

def box30597_14_gram7 : Tree 12 := .close 39 0xa0b6b093b3619041637063ba91b797647354b371b761a37053706350534031204076a675647543757354b1a254714071a061a75153703270b0a6a175407573547152615270526052a02150215370
private theorem box30597_14_gram7_checked : box30597_14_gram7.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram7_run (by decide +kernel)

def box30597_14_gram5 : Tree 12 := .split 14 0x73545370a26573545320a675a47564525471a7513270715270525021 1 2 (137706632113252) box30597_14_gram6 box30597_14_gram7
private theorem box30597_14_gram5_checked : box30597_14_gram5.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram5_run box30597_14_gram5_left_eq box30597_14_gram5_right_eq box30597_14_gram6_checked box30597_14_gram7_checked

private def box30597_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram4_right.bind (run row30597Orientation.signs 13 0xa265a451a6755471a7515310b062715270526052502131203210))).map Grid.toRows)
private def box30597_14_gram8_run0 : Option (Grid 12) := box30597_14_gram8_run0Rows.map Grid.ofRows
private theorem box30597_14_gram8_run0_eq : (box30597_14_gram4_right.bind (run row30597Orientation.signs 13 0xa265a451a6755471a7515310b062715270526052502131203210)) = box30597_14_gram8_run0 := by decide +kernel

private theorem box30597_14_gram8_run : box30597_14_gram4_right.bind (run row30597Orientation.signs 13 0xa265a451a6755471a7515310b062715270526052502131203210) = box30597_14_gram8_run0 :=
  box30597_14_gram8_run0_eq

private def box30597_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram8_run0 0 0 1 10 (98630228011467) false).map Grid.toRows)
private def box30597_14_gram8_left : Option (Grid 12) := box30597_14_gram8_leftRows.map Grid.ofRows
private theorem box30597_14_gram8_left_eq : splitChild? row30597Orientation.signs box30597_14_gram8_run0 0 0 1 10 (98630228011467) false = box30597_14_gram8_left := by decide +kernel

private def box30597_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram8_run0 0 0 1 10 (98630228011467) true).map Grid.toRows)
private def box30597_14_gram8_right : Option (Grid 12) := box30597_14_gram8_rightRows.map Grid.ofRows
private theorem box30597_14_gram8_right_eq : splitChild? row30597Orientation.signs box30597_14_gram8_run0 0 0 1 10 (98630228011467) true = box30597_14_gram8_right := by decide +kernel

private def box30597_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram8_left.bind (run row30597Orientation.signs 32 0x735453707354537073545370735453707354537073545370735453707354537073545370a265735470525061a451537085a7a675617573545471a751537071a561a5734242a1a451))).map Grid.toRows)
private def box30597_14_gram9_run0 : Option (Grid 12) := box30597_14_gram9_run0Rows.map Grid.ofRows
private theorem box30597_14_gram9_run0_eq : (box30597_14_gram8_left.bind (run row30597Orientation.signs 32 0x735453707354537073545370735453707354537073545370735453707354537073545370a265735470525061a451537085a7a675617573545471a751537071a561a5734242a1a451)) = box30597_14_gram9_run0 := by decide +kernel

private def box30597_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram9_run0.bind (run row30597Orientation.signs 4 0x7354537073545370))).map Grid.toRows)
private def box30597_14_gram9_run32 : Option (Grid 12) := box30597_14_gram9_run32Rows.map Grid.ofRows
private theorem box30597_14_gram9_run32_eq : (box30597_14_gram9_run0.bind (run row30597Orientation.signs 4 0x7354537073545370)) = box30597_14_gram9_run32 := by decide +kernel

private theorem box30597_14_gram9_run : box30597_14_gram8_left.bind (run row30597Orientation.signs 36 0x735453707354537073545370735453707354537073545370735453707354537073545370a265735470525061a451537085a7a675617573545471a751537071a561a5734242a1a451) = box30597_14_gram9_run32 :=
  run_from_eq row30597Orientation.signs 32 4 0x735453707354537073545370735453707354537073545370735453707354537073545370a265735470525061a451537085a7a675617573545471a751537071a561a5734242a1a451 box30597_14_gram9_run0_eq (box30597_14_gram9_run32_eq)

private def box30597_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram9_run32 0 0 1 2 (157473795169786) false).map Grid.toRows)
private def box30597_14_gram9_left : Option (Grid 12) := box30597_14_gram9_leftRows.map Grid.ofRows
private theorem box30597_14_gram9_left_eq : splitChild? row30597Orientation.signs box30597_14_gram9_run32 0 0 1 2 (157473795169786) false = box30597_14_gram9_left := by decide +kernel

private def box30597_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram9_run32 0 0 1 2 (157473795169786) true).map Grid.toRows)
private def box30597_14_gram9_right : Option (Grid 12) := box30597_14_gram9_rightRows.map Grid.ofRows
private theorem box30597_14_gram9_right_eq : splitChild? row30597Orientation.signs box30597_14_gram9_run32 0 0 1 2 (157473795169786) true = box30597_14_gram9_right := by decide +kernel

private def box30597_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram9_left.bind (run row30597Orientation.signs 32 0xa04343a240a2a342a432a03243a142a132a1a3717341a43173a07360a4303120321063ba32ba43b931a7b2a67385a265b4a242a1a471b371b761a45163514051a3705370317073a885a7b2a6b1a6a6757354b1a254714071a061a751a651537061a5a175a0657354715261527052605250215370))).map Grid.toRows)
private def box30597_14_gram10_run0 : Option (Grid 12) := box30597_14_gram10_run0Rows.map Grid.ofRows
private theorem box30597_14_gram10_run0_eq : (box30597_14_gram9_left.bind (run row30597Orientation.signs 32 0xa04343a240a2a342a432a03243a142a132a1a3717341a43173a07360a4303120321063ba32ba43b931a7b2a67385a265b4a242a1a471b371b761a45163514051a3705370317073a885a7b2a6b1a6a6757354b1a254714071a061a751a651537061a5a175a0657354715261527052605250215370)) = box30597_14_gram10_run0 := by decide +kernel

private def box30597_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram10_run0.bind (run row30597Orientation.signs 26 0xa04343a240a2a342a432a03243a142a132a1a3717341a43173a07360a4303120321063ba32ba43b931a7b2a67385a265b4a242a1))).map Grid.toRows)
private def box30597_14_gram10_run32 : Option (Grid 12) := box30597_14_gram10_run32Rows.map Grid.ofRows
private theorem box30597_14_gram10_run32_eq : (box30597_14_gram10_run0.bind (run row30597Orientation.signs 26 0xa04343a240a2a342a432a03243a142a132a1a3717341a43173a07360a4303120321063ba32ba43b931a7b2a67385a265b4a242a1)) = box30597_14_gram10_run32 := by decide +kernel

private theorem box30597_14_gram10_run : box30597_14_gram9_left.bind (run row30597Orientation.signs 58 0xa04343a240a2a342a432a03243a142a132a1a3717341a43173a07360a4303120321063ba32ba43b931a7b2a67385a265b4a242a1a471b371b761a45163514051a3705370317073a885a7b2a6b1a6a6757354b1a254714071a061a751a651537061a5a175a0657354715261527052605250215370) = box30597_14_gram10_run32 :=
  run_from_eq row30597Orientation.signs 32 26 0xa04343a240a2a342a432a03243a142a132a1a3717341a43173a07360a4303120321063ba32ba43b931a7b2a67385a265b4a242a1a471b371b761a45163514051a3705370317073a885a7b2a6b1a6a6757354b1a254714071a061a751a651537061a5a175a0657354715261527052605250215370 box30597_14_gram10_run0_eq (box30597_14_gram10_run32_eq)

def box30597_14_gram10 : Tree 12 := .close 58 0xa04343a240a2a342a432a03243a142a132a1a3717341a43173a07360a4303120321063ba32ba43b931a7b2a67385a265b4a242a1a471b371b761a45163514051a3705370317073a885a7b2a6b1a6a6757354b1a254714071a061a751a651537061a5a175a0657354715261527052605250215370
private theorem box30597_14_gram10_checked : box30597_14_gram10.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram10_run (by decide +kernel)

private def box30597_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram9_right.bind (run row30597Orientation.signs 32 0x807580a370a3a083806373a163a17341a3703160634063ba85a731a7a6756475735486715471b371637143714071b761a0618061a7517341a370537031706320312081756175a065b1a27152615270526052734242a14051a02150213210))).map Grid.toRows)
private def box30597_14_gram11_run0 : Option (Grid 12) := box30597_14_gram11_run0Rows.map Grid.ofRows
private theorem box30597_14_gram11_run0_eq : (box30597_14_gram9_right.bind (run row30597Orientation.signs 32 0x807580a370a3a083806373a163a17341a3703160634063ba85a731a7a6756475735486715471b371637143714071b761a0618061a7517341a370537031706320312081756175a065b1a27152615270526052734242a14051a02150213210)) = box30597_14_gram11_run0 := by decide +kernel

private def box30597_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram11_run0.bind (run row30597Orientation.signs 15 0x807580a370a3a083806373a163a17341a3703160634063ba85a731a7a675))).map Grid.toRows)
private def box30597_14_gram11_run32 : Option (Grid 12) := box30597_14_gram11_run32Rows.map Grid.ofRows
private theorem box30597_14_gram11_run32_eq : (box30597_14_gram11_run0.bind (run row30597Orientation.signs 15 0x807580a370a3a083806373a163a17341a3703160634063ba85a731a7a675)) = box30597_14_gram11_run32 := by decide +kernel

private theorem box30597_14_gram11_run : box30597_14_gram9_right.bind (run row30597Orientation.signs 47 0x807580a370a3a083806373a163a17341a3703160634063ba85a731a7a6756475735486715471b371637143714071b761a0618061a7517341a370537031706320312081756175a065b1a27152615270526052734242a14051a02150213210) = box30597_14_gram11_run32 :=
  run_from_eq row30597Orientation.signs 32 15 0x807580a370a3a083806373a163a17341a3703160634063ba85a731a7a6756475735486715471b371637143714071b761a0618061a7517341a370537031706320312081756175a065b1a27152615270526052734242a14051a02150213210 box30597_14_gram11_run0_eq (box30597_14_gram11_run32_eq)

def box30597_14_gram11 : Tree 12 := .close 47 0x807580a370a3a083806373a163a17341a3703160634063ba85a731a7a6756475735486715471b371637143714071b761a0618061a7517341a370537031706320312081756175a065b1a27152615270526052734242a14051a02150213210
private theorem box30597_14_gram11_checked : box30597_14_gram11.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram11_run (by decide +kernel)

def box30597_14_gram9 : Tree 12 := .split 36 0x735453707354537073545370735453707354537073545370735453707354537073545370a265735470525061a451537085a7a675617573545471a751537071a561a5734242a1a451 1 2 (157473795169786) box30597_14_gram10 box30597_14_gram11
private theorem box30597_14_gram9_checked : box30597_14_gram9.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram9_run box30597_14_gram9_left_eq box30597_14_gram9_right_eq box30597_14_gram10_checked box30597_14_gram11_checked

private theorem box30597_14_gram12_run : box30597_14_gram8_right.bind (run row30597Orientation.signs 0 0x0) = box30597_14_gram8_right :=
  run_from_zero row30597Orientation.signs 0 box30597_14_gram8_right

private def box30597_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram8_right 0 0 1 2 (157473795169786) false).map Grid.toRows)
private def box30597_14_gram12_left : Option (Grid 12) := box30597_14_gram12_leftRows.map Grid.ofRows
private theorem box30597_14_gram12_left_eq : splitChild? row30597Orientation.signs box30597_14_gram8_right 0 0 1 2 (157473795169786) false = box30597_14_gram12_left := by decide +kernel

private def box30597_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram8_right 0 0 1 2 (157473795169786) true).map Grid.toRows)
private def box30597_14_gram12_right : Option (Grid 12) := box30597_14_gram12_rightRows.map Grid.ofRows
private theorem box30597_14_gram12_right_eq : splitChild? row30597Orientation.signs box30597_14_gram8_right 0 0 1 2 (157473795169786) true = box30597_14_gram12_right := by decide +kernel

private def box30597_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram12_left.bind (run row30597Orientation.signs 32 0x621060baa0b6b093a073904373a1b37173414031316043b963b1b371b431316063ba43b97354b371b761a37063705370316063ba7354b4a2b1a242a1b371b761a37063705370a2657354b1a26371a061a451635153703170a67573545471a751537073207152615270526052a0515021))).map Grid.toRows)
private def box30597_14_gram13_run0 : Option (Grid 12) := box30597_14_gram13_run0Rows.map Grid.ofRows
private theorem box30597_14_gram13_run0_eq : (box30597_14_gram12_left.bind (run row30597Orientation.signs 32 0x621060baa0b6b093a073904373a1b37173414031316043b963b1b371b431316063ba43b97354b371b761a37063705370316063ba7354b4a2b1a242a1b371b761a37063705370a2657354b1a26371a061a451635153703170a67573545471a751537073207152615270526052a0515021)) = box30597_14_gram13_run0 := by decide +kernel

private def box30597_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram13_run0.bind (run row30597Orientation.signs 24 0x621060baa0b6b093a073904373a1b37173414031316043b963b1b371b431316063ba43b97354b371b761a37063705370))).map Grid.toRows)
private def box30597_14_gram13_run32 : Option (Grid 12) := box30597_14_gram13_run32Rows.map Grid.ofRows
private theorem box30597_14_gram13_run32_eq : (box30597_14_gram13_run0.bind (run row30597Orientation.signs 24 0x621060baa0b6b093a073904373a1b37173414031316043b963b1b371b431316063ba43b97354b371b761a37063705370)) = box30597_14_gram13_run32 := by decide +kernel

private theorem box30597_14_gram13_run : box30597_14_gram12_left.bind (run row30597Orientation.signs 56 0x621060baa0b6b093a073904373a1b37173414031316043b963b1b371b431316063ba43b97354b371b761a37063705370316063ba7354b4a2b1a242a1b371b761a37063705370a2657354b1a26371a061a451635153703170a67573545471a751537073207152615270526052a0515021) = box30597_14_gram13_run32 :=
  run_from_eq row30597Orientation.signs 32 24 0x621060baa0b6b093a073904373a1b37173414031316043b963b1b371b431316063ba43b97354b371b761a37063705370316063ba7354b4a2b1a242a1b371b761a37063705370a2657354b1a26371a061a451635153703170a67573545471a751537073207152615270526052a0515021 box30597_14_gram13_run0_eq (box30597_14_gram13_run32_eq)

def box30597_14_gram13 : Tree 12 := .close 56 0x621060baa0b6b093a073904373a1b37173414031316043b963b1b371b431316063ba43b97354b371b761a37063705370316063ba7354b4a2b1a242a1b371b761a37063705370a2657354b1a26371a061a451635153703170a67573545471a751537073207152615270526052a0515021
private theorem box30597_14_gram13_checked : box30597_14_gram13.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram13_run (by decide +kernel)

private def box30597_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram12_right.bind (run row30597Orientation.signs 32 0x70a373a1a37173617341a73131606340735463b1b371437153703160634063ba7354b371637143716351a37053703170a6756475735454714071b761a061a7515370b1a27152615270526052734242a1a05150213210))).map Grid.toRows)
private def box30597_14_gram14_run0 : Option (Grid 12) := box30597_14_gram14_run0Rows.map Grid.ofRows
private theorem box30597_14_gram14_run0_eq : (box30597_14_gram12_right.bind (run row30597Orientation.signs 32 0x70a373a1a37173617341a73131606340735463b1b371437153703160634063ba7354b371637143716351a37053703170a6756475735454714071b761a061a7515370b1a27152615270526052734242a1a05150213210)) = box30597_14_gram14_run0 := by decide +kernel

private def box30597_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram14_run0.bind (run row30597Orientation.signs 11 0x70a373a1a37173617341a73131606340735463b1b371))).map Grid.toRows)
private def box30597_14_gram14_run32 : Option (Grid 12) := box30597_14_gram14_run32Rows.map Grid.ofRows
private theorem box30597_14_gram14_run32_eq : (box30597_14_gram14_run0.bind (run row30597Orientation.signs 11 0x70a373a1a37173617341a73131606340735463b1b371)) = box30597_14_gram14_run32 := by decide +kernel

private theorem box30597_14_gram14_run : box30597_14_gram12_right.bind (run row30597Orientation.signs 43 0x70a373a1a37173617341a73131606340735463b1b371437153703160634063ba7354b371637143716351a37053703170a6756475735454714071b761a061a7515370b1a27152615270526052734242a1a05150213210) = box30597_14_gram14_run32 :=
  run_from_eq row30597Orientation.signs 32 11 0x70a373a1a37173617341a73131606340735463b1b371437153703160634063ba7354b371637143716351a37053703170a6756475735454714071b761a061a7515370b1a27152615270526052734242a1a05150213210 box30597_14_gram14_run0_eq (box30597_14_gram14_run32_eq)

def box30597_14_gram14 : Tree 12 := .close 43 0x70a373a1a37173617341a73131606340735463b1b371437153703160634063ba7354b371637143716351a37053703170a6756475735454714071b761a061a7515370b1a27152615270526052734242a1a05150213210
private theorem box30597_14_gram14_checked : box30597_14_gram14.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram14_run (by decide +kernel)

def box30597_14_gram12 : Tree 12 := .split 0 0x0 1 2 (157473795169786) box30597_14_gram13 box30597_14_gram14
private theorem box30597_14_gram12_checked : box30597_14_gram12.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram12_run box30597_14_gram12_left_eq box30597_14_gram12_right_eq box30597_14_gram13_checked box30597_14_gram14_checked

def box30597_14_gram8 : Tree 12 := .split 13 0xa265a451a6755471a7515310b062715270526052502131203210 1 10 (98630228011467) box30597_14_gram9 box30597_14_gram12
private theorem box30597_14_gram8_checked : box30597_14_gram8.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram8_run box30597_14_gram8_left_eq box30597_14_gram8_right_eq box30597_14_gram9_checked box30597_14_gram12_checked

def box30597_14_gram4 : Tree 12 := .split 3 0x217571a5a621 1 2 (147590213641519) box30597_14_gram5 box30597_14_gram8
theorem box30597_14_gram4_checked : box30597_14_gram4.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram4_run box30597_14_gram4_left_eq box30597_14_gram4_right_eq box30597_14_gram5_checked box30597_14_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
