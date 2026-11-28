module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram62_right.bind (run row11104Orientation.signs 5 0x92433240936465434031))).map Grid.toRows)
private def box11104_15_gram116_run0 : Option (Grid 12) := box11104_15_gram116_run0Rows.map Grid.ofRows
private theorem box11104_15_gram116_run0_eq : (box11104_15_gram62_right.bind (run row11104Orientation.signs 5 0x92433240936465434031)) = box11104_15_gram116_run0 := by decide +kernel

private theorem box11104_15_gram116_run : box11104_15_gram62_right.bind (run row11104Orientation.signs 5 0x92433240936465434031) = box11104_15_gram116_run0 :=
  box11104_15_gram116_run0_eq

private def box11104_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram116_run0 0 0 3 6 (90622501830722) false).map Grid.toRows)
private def box11104_15_gram116_left : Option (Grid 12) := box11104_15_gram116_leftRows.map Grid.ofRows
private theorem box11104_15_gram116_left_eq : splitChild? row11104Orientation.signs box11104_15_gram116_run0 0 0 3 6 (90622501830722) false = box11104_15_gram116_left := by decide +kernel

private def box11104_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram116_run0 0 0 3 6 (90622501830722) true).map Grid.toRows)
private def box11104_15_gram116_right : Option (Grid 12) := box11104_15_gram116_rightRows.map Grid.ofRows
private theorem box11104_15_gram116_right_eq : splitChild? row11104Orientation.signs box11104_15_gram116_run0 0 0 3 6 (90622501830722) true = box11104_15_gram116_right := by decide +kernel

private def box11104_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram116_left.bind (run row11104Orientation.signs 5 0x81635163216375626532))).map Grid.toRows)
private def box11104_15_gram117_run0 : Option (Grid 12) := box11104_15_gram117_run0Rows.map Grid.ofRows
private theorem box11104_15_gram117_run0_eq : (box11104_15_gram116_left.bind (run row11104Orientation.signs 5 0x81635163216375626532)) = box11104_15_gram117_run0 := by decide +kernel

private theorem box11104_15_gram117_run : box11104_15_gram116_left.bind (run row11104Orientation.signs 5 0x81635163216375626532) = box11104_15_gram117_run0 :=
  box11104_15_gram117_run0_eq

private def box11104_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram117_run0 0 0 3 4 (86994545776877) false).map Grid.toRows)
private def box11104_15_gram117_left : Option (Grid 12) := box11104_15_gram117_leftRows.map Grid.ofRows
private theorem box11104_15_gram117_left_eq : splitChild? row11104Orientation.signs box11104_15_gram117_run0 0 0 3 4 (86994545776877) false = box11104_15_gram117_left := by decide +kernel

private def box11104_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram117_run0 0 0 3 4 (86994545776877) true).map Grid.toRows)
private def box11104_15_gram117_right : Option (Grid 12) := box11104_15_gram117_rightRows.map Grid.ofRows
private theorem box11104_15_gram117_right_eq : splitChild? row11104Orientation.signs box11104_15_gram117_run0 0 0 3 4 (86994545776877) true = box11104_15_gram117_right := by decide +kernel

private def box11104_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram117_left.bind (run row11104Orientation.signs 32 0xb480804384908043b4908490b097b0737063875390626042b0989264b183756342638143904390627432603275613240b398936472634263845361435043513240313240))).map Grid.toRows)
private def box11104_15_gram118_run0 : Option (Grid 12) := box11104_15_gram118_run0Rows.map Grid.ofRows
private theorem box11104_15_gram118_run0_eq : (box11104_15_gram117_left.bind (run row11104Orientation.signs 32 0xb480804384908043b4908490b097b0737063875390626042b0989264b183756342638143904390627432603275613240b398936472634263845361435043513240313240)) = box11104_15_gram118_run0 := by decide +kernel

private def box11104_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram118_run0.bind (run row11104Orientation.signs 2 0xb4808043))).map Grid.toRows)
private def box11104_15_gram118_run32 : Option (Grid 12) := box11104_15_gram118_run32Rows.map Grid.ofRows
private theorem box11104_15_gram118_run32_eq : (box11104_15_gram118_run0.bind (run row11104Orientation.signs 2 0xb4808043)) = box11104_15_gram118_run32 := by decide +kernel

private theorem box11104_15_gram118_run : box11104_15_gram117_left.bind (run row11104Orientation.signs 34 0xb480804384908043b4908490b097b0737063875390626042b0989264b183756342638143904390627432603275613240b398936472634263845361435043513240313240) = box11104_15_gram118_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0xb480804384908043b4908490b097b0737063875390626042b0989264b183756342638143904390627432603275613240b398936472634263845361435043513240313240 box11104_15_gram118_run0_eq (box11104_15_gram118_run32_eq)

private def box11104_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram118_run32 0 0 3 6 (80498146851202) false).map Grid.toRows)
private def box11104_15_gram118_left : Option (Grid 12) := box11104_15_gram118_leftRows.map Grid.ofRows
private theorem box11104_15_gram118_left_eq : splitChild? row11104Orientation.signs box11104_15_gram118_run32 0 0 3 6 (80498146851202) false = box11104_15_gram118_left := by decide +kernel

private def box11104_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram118_run32 0 0 3 6 (80498146851202) true).map Grid.toRows)
private def box11104_15_gram118_right : Option (Grid 12) := box11104_15_gram118_rightRows.map Grid.ofRows
private theorem box11104_15_gram118_right_eq : splitChild? row11104Orientation.signs box11104_15_gram118_run32 0 0 3 6 (80498146851202) true = box11104_15_gram118_right := by decide +kernel

private def box11104_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram118_left.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b097926475637263426370638753914380439062653260318490b5403240b097b274976493649264b2738763756374635463726342637163706361436043906265326031))).map Grid.toRows)
private def box11104_15_gram119_run0 : Option (Grid 12) := box11104_15_gram119_run0Rows.map Grid.ofRows
private theorem box11104_15_gram119_run0_eq : (box11104_15_gram118_left.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b097926475637263426370638753914380439062653260318490b5403240b097b274976493649264b2738763756374635463726342637163706361436043906265326031)) = box11104_15_gram119_run0 := by decide +kernel

private def box11104_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram119_run0.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b0979264))).map Grid.toRows)
private def box11104_15_gram119_run32 : Option (Grid 12) := box11104_15_gram119_run32Rows.map Grid.ofRows
private theorem box11104_15_gram119_run32_eq : (box11104_15_gram119_run0.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b0979264)) = box11104_15_gram119_run32 := by decide +kernel

private def box11104_15_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram119_run32.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b285))).map Grid.toRows)
private def box11104_15_gram119_run64 : Option (Grid 12) := box11104_15_gram119_run64Rows.map Grid.ofRows
private theorem box11104_15_gram119_run64_eq : (box11104_15_gram119_run32.bind (run row11104Orientation.signs 32 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b285)) = box11104_15_gram119_run64 := by decide +kernel

private def box11104_15_gram119_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram119_run64.bind (run row11104Orientation.signs 8 0xb2a3a243a3b2b372b271a341b32121b7))).map Grid.toRows)
private def box11104_15_gram119_run96 : Option (Grid 12) := box11104_15_gram119_run96Rows.map Grid.ofRows
private theorem box11104_15_gram119_run96_eq : (box11104_15_gram119_run64.bind (run row11104Orientation.signs 8 0xb2a3a243a3b2b372b271a341b32121b7)) = box11104_15_gram119_run96 := by decide +kernel

private theorem box11104_15_gram119_run : box11104_15_gram118_left.bind (run row11104Orientation.signs 104 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b097926475637263426370638753914380439062653260318490b5403240b097b274976493649264b2738763756374635463726342637163706361436043906265326031) = box11104_15_gram119_run96 :=
  run_from_eq row11104Orientation.signs 32 72 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b097926475637263426370638753914380439062653260318490b5403240b097b274976493649264b2738763756374635463726342637163706361436043906265326031 box11104_15_gram119_run0_eq (run_from_eq row11104Orientation.signs 32 40 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b0979264 box11104_15_gram119_run32_eq (run_from_eq row11104Orientation.signs 32 8 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b285 box11104_15_gram119_run64_eq (box11104_15_gram119_run96_eq)))

def box11104_15_gram119 : Tree 12 := .close 104 0xb2a3a243a3b2b372b271a341b32121b7b285b1a48254b573a1b2b472b1728490b48054bab386b685b285a2548254b57372632163824054bab386b685b5738043b4729062b0428490b480b386b685b2859264b57375638643824321438043b042653284908240324075b8b386b685b285b57372634263875386438243804390628490b480324075b8b297b197b097926475637263426370638753914380439062653260318490b5403240b097b274976493649264b2738763756374635463726342637163706361436043906265326031
private theorem box11104_15_gram119_checked : box11104_15_gram119.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram119_run (by decide +kernel)

private def box11104_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram118_right.bind (run row11104Orientation.signs 27 0x537275b83264b573876372638753864343628490b540324075b8b398b097b58493643264876375638463546342637063906260326031))).map Grid.toRows)
private def box11104_15_gram120_run0 : Option (Grid 12) := box11104_15_gram120_run0Rows.map Grid.ofRows
private theorem box11104_15_gram120_run0_eq : (box11104_15_gram118_right.bind (run row11104Orientation.signs 27 0x537275b83264b573876372638753864343628490b540324075b8b398b097b58493643264876375638463546342637063906260326031)) = box11104_15_gram120_run0 := by decide +kernel

private theorem box11104_15_gram120_run : box11104_15_gram118_right.bind (run row11104Orientation.signs 27 0x537275b83264b573876372638753864343628490b540324075b8b398b097b58493643264876375638463546342637063906260326031) = box11104_15_gram120_run0 :=
  box11104_15_gram120_run0_eq

def box11104_15_gram120 : Tree 12 := .close 27 0x537275b83264b573876372638753864343628490b540324075b8b398b097b58493643264876375638463546342637063906260326031
private theorem box11104_15_gram120_checked : box11104_15_gram120.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram120_run (by decide +kernel)

def box11104_15_gram118 : Tree 12 := .split 34 0xb480804384908043b4908490b097b0737063875390626042b0989264b183756342638143904390627432603275613240b398936472634263845361435043513240313240 3 6 (80498146851202) box11104_15_gram119 box11104_15_gram120
private theorem box11104_15_gram118_checked : box11104_15_gram118.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram118_run box11104_15_gram118_left_eq box11104_15_gram118_right_eq box11104_15_gram119_checked box11104_15_gram120_checked

private def box11104_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram117_right.bind (run row11104Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11104_15_gram121_run0 : Option (Grid 12) := box11104_15_gram121_run0Rows.map Grid.ofRows
private theorem box11104_15_gram121_run0_eq : (box11104_15_gram117_right.bind (run row11104Orientation.signs 2 0x43203264)) = box11104_15_gram121_run0 := by decide +kernel

private theorem box11104_15_gram121_run : box11104_15_gram117_right.bind (run row11104Orientation.signs 2 0x43203264) = box11104_15_gram121_run0 :=
  box11104_15_gram121_run0_eq

def box11104_15_gram121 : Tree 12 := .close 2 0x43203264
private theorem box11104_15_gram121_checked : box11104_15_gram121.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram117_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram121_run (by decide +kernel)

def box11104_15_gram117 : Tree 12 := .split 5 0x81635163216375626532 3 4 (86994545776877) box11104_15_gram118 box11104_15_gram121
private theorem box11104_15_gram117_checked : box11104_15_gram117.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram117_run box11104_15_gram117_left_eq box11104_15_gram117_right_eq box11104_15_gram118_checked box11104_15_gram121_checked

private def box11104_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram116_right.bind (run row11104Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11104_15_gram122_run0 : Option (Grid 12) := box11104_15_gram122_run0Rows.map Grid.ofRows
private theorem box11104_15_gram122_run0_eq : (box11104_15_gram116_right.bind (run row11104Orientation.signs 2 0x43203264)) = box11104_15_gram122_run0 := by decide +kernel

private theorem box11104_15_gram122_run : box11104_15_gram116_right.bind (run row11104Orientation.signs 2 0x43203264) = box11104_15_gram122_run0 :=
  box11104_15_gram122_run0_eq

def box11104_15_gram122 : Tree 12 := .close 2 0x43203264
private theorem box11104_15_gram122_checked : box11104_15_gram122.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram122_run (by decide +kernel)

def box11104_15_gram116 : Tree 12 := .split 5 0x92433240936465434031 3 6 (90622501830722) box11104_15_gram117 box11104_15_gram122
theorem box11104_15_gram116_checked : box11104_15_gram116.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram116_run box11104_15_gram116_left_eq box11104_15_gram116_right_eq box11104_15_gram117_checked box11104_15_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
