module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27641_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27641_7_start : Option (Grid 12) := box27641_7_startRows.map Grid.ofRows
private theorem box27641_7_start_eq : (some (angleStart row27641Pattern row27641Cuts (206373934487043, 206743370393976))) = box27641_7_start := by decide +kernel

private def box27641_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_start.bind (run row27641Orientation.signs 4 0xa89797a891848531))).map Grid.toRows)
private def box27641_7_gram0_run0 : Option (Grid 12) := box27641_7_gram0_run0Rows.map Grid.ofRows
private theorem box27641_7_gram0_run0_eq : (box27641_7_start.bind (run row27641Orientation.signs 4 0xa89797a891848531)) = box27641_7_gram0_run0 := by decide +kernel

private theorem box27641_7_gram0_run : box27641_7_start.bind (run row27641Orientation.signs 4 0xa89797a891848531) = box27641_7_gram0_run0 :=
  box27641_7_gram0_run0_eq

private def box27641_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram0_run0 0 0 5 9 (-104095918997008) false).map Grid.toRows)
private def box27641_7_gram0_left : Option (Grid 12) := box27641_7_gram0_leftRows.map Grid.ofRows
private theorem box27641_7_gram0_left_eq : splitChild? row27641Orientation.signs box27641_7_gram0_run0 0 0 5 9 (-104095918997008) false = box27641_7_gram0_left := by decide +kernel

private def box27641_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram0_run0 0 0 5 9 (-104095918997008) true).map Grid.toRows)
private def box27641_7_gram0_right : Option (Grid 12) := box27641_7_gram0_rightRows.map Grid.ofRows
private theorem box27641_7_gram0_right_eq : splitChild? row27641Orientation.signs box27641_7_gram0_run0 0 0 5 9 (-104095918997008) true = box27641_7_gram0_right := by decide +kernel

private def box27641_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram0_left.bind (run row27641Orientation.signs 28 0x739897a8a897a893a34195ba97a8a897a395a195a893ba53a34195ba97a8a395a19595a3a893ba53a34175a9a9b5ba95a3954395a1959153))).map Grid.toRows)
private def box27641_7_gram1_run0 : Option (Grid 12) := box27641_7_gram1_run0Rows.map Grid.ofRows
private theorem box27641_7_gram1_run0_eq : (box27641_7_gram0_left.bind (run row27641Orientation.signs 28 0x739897a8a897a893a34195ba97a8a897a395a195a893ba53a34195ba97a8a395a19595a3a893ba53a34175a9a9b5ba95a3954395a1959153)) = box27641_7_gram1_run0 := by decide +kernel

private theorem box27641_7_gram1_run : box27641_7_gram0_left.bind (run row27641Orientation.signs 28 0x739897a8a897a893a34195ba97a8a897a395a195a893ba53a34195ba97a8a395a19595a3a893ba53a34175a9a9b5ba95a3954395a1959153) = box27641_7_gram1_run0 :=
  box27641_7_gram1_run0_eq

private def box27641_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram1_run0 0 0 1 9 (97238023776105) false).map Grid.toRows)
private def box27641_7_gram1_left : Option (Grid 12) := box27641_7_gram1_leftRows.map Grid.ofRows
private theorem box27641_7_gram1_left_eq : splitChild? row27641Orientation.signs box27641_7_gram1_run0 0 0 1 9 (97238023776105) false = box27641_7_gram1_left := by decide +kernel

private def box27641_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram1_run0 0 0 1 9 (97238023776105) true).map Grid.toRows)
private def box27641_7_gram1_right : Option (Grid 12) := box27641_7_gram1_rightRows.map Grid.ofRows
private theorem box27641_7_gram1_right_eq : splitChild? row27641Orientation.signs box27641_7_gram1_run0 0 0 1 9 (97238023776105) true = box27641_7_gram1_right := by decide +kernel

private def box27641_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram1_left.bind (run row27641Orientation.signs 2 0x81939641))).map Grid.toRows)
private def box27641_7_gram2_run0 : Option (Grid 12) := box27641_7_gram2_run0Rows.map Grid.ofRows
private theorem box27641_7_gram2_run0_eq : (box27641_7_gram1_left.bind (run row27641Orientation.signs 2 0x81939641)) = box27641_7_gram2_run0 := by decide +kernel

private theorem box27641_7_gram2_run : box27641_7_gram1_left.bind (run row27641Orientation.signs 2 0x81939641) = box27641_7_gram2_run0 :=
  box27641_7_gram2_run0_eq

private def box27641_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram2_run0 0 0 5 9 (-127570164269872) false).map Grid.toRows)
private def box27641_7_gram2_left : Option (Grid 12) := box27641_7_gram2_leftRows.map Grid.ofRows
private theorem box27641_7_gram2_left_eq : splitChild? row27641Orientation.signs box27641_7_gram2_run0 0 0 5 9 (-127570164269872) false = box27641_7_gram2_left := by decide +kernel

private def box27641_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram2_run0 0 0 5 9 (-127570164269872) true).map Grid.toRows)
private def box27641_7_gram2_right : Option (Grid 12) := box27641_7_gram2_rightRows.map Grid.ofRows
private theorem box27641_7_gram2_right_eq : splitChild? row27641Orientation.signs box27641_7_gram2_run0 0 0 5 9 (-127570164269872) true = box27641_7_gram2_right := by decide +kernel

private def box27641_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box27641_7_gram3_run0 : Option (Grid 12) := box27641_7_gram3_run0Rows.map Grid.ofRows
private theorem box27641_7_gram3_run0_eq : (box27641_7_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5)) = box27641_7_gram3_run0 := by decide +kernel

private theorem box27641_7_gram3_run : box27641_7_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5) = box27641_7_gram3_run0 :=
  box27641_7_gram3_run0_eq

def box27641_7_gram3 : Tree 12 := .close 1 0xa9b5
private theorem box27641_7_gram3_checked : box27641_7_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram3_run (by decide +kernel)

private def box27641_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram2_right.bind (run row27641Orientation.signs 7 0x71a597a8a84186b9b8a9ba95a195))).map Grid.toRows)
private def box27641_7_gram4_run0 : Option (Grid 12) := box27641_7_gram4_run0Rows.map Grid.ofRows
private theorem box27641_7_gram4_run0_eq : (box27641_7_gram2_right.bind (run row27641Orientation.signs 7 0x71a597a8a84186b9b8a9ba95a195)) = box27641_7_gram4_run0 := by decide +kernel

private theorem box27641_7_gram4_run : box27641_7_gram2_right.bind (run row27641Orientation.signs 7 0x71a597a8a84186b9b8a9ba95a195) = box27641_7_gram4_run0 :=
  box27641_7_gram4_run0_eq

private def box27641_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram4_run0 0 0 1 9 (73977013336126) false).map Grid.toRows)
private def box27641_7_gram4_left : Option (Grid 12) := box27641_7_gram4_leftRows.map Grid.ofRows
private theorem box27641_7_gram4_left_eq : splitChild? row27641Orientation.signs box27641_7_gram4_run0 0 0 1 9 (73977013336126) false = box27641_7_gram4_left := by decide +kernel

private def box27641_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram4_run0 0 0 1 9 (73977013336126) true).map Grid.toRows)
private def box27641_7_gram4_right : Option (Grid 12) := box27641_7_gram4_rightRows.map Grid.ofRows
private theorem box27641_7_gram4_right_eq : splitChild? row27641Orientation.signs box27641_7_gram4_run0 0 0 1 9 (73977013336126) true = box27641_7_gram4_right := by decide +kernel

private def box27641_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram4_left.bind (run row27641Orientation.signs 13 0x706276817190612071a970a9a194819460948691a09196419041))).map Grid.toRows)
private def box27641_7_gram5_run0 : Option (Grid 12) := box27641_7_gram5_run0Rows.map Grid.ofRows
private theorem box27641_7_gram5_run0_eq : (box27641_7_gram4_left.bind (run row27641Orientation.signs 13 0x706276817190612071a970a9a194819460948691a09196419041)) = box27641_7_gram5_run0 := by decide +kernel

private theorem box27641_7_gram5_run : box27641_7_gram4_left.bind (run row27641Orientation.signs 13 0x706276817190612071a970a9a194819460948691a09196419041) = box27641_7_gram5_run0 :=
  box27641_7_gram5_run0_eq

def box27641_7_gram5 : Tree 12 := .close 13 0x706276817190612071a970a9a194819460948691a09196419041
private theorem box27641_7_gram5_checked : box27641_7_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram5_run (by decide +kernel)

private def box27641_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram4_right.bind (run row27641Orientation.signs 23 0x9064607276819671762071a970a997a8a897609471938691a0919781a841403171a971a5a1958193439196419031))).map Grid.toRows)
private def box27641_7_gram6_run0 : Option (Grid 12) := box27641_7_gram6_run0Rows.map Grid.ofRows
private theorem box27641_7_gram6_run0_eq : (box27641_7_gram4_right.bind (run row27641Orientation.signs 23 0x9064607276819671762071a970a997a8a897609471938691a0919781a841403171a971a5a1958193439196419031)) = box27641_7_gram6_run0 := by decide +kernel

private theorem box27641_7_gram6_run : box27641_7_gram4_right.bind (run row27641Orientation.signs 23 0x9064607276819671762071a970a997a8a897609471938691a0919781a841403171a971a5a1958193439196419031) = box27641_7_gram6_run0 :=
  box27641_7_gram6_run0_eq

def box27641_7_gram6 : Tree 12 := .close 23 0x9064607276819671762071a970a997a8a897609471938691a0919781a841403171a971a5a1958193439196419031
private theorem box27641_7_gram6_checked : box27641_7_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram6_run (by decide +kernel)

def box27641_7_gram4 : Tree 12 := .split 7 0x71a597a8a84186b9b8a9ba95a195 1 9 (73977013336126) box27641_7_gram5 box27641_7_gram6
private theorem box27641_7_gram4_checked : box27641_7_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram4_run box27641_7_gram4_left_eq box27641_7_gram4_right_eq box27641_7_gram5_checked box27641_7_gram6_checked

def box27641_7_gram2 : Tree 12 := .split 2 0x81939641 5 9 (-127570164269872) box27641_7_gram3 box27641_7_gram4
private theorem box27641_7_gram2_checked : box27641_7_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram2_run box27641_7_gram2_left_eq box27641_7_gram2_right_eq box27641_7_gram3_checked box27641_7_gram4_checked

private def box27641_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram1_right.bind (run row27641Orientation.signs 32 0x80a7706280917681a051a8418641612086b9b8a971a970a950a997a8a98791a56094965495a381937193ba5354a1a051a841a3419031403191a571a5a195819343915091))).map Grid.toRows)
private def box27641_7_gram7_run0 : Option (Grid 12) := box27641_7_gram7_run0Rows.map Grid.ofRows
private theorem box27641_7_gram7_run0_eq : (box27641_7_gram1_right.bind (run row27641Orientation.signs 32 0x80a7706280917681a051a8418641612086b9b8a971a970a950a997a8a98791a56094965495a381937193ba5354a1a051a841a3419031403191a571a5a195819343915091)) = box27641_7_gram7_run0 := by decide +kernel

private def box27641_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram7_run0.bind (run row27641Orientation.signs 2 0x80a77062))).map Grid.toRows)
private def box27641_7_gram7_run32 : Option (Grid 12) := box27641_7_gram7_run32Rows.map Grid.ofRows
private theorem box27641_7_gram7_run32_eq : (box27641_7_gram7_run0.bind (run row27641Orientation.signs 2 0x80a77062)) = box27641_7_gram7_run32 := by decide +kernel

private theorem box27641_7_gram7_run : box27641_7_gram1_right.bind (run row27641Orientation.signs 34 0x80a7706280917681a051a8418641612086b9b8a971a970a950a997a8a98791a56094965495a381937193ba5354a1a051a841a3419031403191a571a5a195819343915091) = box27641_7_gram7_run32 :=
  run_from_eq row27641Orientation.signs 32 2 0x80a7706280917681a051a8418641612086b9b8a971a970a950a997a8a98791a56094965495a381937193ba5354a1a051a841a3419031403191a571a5a195819343915091 box27641_7_gram7_run0_eq (box27641_7_gram7_run32_eq)

def box27641_7_gram7 : Tree 12 := .close 34 0x80a7706280917681a051a8418641612086b9b8a971a970a950a997a8a98791a56094965495a381937193ba5354a1a051a841a3419031403191a571a5a195819343915091
private theorem box27641_7_gram7_checked : box27641_7_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram7_run (by decide +kernel)

def box27641_7_gram1 : Tree 12 := .split 28 0x739897a8a897a893a34195ba97a8a897a395a195a893ba53a34195ba97a8a395a19595a3a893ba53a34175a9a9b5ba95a3954395a1959153 1 9 (97238023776105) box27641_7_gram2 box27641_7_gram7
private theorem box27641_7_gram1_checked : box27641_7_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram1_run box27641_7_gram1_left_eq box27641_7_gram1_right_eq box27641_7_gram2_checked box27641_7_gram7_checked

private theorem box27641_7_gram8_run : box27641_7_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_7_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_7_gram0_right

private def box27641_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram0_right 0 0 1 9 (128729686645062) false).map Grid.toRows)
private def box27641_7_gram8_left : Option (Grid 12) := box27641_7_gram8_leftRows.map Grid.ofRows
private theorem box27641_7_gram8_left_eq : splitChild? row27641Orientation.signs box27641_7_gram0_right 0 0 1 9 (128729686645062) false = box27641_7_gram8_left := by decide +kernel

private def box27641_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram0_right 0 0 1 9 (128729686645062) true).map Grid.toRows)
private def box27641_7_gram8_right : Option (Grid 12) := box27641_7_gram8_rightRows.map Grid.ofRows
private theorem box27641_7_gram8_right_eq : splitChild? row27641Orientation.signs box27641_7_gram0_right 0 0 1 9 (128729686645062) true = box27641_7_gram8_right := by decide +kernel

private def box27641_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram8_left.bind (run row27641Orientation.signs 1 0xa194))).map Grid.toRows)
private def box27641_7_gram9_run0 : Option (Grid 12) := box27641_7_gram9_run0Rows.map Grid.ofRows
private theorem box27641_7_gram9_run0_eq : (box27641_7_gram8_left.bind (run row27641Orientation.signs 1 0xa194)) = box27641_7_gram9_run0 := by decide +kernel

private theorem box27641_7_gram9_run : box27641_7_gram8_left.bind (run row27641Orientation.signs 1 0xa194) = box27641_7_gram9_run0 :=
  box27641_7_gram9_run0_eq

private def box27641_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram9_run0 0 0 5 9 (-62621260234894) false).map Grid.toRows)
private def box27641_7_gram9_left : Option (Grid 12) := box27641_7_gram9_leftRows.map Grid.ofRows
private theorem box27641_7_gram9_left_eq : splitChild? row27641Orientation.signs box27641_7_gram9_run0 0 0 5 9 (-62621260234894) false = box27641_7_gram9_left := by decide +kernel

private def box27641_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram9_run0 0 0 5 9 (-62621260234894) true).map Grid.toRows)
private def box27641_7_gram9_right : Option (Grid 12) := box27641_7_gram9_rightRows.map Grid.ofRows
private theorem box27641_7_gram9_right_eq : splitChild? row27641Orientation.signs box27641_7_gram9_run0 0 0 5 9 (-62621260234894) true = box27641_7_gram9_right := by decide +kernel

private theorem box27641_7_gram10_run : box27641_7_gram9_left.bind (run row27641Orientation.signs 0 0x0) = box27641_7_gram9_left :=
  run_from_zero row27641Orientation.signs 0 box27641_7_gram9_left

private def box27641_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram9_left 0 0 1 9 (89722844770605) false).map Grid.toRows)
private def box27641_7_gram10_left : Option (Grid 12) := box27641_7_gram10_leftRows.map Grid.ofRows
private theorem box27641_7_gram10_left_eq : splitChild? row27641Orientation.signs box27641_7_gram9_left 0 0 1 9 (89722844770605) false = box27641_7_gram10_left := by decide +kernel

private def box27641_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram9_left 0 0 1 9 (89722844770605) true).map Grid.toRows)
private def box27641_7_gram10_right : Option (Grid 12) := box27641_7_gram10_rightRows.map Grid.ofRows
private theorem box27641_7_gram10_right_eq : splitChild? row27641Orientation.signs box27641_7_gram9_left 0 0 1 9 (89722844770605) true = box27641_7_gram10_right := by decide +kernel

private def box27641_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram10_left.bind (run row27641Orientation.signs 20 0x86b9b8a9609465b381938091a051a84180419031403165b96394a194719491848493819343919641))).map Grid.toRows)
private def box27641_7_gram11_run0 : Option (Grid 12) := box27641_7_gram11_run0Rows.map Grid.ofRows
private theorem box27641_7_gram11_run0_eq : (box27641_7_gram10_left.bind (run row27641Orientation.signs 20 0x86b9b8a9609465b381938091a051a84180419031403165b96394a194719491848493819343919641)) = box27641_7_gram11_run0 := by decide +kernel

private theorem box27641_7_gram11_run : box27641_7_gram10_left.bind (run row27641Orientation.signs 20 0x86b9b8a9609465b381938091a051a84180419031403165b96394a194719491848493819343919641) = box27641_7_gram11_run0 :=
  box27641_7_gram11_run0_eq

private def box27641_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram11_run0 0 0 5 9 (-83358589615951) false).map Grid.toRows)
private def box27641_7_gram11_left : Option (Grid 12) := box27641_7_gram11_leftRows.map Grid.ofRows
private theorem box27641_7_gram11_left_eq : splitChild? row27641Orientation.signs box27641_7_gram11_run0 0 0 5 9 (-83358589615951) false = box27641_7_gram11_left := by decide +kernel

private def box27641_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram11_run0 0 0 5 9 (-83358589615951) true).map Grid.toRows)
private def box27641_7_gram11_right : Option (Grid 12) := box27641_7_gram11_rightRows.map Grid.ofRows
private theorem box27641_7_gram11_right_eq : splitChild? row27641Orientation.signs box27641_7_gram11_run0 0 0 5 9 (-83358589615951) true = box27641_7_gram11_right := by decide +kernel

private def box27641_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram11_left.bind (run row27641Orientation.signs 1 0x75a9))).map Grid.toRows)
private def box27641_7_gram12_run0 : Option (Grid 12) := box27641_7_gram12_run0Rows.map Grid.ofRows
private theorem box27641_7_gram12_run0_eq : (box27641_7_gram11_left.bind (run row27641Orientation.signs 1 0x75a9)) = box27641_7_gram12_run0 := by decide +kernel

private theorem box27641_7_gram12_run : box27641_7_gram11_left.bind (run row27641Orientation.signs 1 0x75a9) = box27641_7_gram12_run0 :=
  box27641_7_gram12_run0_eq

private def box27641_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram12_run0 0 0 1 9 (70737800467718) false).map Grid.toRows)
private def box27641_7_gram12_left : Option (Grid 12) := box27641_7_gram12_leftRows.map Grid.ofRows
private theorem box27641_7_gram12_left_eq : splitChild? row27641Orientation.signs box27641_7_gram12_run0 0 0 1 9 (70737800467718) false = box27641_7_gram12_left := by decide +kernel

private def box27641_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram12_run0 0 0 1 9 (70737800467718) true).map Grid.toRows)
private def box27641_7_gram12_right : Option (Grid 12) := box27641_7_gram12_rightRows.map Grid.ofRows
private theorem box27641_7_gram12_right_eq : splitChild? row27641Orientation.signs box27641_7_gram12_run0 0 0 1 9 (70737800467718) true = box27641_7_gram12_right := by decide +kernel

private def box27641_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram12_left.bind (run row27641Orientation.signs 20 0xa08770957062a0918091509197817681a84186418041612071a5a195819460948691849196419041))).map Grid.toRows)
private def box27641_7_gram13_run0 : Option (Grid 12) := box27641_7_gram13_run0Rows.map Grid.ofRows
private theorem box27641_7_gram13_run0_eq : (box27641_7_gram12_left.bind (run row27641Orientation.signs 20 0xa08770957062a0918091509197817681a84186418041612071a5a195819460948691849196419041)) = box27641_7_gram13_run0 := by decide +kernel

private theorem box27641_7_gram13_run : box27641_7_gram12_left.bind (run row27641Orientation.signs 20 0xa08770957062a0918091509197817681a84186418041612071a5a195819460948691849196419041) = box27641_7_gram13_run0 :=
  box27641_7_gram13_run0_eq

def box27641_7_gram13 : Tree 12 := .close 20 0xa08770957062a0918091509197817681a84186418041612071a5a195819460948691849196419041
private theorem box27641_7_gram13_checked : box27641_7_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram13_run (by decide +kernel)

private def box27641_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram12_right.bind (run row27641Orientation.signs 10 0x5490759885918091509150318593819353919031))).map Grid.toRows)
private def box27641_7_gram14_run0 : Option (Grid 12) := box27641_7_gram14_run0Rows.map Grid.ofRows
private theorem box27641_7_gram14_run0_eq : (box27641_7_gram12_right.bind (run row27641Orientation.signs 10 0x5490759885918091509150318593819353919031)) = box27641_7_gram14_run0 := by decide +kernel

private theorem box27641_7_gram14_run : box27641_7_gram12_right.bind (run row27641Orientation.signs 10 0x5490759885918091509150318593819353919031) = box27641_7_gram14_run0 :=
  box27641_7_gram14_run0_eq

private def box27641_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram14_run0 0 0 5 9 (-93727254306480) false).map Grid.toRows)
private def box27641_7_gram14_left : Option (Grid 12) := box27641_7_gram14_leftRows.map Grid.ofRows
private theorem box27641_7_gram14_left_eq : splitChild? row27641Orientation.signs box27641_7_gram14_run0 0 0 5 9 (-93727254306480) false = box27641_7_gram14_left := by decide +kernel

private def box27641_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram14_run0 0 0 5 9 (-93727254306480) true).map Grid.toRows)
private def box27641_7_gram14_right : Option (Grid 12) := box27641_7_gram14_rightRows.map Grid.ofRows
private theorem box27641_7_gram14_right_eq : splitChild? row27641Orientation.signs box27641_7_gram14_run0 0 0 5 9 (-93727254306480) true = box27641_7_gram14_right := by decide +kernel

private def box27641_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram14_left.bind (run row27641Orientation.signs 18 0xa0877062768170a997a8a08771a570628691a091a84161207598a1956094965485915491))).map Grid.toRows)
private def box27641_7_gram15_run0 : Option (Grid 12) := box27641_7_gram15_run0Rows.map Grid.ofRows
private theorem box27641_7_gram15_run0_eq : (box27641_7_gram14_left.bind (run row27641Orientation.signs 18 0xa0877062768170a997a8a08771a570628691a091a84161207598a1956094965485915491)) = box27641_7_gram15_run0 := by decide +kernel

private theorem box27641_7_gram15_run : box27641_7_gram14_left.bind (run row27641Orientation.signs 18 0xa0877062768170a997a8a08771a570628691a091a84161207598a1956094965485915491) = box27641_7_gram15_run0 :=
  box27641_7_gram15_run0_eq

def box27641_7_gram15 : Tree 12 := .close 18 0xa0877062768170a997a8a08771a570628691a091a84161207598a1956094965485915491
private theorem box27641_7_gram15_checked : box27641_7_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram15_run (by decide +kernel)

private def box27641_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram14_right.bind (run row27641Orientation.signs 13 0xa0877062a0917681a841612071a5a19560949654865486915491))).map Grid.toRows)
private def box27641_7_gram16_run0 : Option (Grid 12) := box27641_7_gram16_run0Rows.map Grid.ofRows
private theorem box27641_7_gram16_run0_eq : (box27641_7_gram14_right.bind (run row27641Orientation.signs 13 0xa0877062a0917681a841612071a5a19560949654865486915491)) = box27641_7_gram16_run0 := by decide +kernel

private theorem box27641_7_gram16_run : box27641_7_gram14_right.bind (run row27641Orientation.signs 13 0xa0877062a0917681a841612071a5a19560949654865486915491) = box27641_7_gram16_run0 :=
  box27641_7_gram16_run0_eq

def box27641_7_gram16 : Tree 12 := .close 13 0xa0877062a0917681a841612071a5a19560949654865486915491
private theorem box27641_7_gram16_checked : box27641_7_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram16_run (by decide +kernel)

def box27641_7_gram14 : Tree 12 := .split 10 0x5490759885918091509150318593819353919031 5 9 (-93727254306480) box27641_7_gram15 box27641_7_gram16
private theorem box27641_7_gram14_checked : box27641_7_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram14_run box27641_7_gram14_left_eq box27641_7_gram14_right_eq box27641_7_gram15_checked box27641_7_gram16_checked

def box27641_7_gram12 : Tree 12 := .split 1 0x75a9 1 9 (70737800467718) box27641_7_gram13 box27641_7_gram14
private theorem box27641_7_gram12_checked : box27641_7_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram12_run box27641_7_gram12_left_eq box27641_7_gram12_right_eq box27641_7_gram13_checked box27641_7_gram14_checked

private def box27641_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram11_right.bind (run row27641Orientation.signs 32 0xa08770957062a091768175a971a5a19561a4a194a964a6918691a6519651a84175a97598a19561a4a1946094a96465b38593a651964153415490635097a8a897a19561a4a1946094a964a69150915061a651964150a997a861a4a691a091a841a195))).map Grid.toRows)
private def box27641_7_gram17_run0 : Option (Grid 12) := box27641_7_gram17_run0Rows.map Grid.ofRows
private theorem box27641_7_gram17_run0_eq : (box27641_7_gram11_right.bind (run row27641Orientation.signs 32 0xa08770957062a091768175a971a5a19561a4a194a964a6918691a6519651a84175a97598a19561a4a1946094a96465b38593a651964153415490635097a8a897a19561a4a1946094a964a69150915061a651964150a997a861a4a691a091a841a195)) = box27641_7_gram17_run0 := by decide +kernel

private def box27641_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram17_run0.bind (run row27641Orientation.signs 17 0xa08770957062a091768175a971a5a19561a4a194a964a6918691a6519651a84175a9))).map Grid.toRows)
private def box27641_7_gram17_run32 : Option (Grid 12) := box27641_7_gram17_run32Rows.map Grid.ofRows
private theorem box27641_7_gram17_run32_eq : (box27641_7_gram17_run0.bind (run row27641Orientation.signs 17 0xa08770957062a091768175a971a5a19561a4a194a964a6918691a6519651a84175a9)) = box27641_7_gram17_run32 := by decide +kernel

private theorem box27641_7_gram17_run : box27641_7_gram11_right.bind (run row27641Orientation.signs 49 0xa08770957062a091768175a971a5a19561a4a194a964a6918691a6519651a84175a97598a19561a4a1946094a96465b38593a651964153415490635097a8a897a19561a4a1946094a964a69150915061a651964150a997a861a4a691a091a841a195) = box27641_7_gram17_run32 :=
  run_from_eq row27641Orientation.signs 32 17 0xa08770957062a091768175a971a5a19561a4a194a964a6918691a6519651a84175a97598a19561a4a1946094a96465b38593a651964153415490635097a8a897a19561a4a1946094a964a69150915061a651964150a997a861a4a691a091a841a195 box27641_7_gram17_run0_eq (box27641_7_gram17_run32_eq)

def box27641_7_gram17 : Tree 12 := .close 49 0xa08770957062a091768175a971a5a19561a4a194a964a6918691a6519651a84175a97598a19561a4a1946094a96465b38593a651964153415490635097a8a897a19561a4a1946094a964a69150915061a651964150a997a861a4a691a091a841a195
private theorem box27641_7_gram17_checked : box27641_7_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram17_run (by decide +kernel)

def box27641_7_gram11 : Tree 12 := .split 20 0x86b9b8a9609465b381938091a051a84180419031403165b96394a194719491848493819343919641 5 9 (-83358589615951) box27641_7_gram12 box27641_7_gram17
private theorem box27641_7_gram11_checked : box27641_7_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram11_run box27641_7_gram11_left_eq box27641_7_gram11_right_eq box27641_7_gram12_checked box27641_7_gram17_checked

private def box27641_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram10_right.bind (run row27641Orientation.signs 6 0x7183739897a8a841a1958193))).map Grid.toRows)
private def box27641_7_gram18_run0 : Option (Grid 12) := box27641_7_gram18_run0Rows.map Grid.ofRows
private theorem box27641_7_gram18_run0_eq : (box27641_7_gram10_right.bind (run row27641Orientation.signs 6 0x7183739897a8a841a1958193)) = box27641_7_gram18_run0 := by decide +kernel

private theorem box27641_7_gram18_run : box27641_7_gram10_right.bind (run row27641Orientation.signs 6 0x7183739897a8a841a1958193) = box27641_7_gram18_run0 :=
  box27641_7_gram18_run0_eq

private def box27641_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram18_run0 0 0 5 9 (-83358589615951) false).map Grid.toRows)
private def box27641_7_gram18_left : Option (Grid 12) := box27641_7_gram18_leftRows.map Grid.ofRows
private theorem box27641_7_gram18_left_eq : splitChild? row27641Orientation.signs box27641_7_gram18_run0 0 0 5 9 (-83358589615951) false = box27641_7_gram18_left := by decide +kernel

private def box27641_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram18_run0 0 0 5 9 (-83358589615951) true).map Grid.toRows)
private def box27641_7_gram18_right : Option (Grid 12) := box27641_7_gram18_rightRows.map Grid.ofRows
private theorem box27641_7_gram18_right_eq : splitChild? row27641Orientation.signs box27641_7_gram18_run0 0 0 5 9 (-83358589615951) true = box27641_7_gram18_right := by decide +kernel

private def box27641_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram18_left.bind (run row27641Orientation.signs 7 0xa89771a5a051b7a975a9ba95a195))).map Grid.toRows)
private def box27641_7_gram19_run0 : Option (Grid 12) := box27641_7_gram19_run0Rows.map Grid.ofRows
private theorem box27641_7_gram19_run0_eq : (box27641_7_gram18_left.bind (run row27641Orientation.signs 7 0xa89771a5a051b7a975a9ba95a195)) = box27641_7_gram19_run0 := by decide +kernel

private theorem box27641_7_gram19_run : box27641_7_gram18_left.bind (run row27641Orientation.signs 7 0xa89771a5a051b7a975a9ba95a195) = box27641_7_gram19_run0 :=
  box27641_7_gram19_run0_eq

private def box27641_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram19_run0 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27641_7_gram19_left : Option (Grid 12) := box27641_7_gram19_leftRows.map Grid.ofRows
private theorem box27641_7_gram19_left_eq : splitChild? row27641Orientation.signs box27641_7_gram19_run0 0 0 1 9 (109226265707833) false = box27641_7_gram19_left := by decide +kernel

private def box27641_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram19_run0 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27641_7_gram19_right : Option (Grid 12) := box27641_7_gram19_rightRows.map Grid.ofRows
private theorem box27641_7_gram19_right_eq : splitChild? row27641Orientation.signs box27641_7_gram19_run0 0 0 1 9 (109226265707833) true = box27641_7_gram19_right := by decide +kernel

private def box27641_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram19_left.bind (run row27641Orientation.signs 32 0xa08770627691978171a99781719070a9a0877193706297817621719070a9a087719370919781719070a97398a087719370629781762170a9739871a57193978175a971939781739871a5719375a997a87398a89797a8a897a987a84197a8a987609484918091a841403181934391a09196419031))).map Grid.toRows)
private def box27641_7_gram20_run0 : Option (Grid 12) := box27641_7_gram20_run0Rows.map Grid.ofRows
private theorem box27641_7_gram20_run0_eq : (box27641_7_gram19_left.bind (run row27641Orientation.signs 32 0xa08770627691978171a99781719070a9a0877193706297817621719070a9a087719370919781719070a97398a087719370629781762170a9739871a57193978175a971939781739871a5719375a997a87398a89797a8a897a987a84197a8a987609484918091a841403181934391a09196419031)) = box27641_7_gram20_run0 := by decide +kernel

private def box27641_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram20_run0.bind (run row27641Orientation.signs 26 0xa08770627691978171a99781719070a9a0877193706297817621719070a9a087719370919781719070a97398a087719370629781))).map Grid.toRows)
private def box27641_7_gram20_run32 : Option (Grid 12) := box27641_7_gram20_run32Rows.map Grid.ofRows
private theorem box27641_7_gram20_run32_eq : (box27641_7_gram20_run0.bind (run row27641Orientation.signs 26 0xa08770627691978171a99781719070a9a0877193706297817621719070a9a087719370919781719070a97398a087719370629781)) = box27641_7_gram20_run32 := by decide +kernel

private theorem box27641_7_gram20_run : box27641_7_gram19_left.bind (run row27641Orientation.signs 58 0xa08770627691978171a99781719070a9a0877193706297817621719070a9a087719370919781719070a97398a087719370629781762170a9739871a57193978175a971939781739871a5719375a997a87398a89797a8a897a987a84197a8a987609484918091a841403181934391a09196419031) = box27641_7_gram20_run32 :=
  run_from_eq row27641Orientation.signs 32 26 0xa08770627691978171a99781719070a9a0877193706297817621719070a9a087719370919781719070a97398a087719370629781762170a9739871a57193978175a971939781739871a5719375a997a87398a89797a8a897a987a84197a8a987609484918091a841403181934391a09196419031 box27641_7_gram20_run0_eq (box27641_7_gram20_run32_eq)

def box27641_7_gram20 : Tree 12 := .close 58 0xa08770627691978171a99781719070a9a0877193706297817621719070a9a087719370919781719070a97398a087719370629781762170a9739871a57193978175a971939781739871a5719375a997a87398a89797a8a897a987a84197a8a987609484918091a841403181934391a09196419031
private theorem box27641_7_gram20_checked : box27641_7_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram20_run (by decide +kernel)

private def box27641_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram19_right.bind (run row27641Orientation.signs 12 0x91a8a897a9879781a84171bab195a1848493819371934391))).map Grid.toRows)
private def box27641_7_gram21_run0 : Option (Grid 12) := box27641_7_gram21_run0Rows.map Grid.ofRows
private theorem box27641_7_gram21_run0_eq : (box27641_7_gram19_right.bind (run row27641Orientation.signs 12 0x91a8a897a9879781a84171bab195a1848493819371934391)) = box27641_7_gram21_run0 := by decide +kernel

private theorem box27641_7_gram21_run : box27641_7_gram19_right.bind (run row27641Orientation.signs 12 0x91a8a897a9879781a84171bab195a1848493819371934391) = box27641_7_gram21_run0 :=
  box27641_7_gram21_run0_eq

def box27641_7_gram21 : Tree 12 := .close 12 0x91a8a897a9879781a84171bab195a1848493819371934391
private theorem box27641_7_gram21_checked : box27641_7_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram21_run (by decide +kernel)

def box27641_7_gram19 : Tree 12 := .split 7 0xa89771a5a051b7a975a9ba95a195 1 9 (109226265707833) box27641_7_gram20 box27641_7_gram21
private theorem box27641_7_gram19_checked : box27641_7_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram19_run box27641_7_gram19_left_eq box27641_7_gram19_right_eq box27641_7_gram20_checked box27641_7_gram21_checked

private def box27641_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram18_right.bind (run row27641Orientation.signs 8 0x75a997a8a897a8417598ba95a1958593))).map Grid.toRows)
private def box27641_7_gram22_run0 : Option (Grid 12) := box27641_7_gram22_run0Rows.map Grid.ofRows
private theorem box27641_7_gram22_run0_eq : (box27641_7_gram18_right.bind (run row27641Orientation.signs 8 0x75a997a8a897a8417598ba95a1958593)) = box27641_7_gram22_run0 := by decide +kernel

private theorem box27641_7_gram22_run : box27641_7_gram18_right.bind (run row27641Orientation.signs 8 0x75a997a8a897a8417598ba95a1958593) = box27641_7_gram22_run0 :=
  box27641_7_gram22_run0_eq

private def box27641_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram22_run0 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27641_7_gram22_left : Option (Grid 12) := box27641_7_gram22_leftRows.map Grid.ofRows
private theorem box27641_7_gram22_left_eq : splitChild? row27641Orientation.signs box27641_7_gram22_run0 0 0 1 9 (109226265707833) false = box27641_7_gram22_left := by decide +kernel

private def box27641_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram22_run0 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27641_7_gram22_right : Option (Grid 12) := box27641_7_gram22_rightRows.map Grid.ofRows
private theorem box27641_7_gram22_right_eq : splitChild? row27641Orientation.signs box27641_7_gram22_run0 0 0 1 9 (109226265707833) true = box27641_7_gram22_right := by decide +kernel

private def box27641_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram22_left.bind (run row27641Orientation.signs 32 0x7062768186717620612071a9a18771a570956094719370628691978176819641612086b975a97598739871a5b89560949654719385915491978140315490759871a5a1958593819371935391439150919031))).map Grid.toRows)
private def box27641_7_gram23_run0 : Option (Grid 12) := box27641_7_gram23_run0Rows.map Grid.ofRows
private theorem box27641_7_gram23_run0_eq : (box27641_7_gram22_left.bind (run row27641Orientation.signs 32 0x7062768186717620612071a9a18771a570956094719370628691978176819641612086b975a97598739871a5b89560949654719385915491978140315490759871a5a1958593819371935391439150919031)) = box27641_7_gram23_run0 := by decide +kernel

private def box27641_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram23_run0.bind (run row27641Orientation.signs 9 0x7062768186717620612071a9a18771a57095))).map Grid.toRows)
private def box27641_7_gram23_run32 : Option (Grid 12) := box27641_7_gram23_run32Rows.map Grid.ofRows
private theorem box27641_7_gram23_run32_eq : (box27641_7_gram23_run0.bind (run row27641Orientation.signs 9 0x7062768186717620612071a9a18771a57095)) = box27641_7_gram23_run32 := by decide +kernel

private theorem box27641_7_gram23_run : box27641_7_gram22_left.bind (run row27641Orientation.signs 41 0x7062768186717620612071a9a18771a570956094719370628691978176819641612086b975a97598739871a5b89560949654719385915491978140315490759871a5a1958593819371935391439150919031) = box27641_7_gram23_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0x7062768186717620612071a9a18771a570956094719370628691978176819641612086b975a97598739871a5b89560949654719385915491978140315490759871a5a1958593819371935391439150919031 box27641_7_gram23_run0_eq (box27641_7_gram23_run32_eq)

def box27641_7_gram23 : Tree 12 := .close 41 0x7062768186717620612071a9a18771a570956094719370628691978176819641612086b975a97598739871a5b89560949654719385915491978140315490759871a5a1958593819371935391439150919031
private theorem box27641_7_gram23_checked : box27641_7_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram23_run (by decide +kernel)

private def box27641_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram22_right.bind (run row27641Orientation.signs 32 0x70627681703173a871a87398a89771a597838691a84186b9b8a975a973a997a8a3987398a198a897a9876094a841a3414031a19584938193719396b143919031))).map Grid.toRows)
private def box27641_7_gram24_run0 : Option (Grid 12) := box27641_7_gram24_run0Rows.map Grid.ofRows
private theorem box27641_7_gram24_run0_eq : (box27641_7_gram22_right.bind (run row27641Orientation.signs 32 0x70627681703173a871a87398a89771a597838691a84186b9b8a975a973a997a8a3987398a198a897a9876094a841a3414031a19584938193719396b143919031)) = box27641_7_gram24_run0 := by decide +kernel

private theorem box27641_7_gram24_run : box27641_7_gram22_right.bind (run row27641Orientation.signs 32 0x70627681703173a871a87398a89771a597838691a84186b9b8a975a973a997a8a3987398a198a897a9876094a841a3414031a19584938193719396b143919031) = box27641_7_gram24_run0 :=
  box27641_7_gram24_run0_eq

def box27641_7_gram24 : Tree 12 := .close 32 0x70627681703173a871a87398a89771a597838691a84186b9b8a975a973a997a8a3987398a198a897a9876094a841a3414031a19584938193719396b143919031
private theorem box27641_7_gram24_checked : box27641_7_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram24_run (by decide +kernel)

def box27641_7_gram22 : Tree 12 := .split 8 0x75a997a8a897a8417598ba95a1958593 1 9 (109226265707833) box27641_7_gram23 box27641_7_gram24
private theorem box27641_7_gram22_checked : box27641_7_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram22_run box27641_7_gram22_left_eq box27641_7_gram22_right_eq box27641_7_gram23_checked box27641_7_gram24_checked

def box27641_7_gram18 : Tree 12 := .split 6 0x7183739897a8a841a1958193 5 9 (-83358589615951) box27641_7_gram19 box27641_7_gram22
private theorem box27641_7_gram18_checked : box27641_7_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram18_run box27641_7_gram18_left_eq box27641_7_gram18_right_eq box27641_7_gram19_checked box27641_7_gram22_checked

def box27641_7_gram10 : Tree 12 := .split 0 0x0 1 9 (89722844770605) box27641_7_gram11 box27641_7_gram18
private theorem box27641_7_gram10_checked : box27641_7_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram10_run box27641_7_gram10_left_eq box27641_7_gram10_right_eq box27641_7_gram11_checked box27641_7_gram18_checked

private def box27641_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram9_right.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_7_gram25_run0 : Option (Grid 12) := box27641_7_gram25_run0Rows.map Grid.ofRows
private theorem box27641_7_gram25_run0_eq : (box27641_7_gram9_right.bind (run row27641Orientation.signs 1 0x8593)) = box27641_7_gram25_run0 := by decide +kernel

private theorem box27641_7_gram25_run : box27641_7_gram9_right.bind (run row27641Orientation.signs 1 0x8593) = box27641_7_gram25_run0 :=
  box27641_7_gram25_run0_eq

private def box27641_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram25_run0 0 0 1 9 (89722844770605) false).map Grid.toRows)
private def box27641_7_gram25_left : Option (Grid 12) := box27641_7_gram25_leftRows.map Grid.ofRows
private theorem box27641_7_gram25_left_eq : splitChild? row27641Orientation.signs box27641_7_gram25_run0 0 0 1 9 (89722844770605) false = box27641_7_gram25_left := by decide +kernel

private def box27641_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram25_run0 0 0 1 9 (89722844770605) true).map Grid.toRows)
private def box27641_7_gram25_right : Option (Grid 12) := box27641_7_gram25_rightRows.map Grid.ofRows
private theorem box27641_7_gram25_right_eq : splitChild? row27641Orientation.signs box27641_7_gram25_run0 0 0 1 9 (89722844770605) true = box27641_7_gram25_right := by decide +kernel

private def box27641_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram25_left.bind (run row27641Orientation.signs 14 0x916565a461a4a194a96496a154a1a691a961a651a195a19465919641))).map Grid.toRows)
private def box27641_7_gram26_run0 : Option (Grid 12) := box27641_7_gram26_run0Rows.map Grid.ofRows
private theorem box27641_7_gram26_run0_eq : (box27641_7_gram25_left.bind (run row27641Orientation.signs 14 0x916565a461a4a194a96496a154a1a691a961a651a195a19465919641)) = box27641_7_gram26_run0 := by decide +kernel

private theorem box27641_7_gram26_run : box27641_7_gram25_left.bind (run row27641Orientation.signs 14 0x916565a461a4a194a96496a154a1a691a961a651a195a19465919641) = box27641_7_gram26_run0 :=
  box27641_7_gram26_run0_eq

def box27641_7_gram26 : Tree 12 := .close 14 0x916565a461a4a194a96496a154a1a691a961a651a195a19465919641
private theorem box27641_7_gram26_checked : box27641_7_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram26_run (by decide +kernel)

private def box27641_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram25_right.bind (run row27641Orientation.signs 9 0x718373987598a89797a8a841a34181934391))).map Grid.toRows)
private def box27641_7_gram27_run0 : Option (Grid 12) := box27641_7_gram27_run0Rows.map Grid.ofRows
private theorem box27641_7_gram27_run0_eq : (box27641_7_gram25_right.bind (run row27641Orientation.signs 9 0x718373987598a89797a8a841a34181934391)) = box27641_7_gram27_run0 := by decide +kernel

private theorem box27641_7_gram27_run : box27641_7_gram25_right.bind (run row27641Orientation.signs 9 0x718373987598a89797a8a841a34181934391) = box27641_7_gram27_run0 :=
  box27641_7_gram27_run0_eq

private def box27641_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram27_run0 0 0 5 9 (-41883930853837) false).map Grid.toRows)
private def box27641_7_gram27_left : Option (Grid 12) := box27641_7_gram27_leftRows.map Grid.ofRows
private theorem box27641_7_gram27_left_eq : splitChild? row27641Orientation.signs box27641_7_gram27_run0 0 0 5 9 (-41883930853837) false = box27641_7_gram27_left := by decide +kernel

private def box27641_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram27_run0 0 0 5 9 (-41883930853837) true).map Grid.toRows)
private def box27641_7_gram27_right : Option (Grid 12) := box27641_7_gram27_rightRows.map Grid.ofRows
private theorem box27641_7_gram27_right_eq : splitChild? row27641Orientation.signs box27641_7_gram27_run0 0 0 5 9 (-41883930853837) true = box27641_7_gram27_right := by decide +kernel

private def box27641_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram27_left.bind (run row27641Orientation.signs 32 0x81a7a897a18771a575a371939781a84175a975987398a387a18771a5739571939753a84175a97398a187719397817193978171a57395718375a97398978171a5718375a975987398978171a5718375a997a875987398a89797a8a841a395a1958593))).map Grid.toRows)
private def box27641_7_gram28_run0 : Option (Grid 12) := box27641_7_gram28_run0Rows.map Grid.ofRows
private theorem box27641_7_gram28_run0_eq : (box27641_7_gram27_left.bind (run row27641Orientation.signs 32 0x81a7a897a18771a575a371939781a84175a975987398a387a18771a5739571939753a84175a97398a187719397817193978171a57395718375a97398978171a5718375a975987398978171a5718375a997a875987398a89797a8a841a395a1958593)) = box27641_7_gram28_run0 := by decide +kernel

private def box27641_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram28_run0.bind (run row27641Orientation.signs 17 0x81a7a897a18771a575a371939781a84175a975987398a387a18771a5739571939753))).map Grid.toRows)
private def box27641_7_gram28_run32 : Option (Grid 12) := box27641_7_gram28_run32Rows.map Grid.ofRows
private theorem box27641_7_gram28_run32_eq : (box27641_7_gram28_run0.bind (run row27641Orientation.signs 17 0x81a7a897a18771a575a371939781a84175a975987398a387a18771a5739571939753)) = box27641_7_gram28_run32 := by decide +kernel

private theorem box27641_7_gram28_run : box27641_7_gram27_left.bind (run row27641Orientation.signs 49 0x81a7a897a18771a575a371939781a84175a975987398a387a18771a5739571939753a84175a97398a187719397817193978171a57395718375a97398978171a5718375a975987398978171a5718375a997a875987398a89797a8a841a395a1958593) = box27641_7_gram28_run32 :=
  run_from_eq row27641Orientation.signs 32 17 0x81a7a897a18771a575a371939781a84175a975987398a387a18771a5739571939753a84175a97398a187719397817193978171a57395718375a97398978171a5718375a975987398978171a5718375a997a875987398a89797a8a841a395a1958593 box27641_7_gram28_run0_eq (box27641_7_gram28_run32_eq)

def box27641_7_gram28 : Tree 12 := .close 49 0x81a7a897a18771a575a371939781a84175a975987398a387a18771a5739571939753a84175a97398a187719397817193978171a57395718375a97398978171a5718375a975987398978171a5718375a997a875987398a89797a8a841a395a1958593
private theorem box27641_7_gram28_checked : box27641_7_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram28_run (by decide +kernel)

private def box27641_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram27_right.bind (run row27641Orientation.signs 18 0x73a997a8a3987398a897a98797a5a3957395a891978153415490759871a5a19585935091))).map Grid.toRows)
private def box27641_7_gram29_run0 : Option (Grid 12) := box27641_7_gram29_run0Rows.map Grid.ofRows
private theorem box27641_7_gram29_run0_eq : (box27641_7_gram27_right.bind (run row27641Orientation.signs 18 0x73a997a8a3987398a897a98797a5a3957395a891978153415490759871a5a19585935091)) = box27641_7_gram29_run0 := by decide +kernel

private theorem box27641_7_gram29_run : box27641_7_gram27_right.bind (run row27641Orientation.signs 18 0x73a997a8a3987398a897a98797a5a3957395a891978153415490759871a5a19585935091) = box27641_7_gram29_run0 :=
  box27641_7_gram29_run0_eq

def box27641_7_gram29 : Tree 12 := .close 18 0x73a997a8a3987398a897a98797a5a3957395a891978153415490759871a5a19585935091
private theorem box27641_7_gram29_checked : box27641_7_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram29_run (by decide +kernel)

def box27641_7_gram27 : Tree 12 := .split 9 0x718373987598a89797a8a841a34181934391 5 9 (-41883930853837) box27641_7_gram28 box27641_7_gram29
private theorem box27641_7_gram27_checked : box27641_7_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram27_run box27641_7_gram27_left_eq box27641_7_gram27_right_eq box27641_7_gram28_checked box27641_7_gram29_checked

def box27641_7_gram25 : Tree 12 := .split 1 0x8593 1 9 (89722844770605) box27641_7_gram26 box27641_7_gram27
private theorem box27641_7_gram25_checked : box27641_7_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram25_run box27641_7_gram25_left_eq box27641_7_gram25_right_eq box27641_7_gram26_checked box27641_7_gram27_checked

def box27641_7_gram9 : Tree 12 := .split 1 0xa194 5 9 (-62621260234894) box27641_7_gram10 box27641_7_gram25
private theorem box27641_7_gram9_checked : box27641_7_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram9_run box27641_7_gram9_left_eq box27641_7_gram9_right_eq box27641_7_gram10_checked box27641_7_gram25_checked

private def box27641_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram8_right.bind (run row27641Orientation.signs 3 0x2160609496b1))).map Grid.toRows)
private def box27641_7_gram30_run0 : Option (Grid 12) := box27641_7_gram30_run0Rows.map Grid.ofRows
private theorem box27641_7_gram30_run0_eq : (box27641_7_gram8_right.bind (run row27641Orientation.signs 3 0x2160609496b1)) = box27641_7_gram30_run0 := by decide +kernel

private theorem box27641_7_gram30_run : box27641_7_gram8_right.bind (run row27641Orientation.signs 3 0x2160609496b1) = box27641_7_gram30_run0 :=
  box27641_7_gram30_run0_eq

private def box27641_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram30_run0 0 0 5 9 (-62621260234894) false).map Grid.toRows)
private def box27641_7_gram30_left : Option (Grid 12) := box27641_7_gram30_leftRows.map Grid.ofRows
private theorem box27641_7_gram30_left_eq : splitChild? row27641Orientation.signs box27641_7_gram30_run0 0 0 5 9 (-62621260234894) false = box27641_7_gram30_left := by decide +kernel

private def box27641_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram30_run0 0 0 5 9 (-62621260234894) true).map Grid.toRows)
private def box27641_7_gram30_right : Option (Grid 12) := box27641_7_gram30_rightRows.map Grid.ofRows
private theorem box27641_7_gram30_right_eq : splitChild? row27641Orientation.signs box27641_7_gram30_run0 0 0 5 9 (-62621260234894) true = box27641_7_gram30_right := by decide +kernel

private def box27641_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram30_left.bind (run row27641Orientation.signs 5 0x7398a89797a8a841a195))).map Grid.toRows)
private def box27641_7_gram31_run0 : Option (Grid 12) := box27641_7_gram31_run0Rows.map Grid.ofRows
private theorem box27641_7_gram31_run0_eq : (box27641_7_gram30_left.bind (run row27641Orientation.signs 5 0x7398a89797a8a841a195)) = box27641_7_gram31_run0 := by decide +kernel

private theorem box27641_7_gram31_run : box27641_7_gram30_left.bind (run row27641Orientation.signs 5 0x7398a89797a8a841a195) = box27641_7_gram31_run0 :=
  box27641_7_gram31_run0_eq

private def box27641_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram31_run0 0 0 1 9 (153509212796437) false).map Grid.toRows)
private def box27641_7_gram31_left : Option (Grid 12) := box27641_7_gram31_leftRows.map Grid.ofRows
private theorem box27641_7_gram31_left_eq : splitChild? row27641Orientation.signs box27641_7_gram31_run0 0 0 1 9 (153509212796437) false = box27641_7_gram31_left := by decide +kernel

private def box27641_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram31_run0 0 0 1 9 (153509212796437) true).map Grid.toRows)
private def box27641_7_gram31_right : Option (Grid 12) := box27641_7_gram31_rightRows.map Grid.ofRows
private theorem box27641_7_gram31_right_eq : splitChild? row27641Orientation.signs box27641_7_gram31_run0 0 0 1 9 (153509212796437) true = box27641_7_gram31_right := by decide +kernel

private def box27641_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram31_left.bind (run row27641Orientation.signs 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391))).map Grid.toRows)
private def box27641_7_gram32_run0 : Option (Grid 12) := box27641_7_gram32_run0Rows.map Grid.ofRows
private theorem box27641_7_gram32_run0_eq : (box27641_7_gram31_left.bind (run row27641Orientation.signs 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391)) = box27641_7_gram32_run0 := by decide +kernel

private theorem box27641_7_gram32_run : box27641_7_gram31_left.bind (run row27641Orientation.signs 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391) = box27641_7_gram32_run0 :=
  box27641_7_gram32_run0_eq

def box27641_7_gram32 : Tree 12 := .close 18 0x73a87398a8979783a841a34173a997a8a398a987a18484934381a841a341849381934391
private theorem box27641_7_gram32_checked : box27641_7_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram32_run (by decide +kernel)

private def box27641_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram31_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_7_gram33_run0 : Option (Grid 12) := box27641_7_gram33_run0Rows.map Grid.ofRows
private theorem box27641_7_gram33_run0_eq : (box27641_7_gram31_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_7_gram33_run0 := by decide +kernel

private theorem box27641_7_gram33_run : box27641_7_gram31_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_7_gram33_run0 :=
  box27641_7_gram33_run0_eq

def box27641_7_gram33 : Tree 12 := .close 1 0x9051
private theorem box27641_7_gram33_checked : box27641_7_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram33_run (by decide +kernel)

def box27641_7_gram31 : Tree 12 := .split 5 0x7398a89797a8a841a195 1 9 (153509212796437) box27641_7_gram32 box27641_7_gram33
private theorem box27641_7_gram31_checked : box27641_7_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram31_run box27641_7_gram31_left_eq box27641_7_gram31_right_eq box27641_7_gram32_checked box27641_7_gram33_checked

private def box27641_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram30_right.bind (run row27641Orientation.signs 4 0x7398a19585933210))).map Grid.toRows)
private def box27641_7_gram34_run0 : Option (Grid 12) := box27641_7_gram34_run0Rows.map Grid.ofRows
private theorem box27641_7_gram34_run0_eq : (box27641_7_gram30_right.bind (run row27641Orientation.signs 4 0x7398a19585933210)) = box27641_7_gram34_run0 := by decide +kernel

private theorem box27641_7_gram34_run : box27641_7_gram30_right.bind (run row27641Orientation.signs 4 0x7398a19585933210) = box27641_7_gram34_run0 :=
  box27641_7_gram34_run0_eq

private def box27641_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram34_run0 0 0 1 9 (167736528519519) false).map Grid.toRows)
private def box27641_7_gram34_left : Option (Grid 12) := box27641_7_gram34_leftRows.map Grid.ofRows
private theorem box27641_7_gram34_left_eq : splitChild? row27641Orientation.signs box27641_7_gram34_run0 0 0 1 9 (167736528519519) false = box27641_7_gram34_left := by decide +kernel

private def box27641_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram34_run0 0 0 1 9 (167736528519519) true).map Grid.toRows)
private def box27641_7_gram34_right : Option (Grid 12) := box27641_7_gram34_rightRows.map Grid.ofRows
private theorem box27641_7_gram34_right_eq : splitChild? row27641Orientation.signs box27641_7_gram34_run0 0 0 1 9 (167736528519519) true = box27641_7_gram34_right := by decide +kernel

private def box27641_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram34_left.bind (run row27641Orientation.signs 12 0x75a997a875987398a89797a871834381a841a34181934391))).map Grid.toRows)
private def box27641_7_gram35_run0 : Option (Grid 12) := box27641_7_gram35_run0Rows.map Grid.ofRows
private theorem box27641_7_gram35_run0_eq : (box27641_7_gram34_left.bind (run row27641Orientation.signs 12 0x75a997a875987398a89797a871834381a841a34181934391)) = box27641_7_gram35_run0 := by decide +kernel

private theorem box27641_7_gram35_run : box27641_7_gram34_left.bind (run row27641Orientation.signs 12 0x75a997a875987398a89797a871834381a841a34181934391) = box27641_7_gram35_run0 :=
  box27641_7_gram35_run0_eq

private def box27641_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram35_run0 0 0 5 9 (-41883930853837) false).map Grid.toRows)
private def box27641_7_gram35_left : Option (Grid 12) := box27641_7_gram35_leftRows.map Grid.ofRows
private theorem box27641_7_gram35_left_eq : splitChild? row27641Orientation.signs box27641_7_gram35_run0 0 0 5 9 (-41883930853837) false = box27641_7_gram35_left := by decide +kernel

private def box27641_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_7_gram35_run0 0 0 5 9 (-41883930853837) true).map Grid.toRows)
private def box27641_7_gram35_right : Option (Grid 12) := box27641_7_gram35_rightRows.map Grid.ofRows
private theorem box27641_7_gram35_right_eq : splitChild? row27641Orientation.signs box27641_7_gram35_run0 0 0 5 9 (-41883930853837) true = box27641_7_gram35_right := by decide +kernel

private def box27641_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram35_left.bind (run row27641Orientation.signs 32 0x51a7a18771a575a37193a841a34175a975987398a897a387a18771a5739571939781a84175a975987398a897a18771a573957193978175a997a871a573957193a84175987395a1958593))).map Grid.toRows)
private def box27641_7_gram36_run0 : Option (Grid 12) := box27641_7_gram36_run0Rows.map Grid.ofRows
private theorem box27641_7_gram36_run0_eq : (box27641_7_gram35_left.bind (run row27641Orientation.signs 32 0x51a7a18771a575a37193a841a34175a975987398a897a387a18771a5739571939781a84175a975987398a897a18771a573957193978175a997a871a573957193a84175987395a1958593)) = box27641_7_gram36_run0 := by decide +kernel

private def box27641_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram36_run0.bind (run row27641Orientation.signs 5 0x51a7a18771a575a37193))).map Grid.toRows)
private def box27641_7_gram36_run32 : Option (Grid 12) := box27641_7_gram36_run32Rows.map Grid.ofRows
private theorem box27641_7_gram36_run32_eq : (box27641_7_gram36_run0.bind (run row27641Orientation.signs 5 0x51a7a18771a575a37193)) = box27641_7_gram36_run32 := by decide +kernel

private theorem box27641_7_gram36_run : box27641_7_gram35_left.bind (run row27641Orientation.signs 37 0x51a7a18771a575a37193a841a34175a975987398a897a387a18771a5739571939781a84175a975987398a897a18771a573957193978175a997a871a573957193a84175987395a1958593) = box27641_7_gram36_run32 :=
  run_from_eq row27641Orientation.signs 32 5 0x51a7a18771a575a37193a841a34175a975987398a897a387a18771a5739571939781a84175a975987398a897a18771a573957193978175a997a871a573957193a84175987395a1958593 box27641_7_gram36_run0_eq (box27641_7_gram36_run32_eq)

def box27641_7_gram36 : Tree 12 := .close 37 0x51a7a18771a575a37193a841a34175a975987398a897a387a18771a5739571939781a84175a975987398a897a18771a573957193978175a997a871a573957193a84175987395a1958593
private theorem box27641_7_gram36_checked : box27641_7_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box27641_7_gram36_run (by decide +kernel)

private def box27641_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram35_right.bind (run row27641Orientation.signs 11 0xa398a897a98797a5a89397837598a387a39573958593))).map Grid.toRows)
private def box27641_7_gram37_run0 : Option (Grid 12) := box27641_7_gram37_run0Rows.map Grid.ofRows
private theorem box27641_7_gram37_run0_eq : (box27641_7_gram35_right.bind (run row27641Orientation.signs 11 0xa398a897a98797a5a89397837598a387a39573958593)) = box27641_7_gram37_run0 := by decide +kernel

private theorem box27641_7_gram37_run : box27641_7_gram35_right.bind (run row27641Orientation.signs 11 0xa398a897a98797a5a89397837598a387a39573958593) = box27641_7_gram37_run0 :=
  box27641_7_gram37_run0_eq

def box27641_7_gram37 : Tree 12 := .close 11 0xa398a897a98797a5a89397837598a387a39573958593
private theorem box27641_7_gram37_checked : box27641_7_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram37_run (by decide +kernel)

def box27641_7_gram35 : Tree 12 := .split 12 0x75a997a875987398a89797a871834381a841a34181934391 5 9 (-41883930853837) box27641_7_gram36 box27641_7_gram37
private theorem box27641_7_gram35_checked : box27641_7_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box27641_7_gram35_run box27641_7_gram35_left_eq box27641_7_gram35_right_eq box27641_7_gram36_checked box27641_7_gram37_checked

private def box27641_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_7_gram34_right.bind (run row27641Orientation.signs 32 0x206363b132b16081b26163216021328021808230632061206310321086b9609432b1b8914081b26180316021849021808230b19381938093804396b143919031))).map Grid.toRows)
private def box27641_7_gram38_run0 : Option (Grid 12) := box27641_7_gram38_run0Rows.map Grid.ofRows
private theorem box27641_7_gram38_run0_eq : (box27641_7_gram34_right.bind (run row27641Orientation.signs 32 0x206363b132b16081b26163216021328021808230632061206310321086b9609432b1b8914081b26180316021849021808230b19381938093804396b143919031)) = box27641_7_gram38_run0 := by decide +kernel

private theorem box27641_7_gram38_run : box27641_7_gram34_right.bind (run row27641Orientation.signs 32 0x206363b132b16081b26163216021328021808230632061206310321086b9609432b1b8914081b26180316021849021808230b19381938093804396b143919031) = box27641_7_gram38_run0 :=
  box27641_7_gram38_run0_eq

def box27641_7_gram38 : Tree 12 := .close 32 0x206363b132b16081b26163216021328021808230632061206310321086b9609432b1b8914081b26180316021849021808230b19381938093804396b143919031
private theorem box27641_7_gram38_checked : box27641_7_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box27641_7_gram38_run (by decide +kernel)

def box27641_7_gram34 : Tree 12 := .split 4 0x7398a19585933210 1 9 (167736528519519) box27641_7_gram35 box27641_7_gram38
private theorem box27641_7_gram34_checked : box27641_7_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram34_run box27641_7_gram34_left_eq box27641_7_gram34_right_eq box27641_7_gram35_checked box27641_7_gram38_checked

def box27641_7_gram30 : Tree 12 := .split 3 0x2160609496b1 5 9 (-62621260234894) box27641_7_gram31 box27641_7_gram34
private theorem box27641_7_gram30_checked : box27641_7_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram30_run box27641_7_gram30_left_eq box27641_7_gram30_right_eq box27641_7_gram31_checked box27641_7_gram34_checked

def box27641_7_gram8 : Tree 12 := .split 0 0x0 1 9 (128729686645062) box27641_7_gram9 box27641_7_gram30
private theorem box27641_7_gram8_checked : box27641_7_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_7_gram8_run box27641_7_gram8_left_eq box27641_7_gram8_right_eq box27641_7_gram9_checked box27641_7_gram30_checked

def box27641_7_gram0 : Tree 12 := .split 4 0xa89797a891848531 5 9 (-104095918997008) box27641_7_gram1 box27641_7_gram8
private theorem box27641_7_gram0_checked : box27641_7_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_7_start = true :=
  Tree.checkToFrom_split_eq box27641_7_gram0_run box27641_7_gram0_left_eq box27641_7_gram0_right_eq box27641_7_gram1_checked box27641_7_gram8_checked

def box27641_7 : CoherenceTree 12 := .box box27641_7_gram0

theorem box27641_7_checked : box27641_7.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27641_7_gram0)
    box27641_7_start_eq box27641_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
