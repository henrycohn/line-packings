module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11133_11_start : Option (Grid 12) := box11133_11_startRows.map Grid.ofRows
private theorem box11133_11_start_eq : (some (angleStart row11133Pattern row11133Cuts (207851678114774, 208221114021707))) = box11133_11_start := by decide +kernel

private def box11133_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a974a995a77261))).map Grid.toRows)
private def box11133_11_gram0_run0 : Option (Grid 12) := box11133_11_gram0_run0Rows.map Grid.ofRows
private theorem box11133_11_gram0_run0_eq : (box11133_11_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a974a995a77261)) = box11133_11_gram0_run0 := by decide +kernel

private theorem box11133_11_gram0_run : box11133_11_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a974a995a77261) = box11133_11_gram0_run0 :=
  box11133_11_gram0_run0_eq

private def box11133_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram0_run0 0 0 3 6 (113014422351686) false).map Grid.toRows)
private def box11133_11_gram0_left : Option (Grid 12) := box11133_11_gram0_leftRows.map Grid.ofRows
private theorem box11133_11_gram0_left_eq : splitChild? row11133Orientation.signs box11133_11_gram0_run0 0 0 3 6 (113014422351686) false = box11133_11_gram0_left := by decide +kernel

private def box11133_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram0_run0 0 0 3 6 (113014422351686) true).map Grid.toRows)
private def box11133_11_gram0_right : Option (Grid 12) := box11133_11_gram0_rightRows.map Grid.ofRows
private theorem box11133_11_gram0_right_eq : splitChild? row11133Orientation.signs box11133_11_gram0_run0 0 0 3 6 (113014422351686) true = box11133_11_gram0_right := by decide +kernel

private theorem box11133_11_gram1_run : box11133_11_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram0_left

private def box11133_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram0_left 0 0 3 4 (104143206257738) false).map Grid.toRows)
private def box11133_11_gram1_left : Option (Grid 12) := box11133_11_gram1_leftRows.map Grid.ofRows
private theorem box11133_11_gram1_left_eq : splitChild? row11133Orientation.signs box11133_11_gram0_left 0 0 3 4 (104143206257738) false = box11133_11_gram1_left := by decide +kernel

private def box11133_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram0_left 0 0 3 4 (104143206257738) true).map Grid.toRows)
private def box11133_11_gram1_right : Option (Grid 12) := box11133_11_gram1_rightRows.map Grid.ofRows
private theorem box11133_11_gram1_right_eq : splitChild? row11133Orientation.signs box11133_11_gram0_left 0 0 3 4 (104143206257738) true = box11133_11_gram1_right := by decide +kernel

private theorem box11133_11_gram2_run : box11133_11_gram1_left.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram1_left :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram1_left

private def box11133_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram1_left 0 0 3 6 (69255196378392) false).map Grid.toRows)
private def box11133_11_gram2_left : Option (Grid 12) := box11133_11_gram2_leftRows.map Grid.ofRows
private theorem box11133_11_gram2_left_eq : splitChild? row11133Orientation.signs box11133_11_gram1_left 0 0 3 6 (69255196378392) false = box11133_11_gram2_left := by decide +kernel

private def box11133_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram1_left 0 0 3 6 (69255196378392) true).map Grid.toRows)
private def box11133_11_gram2_right : Option (Grid 12) := box11133_11_gram2_rightRows.map Grid.ofRows
private theorem box11133_11_gram2_right_eq : splitChild? row11133Orientation.signs box11133_11_gram1_left 0 0 3 6 (69255196378392) true = box11133_11_gram2_right := by decide +kernel

private theorem box11133_11_gram3_run : box11133_11_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram2_left

private def box11133_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram2_left 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11133_11_gram3_left : Option (Grid 12) := box11133_11_gram3_leftRows.map Grid.ofRows
private theorem box11133_11_gram3_left_eq : splitChild? row11133Orientation.signs box11133_11_gram2_left 0 0 3 4 (64819588331418) false = box11133_11_gram3_left := by decide +kernel

private def box11133_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram2_left 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11133_11_gram3_right : Option (Grid 12) := box11133_11_gram3_rightRows.map Grid.ofRows
private theorem box11133_11_gram3_right_eq : splitChild? row11133Orientation.signs box11133_11_gram2_left 0 0 3 4 (64819588331418) true = box11133_11_gram3_right := by decide +kernel

private theorem box11133_11_gram4_run : box11133_11_gram3_left.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram3_left :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram3_left

private def box11133_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram3_left 0 0 3 6 (47375583391745) false).map Grid.toRows)
private def box11133_11_gram4_left : Option (Grid 12) := box11133_11_gram4_leftRows.map Grid.ofRows
private theorem box11133_11_gram4_left_eq : splitChild? row11133Orientation.signs box11133_11_gram3_left 0 0 3 6 (47375583391745) false = box11133_11_gram4_left := by decide +kernel

private def box11133_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram3_left 0 0 3 6 (47375583391745) true).map Grid.toRows)
private def box11133_11_gram4_right : Option (Grid 12) := box11133_11_gram4_rightRows.map Grid.ofRows
private theorem box11133_11_gram4_right_eq : splitChild? row11133Orientation.signs box11133_11_gram3_left 0 0 3 6 (47375583391745) true = box11133_11_gram4_right := by decide +kernel

private def box11133_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram4_left.bind (run row11133Orientation.signs 7 0x3260603232606032326093646031))).map Grid.toRows)
private def box11133_11_gram5_run0 : Option (Grid 12) := box11133_11_gram5_run0Rows.map Grid.ofRows
private theorem box11133_11_gram5_run0_eq : (box11133_11_gram4_left.bind (run row11133Orientation.signs 7 0x3260603232606032326093646031)) = box11133_11_gram5_run0 := by decide +kernel

private theorem box11133_11_gram5_run : box11133_11_gram4_left.bind (run row11133Orientation.signs 7 0x3260603232606032326093646031) = box11133_11_gram5_run0 :=
  box11133_11_gram5_run0_eq

private def box11133_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram5_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11133_11_gram5_left : Option (Grid 12) := box11133_11_gram5_leftRows.map Grid.ofRows
private theorem box11133_11_gram5_left_eq : splitChild? row11133Orientation.signs box11133_11_gram5_run0 0 0 3 4 (45157779368258) false = box11133_11_gram5_left := by decide +kernel

private def box11133_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram5_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11133_11_gram5_right : Option (Grid 12) := box11133_11_gram5_rightRows.map Grid.ofRows
private theorem box11133_11_gram5_right_eq : splitChild? row11133Orientation.signs box11133_11_gram5_run0 0 0 3 4 (45157779368258) true = box11133_11_gram5_right := by decide +kernel

private def box11133_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram5_left.bind (run row11133Orientation.signs 11 0x312032b4b3848493426321633260b398936460439341))).map Grid.toRows)
private def box11133_11_gram6_run0 : Option (Grid 12) := box11133_11_gram6_run0Rows.map Grid.ofRows
private theorem box11133_11_gram6_run0_eq : (box11133_11_gram5_left.bind (run row11133Orientation.signs 11 0x312032b4b3848493426321633260b398936460439341)) = box11133_11_gram6_run0 := by decide +kernel

private theorem box11133_11_gram6_run : box11133_11_gram5_left.bind (run row11133Orientation.signs 11 0x312032b4b3848493426321633260b398936460439341) = box11133_11_gram6_run0 :=
  box11133_11_gram6_run0_eq

def box11133_11_gram6 : Tree 12 := .close 11 0x312032b4b3848493426321633260b398936460439341
private theorem box11133_11_gram6_checked : box11133_11_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram6_run (by decide +kernel)

private def box11133_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram5_right.bind (run row11133Orientation.signs 23 0x4098849690b48694b09484b38493b9838643b04390438043b342b04284903240b398936484934263904390414031))).map Grid.toRows)
private def box11133_11_gram7_run0 : Option (Grid 12) := box11133_11_gram7_run0Rows.map Grid.ofRows
private theorem box11133_11_gram7_run0_eq : (box11133_11_gram5_right.bind (run row11133Orientation.signs 23 0x4098849690b48694b09484b38493b9838643b04390438043b342b04284903240b398936484934263904390414031)) = box11133_11_gram7_run0 := by decide +kernel

private theorem box11133_11_gram7_run : box11133_11_gram5_right.bind (run row11133Orientation.signs 23 0x4098849690b48694b09484b38493b9838643b04390438043b342b04284903240b398936484934263904390414031) = box11133_11_gram7_run0 :=
  box11133_11_gram7_run0_eq

def box11133_11_gram7 : Tree 12 := .close 23 0x4098849690b48694b09484b38493b9838643b04390438043b342b04284903240b398936484934263904390414031
private theorem box11133_11_gram7_checked : box11133_11_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram7_run (by decide +kernel)

def box11133_11_gram5 : Tree 12 := .split 7 0x3260603232606032326093646031 3 4 (45157779368258) box11133_11_gram6 box11133_11_gram7
private theorem box11133_11_gram5_checked : box11133_11_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram5_run box11133_11_gram5_left_eq box11133_11_gram5_right_eq box11133_11_gram6_checked box11133_11_gram7_checked

private def box11133_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram4_right.bind (run row11133Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11133_11_gram8_run0 : Option (Grid 12) := box11133_11_gram8_run0Rows.map Grid.ofRows
private theorem box11133_11_gram8_run0_eq : (box11133_11_gram4_right.bind (run row11133Orientation.signs 1 0x6031)) = box11133_11_gram8_run0 := by decide +kernel

private theorem box11133_11_gram8_run : box11133_11_gram4_right.bind (run row11133Orientation.signs 1 0x6031) = box11133_11_gram8_run0 :=
  box11133_11_gram8_run0_eq

private def box11133_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram8_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11133_11_gram8_left : Option (Grid 12) := box11133_11_gram8_leftRows.map Grid.ofRows
private theorem box11133_11_gram8_left_eq : splitChild? row11133Orientation.signs box11133_11_gram8_run0 0 0 3 4 (45157779368258) false = box11133_11_gram8_left := by decide +kernel

private def box11133_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram8_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11133_11_gram8_right : Option (Grid 12) := box11133_11_gram8_rightRows.map Grid.ofRows
private theorem box11133_11_gram8_right_eq : splitChild? row11133Orientation.signs box11133_11_gram8_run0 0 0 3 4 (45157779368258) true = box11133_11_gram8_right := by decide +kernel

private def box11133_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram8_left.bind (run row11133Orientation.signs 32 0x312032baa3b993b8b39821b6a2b5b2a5b694b983b183b943b643b243b143b342a342b698b398a2b5b2a5b943b243b342b398a2b5b2a54263b943b243b3423260a2b581934263b24360313260b39893648143614360434031))).map Grid.toRows)
private def box11133_11_gram9_run0 : Option (Grid 12) := box11133_11_gram9_run0Rows.map Grid.ofRows
private theorem box11133_11_gram9_run0_eq : (box11133_11_gram8_left.bind (run row11133Orientation.signs 32 0x312032baa3b993b8b39821b6a2b5b2a5b694b983b183b943b643b243b143b342a342b698b398a2b5b2a5b943b243b342b398a2b5b2a54263b943b243b3423260a2b581934263b24360313260b39893648143614360434031)) = box11133_11_gram9_run0 := by decide +kernel

private def box11133_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram9_run0.bind (run row11133Orientation.signs 12 0x312032baa3b993b8b39821b6a2b5b2a5b694b983b183b943))).map Grid.toRows)
private def box11133_11_gram9_run32 : Option (Grid 12) := box11133_11_gram9_run32Rows.map Grid.ofRows
private theorem box11133_11_gram9_run32_eq : (box11133_11_gram9_run0.bind (run row11133Orientation.signs 12 0x312032baa3b993b8b39821b6a2b5b2a5b694b983b183b943)) = box11133_11_gram9_run32 := by decide +kernel

private theorem box11133_11_gram9_run : box11133_11_gram8_left.bind (run row11133Orientation.signs 44 0x312032baa3b993b8b39821b6a2b5b2a5b694b983b183b943b643b243b143b342a342b698b398a2b5b2a5b943b243b342b398a2b5b2a54263b943b243b3423260a2b581934263b24360313260b39893648143614360434031) = box11133_11_gram9_run32 :=
  run_from_eq row11133Orientation.signs 32 12 0x312032baa3b993b8b39821b6a2b5b2a5b694b983b183b943b643b243b143b342a342b698b398a2b5b2a5b943b243b342b398a2b5b2a54263b943b243b3423260a2b581934263b24360313260b39893648143614360434031 box11133_11_gram9_run0_eq (box11133_11_gram9_run32_eq)

def box11133_11_gram9 : Tree 12 := .close 44 0x312032baa3b993b8b39821b6a2b5b2a5b694b983b183b943b643b243b143b342a342b698b398a2b5b2a5b943b243b342b398a2b5b2a54263b943b243b3423260a2b581934263b24360313260b39893648143614360434031
private theorem box11133_11_gram9_checked : box11133_11_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram9_run (by decide +kernel)

private def box11133_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram8_right.bind (run row11133Orientation.signs 16 0xb08484b38493b0438043b04293b8b3988493b943b043b3423240b39893644031))).map Grid.toRows)
private def box11133_11_gram10_run0 : Option (Grid 12) := box11133_11_gram10_run0Rows.map Grid.ofRows
private theorem box11133_11_gram10_run0_eq : (box11133_11_gram8_right.bind (run row11133Orientation.signs 16 0xb08484b38493b0438043b04293b8b3988493b943b043b3423240b39893644031)) = box11133_11_gram10_run0 := by decide +kernel

private theorem box11133_11_gram10_run : box11133_11_gram8_right.bind (run row11133Orientation.signs 16 0xb08484b38493b0438043b04293b8b3988493b943b043b3423240b39893644031) = box11133_11_gram10_run0 :=
  box11133_11_gram10_run0_eq

def box11133_11_gram10 : Tree 12 := .close 16 0xb08484b38493b0438043b04293b8b3988493b943b043b3423240b39893644031
private theorem box11133_11_gram10_checked : box11133_11_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram10_run (by decide +kernel)

def box11133_11_gram8 : Tree 12 := .split 1 0x6031 3 4 (45157779368258) box11133_11_gram9 box11133_11_gram10
private theorem box11133_11_gram8_checked : box11133_11_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram8_run box11133_11_gram8_left_eq box11133_11_gram8_right_eq box11133_11_gram9_checked box11133_11_gram10_checked

def box11133_11_gram4 : Tree 12 := .split 0 0x0 3 6 (47375583391745) box11133_11_gram5 box11133_11_gram8
private theorem box11133_11_gram4_checked : box11133_11_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram4_run box11133_11_gram4_left_eq box11133_11_gram4_right_eq box11133_11_gram5_checked box11133_11_gram8_checked

private def box11133_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031))).map Grid.toRows)
private def box11133_11_gram11_run0 : Option (Grid 12) := box11133_11_gram11_run0Rows.map Grid.ofRows
private theorem box11133_11_gram11_run0_eq : (box11133_11_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031)) = box11133_11_gram11_run0 := by decide +kernel

private theorem box11133_11_gram11_run : box11133_11_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031) = box11133_11_gram11_run0 :=
  box11133_11_gram11_run0_eq

private def box11133_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram11_run0 0 0 3 6 (47375583391745) false).map Grid.toRows)
private def box11133_11_gram11_left : Option (Grid 12) := box11133_11_gram11_leftRows.map Grid.ofRows
private theorem box11133_11_gram11_left_eq : splitChild? row11133Orientation.signs box11133_11_gram11_run0 0 0 3 6 (47375583391745) false = box11133_11_gram11_left := by decide +kernel

private def box11133_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram11_run0 0 0 3 6 (47375583391745) true).map Grid.toRows)
private def box11133_11_gram11_right : Option (Grid 12) := box11133_11_gram11_rightRows.map Grid.ofRows
private theorem box11133_11_gram11_right_eq : splitChild? row11133Orientation.signs box11133_11_gram11_run0 0 0 3 6 (47375583391745) true = box11133_11_gram11_right := by decide +kernel

private def box11133_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram11_left.bind (run row11133Orientation.signs 2 0xb043b342))).map Grid.toRows)
private def box11133_11_gram12_run0 : Option (Grid 12) := box11133_11_gram12_run0Rows.map Grid.ofRows
private theorem box11133_11_gram12_run0_eq : (box11133_11_gram11_left.bind (run row11133Orientation.signs 2 0xb043b342)) = box11133_11_gram12_run0 := by decide +kernel

private theorem box11133_11_gram12_run : box11133_11_gram11_left.bind (run row11133Orientation.signs 2 0xb043b342) = box11133_11_gram12_run0 :=
  box11133_11_gram12_run0_eq

private def box11133_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram12_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11133_11_gram12_left : Option (Grid 12) := box11133_11_gram12_leftRows.map Grid.ofRows
private theorem box11133_11_gram12_left_eq : splitChild? row11133Orientation.signs box11133_11_gram12_run0 0 0 3 4 (84481397294578) false = box11133_11_gram12_left := by decide +kernel

private def box11133_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram12_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11133_11_gram12_right : Option (Grid 12) := box11133_11_gram12_rightRows.map Grid.ofRows
private theorem box11133_11_gram12_right_eq : splitChild? row11133Orientation.signs box11133_11_gram12_run0 0 0 3 4 (84481397294578) true = box11133_11_gram12_right := by decide +kernel

private def box11133_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram12_left.bind (run row11133Orientation.signs 19 0xb094b08484b38493b983b0439043b342b0423240b398b2a59364a27372634263904140313240))).map Grid.toRows)
private def box11133_11_gram13_run0 : Option (Grid 12) := box11133_11_gram13_run0Rows.map Grid.ofRows
private theorem box11133_11_gram13_run0_eq : (box11133_11_gram12_left.bind (run row11133Orientation.signs 19 0xb094b08484b38493b983b0439043b342b0423240b398b2a59364a27372634263904140313240)) = box11133_11_gram13_run0 := by decide +kernel

private theorem box11133_11_gram13_run : box11133_11_gram12_left.bind (run row11133Orientation.signs 19 0xb094b08484b38493b983b0439043b342b0423240b398b2a59364a27372634263904140313240) = box11133_11_gram13_run0 :=
  box11133_11_gram13_run0_eq

def box11133_11_gram13 : Tree 12 := .close 19 0xb094b08484b38493b983b0439043b342b0423240b398b2a59364a27372634263904140313240
private theorem box11133_11_gram13_checked : box11133_11_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram13_run (by decide +kernel)

private def box11133_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram12_right.bind (run row11133Orientation.signs 21 0x9386869463949384864384b08490b0439043b342b0423240b398b2a59364a2737263a342904140313240))).map Grid.toRows)
private def box11133_11_gram14_run0 : Option (Grid 12) := box11133_11_gram14_run0Rows.map Grid.ofRows
private theorem box11133_11_gram14_run0_eq : (box11133_11_gram12_right.bind (run row11133Orientation.signs 21 0x9386869463949384864384b08490b0439043b342b0423240b398b2a59364a2737263a342904140313240)) = box11133_11_gram14_run0 := by decide +kernel

private theorem box11133_11_gram14_run : box11133_11_gram12_right.bind (run row11133Orientation.signs 21 0x9386869463949384864384b08490b0439043b342b0423240b398b2a59364a2737263a342904140313240) = box11133_11_gram14_run0 :=
  box11133_11_gram14_run0_eq

def box11133_11_gram14 : Tree 12 := .close 21 0x9386869463949384864384b08490b0439043b342b0423240b398b2a59364a2737263a342904140313240
private theorem box11133_11_gram14_checked : box11133_11_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram14_run (by decide +kernel)

def box11133_11_gram12 : Tree 12 := .split 2 0xb043b342 3 4 (84481397294578) box11133_11_gram13 box11133_11_gram14
private theorem box11133_11_gram12_checked : box11133_11_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram12_run box11133_11_gram12_left_eq box11133_11_gram12_right_eq box11133_11_gram13_checked box11133_11_gram14_checked

private def box11133_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram11_right.bind (run row11133Orientation.signs 2 0xb043b342))).map Grid.toRows)
private def box11133_11_gram15_run0 : Option (Grid 12) := box11133_11_gram15_run0Rows.map Grid.ofRows
private theorem box11133_11_gram15_run0_eq : (box11133_11_gram11_right.bind (run row11133Orientation.signs 2 0xb043b342)) = box11133_11_gram15_run0 := by decide +kernel

private theorem box11133_11_gram15_run : box11133_11_gram11_right.bind (run row11133Orientation.signs 2 0xb043b342) = box11133_11_gram15_run0 :=
  box11133_11_gram15_run0_eq

private def box11133_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram15_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11133_11_gram15_left : Option (Grid 12) := box11133_11_gram15_leftRows.map Grid.ofRows
private theorem box11133_11_gram15_left_eq : splitChild? row11133Orientation.signs box11133_11_gram15_run0 0 0 3 4 (84481397294578) false = box11133_11_gram15_left := by decide +kernel

private def box11133_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram15_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11133_11_gram15_right : Option (Grid 12) := box11133_11_gram15_rightRows.map Grid.ofRows
private theorem box11133_11_gram15_right_eq : splitChild? row11133Orientation.signs box11133_11_gram15_run0 0 0 3 4 (84481397294578) true = box11133_11_gram15_right := by decide +kernel

private def box11133_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram15_left.bind (run row11133Orientation.signs 30 0x83969386869463949384864384b08490b04380439062b342b04260328490b2a592644263b243a243924390433240b398936442636043904140313240))).map Grid.toRows)
private def box11133_11_gram16_run0 : Option (Grid 12) := box11133_11_gram16_run0Rows.map Grid.ofRows
private theorem box11133_11_gram16_run0_eq : (box11133_11_gram15_left.bind (run row11133Orientation.signs 30 0x83969386869463949384864384b08490b04380439062b342b04260328490b2a592644263b243a243924390433240b398936442636043904140313240)) = box11133_11_gram16_run0 := by decide +kernel

private theorem box11133_11_gram16_run : box11133_11_gram15_left.bind (run row11133Orientation.signs 30 0x83969386869463949384864384b08490b04380439062b342b04260328490b2a592644263b243a243924390433240b398936442636043904140313240) = box11133_11_gram16_run0 :=
  box11133_11_gram16_run0_eq

def box11133_11_gram16 : Tree 12 := .close 30 0x83969386869463949384864384b08490b04380439062b342b04260328490b2a592644263b243a243924390433240b398936442636043904140313240
private theorem box11133_11_gram16_checked : box11133_11_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram16_run (by decide +kernel)

private def box11133_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram15_right.bind (run row11133Orientation.signs 32 0x431040b8b098b9a7b043904380439062b7428490b398b9a7a9649264b9837263426374a29062b742b342b042a632603232407430b2a593649264a263726342637063a643924360439362a342603240313240))).map Grid.toRows)
private def box11133_11_gram17_run0 : Option (Grid 12) := box11133_11_gram17_run0Rows.map Grid.ofRows
private theorem box11133_11_gram17_run0_eq : (box11133_11_gram15_right.bind (run row11133Orientation.signs 32 0x431040b8b098b9a7b043904380439062b7428490b398b9a7a9649264b9837263426374a29062b742b342b042a632603232407430b2a593649264a263726342637063a643924360439362a342603240313240)) = box11133_11_gram17_run0 := by decide +kernel

private def box11133_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram17_run0.bind (run row11133Orientation.signs 9 0x431040b8b098b9a7b043904380439062b742))).map Grid.toRows)
private def box11133_11_gram17_run32 : Option (Grid 12) := box11133_11_gram17_run32Rows.map Grid.ofRows
private theorem box11133_11_gram17_run32_eq : (box11133_11_gram17_run0.bind (run row11133Orientation.signs 9 0x431040b8b098b9a7b043904380439062b742)) = box11133_11_gram17_run32 := by decide +kernel

private theorem box11133_11_gram17_run : box11133_11_gram15_right.bind (run row11133Orientation.signs 41 0x431040b8b098b9a7b043904380439062b7428490b398b9a7a9649264b9837263426374a29062b742b342b042a632603232407430b2a593649264a263726342637063a643924360439362a342603240313240) = box11133_11_gram17_run32 :=
  run_from_eq row11133Orientation.signs 32 9 0x431040b8b098b9a7b043904380439062b7428490b398b9a7a9649264b9837263426374a29062b742b342b042a632603232407430b2a593649264a263726342637063a643924360439362a342603240313240 box11133_11_gram17_run0_eq (box11133_11_gram17_run32_eq)

def box11133_11_gram17 : Tree 12 := .close 41 0x431040b8b098b9a7b043904380439062b7428490b398b9a7a9649264b9837263426374a29062b742b342b042a632603232407430b2a593649264a263726342637063a643924360439362a342603240313240
private theorem box11133_11_gram17_checked : box11133_11_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram17_run (by decide +kernel)

def box11133_11_gram15 : Tree 12 := .split 2 0xb043b342 3 4 (84481397294578) box11133_11_gram16 box11133_11_gram17
private theorem box11133_11_gram15_checked : box11133_11_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram15_run box11133_11_gram15_left_eq box11133_11_gram15_right_eq box11133_11_gram16_checked box11133_11_gram17_checked

def box11133_11_gram11 : Tree 12 := .split 3 0x3240a3424031 3 6 (47375583391745) box11133_11_gram12 box11133_11_gram15
private theorem box11133_11_gram11_checked : box11133_11_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram11_run box11133_11_gram11_left_eq box11133_11_gram11_right_eq box11133_11_gram12_checked box11133_11_gram15_checked

def box11133_11_gram3 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11133_11_gram4 box11133_11_gram11
private theorem box11133_11_gram3_checked : box11133_11_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram3_run box11133_11_gram3_left_eq box11133_11_gram3_right_eq box11133_11_gram4_checked box11133_11_gram11_checked

private theorem box11133_11_gram18_run : box11133_11_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram2_right

private def box11133_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram2_right 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11133_11_gram18_left : Option (Grid 12) := box11133_11_gram18_leftRows.map Grid.ofRows
private theorem box11133_11_gram18_left_eq : splitChild? row11133Orientation.signs box11133_11_gram2_right 0 0 3 4 (64819588331418) false = box11133_11_gram18_left := by decide +kernel

private def box11133_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram2_right 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11133_11_gram18_right : Option (Grid 12) := box11133_11_gram18_rightRows.map Grid.ofRows
private theorem box11133_11_gram18_right_eq : splitChild? row11133Orientation.signs box11133_11_gram2_right 0 0 3 4 (64819588331418) true = box11133_11_gram18_right := by decide +kernel

private def box11133_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram18_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11133_11_gram19_run0 : Option (Grid 12) := box11133_11_gram19_run0Rows.map Grid.ofRows
private theorem box11133_11_gram19_run0_eq : (box11133_11_gram18_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_11_gram19_run0 := by decide +kernel

private theorem box11133_11_gram19_run : box11133_11_gram18_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_11_gram19_run0 :=
  box11133_11_gram19_run0_eq

private def box11133_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram19_run0 0 0 3 6 (91134809365039) false).map Grid.toRows)
private def box11133_11_gram19_left : Option (Grid 12) := box11133_11_gram19_leftRows.map Grid.ofRows
private theorem box11133_11_gram19_left_eq : splitChild? row11133Orientation.signs box11133_11_gram19_run0 0 0 3 6 (91134809365039) false = box11133_11_gram19_left := by decide +kernel

private def box11133_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram19_run0 0 0 3 6 (91134809365039) true).map Grid.toRows)
private def box11133_11_gram19_right : Option (Grid 12) := box11133_11_gram19_rightRows.map Grid.ofRows
private theorem box11133_11_gram19_right_eq : splitChild? row11133Orientation.signs box11133_11_gram19_run0 0 0 3 6 (91134809365039) true = box11133_11_gram19_right := by decide +kernel

private theorem box11133_11_gram20_run : box11133_11_gram19_left.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram19_left :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram19_left

private def box11133_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram19_left 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11133_11_gram20_left : Option (Grid 12) := box11133_11_gram20_leftRows.map Grid.ofRows
private theorem box11133_11_gram20_left_eq : splitChild? row11133Orientation.signs box11133_11_gram19_left 0 0 3 4 (45157779368258) false = box11133_11_gram20_left := by decide +kernel

private def box11133_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram19_left 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11133_11_gram20_right : Option (Grid 12) := box11133_11_gram20_rightRows.map Grid.ofRows
private theorem box11133_11_gram20_right_eq : splitChild? row11133Orientation.signs box11133_11_gram19_left 0 0 3 4 (45157779368258) true = box11133_11_gram20_right := by decide +kernel

private theorem box11133_11_gram21_run : box11133_11_gram20_left.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram20_left :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram20_left

private def box11133_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram20_left 0 0 3 6 (80195002871715) false).map Grid.toRows)
private def box11133_11_gram21_left : Option (Grid 12) := box11133_11_gram21_leftRows.map Grid.ofRows
private theorem box11133_11_gram21_left_eq : splitChild? row11133Orientation.signs box11133_11_gram20_left 0 0 3 6 (80195002871715) false = box11133_11_gram21_left := by decide +kernel

private def box11133_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram20_left 0 0 3 6 (80195002871715) true).map Grid.toRows)
private def box11133_11_gram21_right : Option (Grid 12) := box11133_11_gram21_rightRows.map Grid.ofRows
private theorem box11133_11_gram21_right_eq : splitChild? row11133Orientation.signs box11133_11_gram20_left 0 0 3 6 (80195002871715) true = box11133_11_gram21_right := by decide +kernel

private def box11133_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram21_left.bind (run row11133Orientation.signs 4 0x8493b39893646031))).map Grid.toRows)
private def box11133_11_gram22_run0 : Option (Grid 12) := box11133_11_gram22_run0Rows.map Grid.ofRows
private theorem box11133_11_gram22_run0_eq : (box11133_11_gram21_left.bind (run row11133Orientation.signs 4 0x8493b39893646031)) = box11133_11_gram22_run0 := by decide +kernel

private theorem box11133_11_gram22_run : box11133_11_gram21_left.bind (run row11133Orientation.signs 4 0x8493b39893646031) = box11133_11_gram22_run0 :=
  box11133_11_gram22_run0_eq

private def box11133_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram22_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11133_11_gram22_left : Option (Grid 12) := box11133_11_gram22_leftRows.map Grid.ofRows
private theorem box11133_11_gram22_left_eq : splitChild? row11133Orientation.signs box11133_11_gram22_run0 0 0 3 4 (35326874886678) false = box11133_11_gram22_left := by decide +kernel

private def box11133_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram22_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11133_11_gram22_right : Option (Grid 12) := box11133_11_gram22_rightRows.map Grid.ofRows
private theorem box11133_11_gram22_right_eq : splitChild? row11133Orientation.signs box11133_11_gram22_run0 0 0 3 4 (35326874886678) true = box11133_11_gram22_right := by decide +kernel

private def box11133_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram22_left.bind (run row11133Orientation.signs 4 0x632032b4b3848493))).map Grid.toRows)
private def box11133_11_gram23_run0 : Option (Grid 12) := box11133_11_gram23_run0Rows.map Grid.ofRows
private theorem box11133_11_gram23_run0_eq : (box11133_11_gram22_left.bind (run row11133Orientation.signs 4 0x632032b4b3848493)) = box11133_11_gram23_run0 := by decide +kernel

private theorem box11133_11_gram23_run : box11133_11_gram22_left.bind (run row11133Orientation.signs 4 0x632032b4b3848493) = box11133_11_gram23_run0 :=
  box11133_11_gram23_run0_eq

def box11133_11_gram23 : Tree 12 := .close 4 0x632032b4b3848493
private theorem box11133_11_gram23_checked : box11133_11_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram23_run (by decide +kernel)

private def box11133_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram22_right.bind (run row11133Orientation.signs 8 0xb483b342849032409043804390414031))).map Grid.toRows)
private def box11133_11_gram24_run0 : Option (Grid 12) := box11133_11_gram24_run0Rows.map Grid.ofRows
private theorem box11133_11_gram24_run0_eq : (box11133_11_gram22_right.bind (run row11133Orientation.signs 8 0xb483b342849032409043804390414031)) = box11133_11_gram24_run0 := by decide +kernel

private theorem box11133_11_gram24_run : box11133_11_gram22_right.bind (run row11133Orientation.signs 8 0xb483b342849032409043804390414031) = box11133_11_gram24_run0 :=
  box11133_11_gram24_run0_eq

def box11133_11_gram24 : Tree 12 := .close 8 0xb483b342849032409043804390414031
private theorem box11133_11_gram24_checked : box11133_11_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram24_run (by decide +kernel)

def box11133_11_gram22 : Tree 12 := .split 4 0x8493b39893646031 3 4 (35326874886678) box11133_11_gram23 box11133_11_gram24
private theorem box11133_11_gram22_checked : box11133_11_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram22_run box11133_11_gram22_left_eq box11133_11_gram22_right_eq box11133_11_gram23_checked box11133_11_gram24_checked

private theorem box11133_11_gram25_run : box11133_11_gram21_right.bind (run row11133Orientation.signs 0 0x0) = box11133_11_gram21_right :=
  run_from_zero row11133Orientation.signs 0 box11133_11_gram21_right

private def box11133_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram21_right 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11133_11_gram25_left : Option (Grid 12) := box11133_11_gram25_leftRows.map Grid.ofRows
private theorem box11133_11_gram25_left_eq : splitChild? row11133Orientation.signs box11133_11_gram21_right 0 0 3 4 (35326874886678) false = box11133_11_gram25_left := by decide +kernel

private def box11133_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram21_right 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11133_11_gram25_right : Option (Grid 12) := box11133_11_gram25_rightRows.map Grid.ofRows
private theorem box11133_11_gram25_right_eq : splitChild? row11133Orientation.signs box11133_11_gram21_right 0 0 3 4 (35326874886678) true = box11133_11_gram25_right := by decide +kernel

private def box11133_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram25_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364))).map Grid.toRows)
private def box11133_11_gram26_run0 : Option (Grid 12) := box11133_11_gram26_run0Rows.map Grid.ofRows
private theorem box11133_11_gram26_run0_eq : (box11133_11_gram25_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364)) = box11133_11_gram26_run0 := by decide +kernel

private theorem box11133_11_gram26_run : box11133_11_gram25_left.bind (run row11133Orientation.signs 5 0x312032b4b38484939364) = box11133_11_gram26_run0 :=
  box11133_11_gram26_run0_eq

def box11133_11_gram26 : Tree 12 := .close 5 0x312032b4b38484939364
private theorem box11133_11_gram26_checked : box11133_11_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram26_run (by decide +kernel)

private def box11133_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram25_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031))).map Grid.toRows)
private def box11133_11_gram27_run0 : Option (Grid 12) := box11133_11_gram27_run0Rows.map Grid.ofRows
private theorem box11133_11_gram27_run0_eq : (box11133_11_gram25_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031)) = box11133_11_gram27_run0 := by decide +kernel

private theorem box11133_11_gram27_run : box11133_11_gram25_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031) = box11133_11_gram27_run0 :=
  box11133_11_gram27_run0_eq

def box11133_11_gram27 : Tree 12 := .close 6 0xb3848493b342324093644031
private theorem box11133_11_gram27_checked : box11133_11_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram27_run (by decide +kernel)

def box11133_11_gram25 : Tree 12 := .split 0 0x0 3 4 (35326874886678) box11133_11_gram26 box11133_11_gram27
private theorem box11133_11_gram25_checked : box11133_11_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram25_run box11133_11_gram25_left_eq box11133_11_gram25_right_eq box11133_11_gram26_checked box11133_11_gram27_checked

def box11133_11_gram21 : Tree 12 := .split 0 0x0 3 6 (80195002871715) box11133_11_gram22 box11133_11_gram25
private theorem box11133_11_gram21_checked : box11133_11_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram21_run box11133_11_gram21_left_eq box11133_11_gram21_right_eq box11133_11_gram22_checked box11133_11_gram25_checked

private def box11133_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram20_right.bind (run row11133Orientation.signs 25 0xa253a243a3b25362653253bab398b9a7b2a5b742a2b5b2a5b342a342a2b5746372634263b243324074309364706360434031))).map Grid.toRows)
private def box11133_11_gram28_run0 : Option (Grid 12) := box11133_11_gram28_run0Rows.map Grid.ofRows
private theorem box11133_11_gram28_run0_eq : (box11133_11_gram20_right.bind (run row11133Orientation.signs 25 0xa253a243a3b25362653253bab398b9a7b2a5b742a2b5b2a5b342a342a2b5746372634263b243324074309364706360434031)) = box11133_11_gram28_run0 := by decide +kernel

private theorem box11133_11_gram28_run : box11133_11_gram20_right.bind (run row11133Orientation.signs 25 0xa253a243a3b25362653253bab398b9a7b2a5b742a2b5b2a5b342a342a2b5746372634263b243324074309364706360434031) = box11133_11_gram28_run0 :=
  box11133_11_gram28_run0_eq

def box11133_11_gram28 : Tree 12 := .close 25 0xa253a243a3b25362653253bab398b9a7b2a5b742a2b5b2a5b342a342a2b5746372634263b243324074309364706360434031
private theorem box11133_11_gram28_checked : box11133_11_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram28_run (by decide +kernel)

def box11133_11_gram20 : Tree 12 := .split 0 0x0 3 4 (45157779368258) box11133_11_gram21 box11133_11_gram28
private theorem box11133_11_gram20_checked : box11133_11_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram20_run box11133_11_gram20_left_eq box11133_11_gram20_right_eq box11133_11_gram21_checked box11133_11_gram28_checked

private def box11133_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram19_right.bind (run row11133Orientation.signs 1 0xa643))).map Grid.toRows)
private def box11133_11_gram29_run0 : Option (Grid 12) := box11133_11_gram29_run0Rows.map Grid.ofRows
private theorem box11133_11_gram29_run0_eq : (box11133_11_gram19_right.bind (run row11133Orientation.signs 1 0xa643)) = box11133_11_gram29_run0 := by decide +kernel

private theorem box11133_11_gram29_run : box11133_11_gram19_right.bind (run row11133Orientation.signs 1 0xa643) = box11133_11_gram29_run0 :=
  box11133_11_gram29_run0_eq

private def box11133_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram29_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11133_11_gram29_left : Option (Grid 12) := box11133_11_gram29_leftRows.map Grid.ofRows
private theorem box11133_11_gram29_left_eq : splitChild? row11133Orientation.signs box11133_11_gram29_run0 0 0 3 4 (45157779368258) false = box11133_11_gram29_left := by decide +kernel

private def box11133_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram29_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11133_11_gram29_right : Option (Grid 12) := box11133_11_gram29_rightRows.map Grid.ofRows
private theorem box11133_11_gram29_right_eq : splitChild? row11133Orientation.signs box11133_11_gram29_run0 0 0 3 4 (45157779368258) true = box11133_11_gram29_right := by decide +kernel

private def box11133_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram29_left.bind (run row11133Orientation.signs 3 0x324090414031))).map Grid.toRows)
private def box11133_11_gram30_run0 : Option (Grid 12) := box11133_11_gram30_run0Rows.map Grid.ofRows
private theorem box11133_11_gram30_run0_eq : (box11133_11_gram29_left.bind (run row11133Orientation.signs 3 0x324090414031)) = box11133_11_gram30_run0 := by decide +kernel

private theorem box11133_11_gram30_run : box11133_11_gram29_left.bind (run row11133Orientation.signs 3 0x324090414031) = box11133_11_gram30_run0 :=
  box11133_11_gram30_run0_eq

private def box11133_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram30_run0 0 0 3 6 (102074615858362) false).map Grid.toRows)
private def box11133_11_gram30_left : Option (Grid 12) := box11133_11_gram30_leftRows.map Grid.ofRows
private theorem box11133_11_gram30_left_eq : splitChild? row11133Orientation.signs box11133_11_gram30_run0 0 0 3 6 (102074615858362) false = box11133_11_gram30_left := by decide +kernel

private def box11133_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram30_run0 0 0 3 6 (102074615858362) true).map Grid.toRows)
private def box11133_11_gram30_right : Option (Grid 12) := box11133_11_gram30_rightRows.map Grid.ofRows
private theorem box11133_11_gram30_right_eq : splitChild? row11133Orientation.signs box11133_11_gram30_run0 0 0 3 6 (102074615858362) true = box11133_11_gram30_right := by decide +kernel

private def box11133_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram30_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_11_gram31_run0 : Option (Grid 12) := box11133_11_gram31_run0Rows.map Grid.ofRows
private theorem box11133_11_gram31_run0_eq : (box11133_11_gram30_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_11_gram31_run0 := by decide +kernel

private theorem box11133_11_gram31_run : box11133_11_gram30_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_11_gram31_run0 :=
  box11133_11_gram31_run0_eq

private def box11133_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram31_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11133_11_gram31_left : Option (Grid 12) := box11133_11_gram31_leftRows.map Grid.ofRows
private theorem box11133_11_gram31_left_eq : splitChild? row11133Orientation.signs box11133_11_gram31_run0 0 0 3 4 (35326874886678) false = box11133_11_gram31_left := by decide +kernel

private def box11133_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram31_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11133_11_gram31_right : Option (Grid 12) := box11133_11_gram31_rightRows.map Grid.ofRows
private theorem box11133_11_gram31_right_eq : splitChild? row11133Orientation.signs box11133_11_gram31_run0 0 0 3 4 (35326874886678) true = box11133_11_gram31_right := by decide +kernel

private def box11133_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram31_left.bind (run row11133Orientation.signs 28 0xb54354a253626532b4325432326142302130532053baa397a2b532b4b3848493b2433240b398a376a674976493647463b943b34250424031))).map Grid.toRows)
private def box11133_11_gram32_run0 : Option (Grid 12) := box11133_11_gram32_run0Rows.map Grid.ofRows
private theorem box11133_11_gram32_run0_eq : (box11133_11_gram31_left.bind (run row11133Orientation.signs 28 0xb54354a253626532b4325432326142302130532053baa397a2b532b4b3848493b2433240b398a376a674976493647463b943b34250424031)) = box11133_11_gram32_run0 := by decide +kernel

private theorem box11133_11_gram32_run : box11133_11_gram31_left.bind (run row11133Orientation.signs 28 0xb54354a253626532b4325432326142302130532053baa397a2b532b4b3848493b2433240b398a376a674976493647463b943b34250424031) = box11133_11_gram32_run0 :=
  box11133_11_gram32_run0_eq

def box11133_11_gram32 : Tree 12 := .close 28 0xb54354a253626532b4325432326142302130532053baa397a2b532b4b3848493b2433240b398a376a674976493647463b943b34250424031
private theorem box11133_11_gram32_checked : box11133_11_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram32_run (by decide +kernel)

private def box11133_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram31_right.bind (run row11133Orientation.signs 10 0x30b4b384b0848493b043b34232409364b0424031))).map Grid.toRows)
private def box11133_11_gram33_run0 : Option (Grid 12) := box11133_11_gram33_run0Rows.map Grid.ofRows
private theorem box11133_11_gram33_run0_eq : (box11133_11_gram31_right.bind (run row11133Orientation.signs 10 0x30b4b384b0848493b043b34232409364b0424031)) = box11133_11_gram33_run0 := by decide +kernel

private theorem box11133_11_gram33_run : box11133_11_gram31_right.bind (run row11133Orientation.signs 10 0x30b4b384b0848493b043b34232409364b0424031) = box11133_11_gram33_run0 :=
  box11133_11_gram33_run0_eq

def box11133_11_gram33 : Tree 12 := .close 10 0x30b4b384b0848493b043b34232409364b0424031
private theorem box11133_11_gram33_checked : box11133_11_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram33_run (by decide +kernel)

def box11133_11_gram31 : Tree 12 := .split 1 0x9364 3 4 (35326874886678) box11133_11_gram32 box11133_11_gram33
private theorem box11133_11_gram31_checked : box11133_11_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram31_run box11133_11_gram31_left_eq box11133_11_gram31_right_eq box11133_11_gram32_checked box11133_11_gram33_checked

private def box11133_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram30_right.bind (run row11133Orientation.signs 2 0xa3769364))).map Grid.toRows)
private def box11133_11_gram34_run0 : Option (Grid 12) := box11133_11_gram34_run0Rows.map Grid.ofRows
private theorem box11133_11_gram34_run0_eq : (box11133_11_gram30_right.bind (run row11133Orientation.signs 2 0xa3769364)) = box11133_11_gram34_run0 := by decide +kernel

private theorem box11133_11_gram34_run : box11133_11_gram30_right.bind (run row11133Orientation.signs 2 0xa3769364) = box11133_11_gram34_run0 :=
  box11133_11_gram34_run0_eq

private def box11133_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram34_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11133_11_gram34_left : Option (Grid 12) := box11133_11_gram34_leftRows.map Grid.ofRows
private theorem box11133_11_gram34_left_eq : splitChild? row11133Orientation.signs box11133_11_gram34_run0 0 0 3 4 (35326874886678) false = box11133_11_gram34_left := by decide +kernel

private def box11133_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram34_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11133_11_gram34_right : Option (Grid 12) := box11133_11_gram34_rightRows.map Grid.ofRows
private theorem box11133_11_gram34_right_eq : splitChild? row11133Orientation.signs box11133_11_gram34_run0 0 0 3 4 (35326874886678) true = box11133_11_gram34_right := by decide +kernel

private def box11133_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram34_left.bind (run row11133Orientation.signs 29 0xb3525320321053bab398b2a5b943b243a24350432130532053baa39732b4b384a9648493b3423240b398a674976493647463b943b34250424031))).map Grid.toRows)
private def box11133_11_gram35_run0 : Option (Grid 12) := box11133_11_gram35_run0Rows.map Grid.ofRows
private theorem box11133_11_gram35_run0_eq : (box11133_11_gram34_left.bind (run row11133Orientation.signs 29 0xb3525320321053bab398b2a5b943b243a24350432130532053baa39732b4b384a9648493b3423240b398a674976493647463b943b34250424031)) = box11133_11_gram35_run0 := by decide +kernel

private theorem box11133_11_gram35_run : box11133_11_gram34_left.bind (run row11133Orientation.signs 29 0xb3525320321053bab398b2a5b943b243a24350432130532053baa39732b4b384a9648493b3423240b398a674976493647463b943b34250424031) = box11133_11_gram35_run0 :=
  box11133_11_gram35_run0_eq

def box11133_11_gram35 : Tree 12 := .close 29 0xb3525320321053bab398b2a5b943b243a24350432130532053baa39732b4b384a9648493b3423240b398a674976493647463b943b34250424031
private theorem box11133_11_gram35_checked : box11133_11_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram35_run (by decide +kernel)

private def box11133_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram34_right.bind (run row11133Orientation.signs 31 0xb420b2a5b0848493a253b243a243b04380435362b34265323240532065a753a7a39750979764936432648493846374637063a64390436043b04240313240))).map Grid.toRows)
private def box11133_11_gram36_run0 : Option (Grid 12) := box11133_11_gram36_run0Rows.map Grid.ofRows
private theorem box11133_11_gram36_run0_eq : (box11133_11_gram34_right.bind (run row11133Orientation.signs 31 0xb420b2a5b0848493a253b243a243b04380435362b34265323240532065a753a7a39750979764936432648493846374637063a64390436043b04240313240)) = box11133_11_gram36_run0 := by decide +kernel

private theorem box11133_11_gram36_run : box11133_11_gram34_right.bind (run row11133Orientation.signs 31 0xb420b2a5b0848493a253b243a243b04380435362b34265323240532065a753a7a39750979764936432648493846374637063a64390436043b04240313240) = box11133_11_gram36_run0 :=
  box11133_11_gram36_run0_eq

def box11133_11_gram36 : Tree 12 := .close 31 0xb420b2a5b0848493a253b243a243b04380435362b34265323240532065a753a7a39750979764936432648493846374637063a64390436043b04240313240
private theorem box11133_11_gram36_checked : box11133_11_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram36_run (by decide +kernel)

def box11133_11_gram34 : Tree 12 := .split 2 0xa3769364 3 4 (35326874886678) box11133_11_gram35 box11133_11_gram36
private theorem box11133_11_gram34_checked : box11133_11_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram34_run box11133_11_gram34_left_eq box11133_11_gram34_right_eq box11133_11_gram35_checked box11133_11_gram36_checked

def box11133_11_gram30 : Tree 12 := .split 3 0x324090414031 3 6 (102074615858362) box11133_11_gram31 box11133_11_gram34
private theorem box11133_11_gram30_checked : box11133_11_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram30_run box11133_11_gram30_left_eq box11133_11_gram30_right_eq box11133_11_gram31_checked box11133_11_gram34_checked

private def box11133_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram29_right.bind (run row11133Orientation.signs 30 0xb0848043b0428490b098b2a580438490b980b940b0439062b0426042a2b5b2a5a26492644263b2439243b0439043b3426032904132409364a6434031))).map Grid.toRows)
private def box11133_11_gram37_run0 : Option (Grid 12) := box11133_11_gram37_run0Rows.map Grid.ofRows
private theorem box11133_11_gram37_run0_eq : (box11133_11_gram29_right.bind (run row11133Orientation.signs 30 0xb0848043b0428490b098b2a580438490b980b940b0439062b0426042a2b5b2a5a26492644263b2439243b0439043b3426032904132409364a6434031)) = box11133_11_gram37_run0 := by decide +kernel

private theorem box11133_11_gram37_run : box11133_11_gram29_right.bind (run row11133Orientation.signs 30 0xb0848043b0428490b098b2a580438490b980b940b0439062b0426042a2b5b2a5a26492644263b2439243b0439043b3426032904132409364a6434031) = box11133_11_gram37_run0 :=
  box11133_11_gram37_run0_eq

def box11133_11_gram37 : Tree 12 := .close 30 0xb0848043b0428490b098b2a580438490b980b940b0439062b0426042a2b5b2a5a26492644263b2439243b0439043b3426032904132409364a6434031
private theorem box11133_11_gram37_checked : box11133_11_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram37_run (by decide +kernel)

def box11133_11_gram29 : Tree 12 := .split 1 0xa643 3 4 (45157779368258) box11133_11_gram30 box11133_11_gram37
private theorem box11133_11_gram29_checked : box11133_11_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram29_run box11133_11_gram29_left_eq box11133_11_gram29_right_eq box11133_11_gram30_checked box11133_11_gram37_checked

def box11133_11_gram19 : Tree 12 := .split 1 0x3210 3 6 (91134809365039) box11133_11_gram20 box11133_11_gram29
private theorem box11133_11_gram19_checked : box11133_11_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram19_run box11133_11_gram19_left_eq box11133_11_gram19_right_eq box11133_11_gram20_checked box11133_11_gram29_checked

private def box11133_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram18_right.bind (run row11133Orientation.signs 7 0x9243b043b34232409364a6434031))).map Grid.toRows)
private def box11133_11_gram38_run0 : Option (Grid 12) := box11133_11_gram38_run0Rows.map Grid.ofRows
private theorem box11133_11_gram38_run0_eq : (box11133_11_gram18_right.bind (run row11133Orientation.signs 7 0x9243b043b34232409364a6434031)) = box11133_11_gram38_run0 := by decide +kernel

private theorem box11133_11_gram38_run : box11133_11_gram18_right.bind (run row11133Orientation.signs 7 0x9243b043b34232409364a6434031) = box11133_11_gram38_run0 :=
  box11133_11_gram38_run0_eq

private def box11133_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram38_run0 0 0 3 6 (91134809365039) false).map Grid.toRows)
private def box11133_11_gram38_left : Option (Grid 12) := box11133_11_gram38_leftRows.map Grid.ofRows
private theorem box11133_11_gram38_left_eq : splitChild? row11133Orientation.signs box11133_11_gram38_run0 0 0 3 6 (91134809365039) false = box11133_11_gram38_left := by decide +kernel

private def box11133_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram38_run0 0 0 3 6 (91134809365039) true).map Grid.toRows)
private def box11133_11_gram38_right : Option (Grid 12) := box11133_11_gram38_rightRows.map Grid.ofRows
private theorem box11133_11_gram38_right_eq : splitChild? row11133Orientation.signs box11133_11_gram38_run0 0 0 3 6 (91134809365039) true = box11133_11_gram38_right := by decide +kernel

private def box11133_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram38_left.bind (run row11133Orientation.signs 14 0xb2a5a2637263904393629062a3426032324074309264426370636031))).map Grid.toRows)
private def box11133_11_gram39_run0 : Option (Grid 12) := box11133_11_gram39_run0Rows.map Grid.ofRows
private theorem box11133_11_gram39_run0_eq : (box11133_11_gram38_left.bind (run row11133Orientation.signs 14 0xb2a5a2637263904393629062a3426032324074309264426370636031)) = box11133_11_gram39_run0 := by decide +kernel

private theorem box11133_11_gram39_run : box11133_11_gram38_left.bind (run row11133Orientation.signs 14 0xb2a5a2637263904393629062a3426032324074309264426370636031) = box11133_11_gram39_run0 :=
  box11133_11_gram39_run0_eq

private def box11133_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram39_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11133_11_gram39_left : Option (Grid 12) := box11133_11_gram39_leftRows.map Grid.ofRows
private theorem box11133_11_gram39_left_eq : splitChild? row11133Orientation.signs box11133_11_gram39_run0 0 0 3 4 (84481397294578) false = box11133_11_gram39_left := by decide +kernel

private def box11133_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram39_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11133_11_gram39_right : Option (Grid 12) := box11133_11_gram39_rightRows.map Grid.ofRows
private theorem box11133_11_gram39_right_eq : splitChild? row11133Orientation.signs box11133_11_gram39_run0 0 0 3 4 (84481397294578) true = box11133_11_gram39_right := by decide +kernel

private def box11133_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram39_left.bind (run row11133Orientation.signs 32 0x908480439062604284b08490b098b9a79264b9834263b043804393629062b742b342b0426042849032407430b398b9a7b2a5936492647463726342637063a24380439062b74274326032403184903240))).map Grid.toRows)
private def box11133_11_gram40_run0 : Option (Grid 12) := box11133_11_gram40_run0Rows.map Grid.ofRows
private theorem box11133_11_gram40_run0_eq : (box11133_11_gram39_left.bind (run row11133Orientation.signs 32 0x908480439062604284b08490b098b9a79264b9834263b043804393629062b742b342b0426042849032407430b398b9a7b2a5936492647463726342637063a24380439062b74274326032403184903240)) = box11133_11_gram40_run0 := by decide +kernel

private def box11133_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram40_run0.bind (run row11133Orientation.signs 8 0x908480439062604284b08490b098b9a7))).map Grid.toRows)
private def box11133_11_gram40_run32 : Option (Grid 12) := box11133_11_gram40_run32Rows.map Grid.ofRows
private theorem box11133_11_gram40_run32_eq : (box11133_11_gram40_run0.bind (run row11133Orientation.signs 8 0x908480439062604284b08490b098b9a7)) = box11133_11_gram40_run32 := by decide +kernel

private theorem box11133_11_gram40_run : box11133_11_gram39_left.bind (run row11133Orientation.signs 40 0x908480439062604284b08490b098b9a79264b9834263b043804393629062b742b342b0426042849032407430b398b9a7b2a5936492647463726342637063a24380439062b74274326032403184903240) = box11133_11_gram40_run32 :=
  run_from_eq row11133Orientation.signs 32 8 0x908480439062604284b08490b098b9a79264b9834263b043804393629062b742b342b0426042849032407430b398b9a7b2a5936492647463726342637063a24380439062b74274326032403184903240 box11133_11_gram40_run0_eq (box11133_11_gram40_run32_eq)

def box11133_11_gram40 : Tree 12 := .close 40 0x908480439062604284b08490b098b9a79264b9834263b043804393629062b742b342b0426042849032407430b398b9a7b2a5936492647463726342637063a24380439062b74274326032403184903240
private theorem box11133_11_gram40_checked : box11133_11_gram40.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram40_run (by decide +kernel)

private def box11133_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram39_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_11_gram41_run0 : Option (Grid 12) := box11133_11_gram41_run0Rows.map Grid.ofRows
private theorem box11133_11_gram41_run0_eq : (box11133_11_gram39_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_11_gram41_run0 := by decide +kernel

private theorem box11133_11_gram41_run : box11133_11_gram39_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_11_gram41_run0 :=
  box11133_11_gram41_run0_eq

def box11133_11_gram41 : Tree 12 := .close 3 0x432032644031
private theorem box11133_11_gram41_checked : box11133_11_gram41.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram41_run (by decide +kernel)

def box11133_11_gram39 : Tree 12 := .split 14 0xb2a5a2637263904393629062a3426032324074309264426370636031 3 4 (84481397294578) box11133_11_gram40 box11133_11_gram41
private theorem box11133_11_gram39_checked : box11133_11_gram39.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram39_run box11133_11_gram39_left_eq box11133_11_gram39_right_eq box11133_11_gram40_checked box11133_11_gram41_checked

private def box11133_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram38_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_11_gram42_run0 : Option (Grid 12) := box11133_11_gram42_run0Rows.map Grid.ofRows
private theorem box11133_11_gram42_run0_eq : (box11133_11_gram38_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_11_gram42_run0 := by decide +kernel

private theorem box11133_11_gram42_run : box11133_11_gram38_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_11_gram42_run0 :=
  box11133_11_gram42_run0_eq

def box11133_11_gram42 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_11_gram42_checked : box11133_11_gram42.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram42_run (by decide +kernel)

def box11133_11_gram38 : Tree 12 := .split 7 0x9243b043b34232409364a6434031 3 6 (91134809365039) box11133_11_gram39 box11133_11_gram42
private theorem box11133_11_gram38_checked : box11133_11_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram38_run box11133_11_gram38_left_eq box11133_11_gram38_right_eq box11133_11_gram39_checked box11133_11_gram42_checked

def box11133_11_gram18 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11133_11_gram19 box11133_11_gram38
private theorem box11133_11_gram18_checked : box11133_11_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram18_run box11133_11_gram18_left_eq box11133_11_gram18_right_eq box11133_11_gram19_checked box11133_11_gram38_checked

def box11133_11_gram2 : Tree 12 := .split 0 0x0 3 6 (69255196378392) box11133_11_gram3 box11133_11_gram18
private theorem box11133_11_gram2_checked : box11133_11_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram2_run box11133_11_gram2_left_eq box11133_11_gram2_right_eq box11133_11_gram3_checked box11133_11_gram18_checked

private def box11133_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_11_gram43_run0 : Option (Grid 12) := box11133_11_gram43_run0Rows.map Grid.ofRows
private theorem box11133_11_gram43_run0_eq : (box11133_11_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_11_gram43_run0 := by decide +kernel

private theorem box11133_11_gram43_run : box11133_11_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_11_gram43_run0 :=
  box11133_11_gram43_run0_eq

def box11133_11_gram43 : Tree 12 := .close 1 0x3041
private theorem box11133_11_gram43_checked : box11133_11_gram43.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram43_run (by decide +kernel)

def box11133_11_gram1 : Tree 12 := .split 0 0x0 3 4 (104143206257738) box11133_11_gram2 box11133_11_gram43
private theorem box11133_11_gram1_checked : box11133_11_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram1_run box11133_11_gram1_left_eq box11133_11_gram1_right_eq box11133_11_gram2_checked box11133_11_gram43_checked

private def box11133_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361))).map Grid.toRows)
private def box11133_11_gram44_run0 : Option (Grid 12) := box11133_11_gram44_run0Rows.map Grid.ofRows
private theorem box11133_11_gram44_run0_eq : (box11133_11_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361)) = box11133_11_gram44_run0 := by decide +kernel

private theorem box11133_11_gram44_run : box11133_11_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361) = box11133_11_gram44_run0 :=
  box11133_11_gram44_run0_eq

private def box11133_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram44_run0 0 0 3 4 (74881178938228) false).map Grid.toRows)
private def box11133_11_gram44_left : Option (Grid 12) := box11133_11_gram44_leftRows.map Grid.ofRows
private theorem box11133_11_gram44_left_eq : splitChild? row11133Orientation.signs box11133_11_gram44_run0 0 0 3 4 (74881178938228) false = box11133_11_gram44_left := by decide +kernel

private def box11133_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram44_run0 0 0 3 4 (74881178938228) true).map Grid.toRows)
private def box11133_11_gram44_right : Option (Grid 12) := box11133_11_gram44_rightRows.map Grid.ofRows
private theorem box11133_11_gram44_right_eq : splitChild? row11133Orientation.signs box11133_11_gram44_run0 0 0 3 4 (74881178938228) true = box11133_11_gram44_right := by decide +kernel

private def box11133_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram44_left.bind (run row11133Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11133_11_gram45_run0 : Option (Grid 12) := box11133_11_gram45_run0Rows.map Grid.ofRows
private theorem box11133_11_gram45_run0_eq : (box11133_11_gram44_left.bind (run row11133Orientation.signs 6 0x321021303210213063943264)) = box11133_11_gram45_run0 := by decide +kernel

private theorem box11133_11_gram45_run : box11133_11_gram44_left.bind (run row11133Orientation.signs 6 0x321021303210213063943264) = box11133_11_gram45_run0 :=
  box11133_11_gram45_run0_eq

private def box11133_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram45_run0 0 0 3 6 (139631449255450) false).map Grid.toRows)
private def box11133_11_gram45_left : Option (Grid 12) := box11133_11_gram45_leftRows.map Grid.ofRows
private theorem box11133_11_gram45_left_eq : splitChild? row11133Orientation.signs box11133_11_gram45_run0 0 0 3 6 (139631449255450) false = box11133_11_gram45_left := by decide +kernel

private def box11133_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram45_run0 0 0 3 6 (139631449255450) true).map Grid.toRows)
private def box11133_11_gram45_right : Option (Grid 12) := box11133_11_gram45_rightRows.map Grid.ofRows
private theorem box11133_11_gram45_right_eq : splitChild? row11133Orientation.signs box11133_11_gram45_run0 0 0 3 6 (139631449255450) true = box11133_11_gram45_right := by decide +kernel

private def box11133_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram45_left.bind (run row11133Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11133_11_gram46_run0 : Option (Grid 12) := box11133_11_gram46_run0Rows.map Grid.ofRows
private theorem box11133_11_gram46_run0_eq : (box11133_11_gram45_left.bind (run row11133Orientation.signs 1 0xa376)) = box11133_11_gram46_run0 := by decide +kernel

private theorem box11133_11_gram46_run : box11133_11_gram45_left.bind (run row11133Orientation.signs 1 0xa376) = box11133_11_gram46_run0 :=
  box11133_11_gram46_run0_eq

private def box11133_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram46_run0 0 0 3 4 (50188574671663) false).map Grid.toRows)
private def box11133_11_gram46_left : Option (Grid 12) := box11133_11_gram46_leftRows.map Grid.ofRows
private theorem box11133_11_gram46_left_eq : splitChild? row11133Orientation.signs box11133_11_gram46_run0 0 0 3 4 (50188574671663) false = box11133_11_gram46_left := by decide +kernel

private def box11133_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram46_run0 0 0 3 4 (50188574671663) true).map Grid.toRows)
private def box11133_11_gram46_right : Option (Grid 12) := box11133_11_gram46_rightRows.map Grid.ofRows
private theorem box11133_11_gram46_right_eq : splitChild? row11133Orientation.signs box11133_11_gram46_run0 0 0 3 4 (50188574671663) true = box11133_11_gram46_right := by decide +kernel

private def box11133_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram46_left.bind (run row11133Orientation.signs 9 0x956292433210213090839364326490434031))).map Grid.toRows)
private def box11133_11_gram47_run0 : Option (Grid 12) := box11133_11_gram47_run0Rows.map Grid.ofRows
private theorem box11133_11_gram47_run0_eq : (box11133_11_gram46_left.bind (run row11133Orientation.signs 9 0x956292433210213090839364326490434031)) = box11133_11_gram47_run0 := by decide +kernel

private theorem box11133_11_gram47_run : box11133_11_gram46_left.bind (run row11133Orientation.signs 9 0x956292433210213090839364326490434031) = box11133_11_gram47_run0 :=
  box11133_11_gram47_run0_eq

private def box11133_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram47_run0 0 0 3 6 (126322935803568) false).map Grid.toRows)
private def box11133_11_gram47_left : Option (Grid 12) := box11133_11_gram47_leftRows.map Grid.ofRows
private theorem box11133_11_gram47_left_eq : splitChild? row11133Orientation.signs box11133_11_gram47_run0 0 0 3 6 (126322935803568) false = box11133_11_gram47_left := by decide +kernel

private def box11133_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram47_run0 0 0 3 6 (126322935803568) true).map Grid.toRows)
private def box11133_11_gram47_right : Option (Grid 12) := box11133_11_gram47_rightRows.map Grid.ofRows
private theorem box11133_11_gram47_right_eq : splitChild? row11133Orientation.signs box11133_11_gram47_run0 0 0 3 6 (126322935803568) true = box11133_11_gram47_right := by decide +kernel

private def box11133_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram47_left.bind (run row11133Orientation.signs 5 0x90727432726370636031))).map Grid.toRows)
private def box11133_11_gram48_run0 : Option (Grid 12) := box11133_11_gram48_run0Rows.map Grid.ofRows
private theorem box11133_11_gram48_run0_eq : (box11133_11_gram47_left.bind (run row11133Orientation.signs 5 0x90727432726370636031)) = box11133_11_gram48_run0 := by decide +kernel

private theorem box11133_11_gram48_run : box11133_11_gram47_left.bind (run row11133Orientation.signs 5 0x90727432726370636031) = box11133_11_gram48_run0 :=
  box11133_11_gram48_run0_eq

private def box11133_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram48_run0 0 0 3 4 (37842272538380) false).map Grid.toRows)
private def box11133_11_gram48_left : Option (Grid 12) := box11133_11_gram48_leftRows.map Grid.ofRows
private theorem box11133_11_gram48_left_eq : splitChild? row11133Orientation.signs box11133_11_gram48_run0 0 0 3 4 (37842272538380) false = box11133_11_gram48_left := by decide +kernel

private def box11133_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram48_run0 0 0 3 4 (37842272538380) true).map Grid.toRows)
private def box11133_11_gram48_right : Option (Grid 12) := box11133_11_gram48_rightRows.map Grid.ofRows
private theorem box11133_11_gram48_right_eq : splitChild? row11133Orientation.signs box11133_11_gram48_run0 0 0 3 4 (37842272538380) true = box11133_11_gram48_right := by decide +kernel

private def box11133_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram48_left.bind (run row11133Orientation.signs 5 0x3210a397213032644031))).map Grid.toRows)
private def box11133_11_gram49_run0 : Option (Grid 12) := box11133_11_gram49_run0Rows.map Grid.ofRows
private theorem box11133_11_gram49_run0_eq : (box11133_11_gram48_left.bind (run row11133Orientation.signs 5 0x3210a397213032644031)) = box11133_11_gram49_run0 := by decide +kernel

private theorem box11133_11_gram49_run : box11133_11_gram48_left.bind (run row11133Orientation.signs 5 0x3210a397213032644031) = box11133_11_gram49_run0 :=
  box11133_11_gram49_run0_eq

private def box11133_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram49_run0 0 0 3 6 (119668679077627) false).map Grid.toRows)
private def box11133_11_gram49_left : Option (Grid 12) := box11133_11_gram49_leftRows.map Grid.ofRows
private theorem box11133_11_gram49_left_eq : splitChild? row11133Orientation.signs box11133_11_gram49_run0 0 0 3 6 (119668679077627) false = box11133_11_gram49_left := by decide +kernel

private def box11133_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_11_gram49_run0 0 0 3 6 (119668679077627) true).map Grid.toRows)
private def box11133_11_gram49_right : Option (Grid 12) := box11133_11_gram49_rightRows.map Grid.ofRows
private theorem box11133_11_gram49_right_eq : splitChild? row11133Orientation.signs box11133_11_gram49_run0 0 0 3 6 (119668679077627) true = box11133_11_gram49_right := by decide +kernel

private def box11133_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram49_left.bind (run row11133Orientation.signs 23 0x74a2a2b5b2a57263b243a2b5b384b2433210b398b9a7a9648493a643b7422170a397976493647463726370636043))).map Grid.toRows)
private def box11133_11_gram50_run0 : Option (Grid 12) := box11133_11_gram50_run0Rows.map Grid.ofRows
private theorem box11133_11_gram50_run0_eq : (box11133_11_gram49_left.bind (run row11133Orientation.signs 23 0x74a2a2b5b2a57263b243a2b5b384b2433210b398b9a7a9648493a643b7422170a397976493647463726370636043)) = box11133_11_gram50_run0 := by decide +kernel

private theorem box11133_11_gram50_run : box11133_11_gram49_left.bind (run row11133Orientation.signs 23 0x74a2a2b5b2a57263b243a2b5b384b2433210b398b9a7a9648493a643b7422170a397976493647463726370636043) = box11133_11_gram50_run0 :=
  box11133_11_gram50_run0_eq

def box11133_11_gram50 : Tree 12 := .close 23 0x74a2a2b5b2a57263b243a2b5b384b2433210b398b9a7a9648493a643b7422170a397976493647463726370636043
private theorem box11133_11_gram50_checked : box11133_11_gram50.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box11133_11_gram50_run (by decide +kernel)

private def box11133_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram49_right.bind (run row11133Orientation.signs 32 0x32a63276a2b5b2a572a4a674a643b243a24374a2a3423210b398b9a7a2b5b2a57263a253b243a243b74221305320321053bab398b9a7a3975097b2a5a964a2637263a6439043b742213095a7a397b2a5a9649764936432647463a263726342637063a6436043))).map Grid.toRows)
private def box11133_11_gram51_run0 : Option (Grid 12) := box11133_11_gram51_run0Rows.map Grid.ofRows
private theorem box11133_11_gram51_run0_eq : (box11133_11_gram49_right.bind (run row11133Orientation.signs 32 0x32a63276a2b5b2a572a4a674a643b243a24374a2a3423210b398b9a7a2b5b2a57263a253b243a243b74221305320321053bab398b9a7a3975097b2a5a964a2637263a6439043b742213095a7a397b2a5a9649764936432647463a263726342637063a6436043)) = box11133_11_gram51_run0 := by decide +kernel

private def box11133_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram51_run0.bind (run row11133Orientation.signs 19 0x32a63276a2b5b2a572a4a674a643b243a24374a2a3423210b398b9a7a2b5b2a57263a253b243))).map Grid.toRows)
private def box11133_11_gram51_run32 : Option (Grid 12) := box11133_11_gram51_run32Rows.map Grid.ofRows
private theorem box11133_11_gram51_run32_eq : (box11133_11_gram51_run0.bind (run row11133Orientation.signs 19 0x32a63276a2b5b2a572a4a674a643b243a24374a2a3423210b398b9a7a2b5b2a57263a253b243)) = box11133_11_gram51_run32 := by decide +kernel

private theorem box11133_11_gram51_run : box11133_11_gram49_right.bind (run row11133Orientation.signs 51 0x32a63276a2b5b2a572a4a674a643b243a24374a2a3423210b398b9a7a2b5b2a57263a253b243a243b74221305320321053bab398b9a7a3975097b2a5a964a2637263a6439043b742213095a7a397b2a5a9649764936432647463a263726342637063a6436043) = box11133_11_gram51_run32 :=
  run_from_eq row11133Orientation.signs 32 19 0x32a63276a2b5b2a572a4a674a643b243a24374a2a3423210b398b9a7a2b5b2a57263a253b243a243b74221305320321053bab398b9a7a3975097b2a5a964a2637263a6439043b742213095a7a397b2a5a9649764936432647463a263726342637063a6436043 box11133_11_gram51_run0_eq (box11133_11_gram51_run32_eq)

def box11133_11_gram51 : Tree 12 := .close 51 0x32a63276a2b5b2a572a4a674a643b243a24374a2a3423210b398b9a7a2b5b2a57263a253b243a243b74221305320321053bab398b9a7a3975097b2a5a964a2637263a6439043b742213095a7a397b2a5a9649764936432647463a263726342637063a6436043
private theorem box11133_11_gram51_checked : box11133_11_gram51.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram51_run (by decide +kernel)

def box11133_11_gram49 : Tree 12 := .split 5 0x3210a397213032644031 3 6 (119668679077627) box11133_11_gram50 box11133_11_gram51
private theorem box11133_11_gram49_checked : box11133_11_gram49.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram49_run box11133_11_gram49_left_eq box11133_11_gram49_right_eq box11133_11_gram50_checked box11133_11_gram51_checked

private def box11133_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram48_right.bind (run row11133Orientation.signs 19 0x72637253536263426532324042305320432065a753a7a3975097976493643264746390434031))).map Grid.toRows)
private def box11133_11_gram52_run0 : Option (Grid 12) := box11133_11_gram52_run0Rows.map Grid.ofRows
private theorem box11133_11_gram52_run0_eq : (box11133_11_gram48_right.bind (run row11133Orientation.signs 19 0x72637253536263426532324042305320432065a753a7a3975097976493643264746390434031)) = box11133_11_gram52_run0 := by decide +kernel

private theorem box11133_11_gram52_run : box11133_11_gram48_right.bind (run row11133Orientation.signs 19 0x72637253536263426532324042305320432065a753a7a3975097976493643264746390434031) = box11133_11_gram52_run0 :=
  box11133_11_gram52_run0_eq

def box11133_11_gram52 : Tree 12 := .close 19 0x72637253536263426532324042305320432065a753a7a3975097976493643264746390434031
private theorem box11133_11_gram52_checked : box11133_11_gram52.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram52_run (by decide +kernel)

def box11133_11_gram48 : Tree 12 := .split 5 0x90727432726370636031 3 4 (37842272538380) box11133_11_gram49 box11133_11_gram52
private theorem box11133_11_gram48_checked : box11133_11_gram48.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram48_run box11133_11_gram48_left_eq box11133_11_gram48_right_eq box11133_11_gram49_checked box11133_11_gram52_checked

private def box11133_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram47_right.bind (run row11133Orientation.signs 30 0x326565735372653253203210537665325361502172636543517251422130532032105097726342637063906260322130321092439043213093643264))).map Grid.toRows)
private def box11133_11_gram53_run0 : Option (Grid 12) := box11133_11_gram53_run0Rows.map Grid.ofRows
private theorem box11133_11_gram53_run0_eq : (box11133_11_gram47_right.bind (run row11133Orientation.signs 30 0x326565735372653253203210537665325361502172636543517251422130532032105097726342637063906260322130321092439043213093643264)) = box11133_11_gram53_run0 := by decide +kernel

private theorem box11133_11_gram53_run : box11133_11_gram47_right.bind (run row11133Orientation.signs 30 0x326565735372653253203210537665325361502172636543517251422130532032105097726342637063906260322130321092439043213093643264) = box11133_11_gram53_run0 :=
  box11133_11_gram53_run0_eq

def box11133_11_gram53 : Tree 12 := .close 30 0x326565735372653253203210537665325361502172636543517251422130532032105097726342637063906260322130321092439043213093643264
private theorem box11133_11_gram53_checked : box11133_11_gram53.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram53_run (by decide +kernel)

def box11133_11_gram47 : Tree 12 := .split 9 0x956292433210213090839364326490434031 3 6 (126322935803568) box11133_11_gram48 box11133_11_gram53
private theorem box11133_11_gram47_checked : box11133_11_gram47.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram47_run box11133_11_gram47_left_eq box11133_11_gram47_right_eq box11133_11_gram48_checked box11133_11_gram53_checked

private def box11133_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram46_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_11_gram54_run0 : Option (Grid 12) := box11133_11_gram54_run0Rows.map Grid.ofRows
private theorem box11133_11_gram54_run0_eq : (box11133_11_gram46_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_11_gram54_run0 := by decide +kernel

private theorem box11133_11_gram54_run : box11133_11_gram46_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_11_gram54_run0 :=
  box11133_11_gram54_run0_eq

def box11133_11_gram54 : Tree 12 := .close 3 0x432032644031
private theorem box11133_11_gram54_checked : box11133_11_gram54.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram54_run (by decide +kernel)

def box11133_11_gram46 : Tree 12 := .split 1 0xa376 3 4 (50188574671663) box11133_11_gram47 box11133_11_gram54
private theorem box11133_11_gram46_checked : box11133_11_gram46.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram46_run box11133_11_gram46_left_eq box11133_11_gram46_right_eq box11133_11_gram47_checked box11133_11_gram54_checked

private def box11133_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram45_right.bind (run row11133Orientation.signs 32 0x6375536265325320321053a7a397509763949364326470639043658290625062924182418631823160314031432121303210849686949364326460838463916381632163))).map Grid.toRows)
private def box11133_11_gram55_run0 : Option (Grid 12) := box11133_11_gram55_run0Rows.map Grid.ofRows
private theorem box11133_11_gram55_run0_eq : (box11133_11_gram45_right.bind (run row11133Orientation.signs 32 0x6375536265325320321053a7a397509763949364326470639043658290625062924182418631823160314031432121303210849686949364326460838463916381632163)) = box11133_11_gram55_run0 := by decide +kernel

private def box11133_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram55_run0.bind (run row11133Orientation.signs 2 0x63755362))).map Grid.toRows)
private def box11133_11_gram55_run32 : Option (Grid 12) := box11133_11_gram55_run32Rows.map Grid.ofRows
private theorem box11133_11_gram55_run32_eq : (box11133_11_gram55_run0.bind (run row11133Orientation.signs 2 0x63755362)) = box11133_11_gram55_run32 := by decide +kernel

private theorem box11133_11_gram55_run : box11133_11_gram45_right.bind (run row11133Orientation.signs 34 0x6375536265325320321053a7a397509763949364326470639043658290625062924182418631823160314031432121303210849686949364326460838463916381632163) = box11133_11_gram55_run32 :=
  run_from_eq row11133Orientation.signs 32 2 0x6375536265325320321053a7a397509763949364326470639043658290625062924182418631823160314031432121303210849686949364326460838463916381632163 box11133_11_gram55_run0_eq (box11133_11_gram55_run32_eq)

def box11133_11_gram55 : Tree 12 := .close 34 0x6375536265325320321053a7a397509763949364326470639043658290625062924182418631823160314031432121303210849686949364326460838463916381632163
private theorem box11133_11_gram55_checked : box11133_11_gram55.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram55_run (by decide +kernel)

def box11133_11_gram45 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (139631449255450) box11133_11_gram46 box11133_11_gram55
private theorem box11133_11_gram45_checked : box11133_11_gram45.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box11133_11_gram45_run box11133_11_gram45_left_eq box11133_11_gram45_right_eq box11133_11_gram46_checked box11133_11_gram55_checked

private def box11133_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_11_gram44_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_11_gram56_run0 : Option (Grid 12) := box11133_11_gram56_run0Rows.map Grid.ofRows
private theorem box11133_11_gram56_run0_eq : (box11133_11_gram44_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_11_gram56_run0 := by decide +kernel

private theorem box11133_11_gram56_run : box11133_11_gram44_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_11_gram56_run0 :=
  box11133_11_gram56_run0_eq

def box11133_11_gram56 : Tree 12 := .close 2 0x31203264
private theorem box11133_11_gram56_checked : box11133_11_gram56.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box11133_11_gram56_run (by decide +kernel)

def box11133_11_gram44 : Tree 12 := .split 2 0xa6434361 3 4 (74881178938228) box11133_11_gram45 box11133_11_gram56
private theorem box11133_11_gram44_checked : box11133_11_gram44.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_11_gram44_run box11133_11_gram44_left_eq box11133_11_gram44_right_eq box11133_11_gram45_checked box11133_11_gram56_checked

def box11133_11_gram0 : Tree 12 := .split 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a974a995a77261 3 6 (113014422351686) box11133_11_gram1 box11133_11_gram44
private theorem box11133_11_gram0_checked : box11133_11_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_11_start = true :=
  Tree.checkToFrom_split_eq box11133_11_gram0_run box11133_11_gram0_left_eq box11133_11_gram0_right_eq box11133_11_gram1_checked box11133_11_gram44_checked

def box11133_11 : CoherenceTree 12 := .box box11133_11_gram0

theorem box11133_11_checked : box11133_11.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11133_11_gram0)
    box11133_11_start_eq box11133_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
