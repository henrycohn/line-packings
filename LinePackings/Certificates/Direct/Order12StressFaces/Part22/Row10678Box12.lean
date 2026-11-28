module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10678_12_start : Option (Grid 12) := box10678_12_startRows.map Grid.ofRows
private theorem box10678_12_start_eq : (some (angleStart row10678Pattern row10678Cuts (208590549928640, 208959985835573))) = box10678_12_start := by decide +kernel

private def box10678_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_start.bind (run row10678Orientation.signs 8 0x3210213032102130321074ba90834391))).map Grid.toRows)
private def box10678_12_gram0_run0 : Option (Grid 12) := box10678_12_gram0_run0Rows.map Grid.ofRows
private theorem box10678_12_gram0_run0_eq : (box10678_12_start.bind (run row10678Orientation.signs 8 0x3210213032102130321074ba90834391)) = box10678_12_gram0_run0 := by decide +kernel

private theorem box10678_12_gram0_run : box10678_12_start.bind (run row10678Orientation.signs 8 0x3210213032102130321074ba90834391) = box10678_12_gram0_run0 :=
  box10678_12_gram0_run0_eq

private def box10678_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram0_run0 0 0 4 7 (-103107571433115) false).map Grid.toRows)
private def box10678_12_gram0_left : Option (Grid 12) := box10678_12_gram0_leftRows.map Grid.ofRows
private theorem box10678_12_gram0_left_eq : splitChild? row10678Orientation.signs box10678_12_gram0_run0 0 0 4 7 (-103107571433115) false = box10678_12_gram0_left := by decide +kernel

private def box10678_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram0_run0 0 0 4 7 (-103107571433115) true).map Grid.toRows)
private def box10678_12_gram0_right : Option (Grid 12) := box10678_12_gram0_rightRows.map Grid.ofRows
private theorem box10678_12_gram0_right_eq : splitChild? row10678Orientation.signs box10678_12_gram0_run0 0 0 4 7 (-103107571433115) true = box10678_12_gram0_right := by decide +kernel

private def box10678_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7))).map Grid.toRows)
private def box10678_12_gram1_run0 : Option (Grid 12) := box10678_12_gram1_run0Rows.map Grid.ofRows
private theorem box10678_12_gram1_run0_eq : (box10678_12_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7)) = box10678_12_gram1_run0 := by decide +kernel

private theorem box10678_12_gram1_run : box10678_12_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7) = box10678_12_gram1_run0 :=
  box10678_12_gram1_run0_eq

def box10678_12_gram1 : Tree 12 := .close 8 0x74bab4a774bab4a774bab4a774bab4a7
private theorem box10678_12_gram1_checked : box10678_12_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_12_gram1_run (by decide +kernel)

private def box10678_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram0_right.bind (run row10678Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box10678_12_gram2_run0 : Option (Grid 12) := box10678_12_gram2_run0Rows.map Grid.ofRows
private theorem box10678_12_gram2_run0_eq : (box10678_12_gram0_right.bind (run row10678Orientation.signs 2 0x43104031)) = box10678_12_gram2_run0 := by decide +kernel

private theorem box10678_12_gram2_run : box10678_12_gram0_right.bind (run row10678Orientation.signs 2 0x43104031) = box10678_12_gram2_run0 :=
  box10678_12_gram2_run0_eq

private def box10678_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram2_run0 0 0 3 4 (97574192688569) false).map Grid.toRows)
private def box10678_12_gram2_left : Option (Grid 12) := box10678_12_gram2_leftRows.map Grid.ofRows
private theorem box10678_12_gram2_left_eq : splitChild? row10678Orientation.signs box10678_12_gram2_run0 0 0 3 4 (97574192688569) false = box10678_12_gram2_left := by decide +kernel

private def box10678_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram2_run0 0 0 3 4 (97574192688569) true).map Grid.toRows)
private def box10678_12_gram2_right : Option (Grid 12) := box10678_12_gram2_rightRows.map Grid.ofRows
private theorem box10678_12_gram2_right_eq : splitChild? row10678Orientation.signs box10678_12_gram2_run0 0 0 3 4 (97574192688569) true = box10678_12_gram2_right := by decide +kernel

private def box10678_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram2_left.bind (run row10678Orientation.signs 12 0x534090844031938453848143804350434391538491848143))).map Grid.toRows)
private def box10678_12_gram3_run0 : Option (Grid 12) := box10678_12_gram3_run0Rows.map Grid.ofRows
private theorem box10678_12_gram3_run0_eq : (box10678_12_gram2_left.bind (run row10678Orientation.signs 12 0x534090844031938453848143804350434391538491848143)) = box10678_12_gram3_run0 := by decide +kernel

private theorem box10678_12_gram3_run : box10678_12_gram2_left.bind (run row10678Orientation.signs 12 0x534090844031938453848143804350434391538491848143) = box10678_12_gram3_run0 :=
  box10678_12_gram3_run0_eq

private def box10678_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram3_run0 0 0 4 7 (-65394931767722) false).map Grid.toRows)
private def box10678_12_gram3_left : Option (Grid 12) := box10678_12_gram3_leftRows.map Grid.ofRows
private theorem box10678_12_gram3_left_eq : splitChild? row10678Orientation.signs box10678_12_gram3_run0 0 0 4 7 (-65394931767722) false = box10678_12_gram3_left := by decide +kernel

private def box10678_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram3_run0 0 0 4 7 (-65394931767722) true).map Grid.toRows)
private def box10678_12_gram3_right : Option (Grid 12) := box10678_12_gram3_rightRows.map Grid.ofRows
private theorem box10678_12_gram3_right_eq : splitChild? row10678Orientation.signs box10678_12_gram3_run0 0 0 4 7 (-65394931767722) true = box10678_12_gram3_right := by decide +kernel

private def box10678_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram3_left.bind (run row10678Orientation.signs 8 0xb073b0747054b37575b475baa5b4b4a7))).map Grid.toRows)
private def box10678_12_gram4_run0 : Option (Grid 12) := box10678_12_gram4_run0Rows.map Grid.ofRows
private theorem box10678_12_gram4_run0_eq : (box10678_12_gram3_left.bind (run row10678Orientation.signs 8 0xb073b0747054b37575b475baa5b4b4a7)) = box10678_12_gram4_run0 := by decide +kernel

private theorem box10678_12_gram4_run : box10678_12_gram3_left.bind (run row10678Orientation.signs 8 0xb073b0747054b37575b475baa5b4b4a7) = box10678_12_gram4_run0 :=
  box10678_12_gram4_run0_eq

private def box10678_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram4_run0 0 0 3 4 (78651575507678) false).map Grid.toRows)
private def box10678_12_gram4_left : Option (Grid 12) := box10678_12_gram4_leftRows.map Grid.ofRows
private theorem box10678_12_gram4_left_eq : splitChild? row10678Orientation.signs box10678_12_gram4_run0 0 0 3 4 (78651575507678) false = box10678_12_gram4_left := by decide +kernel

private def box10678_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram4_run0 0 0 3 4 (78651575507678) true).map Grid.toRows)
private def box10678_12_gram4_right : Option (Grid 12) := box10678_12_gram4_rightRows.map Grid.ofRows
private theorem box10678_12_gram4_right_eq : splitChild? row10678Orientation.signs box10678_12_gram4_run0 0 0 3 4 (78651575507678) true = box10678_12_gram4_right := by decide +kernel

private def box10678_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram4_left.bind (run row10678Orientation.signs 7 0x704370b4b074b054705440835043))).map Grid.toRows)
private def box10678_12_gram5_run0 : Option (Grid 12) := box10678_12_gram5_run0Rows.map Grid.ofRows
private theorem box10678_12_gram5_run0_eq : (box10678_12_gram4_left.bind (run row10678Orientation.signs 7 0x704370b4b074b054705440835043)) = box10678_12_gram5_run0 := by decide +kernel

private theorem box10678_12_gram5_run : box10678_12_gram4_left.bind (run row10678Orientation.signs 7 0x704370b4b074b054705440835043) = box10678_12_gram5_run0 :=
  box10678_12_gram5_run0_eq

def box10678_12_gram5 : Tree 12 := .close 7 0x704370b4b074b054705440835043
private theorem box10678_12_gram5_checked : box10678_12_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10678_12_gram5_run (by decide +kernel)

private def box10678_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram4_right.bind (run row10678Orientation.signs 19 0x90629231324042964286869460846498869464b0928093849084b074b0547054804350434031))).map Grid.toRows)
private def box10678_12_gram6_run0 : Option (Grid 12) := box10678_12_gram6_run0Rows.map Grid.ofRows
private theorem box10678_12_gram6_run0_eq : (box10678_12_gram4_right.bind (run row10678Orientation.signs 19 0x90629231324042964286869460846498869464b0928093849084b074b0547054804350434031)) = box10678_12_gram6_run0 := by decide +kernel

private theorem box10678_12_gram6_run : box10678_12_gram4_right.bind (run row10678Orientation.signs 19 0x90629231324042964286869460846498869464b0928093849084b074b0547054804350434031) = box10678_12_gram6_run0 :=
  box10678_12_gram6_run0_eq

def box10678_12_gram6 : Tree 12 := .close 19 0x90629231324042964286869460846498869464b0928093849084b074b0547054804350434031
private theorem box10678_12_gram6_checked : box10678_12_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box10678_12_gram6_run (by decide +kernel)

def box10678_12_gram4 : Tree 12 := .split 8 0xb073b0747054b37575b475baa5b4b4a7 3 4 (78651575507678) box10678_12_gram5 box10678_12_gram6
private theorem box10678_12_gram4_checked : box10678_12_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10678_12_gram4_run box10678_12_gram4_left_eq box10678_12_gram4_right_eq box10678_12_gram5_checked box10678_12_gram6_checked

private def box10678_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram3_right.bind (run row10678Orientation.signs 7 0x7094978470939073974370438741))).map Grid.toRows)
private def box10678_12_gram7_run0 : Option (Grid 12) := box10678_12_gram7_run0Rows.map Grid.ofRows
private theorem box10678_12_gram7_run0_eq : (box10678_12_gram3_right.bind (run row10678Orientation.signs 7 0x7094978470939073974370438741)) = box10678_12_gram7_run0 := by decide +kernel

private theorem box10678_12_gram7_run : box10678_12_gram3_right.bind (run row10678Orientation.signs 7 0x7094978470939073974370438741) = box10678_12_gram7_run0 :=
  box10678_12_gram7_run0_eq

def box10678_12_gram7 : Tree 12 := .close 7 0x7094978470939073974370438741
private theorem box10678_12_gram7_checked : box10678_12_gram7.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_12_gram7_run (by decide +kernel)

def box10678_12_gram3 : Tree 12 := .split 12 0x534090844031938453848143804350434391538491848143 4 7 (-65394931767722) box10678_12_gram4 box10678_12_gram7
private theorem box10678_12_gram3_checked : box10678_12_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_12_gram3_run box10678_12_gram3_left_eq box10678_12_gram3_right_eq box10678_12_gram4_checked box10678_12_gram7_checked

private def box10678_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram2_right.bind (run row10678Orientation.signs 32 0x75baa5b493845384b4a75084a04380434031a54074304310b0a4508470938143a04380434031431093849084804340314310a04140314310a183814340314310403143104031))).map Grid.toRows)
private def box10678_12_gram8_run0 : Option (Grid 12) := box10678_12_gram8_run0Rows.map Grid.ofRows
private theorem box10678_12_gram8_run0_eq : (box10678_12_gram2_right.bind (run row10678Orientation.signs 32 0x75baa5b493845384b4a75084a04380434031a54074304310b0a4508470938143a04380434031431093849084804340314310a04140314310a183814340314310403143104031)) = box10678_12_gram8_run0 := by decide +kernel

private def box10678_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram8_run0.bind (run row10678Orientation.signs 3 0x75baa5b49384))).map Grid.toRows)
private def box10678_12_gram8_run32 : Option (Grid 12) := box10678_12_gram8_run32Rows.map Grid.ofRows
private theorem box10678_12_gram8_run32_eq : (box10678_12_gram8_run0.bind (run row10678Orientation.signs 3 0x75baa5b49384)) = box10678_12_gram8_run32 := by decide +kernel

private theorem box10678_12_gram8_run : box10678_12_gram2_right.bind (run row10678Orientation.signs 35 0x75baa5b493845384b4a75084a04380434031a54074304310b0a4508470938143a04380434031431093849084804340314310a04140314310a183814340314310403143104031) = box10678_12_gram8_run32 :=
  run_from_eq row10678Orientation.signs 32 3 0x75baa5b493845384b4a75084a04380434031a54074304310b0a4508470938143a04380434031431093849084804340314310a04140314310a183814340314310403143104031 box10678_12_gram8_run0_eq (box10678_12_gram8_run32_eq)

private def box10678_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram8_run32 0 0 4 7 (-67869584336591) false).map Grid.toRows)
private def box10678_12_gram8_left : Option (Grid 12) := box10678_12_gram8_leftRows.map Grid.ofRows
private theorem box10678_12_gram8_left_eq : splitChild? row10678Orientation.signs box10678_12_gram8_run32 0 0 4 7 (-67869584336591) false = box10678_12_gram8_left := by decide +kernel

private def box10678_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_12_gram8_run32 0 0 4 7 (-67869584336591) true).map Grid.toRows)
private def box10678_12_gram8_right : Option (Grid 12) := box10678_12_gram8_rightRows.map Grid.ofRows
private theorem box10678_12_gram8_right_eq : splitChild? row10678Orientation.signs box10678_12_gram8_run32 0 0 4 7 (-67869584336591) true = box10678_12_gram8_right := by decide +kernel

private def box10678_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram8_left.bind (run row10678Orientation.signs 26 0xb096b98560b490629231403164b09580b8404310649860b450b491849084b074b054869381438043403163904310b4a79084b074))).map Grid.toRows)
private def box10678_12_gram9_run0 : Option (Grid 12) := box10678_12_gram9_run0Rows.map Grid.ofRows
private theorem box10678_12_gram9_run0_eq : (box10678_12_gram8_left.bind (run row10678Orientation.signs 26 0xb096b98560b490629231403164b09580b8404310649860b450b491849084b074b054869381438043403163904310b4a79084b074)) = box10678_12_gram9_run0 := by decide +kernel

private theorem box10678_12_gram9_run : box10678_12_gram8_left.bind (run row10678Orientation.signs 26 0xb096b98560b490629231403164b09580b8404310649860b450b491849084b074b054869381438043403163904310b4a79084b074) = box10678_12_gram9_run0 :=
  box10678_12_gram9_run0_eq

def box10678_12_gram9 : Tree 12 := .close 26 0xb096b98560b490629231403164b09580b8404310649860b450b491849084b074b054869381438043403163904310b4a79084b074
private theorem box10678_12_gram9_checked : box10678_12_gram9.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box10678_12_gram9_run (by decide +kernel)

private def box10678_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_12_gram8_right.bind (run row10678Orientation.signs 9 0xa7b5a57474939783758387438741a5404310))).map Grid.toRows)
private def box10678_12_gram10_run0 : Option (Grid 12) := box10678_12_gram10_run0Rows.map Grid.ofRows
private theorem box10678_12_gram10_run0_eq : (box10678_12_gram8_right.bind (run row10678Orientation.signs 9 0xa7b5a57474939783758387438741a5404310)) = box10678_12_gram10_run0 := by decide +kernel

private theorem box10678_12_gram10_run : box10678_12_gram8_right.bind (run row10678Orientation.signs 9 0xa7b5a57474939783758387438741a5404310) = box10678_12_gram10_run0 :=
  box10678_12_gram10_run0_eq

def box10678_12_gram10 : Tree 12 := .close 9 0xa7b5a57474939783758387438741a5404310
private theorem box10678_12_gram10_checked : box10678_12_gram10.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box10678_12_gram10_run (by decide +kernel)

def box10678_12_gram8 : Tree 12 := .split 35 0x75baa5b493845384b4a75084a04380434031a54074304310b0a4508470938143a04380434031431093849084804340314310a04140314310a183814340314310403143104031 4 7 (-67869584336591) box10678_12_gram9 box10678_12_gram10
private theorem box10678_12_gram8_checked : box10678_12_gram8.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box10678_12_gram8_run box10678_12_gram8_left_eq box10678_12_gram8_right_eq box10678_12_gram9_checked box10678_12_gram10_checked

def box10678_12_gram2 : Tree 12 := .split 2 0x43104031 3 4 (97574192688569) box10678_12_gram3 box10678_12_gram8
private theorem box10678_12_gram2_checked : box10678_12_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_12_gram2_run box10678_12_gram2_left_eq box10678_12_gram2_right_eq box10678_12_gram3_checked box10678_12_gram8_checked

def box10678_12_gram0 : Tree 12 := .split 8 0x3210213032102130321074ba90834391 4 7 (-103107571433115) box10678_12_gram1 box10678_12_gram2
private theorem box10678_12_gram0_checked : box10678_12_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_12_start = true :=
  Tree.checkToFrom_split_eq box10678_12_gram0_run box10678_12_gram0_left_eq box10678_12_gram0_right_eq box10678_12_gram1_checked box10678_12_gram2_checked

def box10678_12 : CoherenceTree 12 := .box box10678_12_gram0

theorem box10678_12_checked : box10678_12.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10678_12_gram0)
    box10678_12_start_eq box10678_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
