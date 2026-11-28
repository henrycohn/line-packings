module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box19916_13_start : Option (Grid 12) := box19916_13_startRows.map Grid.ofRows
private theorem box19916_13_start_eq : (some (angleStart row19916Pattern row19916Cuts (208590549928640, 208959985835573))) = box19916_13_start := by decide +kernel

private def box19916_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_start.bind (run row19916Orientation.signs 11 0x2153321021303210b175876381532153326021303210))).map Grid.toRows)
private def box19916_13_gram0_run0 : Option (Grid 12) := box19916_13_gram0_run0Rows.map Grid.ofRows
private theorem box19916_13_gram0_run0_eq : (box19916_13_start.bind (run row19916Orientation.signs 11 0x2153321021303210b175876381532153326021303210)) = box19916_13_gram0_run0 := by decide +kernel

private theorem box19916_13_gram0_run : box19916_13_start.bind (run row19916Orientation.signs 11 0x2153321021303210b175876381532153326021303210) = box19916_13_gram0_run0 :=
  box19916_13_gram0_run0_eq

private def box19916_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram0_run0 0 0 1 9 (118321138968950) false).map Grid.toRows)
private def box19916_13_gram0_left : Option (Grid 12) := box19916_13_gram0_leftRows.map Grid.ofRows
private theorem box19916_13_gram0_left_eq : splitChild? row19916Orientation.signs box19916_13_gram0_run0 0 0 1 9 (118321138968950) false = box19916_13_gram0_left := by decide +kernel

private def box19916_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram0_run0 0 0 1 9 (118321138968950) true).map Grid.toRows)
private def box19916_13_gram0_right : Option (Grid 12) := box19916_13_gram0_rightRows.map Grid.ofRows
private theorem box19916_13_gram0_right_eq : splitChild? row19916Orientation.signs box19916_13_gram0_run0 0 0 1 9 (118321138968950) true = box19916_13_gram0_right := by decide +kernel

private def box19916_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram0_left.bind (run row19916Orientation.signs 4 0x21b921b5b192b291))).map Grid.toRows)
private def box19916_13_gram1_run0 : Option (Grid 12) := box19916_13_gram1_run0Rows.map Grid.ofRows
private theorem box19916_13_gram1_run0_eq : (box19916_13_gram0_left.bind (run row19916Orientation.signs 4 0x21b921b5b192b291)) = box19916_13_gram1_run0 := by decide +kernel

private theorem box19916_13_gram1_run : box19916_13_gram0_left.bind (run row19916Orientation.signs 4 0x21b921b5b192b291) = box19916_13_gram1_run0 :=
  box19916_13_gram1_run0_eq

def box19916_13_gram1 : Tree 12 := .close 4 0x21b921b5b192b291
private theorem box19916_13_gram1_checked : box19916_13_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_13_gram1_run (by decide +kernel)

private def box19916_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram0_right.bind (run row19916Orientation.signs 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_13_gram2_run0 : Option (Grid 12) := box19916_13_gram2_run0Rows.map Grid.ofRows
private theorem box19916_13_gram2_run0_eq : (box19916_13_gram0_right.bind (run row19916Orientation.signs 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210)) = box19916_13_gram2_run0 := by decide +kernel

private theorem box19916_13_gram2_run : box19916_13_gram0_right.bind (run row19916Orientation.signs 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210) = box19916_13_gram2_run0 :=
  box19916_13_gram2_run0_eq

private def box19916_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram2_run0 0 0 1 8 (117210918677219) false).map Grid.toRows)
private def box19916_13_gram2_left : Option (Grid 12) := box19916_13_gram2_leftRows.map Grid.ofRows
private theorem box19916_13_gram2_left_eq : splitChild? row19916Orientation.signs box19916_13_gram2_run0 0 0 1 8 (117210918677219) false = box19916_13_gram2_left := by decide +kernel

private def box19916_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram2_run0 0 0 1 8 (117210918677219) true).map Grid.toRows)
private def box19916_13_gram2_right : Option (Grid 12) := box19916_13_gram2_rightRows.map Grid.ofRows
private theorem box19916_13_gram2_right_eq : splitChild? row19916Orientation.signs box19916_13_gram2_run0 0 0 1 8 (117210918677219) true = box19916_13_gram2_right := by decide +kernel

private def box19916_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram2_left.bind (run row19916Orientation.signs 1 0xa183))).map Grid.toRows)
private def box19916_13_gram3_run0 : Option (Grid 12) := box19916_13_gram3_run0Rows.map Grid.ofRows
private theorem box19916_13_gram3_run0_eq : (box19916_13_gram2_left.bind (run row19916Orientation.signs 1 0xa183)) = box19916_13_gram3_run0 := by decide +kernel

private theorem box19916_13_gram3_run : box19916_13_gram2_left.bind (run row19916Orientation.signs 1 0xa183) = box19916_13_gram3_run0 :=
  box19916_13_gram3_run0_eq

private def box19916_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram3_run0 0 0 1 9 (163640562402261) false).map Grid.toRows)
private def box19916_13_gram3_left : Option (Grid 12) := box19916_13_gram3_leftRows.map Grid.ofRows
private theorem box19916_13_gram3_left_eq : splitChild? row19916Orientation.signs box19916_13_gram3_run0 0 0 1 9 (163640562402261) false = box19916_13_gram3_left := by decide +kernel

private def box19916_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram3_run0 0 0 1 9 (163640562402261) true).map Grid.toRows)
private def box19916_13_gram3_right : Option (Grid 12) := box19916_13_gram3_rightRows.map Grid.ofRows
private theorem box19916_13_gram3_right_eq : splitChild? row19916Orientation.signs box19916_13_gram3_run0 0 0 1 9 (163640562402261) true = box19916_13_gram3_right := by decide +kernel

private def box19916_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram3_left.bind (run row19916Orientation.signs 8 0x31202163326161206031612060316198))).map Grid.toRows)
private def box19916_13_gram4_run0 : Option (Grid 12) := box19916_13_gram4_run0Rows.map Grid.ofRows
private theorem box19916_13_gram4_run0_eq : (box19916_13_gram3_left.bind (run row19916Orientation.signs 8 0x31202163326161206031612060316198)) = box19916_13_gram4_run0 := by decide +kernel

private theorem box19916_13_gram4_run : box19916_13_gram3_left.bind (run row19916Orientation.signs 8 0x31202163326161206031612060316198) = box19916_13_gram4_run0 :=
  box19916_13_gram4_run0_eq

def box19916_13_gram4 : Tree 12 := .close 8 0x31202163326161206031612060316198
private theorem box19916_13_gram4_checked : box19916_13_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_13_gram4_run (by decide +kernel)

private def box19916_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram3_right.bind (run row19916Orientation.signs 4 0x5431903143919381))).map Grid.toRows)
private def box19916_13_gram5_run0 : Option (Grid 12) := box19916_13_gram5_run0Rows.map Grid.ofRows
private theorem box19916_13_gram5_run0_eq : (box19916_13_gram3_right.bind (run row19916Orientation.signs 4 0x5431903143919381)) = box19916_13_gram5_run0 := by decide +kernel

private theorem box19916_13_gram5_run : box19916_13_gram3_right.bind (run row19916Orientation.signs 4 0x5431903143919381) = box19916_13_gram5_run0 :=
  box19916_13_gram5_run0_eq

private def box19916_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram5_run0 0 0 1 8 (74447340409643) false).map Grid.toRows)
private def box19916_13_gram5_left : Option (Grid 12) := box19916_13_gram5_leftRows.map Grid.ofRows
private theorem box19916_13_gram5_left_eq : splitChild? row19916Orientation.signs box19916_13_gram5_run0 0 0 1 8 (74447340409643) false = box19916_13_gram5_left := by decide +kernel

private def box19916_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram5_run0 0 0 1 8 (74447340409643) true).map Grid.toRows)
private def box19916_13_gram5_right : Option (Grid 12) := box19916_13_gram5_rightRows.map Grid.ofRows
private theorem box19916_13_gram5_right_eq : splitChild? row19916Orientation.signs box19916_13_gram5_run0 0 0 1 8 (74447340409643) true = box19916_13_gram5_right := by decide +kernel

private def box19916_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram5_left.bind (run row19916Orientation.signs 20 0x803282a1a26132616120a184a263a3816031849061206098849664a3a18361838073908170818731))).map Grid.toRows)
private def box19916_13_gram6_run0 : Option (Grid 12) := box19916_13_gram6_run0Rows.map Grid.ofRows
private theorem box19916_13_gram6_run0_eq : (box19916_13_gram5_left.bind (run row19916Orientation.signs 20 0x803282a1a26132616120a184a263a3816031849061206098849664a3a18361838073908170818731)) = box19916_13_gram6_run0 := by decide +kernel

private theorem box19916_13_gram6_run : box19916_13_gram5_left.bind (run row19916Orientation.signs 20 0x803282a1a26132616120a184a263a3816031849061206098849664a3a18361838073908170818731) = box19916_13_gram6_run0 :=
  box19916_13_gram6_run0_eq

def box19916_13_gram6 : Tree 12 := .close 20 0x803282a1a26132616120a184a263a3816031849061206098849664a3a18361838073908170818731
private theorem box19916_13_gram6_checked : box19916_13_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box19916_13_gram6_run (by decide +kernel)

private def box19916_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram5_right.bind (run row19916Orientation.signs 5 0x6198a184849193818031))).map Grid.toRows)
private def box19916_13_gram7_run0 : Option (Grid 12) := box19916_13_gram7_run0Rows.map Grid.ofRows
private theorem box19916_13_gram7_run0_eq : (box19916_13_gram5_right.bind (run row19916Orientation.signs 5 0x6198a184849193818031)) = box19916_13_gram7_run0 := by decide +kernel

private theorem box19916_13_gram7_run : box19916_13_gram5_right.bind (run row19916Orientation.signs 5 0x6198a184849193818031) = box19916_13_gram7_run0 :=
  box19916_13_gram7_run0_eq

private def box19916_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram7_run0 0 0 1 9 (186300274118917) false).map Grid.toRows)
private def box19916_13_gram7_left : Option (Grid 12) := box19916_13_gram7_leftRows.map Grid.ofRows
private theorem box19916_13_gram7_left_eq : splitChild? row19916Orientation.signs box19916_13_gram7_run0 0 0 1 9 (186300274118917) false = box19916_13_gram7_left := by decide +kernel

private def box19916_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram7_run0 0 0 1 9 (186300274118917) true).map Grid.toRows)
private def box19916_13_gram7_right : Option (Grid 12) := box19916_13_gram7_rightRows.map Grid.ofRows
private theorem box19916_13_gram7_right_eq : splitChild? row19916Orientation.signs box19916_13_gram7_run0 0 0 1 9 (186300274118917) true = box19916_13_gram7_right := by decide +kernel

private def box19916_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram7_left.bind (run row19916Orientation.signs 9 0x321021633261612061986098905295419031))).map Grid.toRows)
private def box19916_13_gram8_run0 : Option (Grid 12) := box19916_13_gram8_run0Rows.map Grid.ofRows
private theorem box19916_13_gram8_run0_eq : (box19916_13_gram7_left.bind (run row19916Orientation.signs 9 0x321021633261612061986098905295419031)) = box19916_13_gram8_run0 := by decide +kernel

private theorem box19916_13_gram8_run : box19916_13_gram7_left.bind (run row19916Orientation.signs 9 0x321021633261612061986098905295419031) = box19916_13_gram8_run0 :=
  box19916_13_gram8_run0_eq

def box19916_13_gram8 : Tree 12 := .close 9 0x321021633261612061986098905295419031
private theorem box19916_13_gram8_checked : box19916_13_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box19916_13_gram8_run (by decide +kernel)

private def box19916_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram7_right.bind (run row19916Orientation.signs 20 0x63212130321061a4a19421636132a981a9412130321061a42163612064986098a1848491a9619031))).map Grid.toRows)
private def box19916_13_gram9_run0 : Option (Grid 12) := box19916_13_gram9_run0Rows.map Grid.ofRows
private theorem box19916_13_gram9_run0_eq : (box19916_13_gram7_right.bind (run row19916Orientation.signs 20 0x63212130321061a4a19421636132a981a9412130321061a42163612064986098a1848491a9619031)) = box19916_13_gram9_run0 := by decide +kernel

private theorem box19916_13_gram9_run : box19916_13_gram7_right.bind (run row19916Orientation.signs 20 0x63212130321061a4a19421636132a981a9412130321061a42163612064986098a1848491a9619031) = box19916_13_gram9_run0 :=
  box19916_13_gram9_run0_eq

def box19916_13_gram9 : Tree 12 := .close 20 0x63212130321061a4a19421636132a981a9412130321061a42163612064986098a1848491a9619031
private theorem box19916_13_gram9_checked : box19916_13_gram9.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box19916_13_gram9_run (by decide +kernel)

def box19916_13_gram7 : Tree 12 := .split 5 0x6198a184849193818031 1 9 (186300274118917) box19916_13_gram8 box19916_13_gram9
private theorem box19916_13_gram7_checked : box19916_13_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box19916_13_gram7_run box19916_13_gram7_left_eq box19916_13_gram7_right_eq box19916_13_gram8_checked box19916_13_gram9_checked

def box19916_13_gram5 : Tree 12 := .split 4 0x5431903143919381 1 8 (74447340409643) box19916_13_gram6 box19916_13_gram7
private theorem box19916_13_gram5_checked : box19916_13_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box19916_13_gram5_run box19916_13_gram5_left_eq box19916_13_gram5_right_eq box19916_13_gram6_checked box19916_13_gram7_checked

def box19916_13_gram3 : Tree 12 := .split 1 0xa183 1 9 (163640562402261) box19916_13_gram4 box19916_13_gram5
private theorem box19916_13_gram3_checked : box19916_13_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_13_gram3_run box19916_13_gram3_left_eq box19916_13_gram3_right_eq box19916_13_gram4_checked box19916_13_gram5_checked

private def box19916_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram2_right.bind (run row19916Orientation.signs 1 0x8510))).map Grid.toRows)
private def box19916_13_gram10_run0 : Option (Grid 12) := box19916_13_gram10_run0Rows.map Grid.ofRows
private theorem box19916_13_gram10_run0_eq : (box19916_13_gram2_right.bind (run row19916Orientation.signs 1 0x8510)) = box19916_13_gram10_run0 := by decide +kernel

private theorem box19916_13_gram10_run : box19916_13_gram2_right.bind (run row19916Orientation.signs 1 0x8510) = box19916_13_gram10_run0 :=
  box19916_13_gram10_run0_eq

private def box19916_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram10_run0 0 0 1 9 (163640562402261) false).map Grid.toRows)
private def box19916_13_gram10_left : Option (Grid 12) := box19916_13_gram10_leftRows.map Grid.ofRows
private theorem box19916_13_gram10_left_eq : splitChild? row19916Orientation.signs box19916_13_gram10_run0 0 0 1 9 (163640562402261) false = box19916_13_gram10_left := by decide +kernel

private def box19916_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram10_run0 0 0 1 9 (163640562402261) true).map Grid.toRows)
private def box19916_13_gram10_right : Option (Grid 12) := box19916_13_gram10_rightRows.map Grid.ofRows
private theorem box19916_13_gram10_right_eq : splitChild? row19916Orientation.signs box19916_13_gram10_run0 0 0 1 9 (163640562402261) true = box19916_13_gram10_right := by decide +kernel

private def box19916_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram10_left.bind (run row19916Orientation.signs 32 0x81b77183b19281b7b265b6819385b1929586b2656532b681652060316120619881b7718360316120619881b7718360316120619881b7718360316120619881b77183603161a8619881b7718381b7718387b181b9b198b192))).map Grid.toRows)
private def box19916_13_gram11_run0 : Option (Grid 12) := box19916_13_gram11_run0Rows.map Grid.ofRows
private theorem box19916_13_gram11_run0_eq : (box19916_13_gram10_left.bind (run row19916Orientation.signs 32 0x81b77183b19281b7b265b6819385b1929586b2656532b681652060316120619881b7718360316120619881b7718360316120619881b7718360316120619881b77183603161a8619881b7718381b7718387b181b9b198b192)) = box19916_13_gram11_run0 := by decide +kernel

private def box19916_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram11_run0.bind (run row19916Orientation.signs 12 0x81b77183b19281b7b265b6819385b1929586b2656532b681))).map Grid.toRows)
private def box19916_13_gram11_run32 : Option (Grid 12) := box19916_13_gram11_run32Rows.map Grid.ofRows
private theorem box19916_13_gram11_run32_eq : (box19916_13_gram11_run0.bind (run row19916Orientation.signs 12 0x81b77183b19281b7b265b6819385b1929586b2656532b681)) = box19916_13_gram11_run32 := by decide +kernel

private theorem box19916_13_gram11_run : box19916_13_gram10_left.bind (run row19916Orientation.signs 44 0x81b77183b19281b7b265b6819385b1929586b2656532b681652060316120619881b7718360316120619881b7718360316120619881b7718360316120619881b77183603161a8619881b7718381b7718387b181b9b198b192) = box19916_13_gram11_run32 :=
  run_from_eq row19916Orientation.signs 32 12 0x81b77183b19281b7b265b6819385b1929586b2656532b681652060316120619881b7718360316120619881b7718360316120619881b7718360316120619881b77183603161a8619881b7718381b7718387b181b9b198b192 box19916_13_gram11_run0_eq (box19916_13_gram11_run32_eq)

private def box19916_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram11_run32 0 0 1 8 (153349346107443) false).map Grid.toRows)
private def box19916_13_gram11_left : Option (Grid 12) := box19916_13_gram11_leftRows.map Grid.ofRows
private theorem box19916_13_gram11_left_eq : splitChild? row19916Orientation.signs box19916_13_gram11_run32 0 0 1 8 (153349346107443) false = box19916_13_gram11_left := by decide +kernel

private def box19916_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram11_run32 0 0 1 8 (153349346107443) true).map Grid.toRows)
private def box19916_13_gram11_right : Option (Grid 12) := box19916_13_gram11_rightRows.map Grid.ofRows
private theorem box19916_13_gram11_right_eq : splitChild? row19916Orientation.signs box19916_13_gram11_run32 0 0 1 8 (153349346107443) true = box19916_13_gram11_right := by decide +kernel

private def box19916_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram11_left.bind (run row19916Orientation.signs 6 0x923121309385953232919381))).map Grid.toRows)
private def box19916_13_gram12_run0 : Option (Grid 12) := box19916_13_gram12_run0Rows.map Grid.ofRows
private theorem box19916_13_gram12_run0_eq : (box19916_13_gram11_left.bind (run row19916Orientation.signs 6 0x923121309385953232919381)) = box19916_13_gram12_run0 := by decide +kernel

private theorem box19916_13_gram12_run : box19916_13_gram11_left.bind (run row19916Orientation.signs 6 0x923121309385953232919381) = box19916_13_gram12_run0 :=
  box19916_13_gram12_run0_eq

def box19916_13_gram12 : Tree 12 := .close 6 0x923121309385953232919381
private theorem box19916_13_gram12_checked : box19916_13_gram12.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box19916_13_gram12_run (by decide +kernel)

private def box19916_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram11_right.bind (run row19916Orientation.signs 9 0x915454935392935295324391329195819381))).map Grid.toRows)
private def box19916_13_gram13_run0 : Option (Grid 12) := box19916_13_gram13_run0Rows.map Grid.ofRows
private theorem box19916_13_gram13_run0_eq : (box19916_13_gram11_right.bind (run row19916Orientation.signs 9 0x915454935392935295324391329195819381)) = box19916_13_gram13_run0 := by decide +kernel

private theorem box19916_13_gram13_run : box19916_13_gram11_right.bind (run row19916Orientation.signs 9 0x915454935392935295324391329195819381) = box19916_13_gram13_run0 :=
  box19916_13_gram13_run0_eq

def box19916_13_gram13 : Tree 12 := .close 9 0x915454935392935295324391329195819381
private theorem box19916_13_gram13_checked : box19916_13_gram13.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box19916_13_gram13_run (by decide +kernel)

def box19916_13_gram11 : Tree 12 := .split 44 0x81b77183b19281b7b265b6819385b1929586b2656532b681652060316120619881b7718360316120619881b7718360316120619881b7718360316120619881b77183603161a8619881b7718381b7718387b181b9b198b192 1 8 (153349346107443) box19916_13_gram12 box19916_13_gram13
private theorem box19916_13_gram11_checked : box19916_13_gram11.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box19916_13_gram11_run box19916_13_gram11_left_eq box19916_13_gram11_right_eq box19916_13_gram12_checked box19916_13_gram13_checked

private theorem box19916_13_gram14_run : box19916_13_gram10_right.bind (run row19916Orientation.signs 0 0x0) = box19916_13_gram10_right :=
  run_from_zero row19916Orientation.signs 0 box19916_13_gram10_right

private def box19916_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram10_right 0 0 1 8 (159974496944795) false).map Grid.toRows)
private def box19916_13_gram14_left : Option (Grid 12) := box19916_13_gram14_leftRows.map Grid.ofRows
private theorem box19916_13_gram14_left_eq : splitChild? row19916Orientation.signs box19916_13_gram10_right 0 0 1 8 (159974496944795) false = box19916_13_gram14_left := by decide +kernel

private def box19916_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_13_gram10_right 0 0 1 8 (159974496944795) true).map Grid.toRows)
private def box19916_13_gram14_right : Option (Grid 12) := box19916_13_gram14_rightRows.map Grid.ofRows
private theorem box19916_13_gram14_right_eq : splitChild? row19916Orientation.signs box19916_13_gram10_right 0 0 1 8 (159974496944795) true = box19916_13_gram14_right := by decide +kernel

private def box19916_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram14_left.bind (run row19916Orientation.signs 32 0x918381639352953261329381326195416321213032105463216365326132213032102163613232102163612060316120603161204381603161a8649861988491))).map Grid.toRows)
private def box19916_13_gram15_run0 : Option (Grid 12) := box19916_13_gram15_run0Rows.map Grid.ofRows
private theorem box19916_13_gram15_run0_eq : (box19916_13_gram14_left.bind (run row19916Orientation.signs 32 0x918381639352953261329381326195416321213032105463216365326132213032102163613232102163612060316120603161204381603161a8649861988491)) = box19916_13_gram15_run0 := by decide +kernel

private theorem box19916_13_gram15_run : box19916_13_gram14_left.bind (run row19916Orientation.signs 32 0x918381639352953261329381326195416321213032105463216365326132213032102163613232102163612060316120603161204381603161a8649861988491) = box19916_13_gram15_run0 :=
  box19916_13_gram15_run0_eq

def box19916_13_gram15 : Tree 12 := .close 32 0x918381639352953261329381326195416321213032105463216365326132213032102163613232102163612060316120603161204381603161a8649861988491
private theorem box19916_13_gram15_checked : box19916_13_gram15.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box19916_13_gram15_run (by decide +kernel)

private def box19916_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_13_gram14_right.bind (run row19916Orientation.signs 9 0x61a4a194a96464986187768387b184918431))).map Grid.toRows)
private def box19916_13_gram16_run0 : Option (Grid 12) := box19916_13_gram16_run0Rows.map Grid.ofRows
private theorem box19916_13_gram16_run0_eq : (box19916_13_gram14_right.bind (run row19916Orientation.signs 9 0x61a4a194a96464986187768387b184918431)) = box19916_13_gram16_run0 := by decide +kernel

private theorem box19916_13_gram16_run : box19916_13_gram14_right.bind (run row19916Orientation.signs 9 0x61a4a194a96464986187768387b184918431) = box19916_13_gram16_run0 :=
  box19916_13_gram16_run0_eq

def box19916_13_gram16 : Tree 12 := .close 9 0x61a4a194a96464986187768387b184918431
private theorem box19916_13_gram16_checked : box19916_13_gram16.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box19916_13_gram16_run (by decide +kernel)

def box19916_13_gram14 : Tree 12 := .split 0 0x0 1 8 (159974496944795) box19916_13_gram15 box19916_13_gram16
private theorem box19916_13_gram14_checked : box19916_13_gram14.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box19916_13_gram14_run box19916_13_gram14_left_eq box19916_13_gram14_right_eq box19916_13_gram15_checked box19916_13_gram16_checked

def box19916_13_gram10 : Tree 12 := .split 1 0x8510 1 9 (163640562402261) box19916_13_gram11 box19916_13_gram14
private theorem box19916_13_gram10_checked : box19916_13_gram10.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_13_gram10_run box19916_13_gram10_left_eq box19916_13_gram10_right_eq box19916_13_gram11_checked box19916_13_gram14_checked

def box19916_13_gram2 : Tree 12 := .split 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210 1 8 (117210918677219) box19916_13_gram3 box19916_13_gram10
private theorem box19916_13_gram2_checked : box19916_13_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_13_gram2_run box19916_13_gram2_left_eq box19916_13_gram2_right_eq box19916_13_gram3_checked box19916_13_gram10_checked

def box19916_13_gram0 : Tree 12 := .split 11 0x2153321021303210b175876381532153326021303210 1 9 (118321138968950) box19916_13_gram1 box19916_13_gram2
private theorem box19916_13_gram0_checked : box19916_13_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_13_start = true :=
  Tree.checkToFrom_split_eq box19916_13_gram0_run box19916_13_gram0_left_eq box19916_13_gram0_right_eq box19916_13_gram1_checked box19916_13_gram2_checked

def box19916_13 : CoherenceTree 12 := .box box19916_13_gram0

theorem box19916_13_checked : box19916_13.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19916_13_gram0)
    box19916_13_start_eq box19916_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
