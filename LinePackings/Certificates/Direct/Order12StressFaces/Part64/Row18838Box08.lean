module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18838_8_start : Option (Grid 12) := box18838_8_startRows.map Grid.ofRows
private theorem box18838_8_start_eq : (some (angleStart row18838Pattern row18838Cuts (206743370393976, 207112806300908))) = box18838_8_start := by decide +kernel

private def box18838_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_start.bind (run row18838Orientation.signs 23 0x215321303210215321303210215321303210215321303210215321303210a3869874726321537531326021303210))).map Grid.toRows)
private def box18838_8_gram0_run0 : Option (Grid 12) := box18838_8_gram0_run0Rows.map Grid.ofRows
private theorem box18838_8_gram0_run0_eq : (box18838_8_start.bind (run row18838Orientation.signs 23 0x215321303210215321303210215321303210215321303210215321303210a3869874726321537531326021303210)) = box18838_8_gram0_run0 := by decide +kernel

private theorem box18838_8_gram0_run : box18838_8_start.bind (run row18838Orientation.signs 23 0x215321303210215321303210215321303210215321303210215321303210a3869874726321537531326021303210) = box18838_8_gram0_run0 :=
  box18838_8_gram0_run0_eq

private def box18838_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram0_run0 0 0 8 9 (113305408813951) false).map Grid.toRows)
private def box18838_8_gram0_left : Option (Grid 12) := box18838_8_gram0_leftRows.map Grid.ofRows
private theorem box18838_8_gram0_left_eq : splitChild? row18838Orientation.signs box18838_8_gram0_run0 0 0 8 9 (113305408813951) false = box18838_8_gram0_left := by decide +kernel

private def box18838_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram0_run0 0 0 8 9 (113305408813951) true).map Grid.toRows)
private def box18838_8_gram0_right : Option (Grid 12) := box18838_8_gram0_rightRows.map Grid.ofRows
private theorem box18838_8_gram0_right_eq : splitChild? row18838Orientation.signs box18838_8_gram0_run0 0 0 8 9 (113305408813951) true = box18838_8_gram0_right := by decide +kernel

private def box18838_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram0_left.bind (run row18838Orientation.signs 22 0xa3656532613232102153502121303210a2652153213061203210608421536032213032106498215321303210))).map Grid.toRows)
private def box18838_8_gram1_run0 : Option (Grid 12) := box18838_8_gram1_run0Rows.map Grid.ofRows
private theorem box18838_8_gram1_run0_eq : (box18838_8_gram0_left.bind (run row18838Orientation.signs 22 0xa3656532613232102153502121303210a2652153213061203210608421536032213032106498215321303210)) = box18838_8_gram1_run0 := by decide +kernel

private theorem box18838_8_gram1_run : box18838_8_gram0_left.bind (run row18838Orientation.signs 22 0xa3656532613232102153502121303210a2652153213061203210608421536032213032106498215321303210) = box18838_8_gram1_run0 :=
  box18838_8_gram1_run0_eq

private def box18838_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram1_run0 0 0 7 8 (115467011413866) false).map Grid.toRows)
private def box18838_8_gram1_left : Option (Grid 12) := box18838_8_gram1_leftRows.map Grid.ofRows
private theorem box18838_8_gram1_left_eq : splitChild? row18838Orientation.signs box18838_8_gram1_run0 0 0 7 8 (115467011413866) false = box18838_8_gram1_left := by decide +kernel

private def box18838_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram1_run0 0 0 7 8 (115467011413866) true).map Grid.toRows)
private def box18838_8_gram1_right : Option (Grid 12) := box18838_8_gram1_rightRows.map Grid.ofRows
private theorem box18838_8_gram1_right_eq : splitChild? row18838Orientation.signs box18838_8_gram1_run0 0 0 7 8 (115467011413866) true = box18838_8_gram1_right := by decide +kernel

private def box18838_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_8_gram2_run0 : Option (Grid 12) := box18838_8_gram2_run0Rows.map Grid.ofRows
private theorem box18838_8_gram2_run0_eq : (box18838_8_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_8_gram2_run0 := by decide +kernel

private theorem box18838_8_gram2_run : box18838_8_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_8_gram2_run0 :=
  box18838_8_gram2_run0_eq

private def box18838_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram2_run0 0 0 8 9 (67768221606021) false).map Grid.toRows)
private def box18838_8_gram2_left : Option (Grid 12) := box18838_8_gram2_leftRows.map Grid.ofRows
private theorem box18838_8_gram2_left_eq : splitChild? row18838Orientation.signs box18838_8_gram2_run0 0 0 8 9 (67768221606021) false = box18838_8_gram2_left := by decide +kernel

private def box18838_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram2_run0 0 0 8 9 (67768221606021) true).map Grid.toRows)
private def box18838_8_gram2_right : Option (Grid 12) := box18838_8_gram2_rightRows.map Grid.ofRows
private theorem box18838_8_gram2_right_eq : splitChild? row18838Orientation.signs box18838_8_gram2_run0 0 0 8 9 (67768221606021) true = box18838_8_gram2_right := by decide +kernel

private def box18838_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram2_left.bind (run row18838Orientation.signs 9 0x849694868694968464989864649898646498))).map Grid.toRows)
private def box18838_8_gram3_run0 : Option (Grid 12) := box18838_8_gram3_run0Rows.map Grid.ofRows
private theorem box18838_8_gram3_run0_eq : (box18838_8_gram2_left.bind (run row18838Orientation.signs 9 0x849694868694968464989864649898646498)) = box18838_8_gram3_run0 := by decide +kernel

private theorem box18838_8_gram3_run : box18838_8_gram2_left.bind (run row18838Orientation.signs 9 0x849694868694968464989864649898646498) = box18838_8_gram3_run0 :=
  box18838_8_gram3_run0_eq

def box18838_8_gram3 : Tree 12 := .close 9 0x849694868694968464989864649898646498
private theorem box18838_8_gram3_checked : box18838_8_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_8_gram3_run (by decide +kernel)

private def box18838_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram2_right.bind (run row18838Orientation.signs 2 0x61846498))).map Grid.toRows)
private def box18838_8_gram4_run0 : Option (Grid 12) := box18838_8_gram4_run0Rows.map Grid.ofRows
private theorem box18838_8_gram4_run0_eq : (box18838_8_gram2_right.bind (run row18838Orientation.signs 2 0x61846498)) = box18838_8_gram4_run0 := by decide +kernel

private theorem box18838_8_gram4_run : box18838_8_gram2_right.bind (run row18838Orientation.signs 2 0x61846498) = box18838_8_gram4_run0 :=
  box18838_8_gram4_run0_eq

private def box18838_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram4_run0 0 0 7 8 (71010625505894) false).map Grid.toRows)
private def box18838_8_gram4_left : Option (Grid 12) := box18838_8_gram4_leftRows.map Grid.ofRows
private theorem box18838_8_gram4_left_eq : splitChild? row18838Orientation.signs box18838_8_gram4_run0 0 0 7 8 (71010625505894) false = box18838_8_gram4_left := by decide +kernel

private def box18838_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram4_run0 0 0 7 8 (71010625505894) true).map Grid.toRows)
private def box18838_8_gram4_right : Option (Grid 12) := box18838_8_gram4_rightRows.map Grid.ofRows
private theorem box18838_8_gram4_right_eq : splitChild? row18838Orientation.signs box18838_8_gram4_run0 0 0 7 8 (71010625505894) true = box18838_8_gram4_right := by decide +kernel

private def box18838_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram4_left.bind (run row18838Orientation.signs 5 0x81979184718481748173))).map Grid.toRows)
private def box18838_8_gram5_run0 : Option (Grid 12) := box18838_8_gram5_run0Rows.map Grid.ofRows
private theorem box18838_8_gram5_run0_eq : (box18838_8_gram4_left.bind (run row18838Orientation.signs 5 0x81979184718481748173)) = box18838_8_gram5_run0 := by decide +kernel

private theorem box18838_8_gram5_run : box18838_8_gram4_left.bind (run row18838Orientation.signs 5 0x81979184718481748173) = box18838_8_gram5_run0 :=
  box18838_8_gram5_run0_eq

def box18838_8_gram5 : Tree 12 := .close 5 0x81979184718481748173
private theorem box18838_8_gram5_checked : box18838_8_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_8_gram5_run (by decide +kernel)

private def box18838_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram4_right.bind (run row18838Orientation.signs 2 0xa798b387))).map Grid.toRows)
private def box18838_8_gram6_run0 : Option (Grid 12) := box18838_8_gram6_run0Rows.map Grid.ofRows
private theorem box18838_8_gram6_run0_eq : (box18838_8_gram4_right.bind (run row18838Orientation.signs 2 0xa798b387)) = box18838_8_gram6_run0 := by decide +kernel

private theorem box18838_8_gram6_run : box18838_8_gram4_right.bind (run row18838Orientation.signs 2 0xa798b387) = box18838_8_gram6_run0 :=
  box18838_8_gram6_run0_eq

private def box18838_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram6_run0 0 0 8 9 (90536815209986) false).map Grid.toRows)
private def box18838_8_gram6_left : Option (Grid 12) := box18838_8_gram6_leftRows.map Grid.ofRows
private theorem box18838_8_gram6_left_eq : splitChild? row18838Orientation.signs box18838_8_gram6_run0 0 0 8 9 (90536815209986) false = box18838_8_gram6_left := by decide +kernel

private def box18838_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram6_run0 0 0 8 9 (90536815209986) true).map Grid.toRows)
private def box18838_8_gram6_right : Option (Grid 12) := box18838_8_gram6_rightRows.map Grid.ofRows
private theorem box18838_8_gram6_right_eq : splitChild? row18838Orientation.signs box18838_8_gram6_run0 0 0 8 9 (90536815209986) true = box18838_8_gram6_right := by decide +kernel

private def box18838_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram6_left.bind (run row18838Orientation.signs 2 0x60846498))).map Grid.toRows)
private def box18838_8_gram7_run0 : Option (Grid 12) := box18838_8_gram7_run0Rows.map Grid.ofRows
private theorem box18838_8_gram7_run0_eq : (box18838_8_gram6_left.bind (run row18838Orientation.signs 2 0x60846498)) = box18838_8_gram7_run0 := by decide +kernel

private theorem box18838_8_gram7_run : box18838_8_gram6_left.bind (run row18838Orientation.signs 2 0x60846498) = box18838_8_gram7_run0 :=
  box18838_8_gram7_run0_eq

private def box18838_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram7_run0 0 0 7 8 (93238818459880) false).map Grid.toRows)
private def box18838_8_gram7_left : Option (Grid 12) := box18838_8_gram7_leftRows.map Grid.ofRows
private theorem box18838_8_gram7_left_eq : splitChild? row18838Orientation.signs box18838_8_gram7_run0 0 0 7 8 (93238818459880) false = box18838_8_gram7_left := by decide +kernel

private def box18838_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram7_run0 0 0 7 8 (93238818459880) true).map Grid.toRows)
private def box18838_8_gram7_right : Option (Grid 12) := box18838_8_gram7_rightRows.map Grid.ofRows
private theorem box18838_8_gram7_right_eq : splitChild? row18838Orientation.signs box18838_8_gram7_run0 0 0 7 8 (93238818459880) true = box18838_8_gram7_right := by decide +kernel

private def box18838_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram7_left.bind (run row18838Orientation.signs 10 0x6021216021306120321021636031618481748173))).map Grid.toRows)
private def box18838_8_gram8_run0 : Option (Grid 12) := box18838_8_gram8_run0Rows.map Grid.ofRows
private theorem box18838_8_gram8_run0_eq : (box18838_8_gram7_left.bind (run row18838Orientation.signs 10 0x6021216021306120321021636031618481748173)) = box18838_8_gram8_run0 := by decide +kernel

private theorem box18838_8_gram8_run : box18838_8_gram7_left.bind (run row18838Orientation.signs 10 0x6021216021306120321021636031618481748173) = box18838_8_gram8_run0 :=
  box18838_8_gram8_run0_eq

def box18838_8_gram8 : Tree 12 := .close 10 0x6021216021306120321021636031618481748173
private theorem box18838_8_gram8_checked : box18838_8_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_8_gram8_run (by decide +kernel)

private def box18838_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram7_right.bind (run row18838Orientation.signs 32 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532a8b7a3b753a6a36565a3a783a8b7a3b7b2a5a36565a3a783a8b7a3b7a783b563a8b7a36565a3a783a05193a8a8b7a3b7a263a163b6a8a798a3b743b7b987b387))).map Grid.toRows)
private def box18838_8_gram9_run0 : Option (Grid 12) := box18838_8_gram9_run0Rows.map Grid.ofRows
private theorem box18838_8_gram9_run0_eq : (box18838_8_gram7_right.bind (run row18838Orientation.signs 32 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532a8b7a3b753a6a36565a3a783a8b7a3b7b2a5a36565a3a783a8b7a3b7a783b563a8b7a36565a3a783a05193a8a8b7a3b7a263a163b6a8a798a3b743b7b987b387)) = box18838_8_gram9_run0 := by decide +kernel

private def box18838_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram9_run0.bind (run row18838Orientation.signs 32 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532))).map Grid.toRows)
private def box18838_8_gram9_run32 : Option (Grid 12) := box18838_8_gram9_run32Rows.map Grid.ofRows
private theorem box18838_8_gram9_run32_eq : (box18838_8_gram9_run0.bind (run row18838Orientation.signs 32 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532)) = box18838_8_gram9_run32 := by decide +kernel

private def box18838_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram9_run32.bind (run row18838Orientation.signs 32 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a365))).map Grid.toRows)
private def box18838_8_gram9_run64 : Option (Grid 12) := box18838_8_gram9_run64Rows.map Grid.ofRows
private theorem box18838_8_gram9_run64_eq : (box18838_8_gram9_run32.bind (run row18838Orientation.signs 32 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a365)) = box18838_8_gram9_run64 := by decide +kernel

private def box18838_8_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram9_run64.bind (run row18838Orientation.signs 31 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3))).map Grid.toRows)
private def box18838_8_gram9_run96 : Option (Grid 12) := box18838_8_gram9_run96Rows.map Grid.ofRows
private theorem box18838_8_gram9_run96_eq : (box18838_8_gram9_run64.bind (run row18838Orientation.signs 31 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3)) = box18838_8_gram9_run96 := by decide +kernel

private theorem box18838_8_gram9_run : box18838_8_gram7_right.bind (run row18838Orientation.signs 127 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532a8b7a3b753a6a36565a3a783a8b7a3b7b2a5a36565a3a783a8b7a3b7a783b563a8b7a36565a3a783a05193a8a8b7a3b7a263a163b6a8a798a3b743b7b987b387) = box18838_8_gram9_run96 :=
  run_from_eq row18838Orientation.signs 32 95 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532a8b7a3b753a6a36565a3a783a8b7a3b7b2a5a36565a3a783a8b7a3b7a783b563a8b7a36565a3a783a05193a8a8b7a3b7a263a163b6a8a798a3b743b7b987b387 box18838_8_gram9_run0_eq (run_from_eq row18838Orientation.signs 32 63 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532 box18838_8_gram9_run32_eq (run_from_eq row18838Orientation.signs 32 31 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a365 box18838_8_gram9_run64_eq (box18838_8_gram9_run96_eq)))

private def box18838_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram9_run96 0 0 8 9 (79152518408003) false).map Grid.toRows)
private def box18838_8_gram9_left : Option (Grid 12) := box18838_8_gram9_leftRows.map Grid.ofRows
private theorem box18838_8_gram9_left_eq : splitChild? row18838Orientation.signs box18838_8_gram9_run96 0 0 8 9 (79152518408003) false = box18838_8_gram9_left := by decide +kernel

private def box18838_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram9_run96 0 0 8 9 (79152518408003) true).map Grid.toRows)
private def box18838_8_gram9_right : Option (Grid 12) := box18838_8_gram9_rightRows.map Grid.ofRows
private theorem box18838_8_gram9_right_eq : splitChild? row18838Orientation.signs box18838_8_gram9_run96 0 0 8 9 (79152518408003) true = box18838_8_gram9_right := by decide +kernel

private def box18838_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram9_left.bind (run row18838Orientation.signs 32 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a3656184217465a382a3a783a263a653a2535062653250312130321072a864984398a8b7a3b753a682964286a36572b465a392a382a3a783a653a25321536532b24021303210))).map Grid.toRows)
private def box18838_8_gram10_run0 : Option (Grid 12) := box18838_8_gram10_run0Rows.map Grid.ofRows
private theorem box18838_8_gram10_run0_eq : (box18838_8_gram9_left.bind (run row18838Orientation.signs 32 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a3656184217465a382a3a783a263a653a2535062653250312130321072a864984398a8b7a3b753a682964286a36572b465a392a382a3a783a653a25321536532b24021303210)) = box18838_8_gram10_run0 := by decide +kernel

private def box18838_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram10_run0.bind (run row18838Orientation.signs 32 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a36561842174))).map Grid.toRows)
private def box18838_8_gram10_run32 : Option (Grid 12) := box18838_8_gram10_run32Rows.map Grid.ofRows
private theorem box18838_8_gram10_run32_eq : (box18838_8_gram10_run0.bind (run row18838Orientation.signs 32 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a36561842174)) = box18838_8_gram10_run32 := by decide +kernel

private def box18838_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram10_run32.bind (run row18838Orientation.signs 7 0x321032a9a3b793b732a621a6b986))).map Grid.toRows)
private def box18838_8_gram10_run64 : Option (Grid 12) := box18838_8_gram10_run64Rows.map Grid.ofRows
private theorem box18838_8_gram10_run64_eq : (box18838_8_gram10_run32.bind (run row18838Orientation.signs 7 0x321032a9a3b793b732a621a6b986)) = box18838_8_gram10_run64 := by decide +kernel

private theorem box18838_8_gram10_run : box18838_8_gram9_left.bind (run row18838Orientation.signs 71 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a3656184217465a382a3a783a263a653a2535062653250312130321072a864984398a8b7a3b753a682964286a36572b465a392a382a3a783a653a25321536532b24021303210) = box18838_8_gram10_run64 :=
  run_from_eq row18838Orientation.signs 32 39 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a3656184217465a382a3a783a263a653a2535062653250312130321072a864984398a8b7a3b753a682964286a36572b465a392a382a3a783a653a25321536532b24021303210 box18838_8_gram10_run0_eq (run_from_eq row18838Orientation.signs 32 7 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a36561842174 box18838_8_gram10_run32_eq (box18838_8_gram10_run64_eq))

def box18838_8_gram10 : Tree 12 := .close 71 0x321032a9a3b793b732a621a6b9869286a365a16593846184817482a3a78374837183a263a163a653a253b643814363a2615265324321213053103210b6a8a8b7a3b753a632a64286a3656184217465a382a3a783a263a653a2535062653250312130321072a864984398a8b7a3b753a682964286a36572b465a392a382a3a783a653a25321536532b24021303210
private theorem box18838_8_gram10_checked : box18838_8_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box18838_8_gram10_run (by decide +kernel)

private def box18838_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram9_right.bind (run row18838Orientation.signs 22 0x312032a993a832a8a8b7a3b721a682969286a165617492a382a3a26393a8a79876986498a8b7a3b7a783a253))).map Grid.toRows)
private def box18838_8_gram11_run0 : Option (Grid 12) := box18838_8_gram11_run0Rows.map Grid.ofRows
private theorem box18838_8_gram11_run0_eq : (box18838_8_gram9_right.bind (run row18838Orientation.signs 22 0x312032a993a832a8a8b7a3b721a682969286a165617492a382a3a26393a8a79876986498a8b7a3b7a783a253)) = box18838_8_gram11_run0 := by decide +kernel

private theorem box18838_8_gram11_run : box18838_8_gram9_right.bind (run row18838Orientation.signs 22 0x312032a993a832a8a8b7a3b721a682969286a165617492a382a3a26393a8a79876986498a8b7a3b7a783a253) = box18838_8_gram11_run0 :=
  box18838_8_gram11_run0_eq

def box18838_8_gram11 : Tree 12 := .close 22 0x312032a993a832a8a8b7a3b721a682969286a165617492a382a3a26393a8a79876986498a8b7a3b7a783a253
private theorem box18838_8_gram11_checked : box18838_8_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box18838_8_gram11_run (by decide +kernel)

def box18838_8_gram9 : Tree 12 := .split 127 0x93a8a8b7a3b753a682964286a36565a392a382a3a783b073a2532153b04265324231b2402130321093a870a8a8b7a3b753a682964286a36565a392a382a3a783b073a653a2532153a06265322130321093a870a8a8b7a3b7a08753a68296a36565a392a3a783a653a253215365322130321093a870a8a8b7a3b753a6a36565a3b293a783a6532153a062653221303210a8b7a3b753a69286a36565a382a3a783a653a2532153653221303210a8b7a3b753a6a36565a3a783a65321536532a8b7a3b753a6a36565a3a783a8b7a3b7b2a5a36565a3a783a8b7a3b7a783b563a8b7a36565a3a783a05193a8a8b7a3b7a263a163b6a8a798a3b743b7b987b387 8 9 (79152518408003) box18838_8_gram10 box18838_8_gram11
private theorem box18838_8_gram9_checked : box18838_8_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_8_gram9_run box18838_8_gram9_left_eq box18838_8_gram9_right_eq box18838_8_gram10_checked box18838_8_gram11_checked

def box18838_8_gram7 : Tree 12 := .split 2 0x60846498 7 8 (93238818459880) box18838_8_gram8 box18838_8_gram9
private theorem box18838_8_gram7_checked : box18838_8_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_8_gram7_run box18838_8_gram7_left_eq box18838_8_gram7_right_eq box18838_8_gram8_checked box18838_8_gram9_checked

private def box18838_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram6_right.bind (run row18838Orientation.signs 32 0xa273a2537253a372a3527532a2617261326121303210a19775a6a1659184617472632163a253769175baa3b7819691846174b5637691b6a8a7987698649881969184))).map Grid.toRows)
private def box18838_8_gram12_run0 : Option (Grid 12) := box18838_8_gram12_run0Rows.map Grid.ofRows
private theorem box18838_8_gram12_run0_eq : (box18838_8_gram6_right.bind (run row18838Orientation.signs 32 0xa273a2537253a372a3527532a2617261326121303210a19775a6a1659184617472632163a253769175baa3b7819691846174b5637691b6a8a7987698649881969184)) = box18838_8_gram12_run0 := by decide +kernel

private def box18838_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram12_run0.bind (run row18838Orientation.signs 1 0xa273))).map Grid.toRows)
private def box18838_8_gram12_run32 : Option (Grid 12) := box18838_8_gram12_run32Rows.map Grid.ofRows
private theorem box18838_8_gram12_run32_eq : (box18838_8_gram12_run0.bind (run row18838Orientation.signs 1 0xa273)) = box18838_8_gram12_run32 := by decide +kernel

private theorem box18838_8_gram12_run : box18838_8_gram6_right.bind (run row18838Orientation.signs 33 0xa273a2537253a372a3527532a2617261326121303210a19775a6a1659184617472632163a253769175baa3b7819691846174b5637691b6a8a7987698649881969184) = box18838_8_gram12_run32 :=
  run_from_eq row18838Orientation.signs 32 1 0xa273a2537253a372a3527532a2617261326121303210a19775a6a1659184617472632163a253769175baa3b7819691846174b5637691b6a8a7987698649881969184 box18838_8_gram12_run0_eq (box18838_8_gram12_run32_eq)

def box18838_8_gram12 : Tree 12 := .close 33 0xa273a2537253a372a3527532a2617261326121303210a19775a6a1659184617472632163a253769175baa3b7819691846174b5637691b6a8a7987698649881969184
private theorem box18838_8_gram12_checked : box18838_8_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box18838_8_gram12_run (by decide +kernel)

def box18838_8_gram6 : Tree 12 := .split 2 0xa798b387 8 9 (90536815209986) box18838_8_gram7 box18838_8_gram12
private theorem box18838_8_gram6_checked : box18838_8_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_8_gram6_run box18838_8_gram6_left_eq box18838_8_gram6_right_eq box18838_8_gram7_checked box18838_8_gram12_checked

def box18838_8_gram4 : Tree 12 := .split 2 0x61846498 7 8 (71010625505894) box18838_8_gram5 box18838_8_gram6
private theorem box18838_8_gram4_checked : box18838_8_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_8_gram4_run box18838_8_gram4_left_eq box18838_8_gram4_right_eq box18838_8_gram5_checked box18838_8_gram6_checked

def box18838_8_gram2 : Tree 12 := .split 1 0x8173 8 9 (67768221606021) box18838_8_gram3 box18838_8_gram4
private theorem box18838_8_gram2_checked : box18838_8_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_8_gram2_run box18838_8_gram2_left_eq box18838_8_gram2_right_eq box18838_8_gram3_checked box18838_8_gram4_checked

private theorem box18838_8_gram13_run : box18838_8_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_8_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_8_gram1_right

private def box18838_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram1_right 0 0 8 9 (67768221606021) false).map Grid.toRows)
private def box18838_8_gram13_left : Option (Grid 12) := box18838_8_gram13_leftRows.map Grid.ofRows
private theorem box18838_8_gram13_left_eq : splitChild? row18838Orientation.signs box18838_8_gram1_right 0 0 8 9 (67768221606021) false = box18838_8_gram13_left := by decide +kernel

private def box18838_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram1_right 0 0 8 9 (67768221606021) true).map Grid.toRows)
private def box18838_8_gram13_right : Option (Grid 12) := box18838_8_gram13_rightRows.map Grid.ofRows
private theorem box18838_8_gram13_right_eq : splitChild? row18838Orientation.signs box18838_8_gram1_right 0 0 8 9 (67768221606021) true = box18838_8_gram13_right := by decide +kernel

private def box18838_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram13_left.bind (run row18838Orientation.signs 9 0x849694868694968464989864649898646498))).map Grid.toRows)
private def box18838_8_gram14_run0 : Option (Grid 12) := box18838_8_gram14_run0Rows.map Grid.ofRows
private theorem box18838_8_gram14_run0_eq : (box18838_8_gram13_left.bind (run row18838Orientation.signs 9 0x849694868694968464989864649898646498)) = box18838_8_gram14_run0 := by decide +kernel

private theorem box18838_8_gram14_run : box18838_8_gram13_left.bind (run row18838Orientation.signs 9 0x849694868694968464989864649898646498) = box18838_8_gram14_run0 :=
  box18838_8_gram14_run0_eq

def box18838_8_gram14 : Tree 12 := .close 9 0x849694868694968464989864649898646498
private theorem box18838_8_gram14_checked : box18838_8_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box18838_8_gram14_run (by decide +kernel)

private def box18838_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram13_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_8_gram15_run0 : Option (Grid 12) := box18838_8_gram15_run0Rows.map Grid.ofRows
private theorem box18838_8_gram15_run0_eq : (box18838_8_gram13_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_8_gram15_run0 := by decide +kernel

private theorem box18838_8_gram15_run : box18838_8_gram13_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_8_gram15_run0 :=
  box18838_8_gram15_run0_eq

private def box18838_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram15_run0 0 0 7 8 (159923397321838) false).map Grid.toRows)
private def box18838_8_gram15_left : Option (Grid 12) := box18838_8_gram15_leftRows.map Grid.ofRows
private theorem box18838_8_gram15_left_eq : splitChild? row18838Orientation.signs box18838_8_gram15_run0 0 0 7 8 (159923397321838) false = box18838_8_gram15_left := by decide +kernel

private def box18838_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_8_gram15_run0 0 0 7 8 (159923397321838) true).map Grid.toRows)
private def box18838_8_gram15_right : Option (Grid 12) := box18838_8_gram15_rightRows.map Grid.ofRows
private theorem box18838_8_gram15_right_eq : splitChild? row18838Orientation.signs box18838_8_gram15_run0 0 0 7 8 (159923397321838) true = box18838_8_gram15_right := by decide +kernel

private def box18838_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram15_left.bind (run row18838Orientation.signs 32 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a36565a3a783b563a653b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_8_gram16_run0 : Option (Grid 12) := box18838_8_gram16_run0Rows.map Grid.ofRows
private theorem box18838_8_gram16_run0_eq : (box18838_8_gram15_left.bind (run row18838Orientation.signs 32 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a36565a3a783b563a653b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b387)) = box18838_8_gram16_run0 := by decide +kernel

private def box18838_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram16_run0.bind (run row18838Orientation.signs 32 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a365))).map Grid.toRows)
private def box18838_8_gram16_run32 : Option (Grid 12) := box18838_8_gram16_run32Rows.map Grid.ofRows
private theorem box18838_8_gram16_run32_eq : (box18838_8_gram16_run0.bind (run row18838Orientation.signs 32 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a365)) = box18838_8_gram16_run32 := by decide +kernel

private def box18838_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram16_run32.bind (run row18838Orientation.signs 32 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6))).map Grid.toRows)
private def box18838_8_gram16_run64 : Option (Grid 12) := box18838_8_gram16_run64Rows.map Grid.ofRows
private theorem box18838_8_gram16_run64_eq : (box18838_8_gram16_run32.bind (run row18838Orientation.signs 32 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6)) = box18838_8_gram16_run64 := by decide +kernel

private def box18838_8_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram16_run64.bind (run row18838Orientation.signs 9 0x50212130321032a9a3b7b3879286b3a593a5))).map Grid.toRows)
private def box18838_8_gram16_run96 : Option (Grid 12) := box18838_8_gram16_run96Rows.map Grid.ofRows
private theorem box18838_8_gram16_run96_eq : (box18838_8_gram16_run64.bind (run row18838Orientation.signs 9 0x50212130321032a9a3b7b3879286b3a593a5)) = box18838_8_gram16_run96 := by decide +kernel

private theorem box18838_8_gram16_run : box18838_8_gram15_left.bind (run row18838Orientation.signs 105 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a36565a3a783b563a653b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b387) = box18838_8_gram16_run96 :=
  run_from_eq row18838Orientation.signs 32 73 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a36565a3a783b563a653b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b387 box18838_8_gram16_run0_eq (run_from_eq row18838Orientation.signs 32 41 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a365 box18838_8_gram16_run32_eq (run_from_eq row18838Orientation.signs 32 9 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6 box18838_8_gram16_run64_eq (box18838_8_gram16_run96_eq)))

def box18838_8_gram16 : Tree 12 := .close 105 0x50212130321032a9a3b7b3879286b3a593a5937592a382a3a7837583b5638753a2532153506275a9a8b7a3b753a632a685969586b3a59375a36595a365a3a7838573a2536532321075baa8b7a3b785a653a6b3a59375a36595a365a3a783b5639563a6532153653275bab6a893a8a8b7a3b753a69586b3a5a36565a3a7838573b563a65375bab6a8a8b7a3b785a6b3a5a36565a3a783b563a653b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b3a5a36565a3a783b563b6a8a8b7a3b7b387
private theorem box18838_8_gram16_checked : box18838_8_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box18838_8_gram16_run (by decide +kernel)

private def box18838_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram15_right.bind (run row18838Orientation.signs 2 0x98767684))).map Grid.toRows)
private def box18838_8_gram17_run0 : Option (Grid 12) := box18838_8_gram17_run0Rows.map Grid.ofRows
private theorem box18838_8_gram17_run0_eq : (box18838_8_gram15_right.bind (run row18838Orientation.signs 2 0x98767684)) = box18838_8_gram17_run0 := by decide +kernel

private theorem box18838_8_gram17_run : box18838_8_gram15_right.bind (run row18838Orientation.signs 2 0x98767684) = box18838_8_gram17_run0 :=
  box18838_8_gram17_run0_eq

def box18838_8_gram17 : Tree 12 := .close 2 0x98767684
private theorem box18838_8_gram17_checked : box18838_8_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box18838_8_gram17_run (by decide +kernel)

def box18838_8_gram15 : Tree 12 := .split 1 0xa798 7 8 (159923397321838) box18838_8_gram16 box18838_8_gram17
private theorem box18838_8_gram15_checked : box18838_8_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box18838_8_gram15_run box18838_8_gram15_left_eq box18838_8_gram15_right_eq box18838_8_gram16_checked box18838_8_gram17_checked

def box18838_8_gram13 : Tree 12 := .split 0 0x0 8 9 (67768221606021) box18838_8_gram14 box18838_8_gram15
private theorem box18838_8_gram13_checked : box18838_8_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_8_gram13_run box18838_8_gram13_left_eq box18838_8_gram13_right_eq box18838_8_gram14_checked box18838_8_gram15_checked

def box18838_8_gram1 : Tree 12 := .split 22 0xa3656532613232102153502121303210a2652153213061203210608421536032213032106498215321303210 7 8 (115467011413866) box18838_8_gram2 box18838_8_gram13
private theorem box18838_8_gram1_checked : box18838_8_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_8_gram1_run box18838_8_gram1_left_eq box18838_8_gram1_right_eq box18838_8_gram2_checked box18838_8_gram13_checked

private def box18838_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram0_right.bind (run row18838Orientation.signs 32 0x986595a385a3a893a3729532653272913291729092302130932093a872a8a398a39785a6829692869184908498a382a3a89392639320321093a88196928661949184908498a382a3a893a25321533210a3b78196a26561949184817321536152653221303210a798b398a398938687949083215321303210))).map Grid.toRows)
private def box18838_8_gram18_run0 : Option (Grid 12) := box18838_8_gram18_run0Rows.map Grid.ofRows
private theorem box18838_8_gram18_run0_eq : (box18838_8_gram0_right.bind (run row18838Orientation.signs 32 0x986595a385a3a893a3729532653272913291729092302130932093a872a8a398a39785a6829692869184908498a382a3a89392639320321093a88196928661949184908498a382a3a893a25321533210a3b78196a26561949184817321536152653221303210a798b398a398938687949083215321303210)) = box18838_8_gram18_run0 := by decide +kernel

private def box18838_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_8_gram18_run0.bind (run row18838Orientation.signs 28 0x986595a385a3a893a3729532653272913291729092302130932093a872a8a398a39785a6829692869184908498a382a3a893926393203210))).map Grid.toRows)
private def box18838_8_gram18_run32 : Option (Grid 12) := box18838_8_gram18_run32Rows.map Grid.ofRows
private theorem box18838_8_gram18_run32_eq : (box18838_8_gram18_run0.bind (run row18838Orientation.signs 28 0x986595a385a3a893a3729532653272913291729092302130932093a872a8a398a39785a6829692869184908498a382a3a893926393203210)) = box18838_8_gram18_run32 := by decide +kernel

private theorem box18838_8_gram18_run : box18838_8_gram0_right.bind (run row18838Orientation.signs 60 0x986595a385a3a893a3729532653272913291729092302130932093a872a8a398a39785a6829692869184908498a382a3a89392639320321093a88196928661949184908498a382a3a893a25321533210a3b78196a26561949184817321536152653221303210a798b398a398938687949083215321303210) = box18838_8_gram18_run32 :=
  run_from_eq row18838Orientation.signs 32 28 0x986595a385a3a893a3729532653272913291729092302130932093a872a8a398a39785a6829692869184908498a382a3a89392639320321093a88196928661949184908498a382a3a893a25321533210a3b78196a26561949184817321536152653221303210a798b398a398938687949083215321303210 box18838_8_gram18_run0_eq (box18838_8_gram18_run32_eq)

def box18838_8_gram18 : Tree 12 := .close 60 0x986595a385a3a893a3729532653272913291729092302130932093a872a8a398a39785a6829692869184908498a382a3a89392639320321093a88196928661949184908498a382a3a893a25321533210a3b78196a26561949184817321536152653221303210a798b398a398938687949083215321303210
private theorem box18838_8_gram18_checked : box18838_8_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_8_gram18_run (by decide +kernel)

def box18838_8_gram0 : Tree 12 := .split 23 0x215321303210215321303210215321303210215321303210215321303210a3869874726321537531326021303210 8 9 (113305408813951) box18838_8_gram1 box18838_8_gram18
private theorem box18838_8_gram0_checked : box18838_8_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_8_start = true :=
  Tree.checkToFrom_split_eq box18838_8_gram0_run box18838_8_gram0_left_eq box18838_8_gram0_right_eq box18838_8_gram1_checked box18838_8_gram18_checked

def box18838_8 : CoherenceTree 12 := .box box18838_8_gram0

theorem box18838_8_checked : box18838_8.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18838_8_gram0)
    box18838_8_start_eq box18838_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
