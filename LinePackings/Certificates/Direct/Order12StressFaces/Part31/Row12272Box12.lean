module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12272 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12272_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12272Pattern row12272Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12272_12_start : Option (Grid 12) := box12272_12_startRows.map Grid.ofRows
private theorem box12272_12_start_eq : (some (angleStart row12272Pattern row12272Cuts (208221114021707, 208590549928640))) = box12272_12_start := by decide +kernel

private def box12272_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_start.bind (run row12272Orientation.signs 13 0x2130321091a4a19490412130321091a4a194a2b591a4a1944031))).map Grid.toRows)
private def box12272_12_gram0_run0 : Option (Grid 12) := box12272_12_gram0_run0Rows.map Grid.ofRows
private theorem box12272_12_gram0_run0_eq : (box12272_12_start.bind (run row12272Orientation.signs 13 0x2130321091a4a19490412130321091a4a194a2b591a4a1944031)) = box12272_12_gram0_run0 := by decide +kernel

private theorem box12272_12_gram0_run : box12272_12_start.bind (run row12272Orientation.signs 13 0x2130321091a4a19490412130321091a4a194a2b591a4a1944031) = box12272_12_gram0_run0 :=
  box12272_12_gram0_run0_eq

private def box12272_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram0_run0 0 0 0 9 (-19730285496202) false).map Grid.toRows)
private def box12272_12_gram0_left : Option (Grid 12) := box12272_12_gram0_leftRows.map Grid.ofRows
private theorem box12272_12_gram0_left_eq : splitChild? row12272Orientation.signs box12272_12_gram0_run0 0 0 0 9 (-19730285496202) false = box12272_12_gram0_left := by decide +kernel

private def box12272_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram0_run0 0 0 0 9 (-19730285496202) true).map Grid.toRows)
private def box12272_12_gram0_right : Option (Grid 12) := box12272_12_gram0_rightRows.map Grid.ofRows
private theorem box12272_12_gram0_right_eq : splitChild? row12272Orientation.signs box12272_12_gram0_run0 0 0 0 9 (-19730285496202) true = box12272_12_gram0_right := by decide +kernel

private theorem box12272_12_gram1_run : box12272_12_gram0_left.bind (run row12272Orientation.signs 0 0x0) = box12272_12_gram0_left :=
  run_from_zero row12272Orientation.signs 0 box12272_12_gram0_left

private def box12272_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram0_left 0 0 0 9 (-104893470720480) false).map Grid.toRows)
private def box12272_12_gram1_left : Option (Grid 12) := box12272_12_gram1_leftRows.map Grid.ofRows
private theorem box12272_12_gram1_left_eq : splitChild? row12272Orientation.signs box12272_12_gram0_left 0 0 0 9 (-104893470720480) false = box12272_12_gram1_left := by decide +kernel

private def box12272_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram0_left 0 0 0 9 (-104893470720480) true).map Grid.toRows)
private def box12272_12_gram1_right : Option (Grid 12) := box12272_12_gram1_rightRows.map Grid.ofRows
private theorem box12272_12_gram1_right_eq : splitChild? row12272Orientation.signs box12272_12_gram0_left 0 0 0 9 (-104893470720480) true = box12272_12_gram1_right := by decide +kernel

private def box12272_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram1_left.bind (run row12272Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12272_12_gram2_run0 : Option (Grid 12) := box12272_12_gram2_run0Rows.map Grid.ofRows
private theorem box12272_12_gram2_run0_eq : (box12272_12_gram1_left.bind (run row12272Orientation.signs 1 0xa098)) = box12272_12_gram2_run0 := by decide +kernel

private theorem box12272_12_gram2_run : box12272_12_gram1_left.bind (run row12272Orientation.signs 1 0xa098) = box12272_12_gram2_run0 :=
  box12272_12_gram2_run0_eq

private def box12272_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram2_run0 0 0 1 9 (90789704607014) false).map Grid.toRows)
private def box12272_12_gram2_left : Option (Grid 12) := box12272_12_gram2_leftRows.map Grid.ofRows
private theorem box12272_12_gram2_left_eq : splitChild? row12272Orientation.signs box12272_12_gram2_run0 0 0 1 9 (90789704607014) false = box12272_12_gram2_left := by decide +kernel

private def box12272_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram2_run0 0 0 1 9 (90789704607014) true).map Grid.toRows)
private def box12272_12_gram2_right : Option (Grid 12) := box12272_12_gram2_rightRows.map Grid.ofRows
private theorem box12272_12_gram2_right_eq : splitChild? row12272Orientation.signs box12272_12_gram2_run0 0 0 1 9 (90789704607014) true = box12272_12_gram2_right := by decide +kernel

private def box12272_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram2_left.bind (run row12272Orientation.signs 1 0x6194))).map Grid.toRows)
private def box12272_12_gram3_run0 : Option (Grid 12) := box12272_12_gram3_run0Rows.map Grid.ofRows
private theorem box12272_12_gram3_run0_eq : (box12272_12_gram2_left.bind (run row12272Orientation.signs 1 0x6194)) = box12272_12_gram3_run0 := by decide +kernel

private theorem box12272_12_gram3_run : box12272_12_gram2_left.bind (run row12272Orientation.signs 1 0x6194) = box12272_12_gram3_run0 :=
  box12272_12_gram3_run0_eq

private def box12272_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram3_run0 0 0 1 2 (90789704607014) false).map Grid.toRows)
private def box12272_12_gram3_left : Option (Grid 12) := box12272_12_gram3_leftRows.map Grid.ofRows
private theorem box12272_12_gram3_left_eq : splitChild? row12272Orientation.signs box12272_12_gram3_run0 0 0 1 2 (90789704607014) false = box12272_12_gram3_left := by decide +kernel

private def box12272_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram3_run0 0 0 1 2 (90789704607014) true).map Grid.toRows)
private def box12272_12_gram3_right : Option (Grid 12) := box12272_12_gram3_rightRows.map Grid.ofRows
private theorem box12272_12_gram3_right_eq : splitChild? row12272Orientation.signs box12272_12_gram3_run0 0 0 1 2 (90789704607014) true = box12272_12_gram3_right := by decide +kernel

private def box12272_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram3_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_12_gram4_run0 : Option (Grid 12) := box12272_12_gram4_run0Rows.map Grid.ofRows
private theorem box12272_12_gram4_run0_eq : (box12272_12_gram3_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_12_gram4_run0 := by decide +kernel

private theorem box12272_12_gram4_run : box12272_12_gram3_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_12_gram4_run0 :=
  box12272_12_gram4_run0_eq

private def box12272_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram4_run0 0 0 0 9 (-137247139927118) false).map Grid.toRows)
private def box12272_12_gram4_left : Option (Grid 12) := box12272_12_gram4_leftRows.map Grid.ofRows
private theorem box12272_12_gram4_left_eq : splitChild? row12272Orientation.signs box12272_12_gram4_run0 0 0 0 9 (-137247139927118) false = box12272_12_gram4_left := by decide +kernel

private def box12272_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram4_run0 0 0 0 9 (-137247139927118) true).map Grid.toRows)
private def box12272_12_gram4_right : Option (Grid 12) := box12272_12_gram4_rightRows.map Grid.ofRows
private theorem box12272_12_gram4_right_eq : splitChild? row12272Orientation.signs box12272_12_gram4_run0 0 0 0 9 (-137247139927118) true = box12272_12_gram4_right := by decide +kernel

private def box12272_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094))).map Grid.toRows)
private def box12272_12_gram5_run0 : Option (Grid 12) := box12272_12_gram5_run0Rows.map Grid.ofRows
private theorem box12272_12_gram5_run0_eq : (box12272_12_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094)) = box12272_12_gram5_run0 := by decide +kernel

private theorem box12272_12_gram5_run : box12272_12_gram4_left.bind (run row12272Orientation.signs 4 0x9062923193106094) = box12272_12_gram5_run0 :=
  box12272_12_gram5_run0_eq

def box12272_12_gram5 : Tree 12 := .close 4 0x9062923193106094
private theorem box12272_12_gram5_checked : box12272_12_gram5.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box12272_12_gram5_run (by decide +kernel)

private def box12272_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9))).map Grid.toRows)
private def box12272_12_gram6_run0 : Option (Grid 12) := box12272_12_gram6_run0Rows.map Grid.ofRows
private theorem box12272_12_gram6_run0_eq : (box12272_12_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9)) = box12272_12_gram6_run0 := by decide +kernel

private theorem box12272_12_gram6_run : box12272_12_gram4_right.bind (run row12272Orientation.signs 2 0x431040a9) = box12272_12_gram6_run0 :=
  box12272_12_gram6_run0_eq

private def box12272_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram6_run0 0 0 1 9 (58688933045736) false).map Grid.toRows)
private def box12272_12_gram6_left : Option (Grid 12) := box12272_12_gram6_leftRows.map Grid.ofRows
private theorem box12272_12_gram6_left_eq : splitChild? row12272Orientation.signs box12272_12_gram6_run0 0 0 1 9 (58688933045736) false = box12272_12_gram6_left := by decide +kernel

private def box12272_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram6_run0 0 0 1 9 (58688933045736) true).map Grid.toRows)
private def box12272_12_gram6_right : Option (Grid 12) := box12272_12_gram6_rightRows.map Grid.ofRows
private theorem box12272_12_gram6_right_eq : splitChild? row12272Orientation.signs box12272_12_gram6_run0 0 0 1 9 (58688933045736) true = box12272_12_gram6_right := by decide +kernel

private def box12272_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram6_left.bind (run row12272Orientation.signs 25 0x9076709370327291329172619721213061207296329193419231213043103291934140314310403143104031619443919731))).map Grid.toRows)
private def box12272_12_gram7_run0 : Option (Grid 12) := box12272_12_gram7_run0Rows.map Grid.ofRows
private theorem box12272_12_gram7_run0_eq : (box12272_12_gram6_left.bind (run row12272Orientation.signs 25 0x9076709370327291329172619721213061207296329193419231213043103291934140314310403143104031619443919731)) = box12272_12_gram7_run0 := by decide +kernel

private theorem box12272_12_gram7_run : box12272_12_gram6_left.bind (run row12272Orientation.signs 25 0x9076709370327291329172619721213061207296329193419231213043103291934140314310403143104031619443919731) = box12272_12_gram7_run0 :=
  box12272_12_gram7_run0_eq

def box12272_12_gram7 : Tree 12 := .close 25 0x9076709370327291329172619721213061207296329193419231213043103291934140314310403143104031619443919731
private theorem box12272_12_gram7_checked : box12272_12_gram7.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box12272_12_gram7_run (by decide +kernel)

private def box12272_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram6_right.bind (run row12272Orientation.signs 8 0x61a9a693a3917296a394a19492319310))).map Grid.toRows)
private def box12272_12_gram8_run0 : Option (Grid 12) := box12272_12_gram8_run0Rows.map Grid.ofRows
private theorem box12272_12_gram8_run0_eq : (box12272_12_gram6_right.bind (run row12272Orientation.signs 8 0x61a9a693a3917296a394a19492319310)) = box12272_12_gram8_run0 := by decide +kernel

private theorem box12272_12_gram8_run : box12272_12_gram6_right.bind (run row12272Orientation.signs 8 0x61a9a693a3917296a394a19492319310) = box12272_12_gram8_run0 :=
  box12272_12_gram8_run0_eq

private def box12272_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram8_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
private def box12272_12_gram8_left : Option (Grid 12) := box12272_12_gram8_leftRows.map Grid.ofRows
private theorem box12272_12_gram8_left_eq : splitChild? row12272Orientation.signs box12272_12_gram8_run0 0 0 1 2 (58688933045736) false = box12272_12_gram8_left := by decide +kernel

private def box12272_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram8_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
private def box12272_12_gram8_right : Option (Grid 12) := box12272_12_gram8_rightRows.map Grid.ofRows
private theorem box12272_12_gram8_right_eq : splitChild? row12272Orientation.signs box12272_12_gram8_run0 0 0 1 2 (58688933045736) true = box12272_12_gram8_right := by decide +kernel

private def box12272_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram8_left.bind (run row12272Orientation.signs 8 0x9172976272a1a2917261923161203210))).map Grid.toRows)
private def box12272_12_gram9_run0 : Option (Grid 12) := box12272_12_gram9_run0Rows.map Grid.ofRows
private theorem box12272_12_gram9_run0_eq : (box12272_12_gram8_left.bind (run row12272Orientation.signs 8 0x9172976272a1a2917261923161203210)) = box12272_12_gram9_run0 := by decide +kernel

private theorem box12272_12_gram9_run : box12272_12_gram8_left.bind (run row12272Orientation.signs 8 0x9172976272a1a2917261923161203210) = box12272_12_gram9_run0 :=
  box12272_12_gram9_run0_eq

def box12272_12_gram9 : Tree 12 := .close 8 0x9172976272a1a2917261923161203210
private theorem box12272_12_gram9_checked : box12272_12_gram9.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12272_12_gram9_run (by decide +kernel)

private def box12272_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210))).map Grid.toRows)
private def box12272_12_gram10_run0 : Option (Grid 12) := box12272_12_gram10_run0Rows.map Grid.ofRows
private theorem box12272_12_gram10_run0_eq : (box12272_12_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210)) = box12272_12_gram10_run0 := by decide +kernel

private theorem box12272_12_gram10_run : box12272_12_gram8_right.bind (run row12272Orientation.signs 4 0x9062603292313210) = box12272_12_gram10_run0 :=
  box12272_12_gram10_run0_eq

def box12272_12_gram10 : Tree 12 := .close 4 0x9062603292313210
private theorem box12272_12_gram10_checked : box12272_12_gram10.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram10_run (by decide +kernel)

def box12272_12_gram8 : Tree 12 := .split 8 0x61a9a693a3917296a394a19492319310 1 2 (58688933045736) box12272_12_gram9 box12272_12_gram10
private theorem box12272_12_gram8_checked : box12272_12_gram8.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12272_12_gram8_run box12272_12_gram8_left_eq box12272_12_gram8_right_eq box12272_12_gram9_checked box12272_12_gram10_checked

def box12272_12_gram6 : Tree 12 := .split 2 0x431040a9 1 9 (58688933045736) box12272_12_gram7 box12272_12_gram8
private theorem box12272_12_gram6_checked : box12272_12_gram6.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12272_12_gram6_run box12272_12_gram6_left_eq box12272_12_gram6_right_eq box12272_12_gram7_checked box12272_12_gram8_checked

def box12272_12_gram4 : Tree 12 := .split 1 0x3210 0 9 (-137247139927118) box12272_12_gram5 box12272_12_gram6
private theorem box12272_12_gram4_checked : box12272_12_gram4.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram4_run box12272_12_gram4_left_eq box12272_12_gram4_right_eq box12272_12_gram5_checked box12272_12_gram6_checked

private def box12272_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram3_right.bind (run row12272Orientation.signs 8 0x90626032923121309310321021303210))).map Grid.toRows)
private def box12272_12_gram11_run0 : Option (Grid 12) := box12272_12_gram11_run0Rows.map Grid.ofRows
private theorem box12272_12_gram11_run0_eq : (box12272_12_gram3_right.bind (run row12272Orientation.signs 8 0x90626032923121309310321021303210)) = box12272_12_gram11_run0 := by decide +kernel

private theorem box12272_12_gram11_run : box12272_12_gram3_right.bind (run row12272Orientation.signs 8 0x90626032923121309310321021303210) = box12272_12_gram11_run0 :=
  box12272_12_gram11_run0_eq

def box12272_12_gram11 : Tree 12 := .close 8 0x90626032923121309310321021303210
private theorem box12272_12_gram11_checked : box12272_12_gram11.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram11_run (by decide +kernel)

def box12272_12_gram3 : Tree 12 := .split 1 0x6194 1 2 (90789704607014) box12272_12_gram4 box12272_12_gram11
private theorem box12272_12_gram3_checked : box12272_12_gram3.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram3_run box12272_12_gram3_left_eq box12272_12_gram3_right_eq box12272_12_gram4_checked box12272_12_gram11_checked

private def box12272_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram2_right.bind (run row12272Orientation.signs 32 0x631061a960a9a096a6946394643060a9a0966394a6934093a391439163716190931061a960a991a4a194a6719031619061a960a991a4a194a693a391a0919031931091a4a394a19443919031931091a4a1946194))).map Grid.toRows)
private def box12272_12_gram12_run0 : Option (Grid 12) := box12272_12_gram12_run0Rows.map Grid.ofRows
private theorem box12272_12_gram12_run0_eq : (box12272_12_gram2_right.bind (run row12272Orientation.signs 32 0x631061a960a9a096a6946394643060a9a0966394a6934093a391439163716190931061a960a991a4a194a6719031619061a960a991a4a194a693a391a0919031931091a4a394a19443919031931091a4a1946194)) = box12272_12_gram12_run0 := by decide +kernel

private def box12272_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram12_run0.bind (run row12272Orientation.signs 10 0x631061a960a9a096a6946394643060a9a0966394))).map Grid.toRows)
private def box12272_12_gram12_run32 : Option (Grid 12) := box12272_12_gram12_run32Rows.map Grid.ofRows
private theorem box12272_12_gram12_run32_eq : (box12272_12_gram12_run0.bind (run row12272Orientation.signs 10 0x631061a960a9a096a6946394643060a9a0966394)) = box12272_12_gram12_run32 := by decide +kernel

private theorem box12272_12_gram12_run : box12272_12_gram2_right.bind (run row12272Orientation.signs 42 0x631061a960a9a096a6946394643060a9a0966394a6934093a391439163716190931061a960a991a4a194a6719031619061a960a991a4a194a693a391a0919031931091a4a394a19443919031931091a4a1946194) = box12272_12_gram12_run32 :=
  run_from_eq row12272Orientation.signs 32 10 0x631061a960a9a096a6946394643060a9a0966394a6934093a391439163716190931061a960a991a4a194a6719031619061a960a991a4a194a693a391a0919031931091a4a394a19443919031931091a4a1946194 box12272_12_gram12_run0_eq (box12272_12_gram12_run32_eq)

def box12272_12_gram12 : Tree 12 := .close 42 0x631061a960a9a096a6946394643060a9a0966394a6934093a391439163716190931061a960a991a4a194a6719031619061a960a991a4a194a693a391a0919031931091a4a394a19443919031931091a4a1946194
private theorem box12272_12_gram12_checked : box12272_12_gram12.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram12_run (by decide +kernel)

def box12272_12_gram2 : Tree 12 := .split 1 0xa098 1 9 (90789704607014) box12272_12_gram3 box12272_12_gram12
private theorem box12272_12_gram2_checked : box12272_12_gram2.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram2_run box12272_12_gram2_left_eq box12272_12_gram2_right_eq box12272_12_gram3_checked box12272_12_gram12_checked

private theorem box12272_12_gram13_run : box12272_12_gram1_right.bind (run row12272Orientation.signs 0 0x0) = box12272_12_gram1_right :=
  run_from_zero row12272Orientation.signs 0 box12272_12_gram1_right

private def box12272_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram1_right 0 0 1 9 (90789704607014) false).map Grid.toRows)
private def box12272_12_gram13_left : Option (Grid 12) := box12272_12_gram13_leftRows.map Grid.ofRows
private theorem box12272_12_gram13_left_eq : splitChild? row12272Orientation.signs box12272_12_gram1_right 0 0 1 9 (90789704607014) false = box12272_12_gram13_left := by decide +kernel

private def box12272_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram1_right 0 0 1 9 (90789704607014) true).map Grid.toRows)
private def box12272_12_gram13_right : Option (Grid 12) := box12272_12_gram13_rightRows.map Grid.ofRows
private theorem box12272_12_gram13_right_eq : splitChild? row12272Orientation.signs box12272_12_gram1_right 0 0 1 9 (90789704607014) true = box12272_12_gram13_right := by decide +kernel

private def box12272_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram13_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371))).map Grid.toRows)
private def box12272_12_gram14_run0 : Option (Grid 12) := box12272_12_gram14_run0Rows.map Grid.ofRows
private theorem box12272_12_gram14_run0_eq : (box12272_12_gram13_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371)) = box12272_12_gram14_run0 := by decide +kernel

private theorem box12272_12_gram14_run : box12272_12_gram13_left.bind (run row12272Orientation.signs 7 0x403143104031a194619443919371) = box12272_12_gram14_run0 :=
  box12272_12_gram14_run0_eq

private def box12272_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram14_run0 0 0 1 2 (90789704607014) false).map Grid.toRows)
private def box12272_12_gram14_left : Option (Grid 12) := box12272_12_gram14_leftRows.map Grid.ofRows
private theorem box12272_12_gram14_left_eq : splitChild? row12272Orientation.signs box12272_12_gram14_run0 0 0 1 2 (90789704607014) false = box12272_12_gram14_left := by decide +kernel

private def box12272_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram14_run0 0 0 1 2 (90789704607014) true).map Grid.toRows)
private def box12272_12_gram14_right : Option (Grid 12) := box12272_12_gram14_rightRows.map Grid.ofRows
private theorem box12272_12_gram14_right_eq : splitChild? row12272Orientation.signs box12272_12_gram14_run0 0 0 1 2 (90789704607014) true = box12272_12_gram14_right := by decide +kernel

private def box12272_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram14_left.bind (run row12272Orientation.signs 2 0x61204310))).map Grid.toRows)
private def box12272_12_gram15_run0 : Option (Grid 12) := box12272_12_gram15_run0Rows.map Grid.ofRows
private theorem box12272_12_gram15_run0_eq : (box12272_12_gram14_left.bind (run row12272Orientation.signs 2 0x61204310)) = box12272_12_gram15_run0 := by decide +kernel

private theorem box12272_12_gram15_run : box12272_12_gram14_left.bind (run row12272Orientation.signs 2 0x61204310) = box12272_12_gram15_run0 :=
  box12272_12_gram15_run0_eq

private def box12272_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram15_run0 0 0 0 9 (-62311878108341) false).map Grid.toRows)
private def box12272_12_gram15_left : Option (Grid 12) := box12272_12_gram15_leftRows.map Grid.ofRows
private theorem box12272_12_gram15_left_eq : splitChild? row12272Orientation.signs box12272_12_gram15_run0 0 0 0 9 (-62311878108341) false = box12272_12_gram15_left := by decide +kernel

private def box12272_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram15_run0 0 0 0 9 (-62311878108341) true).map Grid.toRows)
private def box12272_12_gram15_right : Option (Grid 12) := box12272_12_gram15_rightRows.map Grid.ofRows
private theorem box12272_12_gram15_right_eq : splitChild? row12272Orientation.signs box12272_12_gram15_run0 0 0 0 9 (-62311878108341) true = box12272_12_gram15_right := by decide +kernel

private theorem box12272_12_gram16_run : box12272_12_gram15_left.bind (run row12272Orientation.signs 0 0x0) = box12272_12_gram15_left :=
  run_from_zero row12272Orientation.signs 0 box12272_12_gram15_left

private def box12272_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram15_left 0 0 1 9 (58688933045736) false).map Grid.toRows)
private def box12272_12_gram16_left : Option (Grid 12) := box12272_12_gram16_leftRows.map Grid.ofRows
private theorem box12272_12_gram16_left_eq : splitChild? row12272Orientation.signs box12272_12_gram15_left 0 0 1 9 (58688933045736) false = box12272_12_gram16_left := by decide +kernel

private def box12272_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram15_left 0 0 1 9 (58688933045736) true).map Grid.toRows)
private def box12272_12_gram16_right : Option (Grid 12) := box12272_12_gram16_rightRows.map Grid.ofRows
private theorem box12272_12_gram16_right_eq : splitChild? row12272Orientation.signs box12272_12_gram15_left 0 0 1 9 (58688933045736) true = box12272_12_gram16_right := by decide +kernel

private def box12272_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310))).map Grid.toRows)
private def box12272_12_gram17_run0 : Option (Grid 12) := box12272_12_gram17_run0Rows.map Grid.ofRows
private theorem box12272_12_gram17_run0_eq : (box12272_12_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310)) = box12272_12_gram17_run0 := by decide +kernel

private theorem box12272_12_gram17_run : box12272_12_gram16_left.bind (run row12272Orientation.signs 8 0x90414031431040314310403143919310) = box12272_12_gram17_run0 :=
  box12272_12_gram17_run0_eq

def box12272_12_gram17 : Tree 12 := .close 8 0x90414031431040314310403143919310
private theorem box12272_12_gram17_checked : box12272_12_gram17.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box12272_12_gram17_run (by decide +kernel)

private def box12272_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram16_right.bind (run row12272Orientation.signs 5 0xa34143104031a1944391))).map Grid.toRows)
private def box12272_12_gram18_run0 : Option (Grid 12) := box12272_12_gram18_run0Rows.map Grid.ofRows
private theorem box12272_12_gram18_run0_eq : (box12272_12_gram16_right.bind (run row12272Orientation.signs 5 0xa34143104031a1944391)) = box12272_12_gram18_run0 := by decide +kernel

private theorem box12272_12_gram18_run : box12272_12_gram16_right.bind (run row12272Orientation.signs 5 0xa34143104031a1944391) = box12272_12_gram18_run0 :=
  box12272_12_gram18_run0_eq

private def box12272_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram18_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
private def box12272_12_gram18_left : Option (Grid 12) := box12272_12_gram18_leftRows.map Grid.ofRows
private theorem box12272_12_gram18_left_eq : splitChild? row12272Orientation.signs box12272_12_gram18_run0 0 0 1 2 (58688933045736) false = box12272_12_gram18_left := by decide +kernel

private def box12272_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram18_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
private def box12272_12_gram18_right : Option (Grid 12) := box12272_12_gram18_rightRows.map Grid.ofRows
private theorem box12272_12_gram18_right_eq : splitChild? row12272Orientation.signs box12272_12_gram18_run0 0 0 1 2 (58688933045736) true = box12272_12_gram18_right := by decide +kernel

private def box12272_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram18_left.bind (run row12272Orientation.signs 8 0x40314310439197314031932161203210))).map Grid.toRows)
private def box12272_12_gram19_run0 : Option (Grid 12) := box12272_12_gram19_run0Rows.map Grid.ofRows
private theorem box12272_12_gram19_run0_eq : (box12272_12_gram18_left.bind (run row12272Orientation.signs 8 0x40314310439197314031932161203210)) = box12272_12_gram19_run0 := by decide +kernel

private theorem box12272_12_gram19_run : box12272_12_gram18_left.bind (run row12272Orientation.signs 8 0x40314310439197314031932161203210) = box12272_12_gram19_run0 :=
  box12272_12_gram19_run0_eq

private def box12272_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram19_run0 0 0 0 9 (-83602674414411) false).map Grid.toRows)
private def box12272_12_gram19_left : Option (Grid 12) := box12272_12_gram19_leftRows.map Grid.ofRows
private theorem box12272_12_gram19_left_eq : splitChild? row12272Orientation.signs box12272_12_gram19_run0 0 0 0 9 (-83602674414411) false = box12272_12_gram19_left := by decide +kernel

private def box12272_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram19_run0 0 0 0 9 (-83602674414411) true).map Grid.toRows)
private def box12272_12_gram19_right : Option (Grid 12) := box12272_12_gram19_rightRows.map Grid.ofRows
private theorem box12272_12_gram19_right_eq : splitChild? row12272Orientation.signs box12272_12_gram19_run0 0 0 0 9 (-83602674414411) true = box12272_12_gram19_right := by decide +kernel

private def box12272_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram19_left.bind (run row12272Orientation.signs 13 0x716272a1a2919271726161a9a296a693a293a321a29192319310))).map Grid.toRows)
private def box12272_12_gram20_run0 : Option (Grid 12) := box12272_12_gram20_run0Rows.map Grid.ofRows
private theorem box12272_12_gram20_run0_eq : (box12272_12_gram19_left.bind (run row12272Orientation.signs 13 0x716272a1a2919271726161a9a296a693a293a321a29192319310)) = box12272_12_gram20_run0 := by decide +kernel

private theorem box12272_12_gram20_run : box12272_12_gram19_left.bind (run row12272Orientation.signs 13 0x716272a1a2919271726161a9a296a693a293a321a29192319310) = box12272_12_gram20_run0 :=
  box12272_12_gram20_run0_eq

def box12272_12_gram20 : Tree 12 := .close 13 0x716272a1a2919271726161a9a296a693a293a321a29192319310
private theorem box12272_12_gram20_checked : box12272_12_gram20.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box12272_12_gram20_run (by decide +kernel)

private def box12272_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram19_right.bind (run row12272Orientation.signs 14 0x7631631061a960a9a6976397a09497a1a791a0419731403193104310))).map Grid.toRows)
private def box12272_12_gram21_run0 : Option (Grid 12) := box12272_12_gram21_run0Rows.map Grid.ofRows
private theorem box12272_12_gram21_run0_eq : (box12272_12_gram19_right.bind (run row12272Orientation.signs 14 0x7631631061a960a9a6976397a09497a1a791a0419731403193104310)) = box12272_12_gram21_run0 := by decide +kernel

private theorem box12272_12_gram21_run : box12272_12_gram19_right.bind (run row12272Orientation.signs 14 0x7631631061a960a9a6976397a09497a1a791a0419731403193104310) = box12272_12_gram21_run0 :=
  box12272_12_gram21_run0_eq

def box12272_12_gram21 : Tree 12 := .close 14 0x7631631061a960a9a6976397a09497a1a791a0419731403193104310
private theorem box12272_12_gram21_checked : box12272_12_gram21.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram21_run (by decide +kernel)

def box12272_12_gram19 : Tree 12 := .split 8 0x40314310439197314031932161203210 0 9 (-83602674414411) box12272_12_gram20 box12272_12_gram21
private theorem box12272_12_gram19_checked : box12272_12_gram19.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram19_run box12272_12_gram19_left_eq box12272_12_gram19_right_eq box12272_12_gram20_checked box12272_12_gram21_checked

private def box12272_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram18_right.bind (run row12272Orientation.signs 15 0x62a1a691a291a27192617261a621612061a9a693a29360329231a3213210))).map Grid.toRows)
private def box12272_12_gram22_run0 : Option (Grid 12) := box12272_12_gram22_run0Rows.map Grid.ofRows
private theorem box12272_12_gram22_run0_eq : (box12272_12_gram18_right.bind (run row12272Orientation.signs 15 0x62a1a691a291a27192617261a621612061a9a693a29360329231a3213210)) = box12272_12_gram22_run0 := by decide +kernel

private theorem box12272_12_gram22_run : box12272_12_gram18_right.bind (run row12272Orientation.signs 15 0x62a1a691a291a27192617261a621612061a9a693a29360329231a3213210) = box12272_12_gram22_run0 :=
  box12272_12_gram22_run0_eq

def box12272_12_gram22 : Tree 12 := .close 15 0x62a1a691a291a27192617261a621612061a9a693a29360329231a3213210
private theorem box12272_12_gram22_checked : box12272_12_gram22.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram22_run (by decide +kernel)

def box12272_12_gram18 : Tree 12 := .split 5 0xa34143104031a1944391 1 2 (58688933045736) box12272_12_gram19 box12272_12_gram22
private theorem box12272_12_gram18_checked : box12272_12_gram18.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box12272_12_gram18_run box12272_12_gram18_left_eq box12272_12_gram18_right_eq box12272_12_gram19_checked box12272_12_gram22_checked

def box12272_12_gram16 : Tree 12 := .split 0 0x0 1 9 (58688933045736) box12272_12_gram17 box12272_12_gram18
private theorem box12272_12_gram16_checked : box12272_12_gram16.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram16_run box12272_12_gram16_left_eq box12272_12_gram16_right_eq box12272_12_gram17_checked box12272_12_gram18_checked

private def box12272_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram15_right.bind (run row12272Orientation.signs 32 0x4297749697a4729497644263637297a172a17261423142a032a07490a140a3204310a21061a97496a29672966394a09470949764a69397a1a791a391904140317490a1407430a320931043107496a296a094a6844391709192719041973140318490931043104210a041904140314310403174a9a791439197319310))).map Grid.toRows)
private def box12272_12_gram23_run0 : Option (Grid 12) := box12272_12_gram23_run0Rows.map Grid.ofRows
private theorem box12272_12_gram23_run0_eq : (box12272_12_gram15_right.bind (run row12272Orientation.signs 32 0x4297749697a4729497644263637297a172a17261423142a032a07490a140a3204310a21061a97496a29672966394a09470949764a69397a1a791a391904140317490a1407430a320931043107496a296a094a6844391709192719041973140318490931043104210a041904140314310403174a9a791439197319310)) = box12272_12_gram23_run0 := by decide +kernel

private def box12272_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram23_run0.bind (run row12272Orientation.signs 30 0x4297749697a4729497644263637297a172a17261423142a032a07490a140a3204310a21061a97496a29672966394a09470949764a69397a1a791a391))).map Grid.toRows)
private def box12272_12_gram23_run32 : Option (Grid 12) := box12272_12_gram23_run32Rows.map Grid.ofRows
private theorem box12272_12_gram23_run32_eq : (box12272_12_gram23_run0.bind (run row12272Orientation.signs 30 0x4297749697a4729497644263637297a172a17261423142a032a07490a140a3204310a21061a97496a29672966394a09470949764a69397a1a791a391)) = box12272_12_gram23_run32 := by decide +kernel

private theorem box12272_12_gram23_run : box12272_12_gram15_right.bind (run row12272Orientation.signs 62 0x4297749697a4729497644263637297a172a17261423142a032a07490a140a3204310a21061a97496a29672966394a09470949764a69397a1a791a391904140317490a1407430a320931043107496a296a094a6844391709192719041973140318490931043104210a041904140314310403174a9a791439197319310) = box12272_12_gram23_run32 :=
  run_from_eq row12272Orientation.signs 32 30 0x4297749697a4729497644263637297a172a17261423142a032a07490a140a3204310a21061a97496a29672966394a09470949764a69397a1a791a391904140317490a1407430a320931043107496a296a094a6844391709192719041973140318490931043104210a041904140314310403174a9a791439197319310 box12272_12_gram23_run0_eq (box12272_12_gram23_run32_eq)

def box12272_12_gram23 : Tree 12 := .close 62 0x4297749697a4729497644263637297a172a17261423142a032a07490a140a3204310a21061a97496a29672966394a09470949764a69397a1a791a391904140317490a1407430a320931043107496a296a094a6844391709192719041973140318490931043104210a041904140314310403174a9a791439197319310
private theorem box12272_12_gram23_checked : box12272_12_gram23.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram23_run (by decide +kernel)

def box12272_12_gram15 : Tree 12 := .split 2 0x61204310 0 9 (-62311878108341) box12272_12_gram16 box12272_12_gram23
private theorem box12272_12_gram15_checked : box12272_12_gram15.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram15_run box12272_12_gram15_left_eq box12272_12_gram15_right_eq box12272_12_gram16_checked box12272_12_gram23_checked

private def box12272_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram14_right.bind (run row12272Orientation.signs 32 0x6421612061a9a194a693429342636342913242919261a3419341923163214321213061203210a19442639162613260329341923163214321213061204310321060324291923140312130431042103210))).map Grid.toRows)
private def box12272_12_gram24_run0 : Option (Grid 12) := box12272_12_gram24_run0Rows.map Grid.ofRows
private theorem box12272_12_gram24_run0_eq : (box12272_12_gram14_right.bind (run row12272Orientation.signs 32 0x6421612061a9a194a693429342636342913242919261a3419341923163214321213061203210a19442639162613260329341923163214321213061204310321060324291923140312130431042103210)) = box12272_12_gram24_run0 := by decide +kernel

private def box12272_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram24_run0.bind (run row12272Orientation.signs 8 0x6421612061a9a194a693429342636342))).map Grid.toRows)
private def box12272_12_gram24_run32 : Option (Grid 12) := box12272_12_gram24_run32Rows.map Grid.ofRows
private theorem box12272_12_gram24_run32_eq : (box12272_12_gram24_run0.bind (run row12272Orientation.signs 8 0x6421612061a9a194a693429342636342)) = box12272_12_gram24_run32 := by decide +kernel

private theorem box12272_12_gram24_run : box12272_12_gram14_right.bind (run row12272Orientation.signs 40 0x6421612061a9a194a693429342636342913242919261a3419341923163214321213061203210a19442639162613260329341923163214321213061204310321060324291923140312130431042103210) = box12272_12_gram24_run32 :=
  run_from_eq row12272Orientation.signs 32 8 0x6421612061a9a194a693429342636342913242919261a3419341923163214321213061203210a19442639162613260329341923163214321213061204310321060324291923140312130431042103210 box12272_12_gram24_run0_eq (box12272_12_gram24_run32_eq)

def box12272_12_gram24 : Tree 12 := .close 40 0x6421612061a9a194a693429342636342913242919261a3419341923163214321213061203210a19442639162613260329341923163214321213061204310321060324291923140312130431042103210
private theorem box12272_12_gram24_checked : box12272_12_gram24.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram24_run (by decide +kernel)

def box12272_12_gram14 : Tree 12 := .split 7 0x403143104031a194619443919371 1 2 (90789704607014) box12272_12_gram15 box12272_12_gram24
private theorem box12272_12_gram14_checked : box12272_12_gram14.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram14_run box12272_12_gram14_left_eq box12272_12_gram14_right_eq box12272_12_gram15_checked box12272_12_gram24_checked

private def box12272_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram13_right.bind (run row12272Orientation.signs 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194))).map Grid.toRows)
private def box12272_12_gram25_run0 : Option (Grid 12) := box12272_12_gram25_run0Rows.map Grid.ofRows
private theorem box12272_12_gram25_run0_eq : (box12272_12_gram13_right.bind (run row12272Orientation.signs 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194)) = box12272_12_gram25_run0 := by decide +kernel

private theorem box12272_12_gram25_run : box12272_12_gram13_right.bind (run row12272Orientation.signs 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194) = box12272_12_gram25_run0 :=
  box12272_12_gram25_run0_eq

private def box12272_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram25_run0 0 0 1 2 (90789704607014) false).map Grid.toRows)
private def box12272_12_gram25_left : Option (Grid 12) := box12272_12_gram25_leftRows.map Grid.ofRows
private theorem box12272_12_gram25_left_eq : splitChild? row12272Orientation.signs box12272_12_gram25_run0 0 0 1 2 (90789704607014) false = box12272_12_gram25_left := by decide +kernel

private def box12272_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram25_run0 0 0 1 2 (90789704607014) true).map Grid.toRows)
private def box12272_12_gram25_right : Option (Grid 12) := box12272_12_gram25_rightRows.map Grid.ofRows
private theorem box12272_12_gram25_right_eq : splitChild? row12272Orientation.signs box12272_12_gram25_run0 0 0 1 2 (90789704607014) true = box12272_12_gram25_right := by decide +kernel

private def box12272_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram25_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_12_gram26_run0 : Option (Grid 12) := box12272_12_gram26_run0Rows.map Grid.ofRows
private theorem box12272_12_gram26_run0_eq : (box12272_12_gram25_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_12_gram26_run0 := by decide +kernel

private theorem box12272_12_gram26_run : box12272_12_gram25_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_12_gram26_run0 :=
  box12272_12_gram26_run0_eq

private def box12272_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram26_run0 0 0 0 9 (-62311878108341) false).map Grid.toRows)
private def box12272_12_gram26_left : Option (Grid 12) := box12272_12_gram26_leftRows.map Grid.ofRows
private theorem box12272_12_gram26_left_eq : splitChild? row12272Orientation.signs box12272_12_gram26_run0 0 0 0 9 (-62311878108341) false = box12272_12_gram26_left := by decide +kernel

private def box12272_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram26_run0 0 0 0 9 (-62311878108341) true).map Grid.toRows)
private def box12272_12_gram26_right : Option (Grid 12) := box12272_12_gram26_rightRows.map Grid.ofRows
private theorem box12272_12_gram26_right_eq : splitChild? row12272Orientation.signs box12272_12_gram26_run0 0 0 0 9 (-62311878108341) true = box12272_12_gram26_right := by decide +kernel

private def box12272_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram26_left.bind (run row12272Orientation.signs 3 0xa29192319310))).map Grid.toRows)
private def box12272_12_gram27_run0 : Option (Grid 12) := box12272_12_gram27_run0Rows.map Grid.ofRows
private theorem box12272_12_gram27_run0_eq : (box12272_12_gram26_left.bind (run row12272Orientation.signs 3 0xa29192319310)) = box12272_12_gram27_run0 := by decide +kernel

private theorem box12272_12_gram27_run : box12272_12_gram26_left.bind (run row12272Orientation.signs 3 0xa29192319310) = box12272_12_gram27_run0 :=
  box12272_12_gram27_run0_eq

private def box12272_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram27_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
private def box12272_12_gram27_left : Option (Grid 12) := box12272_12_gram27_leftRows.map Grid.ofRows
private theorem box12272_12_gram27_left_eq : splitChild? row12272Orientation.signs box12272_12_gram27_run0 0 0 1 2 (58688933045736) false = box12272_12_gram27_left := by decide +kernel

private def box12272_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram27_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
private def box12272_12_gram27_right : Option (Grid 12) := box12272_12_gram27_rightRows.map Grid.ofRows
private theorem box12272_12_gram27_right_eq : splitChild? row12272Orientation.signs box12272_12_gram27_run0 0 0 1 2 (58688933045736) true = box12272_12_gram27_right := by decide +kernel

private def box12272_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram27_left.bind (run row12272Orientation.signs 10 0x716272a1a291923161a9a69393a1a32161203210))).map Grid.toRows)
private def box12272_12_gram28_run0 : Option (Grid 12) := box12272_12_gram28_run0Rows.map Grid.ofRows
private theorem box12272_12_gram28_run0_eq : (box12272_12_gram27_left.bind (run row12272Orientation.signs 10 0x716272a1a291923161a9a69393a1a32161203210)) = box12272_12_gram28_run0 := by decide +kernel

private theorem box12272_12_gram28_run : box12272_12_gram27_left.bind (run row12272Orientation.signs 10 0x716272a1a291923161a9a69393a1a32161203210) = box12272_12_gram28_run0 :=
  box12272_12_gram28_run0_eq

def box12272_12_gram28 : Tree 12 := .close 10 0x716272a1a291923161a9a69393a1a32161203210
private theorem box12272_12_gram28_checked : box12272_12_gram28.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box12272_12_gram28_run (by decide +kernel)

private def box12272_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210))).map Grid.toRows)
private def box12272_12_gram29_run0 : Option (Grid 12) := box12272_12_gram29_run0Rows.map Grid.ofRows
private theorem box12272_12_gram29_run0_eq : (box12272_12_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210)) = box12272_12_gram29_run0 := by decide +kernel

private theorem box12272_12_gram29_run : box12272_12_gram27_right.bind (run row12272Orientation.signs 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210) = box12272_12_gram29_run0 :=
  box12272_12_gram29_run0_eq

def box12272_12_gram29 : Tree 12 := .close 13 0xa271a2617261a621612061a9a296a693a29360329231a3213210
private theorem box12272_12_gram29_checked : box12272_12_gram29.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram29_run (by decide +kernel)

def box12272_12_gram27 : Tree 12 := .split 3 0xa29192319310 1 2 (58688933045736) box12272_12_gram28 box12272_12_gram29
private theorem box12272_12_gram27_checked : box12272_12_gram27.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram27_run box12272_12_gram27_left_eq box12272_12_gram27_right_eq box12272_12_gram28_checked box12272_12_gram29_checked

private def box12272_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310))).map Grid.toRows)
private def box12272_12_gram30_run0 : Option (Grid 12) := box12272_12_gram30_run0Rows.map Grid.ofRows
private theorem box12272_12_gram30_run0_eq : (box12272_12_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310)) = box12272_12_gram30_run0 := by decide +kernel

private theorem box12272_12_gram30_run : box12272_12_gram26_right.bind (run row12272Orientation.signs 6 0x749697a174a1a79197319310) = box12272_12_gram30_run0 :=
  box12272_12_gram30_run0_eq

def box12272_12_gram30 : Tree 12 := .close 6 0x749697a174a1a79197319310
private theorem box12272_12_gram30_checked : box12272_12_gram30.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram30_run (by decide +kernel)

def box12272_12_gram26 : Tree 12 := .split 1 0x3210 0 9 (-62311878108341) box12272_12_gram27 box12272_12_gram30
private theorem box12272_12_gram26_checked : box12272_12_gram26.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram26_run box12272_12_gram26_left_eq box12272_12_gram26_right_eq box12272_12_gram27_checked box12272_12_gram30_checked

private def box12272_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram25_right.bind (run row12272Orientation.signs 19 0xa062a0326032a691a271726121306120321061a9a296a6936032a291a0419231a32121303210))).map Grid.toRows)
private def box12272_12_gram31_run0 : Option (Grid 12) := box12272_12_gram31_run0Rows.map Grid.ofRows
private theorem box12272_12_gram31_run0_eq : (box12272_12_gram25_right.bind (run row12272Orientation.signs 19 0xa062a0326032a691a271726121306120321061a9a296a6936032a291a0419231a32121303210)) = box12272_12_gram31_run0 := by decide +kernel

private theorem box12272_12_gram31_run : box12272_12_gram25_right.bind (run row12272Orientation.signs 19 0xa062a0326032a691a271726121306120321061a9a296a6936032a291a0419231a32121303210) = box12272_12_gram31_run0 :=
  box12272_12_gram31_run0_eq

def box12272_12_gram31 : Tree 12 := .close 19 0xa062a0326032a691a271726121306120321061a9a296a6936032a291a0419231a32121303210
private theorem box12272_12_gram31_checked : box12272_12_gram31.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram31_run (by decide +kernel)

def box12272_12_gram25 : Tree 12 := .split 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194 1 2 (90789704607014) box12272_12_gram26 box12272_12_gram31
private theorem box12272_12_gram25_checked : box12272_12_gram25.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12272_12_gram25_run box12272_12_gram25_left_eq box12272_12_gram25_right_eq box12272_12_gram26_checked box12272_12_gram31_checked

def box12272_12_gram13 : Tree 12 := .split 0 0x0 1 9 (90789704607014) box12272_12_gram14 box12272_12_gram25
private theorem box12272_12_gram13_checked : box12272_12_gram13.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12272_12_gram13_run box12272_12_gram13_left_eq box12272_12_gram13_right_eq box12272_12_gram14_checked box12272_12_gram25_checked

def box12272_12_gram1 : Tree 12 := .split 0 0x0 0 9 (-104893470720480) box12272_12_gram2 box12272_12_gram13
private theorem box12272_12_gram1_checked : box12272_12_gram1.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram1_run box12272_12_gram1_left_eq box12272_12_gram1_right_eq box12272_12_gram2_checked box12272_12_gram13_checked

private theorem box12272_12_gram32_run : box12272_12_gram0_right.bind (run row12272Orientation.signs 0 0x0) = box12272_12_gram0_right :=
  run_from_zero row12272Orientation.signs 0 box12272_12_gram0_right

private def box12272_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram0_right 0 0 0 9 (65432899728076) false).map Grid.toRows)
private def box12272_12_gram32_left : Option (Grid 12) := box12272_12_gram32_leftRows.map Grid.ofRows
private theorem box12272_12_gram32_left_eq : splitChild? row12272Orientation.signs box12272_12_gram0_right 0 0 0 9 (65432899728076) false = box12272_12_gram32_left := by decide +kernel

private def box12272_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram0_right 0 0 0 9 (65432899728076) true).map Grid.toRows)
private def box12272_12_gram32_right : Option (Grid 12) := box12272_12_gram32_rightRows.map Grid.ofRows
private theorem box12272_12_gram32_right_eq : splitChild? row12272Orientation.signs box12272_12_gram0_right 0 0 0 9 (65432899728076) true = box12272_12_gram32_right := by decide +kernel

private theorem box12272_12_gram33_run : box12272_12_gram32_left.bind (run row12272Orientation.signs 0 0x0) = box12272_12_gram32_left :=
  run_from_zero row12272Orientation.signs 0 box12272_12_gram32_left

private def box12272_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram32_left 0 0 1 9 (90789704607014) false).map Grid.toRows)
private def box12272_12_gram33_left : Option (Grid 12) := box12272_12_gram33_leftRows.map Grid.ofRows
private theorem box12272_12_gram33_left_eq : splitChild? row12272Orientation.signs box12272_12_gram32_left 0 0 1 9 (90789704607014) false = box12272_12_gram33_left := by decide +kernel

private def box12272_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_12_gram32_left 0 0 1 9 (90789704607014) true).map Grid.toRows)
private def box12272_12_gram33_right : Option (Grid 12) := box12272_12_gram33_rightRows.map Grid.ofRows
private theorem box12272_12_gram33_right_eq : splitChild? row12272Orientation.signs box12272_12_gram32_left 0 0 1 9 (90789704607014) true = box12272_12_gram33_right := by decide +kernel

private def box12272_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310))).map Grid.toRows)
private def box12272_12_gram34_run0 : Option (Grid 12) := box12272_12_gram34_run0Rows.map Grid.ofRows
private theorem box12272_12_gram34_run0_eq : (box12272_12_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310)) = box12272_12_gram34_run0 := by decide +kernel

private theorem box12272_12_gram34_run : box12272_12_gram33_left.bind (run row12272Orientation.signs 9 0x908180414031819091808193439193719310) = box12272_12_gram34_run0 :=
  box12272_12_gram34_run0_eq

def box12272_12_gram34 : Tree 12 := .close 9 0x908180414031819091808193439193719310
private theorem box12272_12_gram34_checked : box12272_12_gram34.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box12272_12_gram34_run (by decide +kernel)

private def box12272_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194))).map Grid.toRows)
private def box12272_12_gram35_run0 : Option (Grid 12) := box12272_12_gram35_run0Rows.map Grid.ofRows
private theorem box12272_12_gram35_run0_eq : (box12272_12_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194)) = box12272_12_gram35_run0 := by decide +kernel

private theorem box12272_12_gram35_run : box12272_12_gram33_right.bind (run row12272Orientation.signs 12 0x403143104097749674a1a791439197319031931091a4a194) = box12272_12_gram35_run0 :=
  box12272_12_gram35_run0_eq

def box12272_12_gram35 : Tree 12 := .close 12 0x403143104097749674a1a791439197319031931091a4a194
private theorem box12272_12_gram35_checked : box12272_12_gram35.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram35_run (by decide +kernel)

def box12272_12_gram33 : Tree 12 := .split 0 0x0 1 9 (90789704607014) box12272_12_gram34 box12272_12_gram35
private theorem box12272_12_gram33_checked : box12272_12_gram33.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box12272_12_gram33_run box12272_12_gram33_left_eq box12272_12_gram33_right_eq box12272_12_gram34_checked box12272_12_gram35_checked

private def box12272_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_12_gram32_right.bind (run row12272Orientation.signs 8 0x97319130931091a4a194917393109380))).map Grid.toRows)
private def box12272_12_gram36_run0 : Option (Grid 12) := box12272_12_gram36_run0Rows.map Grid.ofRows
private theorem box12272_12_gram36_run0_eq : (box12272_12_gram32_right.bind (run row12272Orientation.signs 8 0x97319130931091a4a194917393109380)) = box12272_12_gram36_run0 := by decide +kernel

private theorem box12272_12_gram36_run : box12272_12_gram32_right.bind (run row12272Orientation.signs 8 0x97319130931091a4a194917393109380) = box12272_12_gram36_run0 :=
  box12272_12_gram36_run0_eq

def box12272_12_gram36 : Tree 12 := .close 8 0x97319130931091a4a194917393109380
private theorem box12272_12_gram36_checked : box12272_12_gram36.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box12272_12_gram36_run (by decide +kernel)

def box12272_12_gram32 : Tree 12 := .split 0 0x0 0 9 (65432899728076) box12272_12_gram33 box12272_12_gram36
private theorem box12272_12_gram32_checked : box12272_12_gram32.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12272_12_gram32_run box12272_12_gram32_left_eq box12272_12_gram32_right_eq box12272_12_gram33_checked box12272_12_gram36_checked

def box12272_12_gram0 : Tree 12 := .split 13 0x2130321091a4a19490412130321091a4a194a2b591a4a1944031 0 9 (-19730285496202) box12272_12_gram1 box12272_12_gram32
private theorem box12272_12_gram0_checked : box12272_12_gram0.checkToFrom row12272Orientation.signs (fun _ => false) box12272_12_start = true :=
  Tree.checkToFrom_split_eq box12272_12_gram0_run box12272_12_gram0_left_eq box12272_12_gram0_right_eq box12272_12_gram1_checked box12272_12_gram32_checked

def box12272_12 : CoherenceTree 12 := .box box12272_12_gram0

theorem box12272_12_checked : box12272_12.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12272Pattern) (s := row12272Orientation.signs) (cuts := row12272Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12272_12_gram0)
    box12272_12_start_eq box12272_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
