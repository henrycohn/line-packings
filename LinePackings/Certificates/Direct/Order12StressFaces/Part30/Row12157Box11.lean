module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12157_11_start : Option (Grid 12) := box12157_11_startRows.map Grid.ofRows
private theorem box12157_11_start_eq : (some (angleStart row12157Pattern row12157Cuts (207851678114774, 208221114021707))) = box12157_11_start := by decide +kernel

private def box12157_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_start.bind (run row12157Orientation.signs 26 0x3210a7b964b9b5a9b4a964a997b697a6b4a69576b276605221303210a7b9b6a9a9b697b650626052213064b9b6a9b4a6b296a964))).map Grid.toRows)
private def box12157_11_gram0_run0 : Option (Grid 12) := box12157_11_gram0_run0Rows.map Grid.ofRows
private theorem box12157_11_gram0_run0_eq : (box12157_11_start.bind (run row12157Orientation.signs 26 0x3210a7b964b9b5a9b4a964a997b697a6b4a69576b276605221303210a7b9b6a9a9b697b650626052213064b9b6a9b4a6b296a964)) = box12157_11_gram0_run0 := by decide +kernel

private theorem box12157_11_gram0_run : box12157_11_start.bind (run row12157Orientation.signs 26 0x3210a7b964b9b5a9b4a964a997b697a6b4a69576b276605221303210a7b9b6a9a9b697b650626052213064b9b6a9b4a6b296a964) = box12157_11_gram0_run0 :=
  box12157_11_gram0_run0_eq

private def box12157_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram0_run0 0 0 5 11 (-133133449520496) false).map Grid.toRows)
private def box12157_11_gram0_left : Option (Grid 12) := box12157_11_gram0_leftRows.map Grid.ofRows
private theorem box12157_11_gram0_left_eq : splitChild? row12157Orientation.signs box12157_11_gram0_run0 0 0 5 11 (-133133449520496) false = box12157_11_gram0_left := by decide +kernel

private def box12157_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram0_run0 0 0 5 11 (-133133449520496) true).map Grid.toRows)
private def box12157_11_gram0_right : Option (Grid 12) := box12157_11_gram0_rightRows.map Grid.ofRows
private theorem box12157_11_gram0_right_eq : splitChild? row12157Orientation.signs box12157_11_gram0_run0 0 0 5 11 (-133133449520496) true = box12157_11_gram0_right := by decide +kernel

private def box12157_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram0_left.bind (run row12157Orientation.signs 2 0xb173b375))).map Grid.toRows)
private def box12157_11_gram1_run0 : Option (Grid 12) := box12157_11_gram1_run0Rows.map Grid.ofRows
private theorem box12157_11_gram1_run0_eq : (box12157_11_gram0_left.bind (run row12157Orientation.signs 2 0xb173b375)) = box12157_11_gram1_run0 := by decide +kernel

private theorem box12157_11_gram1_run : box12157_11_gram0_left.bind (run row12157Orientation.signs 2 0xb173b375) = box12157_11_gram1_run0 :=
  box12157_11_gram1_run0_eq

private def box12157_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram1_run0 0 0 5 11 (-170677281771102) false).map Grid.toRows)
private def box12157_11_gram1_left : Option (Grid 12) := box12157_11_gram1_leftRows.map Grid.ofRows
private theorem box12157_11_gram1_left_eq : splitChild? row12157Orientation.signs box12157_11_gram1_run0 0 0 5 11 (-170677281771102) false = box12157_11_gram1_left := by decide +kernel

private def box12157_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram1_run0 0 0 5 11 (-170677281771102) true).map Grid.toRows)
private def box12157_11_gram1_right : Option (Grid 12) := box12157_11_gram1_rightRows.map Grid.ofRows
private theorem box12157_11_gram1_right_eq : splitChild? row12157Orientation.signs box12157_11_gram1_run0 0 0 5 11 (-170677281771102) true = box12157_11_gram1_right := by decide +kernel

private def box12157_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram1_left.bind (run row12157Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12157_11_gram2_run0 : Option (Grid 12) := box12157_11_gram2_run0Rows.map Grid.ofRows
private theorem box12157_11_gram2_run0_eq : (box12157_11_gram1_left.bind (run row12157Orientation.signs 1 0xb065)) = box12157_11_gram2_run0 := by decide +kernel

private theorem box12157_11_gram2_run : box12157_11_gram1_left.bind (run row12157Orientation.signs 1 0xb065) = box12157_11_gram2_run0 :=
  box12157_11_gram2_run0_eq

def box12157_11_gram2 : Tree 12 := .close 1 0xb065
private theorem box12157_11_gram2_checked : box12157_11_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_11_gram2_run (by decide +kernel)

private def box12157_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram1_right.bind (run row12157Orientation.signs 2 0x53b8a8b5))).map Grid.toRows)
private def box12157_11_gram3_run0 : Option (Grid 12) := box12157_11_gram3_run0Rows.map Grid.ofRows
private theorem box12157_11_gram3_run0_eq : (box12157_11_gram1_right.bind (run row12157Orientation.signs 2 0x53b8a8b5)) = box12157_11_gram3_run0 := by decide +kernel

private theorem box12157_11_gram3_run : box12157_11_gram1_right.bind (run row12157Orientation.signs 2 0x53b8a8b5) = box12157_11_gram3_run0 :=
  box12157_11_gram3_run0_eq

private def box12157_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram3_run0 0 0 6 11 (50049143744238) false).map Grid.toRows)
private def box12157_11_gram3_left : Option (Grid 12) := box12157_11_gram3_leftRows.map Grid.ofRows
private theorem box12157_11_gram3_left_eq : splitChild? row12157Orientation.signs box12157_11_gram3_run0 0 0 6 11 (50049143744238) false = box12157_11_gram3_left := by decide +kernel

private def box12157_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram3_run0 0 0 6 11 (50049143744238) true).map Grid.toRows)
private def box12157_11_gram3_right : Option (Grid 12) := box12157_11_gram3_rightRows.map Grid.ofRows
private theorem box12157_11_gram3_right_eq : splitChild? row12157Orientation.signs box12157_11_gram3_run0 0 0 6 11 (50049143744238) true = box12157_11_gram3_right := by decide +kernel

private def box12157_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram3_left.bind (run row12157Orientation.signs 8 0xb183817387a595ba86a9a9b6a7b695b6))).map Grid.toRows)
private def box12157_11_gram4_run0 : Option (Grid 12) := box12157_11_gram4_run0Rows.map Grid.ofRows
private theorem box12157_11_gram4_run0_eq : (box12157_11_gram3_left.bind (run row12157Orientation.signs 8 0xb183817387a595ba86a9a9b6a7b695b6)) = box12157_11_gram4_run0 := by decide +kernel

private theorem box12157_11_gram4_run : box12157_11_gram3_left.bind (run row12157Orientation.signs 8 0xb183817387a595ba86a9a9b6a7b695b6) = box12157_11_gram4_run0 :=
  box12157_11_gram4_run0_eq

private def box12157_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram4_run0 0 0 5 11 (-151905365645799) false).map Grid.toRows)
private def box12157_11_gram4_left : Option (Grid 12) := box12157_11_gram4_leftRows.map Grid.ofRows
private theorem box12157_11_gram4_left_eq : splitChild? row12157Orientation.signs box12157_11_gram4_run0 0 0 5 11 (-151905365645799) false = box12157_11_gram4_left := by decide +kernel

private def box12157_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_11_gram4_run0 0 0 5 11 (-151905365645799) true).map Grid.toRows)
private def box12157_11_gram4_right : Option (Grid 12) := box12157_11_gram4_rightRows.map Grid.ofRows
private theorem box12157_11_gram4_right_eq : splitChild? row12157Orientation.signs box12157_11_gram4_run0 0 0 5 11 (-151905365645799) true = box12157_11_gram4_right := by decide +kernel

private def box12157_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram4_left.bind (run row12157Orientation.signs 32 0x21b9b2a5b164b183816391b261b26352b1323241213061203210b4a932b8a2b642b686a5b2a54295a68561946354b18391b2213054ba53b832b895b6a286a8b586b5b375b265))).map Grid.toRows)
private def box12157_11_gram5_run0 : Option (Grid 12) := box12157_11_gram5_run0Rows.map Grid.ofRows
private theorem box12157_11_gram5_run0_eq : (box12157_11_gram4_left.bind (run row12157Orientation.signs 32 0x21b9b2a5b164b183816391b261b26352b1323241213061203210b4a932b8a2b642b686a5b2a54295a68561946354b18391b2213054ba53b832b895b6a286a8b586b5b375b265)) = box12157_11_gram5_run0 := by decide +kernel

private def box12157_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram5_run0.bind (run row12157Orientation.signs 3 0x21b9b2a5b164))).map Grid.toRows)
private def box12157_11_gram5_run32 : Option (Grid 12) := box12157_11_gram5_run32Rows.map Grid.ofRows
private theorem box12157_11_gram5_run32_eq : (box12157_11_gram5_run0.bind (run row12157Orientation.signs 3 0x21b9b2a5b164)) = box12157_11_gram5_run32 := by decide +kernel

private theorem box12157_11_gram5_run : box12157_11_gram4_left.bind (run row12157Orientation.signs 35 0x21b9b2a5b164b183816391b261b26352b1323241213061203210b4a932b8a2b642b686a5b2a54295a68561946354b18391b2213054ba53b832b895b6a286a8b586b5b375b265) = box12157_11_gram5_run32 :=
  run_from_eq row12157Orientation.signs 32 3 0x21b9b2a5b164b183816391b261b26352b1323241213061203210b4a932b8a2b642b686a5b2a54295a68561946354b18391b2213054ba53b832b895b6a286a8b586b5b375b265 box12157_11_gram5_run0_eq (box12157_11_gram5_run32_eq)

def box12157_11_gram5 : Tree 12 := .close 35 0x21b9b2a5b164b183816391b261b26352b1323241213061203210b4a932b8a2b642b686a5b2a54295a68561946354b18391b2213054ba53b832b895b6a286a8b586b5b375b265
private theorem box12157_11_gram5_checked : box12157_11_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_11_gram5_run (by decide +kernel)

private def box12157_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram4_right.bind (run row12157Orientation.signs 32 0x321021b932959365b164b293b183816391b261b26392b36263523210b1763295936561b2639263522130612032106194b183817391b22130329893b587a5b2959365826595ba86a9a8b586b5b265))).map Grid.toRows)
private def box12157_11_gram6_run0 : Option (Grid 12) := box12157_11_gram6_run0Rows.map Grid.ofRows
private theorem box12157_11_gram6_run0_eq : (box12157_11_gram4_right.bind (run row12157Orientation.signs 32 0x321021b932959365b164b293b183816391b261b26392b36263523210b1763295936561b2639263522130612032106194b183817391b22130329893b587a5b2959365826595ba86a9a8b586b5b265)) = box12157_11_gram6_run0 := by decide +kernel

private def box12157_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram6_run0.bind (run row12157Orientation.signs 7 0x321021b932959365b164b293b183))).map Grid.toRows)
private def box12157_11_gram6_run32 : Option (Grid 12) := box12157_11_gram6_run32Rows.map Grid.ofRows
private theorem box12157_11_gram6_run32_eq : (box12157_11_gram6_run0.bind (run row12157Orientation.signs 7 0x321021b932959365b164b293b183)) = box12157_11_gram6_run32 := by decide +kernel

private theorem box12157_11_gram6_run : box12157_11_gram4_right.bind (run row12157Orientation.signs 39 0x321021b932959365b164b293b183816391b261b26392b36263523210b1763295936561b2639263522130612032106194b183817391b22130329893b587a5b2959365826595ba86a9a8b586b5b265) = box12157_11_gram6_run32 :=
  run_from_eq row12157Orientation.signs 32 7 0x321021b932959365b164b293b183816391b261b26392b36263523210b1763295936561b2639263522130612032106194b183817391b22130329893b587a5b2959365826595ba86a9a8b586b5b265 box12157_11_gram6_run0_eq (box12157_11_gram6_run32_eq)

def box12157_11_gram6 : Tree 12 := .close 39 0x321021b932959365b164b293b183816391b261b26392b36263523210b1763295936561b2639263522130612032106194b183817391b22130329893b587a5b2959365826595ba86a9a8b586b5b265
private theorem box12157_11_gram6_checked : box12157_11_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_11_gram6_run (by decide +kernel)

def box12157_11_gram4 : Tree 12 := .split 8 0xb183817387a595ba86a9a9b6a7b695b6 5 11 (-151905365645799) box12157_11_gram5 box12157_11_gram6
private theorem box12157_11_gram4_checked : box12157_11_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_11_gram4_run box12157_11_gram4_left_eq box12157_11_gram4_right_eq box12157_11_gram5_checked box12157_11_gram6_checked

private def box12157_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram3_right.bind (run row12157Orientation.signs 21 0x3210219797b697a6729632a5a295a3659265213095baa6b9b6a932b8a3b7a9b6a7b697b695b6b9a6b265))).map Grid.toRows)
private def box12157_11_gram7_run0 : Option (Grid 12) := box12157_11_gram7_run0Rows.map Grid.ofRows
private theorem box12157_11_gram7_run0_eq : (box12157_11_gram3_right.bind (run row12157Orientation.signs 21 0x3210219797b697a6729632a5a295a3659265213095baa6b9b6a932b8a3b7a9b6a7b697b695b6b9a6b265)) = box12157_11_gram7_run0 := by decide +kernel

private theorem box12157_11_gram7_run : box12157_11_gram3_right.bind (run row12157Orientation.signs 21 0x3210219797b697a6729632a5a295a3659265213095baa6b9b6a932b8a3b7a9b6a7b697b695b6b9a6b265) = box12157_11_gram7_run0 :=
  box12157_11_gram7_run0_eq

def box12157_11_gram7 : Tree 12 := .close 21 0x3210219797b697a6729632a5a295a3659265213095baa6b9b6a932b8a3b7a9b6a7b697b695b6b9a6b265
private theorem box12157_11_gram7_checked : box12157_11_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_11_gram7_run (by decide +kernel)

def box12157_11_gram3 : Tree 12 := .split 2 0x53b8a8b5 6 11 (50049143744238) box12157_11_gram4 box12157_11_gram7
private theorem box12157_11_gram3_checked : box12157_11_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_11_gram3_run box12157_11_gram3_left_eq box12157_11_gram3_right_eq box12157_11_gram4_checked box12157_11_gram7_checked

def box12157_11_gram1 : Tree 12 := .split 2 0xb173b375 5 11 (-170677281771102) box12157_11_gram2 box12157_11_gram3
private theorem box12157_11_gram1_checked : box12157_11_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_11_gram1_run box12157_11_gram1_left_eq box12157_11_gram1_right_eq box12157_11_gram2_checked box12157_11_gram3_checked

private def box12157_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram0_right.bind (run row12157Orientation.signs 32 0x3241213042103210329842b643659265b27395637263b392639293626352932121303210329893659172635293212130321091722130329893b5b29572954285936595ba))).map Grid.toRows)
private def box12157_11_gram8_run0 : Option (Grid 12) := box12157_11_gram8_run0Rows.map Grid.ofRows
private theorem box12157_11_gram8_run0_eq : (box12157_11_gram0_right.bind (run row12157Orientation.signs 32 0x3241213042103210329842b643659265b27395637263b392639293626352932121303210329893659172635293212130321091722130329893b5b29572954285936595ba)) = box12157_11_gram8_run0 := by decide +kernel

private def box12157_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_11_gram8_run0.bind (run row12157Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box12157_11_gram8_run32 : Option (Grid 12) := box12157_11_gram8_run32Rows.map Grid.ofRows
private theorem box12157_11_gram8_run32_eq : (box12157_11_gram8_run0.bind (run row12157Orientation.signs 2 0x32412130)) = box12157_11_gram8_run32 := by decide +kernel

private theorem box12157_11_gram8_run : box12157_11_gram0_right.bind (run row12157Orientation.signs 34 0x3241213042103210329842b643659265b27395637263b392639293626352932121303210329893659172635293212130321091722130329893b5b29572954285936595ba) = box12157_11_gram8_run32 :=
  run_from_eq row12157Orientation.signs 32 2 0x3241213042103210329842b643659265b27395637263b392639293626352932121303210329893659172635293212130321091722130329893b5b29572954285936595ba box12157_11_gram8_run0_eq (box12157_11_gram8_run32_eq)

def box12157_11_gram8 : Tree 12 := .close 34 0x3241213042103210329842b643659265b27395637263b392639293626352932121303210329893659172635293212130321091722130329893b5b29572954285936595ba
private theorem box12157_11_gram8_checked : box12157_11_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_11_gram8_run (by decide +kernel)

def box12157_11_gram0 : Tree 12 := .split 26 0x3210a7b964b9b5a9b4a964a997b697a6b4a69576b276605221303210a7b9b6a9a9b697b650626052213064b9b6a9b4a6b296a964 5 11 (-133133449520496) box12157_11_gram1 box12157_11_gram8
private theorem box12157_11_gram0_checked : box12157_11_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_11_start = true :=
  Tree.checkToFrom_split_eq box12157_11_gram0_run box12157_11_gram0_left_eq box12157_11_gram0_right_eq box12157_11_gram1_checked box12157_11_gram8_checked

def box12157_11 : CoherenceTree 12 := .box box12157_11_gram0

theorem box12157_11_checked : box12157_11.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12157_11_gram0)
    box12157_11_start_eq box12157_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
