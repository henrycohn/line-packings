module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30376_9_start : Option (Grid 12) := box30376_9_startRows.map Grid.ofRows
private theorem box30376_9_start_eq : (some (angleStart row30376Pattern row30376Cuts (207851678114774, 208221114021707))) = box30376_9_start := by decide +kernel

private def box30376_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_start.bind (run row30376Orientation.signs 7 0x72a870a863a76397a086a0836082))).map Grid.toRows)
private def box30376_9_gram0_run0 : Option (Grid 12) := box30376_9_gram0_run0Rows.map Grid.ofRows
private theorem box30376_9_gram0_run0_eq : (box30376_9_start.bind (run row30376Orientation.signs 7 0x72a870a863a76397a086a0836082)) = box30376_9_gram0_run0 := by decide +kernel

private theorem box30376_9_gram0_run : box30376_9_start.bind (run row30376Orientation.signs 7 0x72a870a863a76397a086a0836082) = box30376_9_gram0_run0 :=
  box30376_9_gram0_run0_eq

private def box30376_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram0_run0 0 0 5 6 (89177951397369) false).map Grid.toRows)
private def box30376_9_gram0_left : Option (Grid 12) := box30376_9_gram0_leftRows.map Grid.ofRows
private theorem box30376_9_gram0_left_eq : splitChild? row30376Orientation.signs box30376_9_gram0_run0 0 0 5 6 (89177951397369) false = box30376_9_gram0_left := by decide +kernel

private def box30376_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram0_run0 0 0 5 6 (89177951397369) true).map Grid.toRows)
private def box30376_9_gram0_right : Option (Grid 12) := box30376_9_gram0_rightRows.map Grid.ofRows
private theorem box30376_9_gram0_right_eq : splitChild? row30376Orientation.signs box30376_9_gram0_run0 0 0 5 6 (89177951397369) true = box30376_9_gram0_right := by decide +kernel

private def box30376_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram0_left.bind (run row30376Orientation.signs 1 0x5386))).map Grid.toRows)
private def box30376_9_gram1_run0 : Option (Grid 12) := box30376_9_gram1_run0Rows.map Grid.ofRows
private theorem box30376_9_gram1_run0_eq : (box30376_9_gram0_left.bind (run row30376Orientation.signs 1 0x5386)) = box30376_9_gram1_run0 := by decide +kernel

private theorem box30376_9_gram1_run : box30376_9_gram0_left.bind (run row30376Orientation.signs 1 0x5386) = box30376_9_gram1_run0 :=
  box30376_9_gram1_run0_eq

private def box30376_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram1_run0 0 0 5 6 (57336960901233) false).map Grid.toRows)
private def box30376_9_gram1_left : Option (Grid 12) := box30376_9_gram1_leftRows.map Grid.ofRows
private theorem box30376_9_gram1_left_eq : splitChild? row30376Orientation.signs box30376_9_gram1_run0 0 0 5 6 (57336960901233) false = box30376_9_gram1_left := by decide +kernel

private def box30376_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram1_run0 0 0 5 6 (57336960901233) true).map Grid.toRows)
private def box30376_9_gram1_right : Option (Grid 12) := box30376_9_gram1_rightRows.map Grid.ofRows
private theorem box30376_9_gram1_right_eq : splitChild? row30376Orientation.signs box30376_9_gram1_run0 0 0 5 6 (57336960901233) true = box30376_9_gram1_right := by decide +kernel

private def box30376_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_9_gram2_run0 : Option (Grid 12) := box30376_9_gram2_run0Rows.map Grid.ofRows
private theorem box30376_9_gram2_run0_eq : (box30376_9_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_9_gram2_run0 := by decide +kernel

private theorem box30376_9_gram2_run : box30376_9_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_9_gram2_run0 :=
  box30376_9_gram2_run0_eq

def box30376_9_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_9_gram2_checked : box30376_9_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_9_gram2_run (by decide +kernel)

private def box30376_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram1_right.bind (run row30376Orientation.signs 32 0xba40ba20a0b4b0a4a0636082b05240515041b4a040bab4975497a0b4b0a45073a063806370639753b0a26082b052405140ba95b7b4975497a2765073a06380637063ba539753b0a26082b36295b7ba867286328682b5b375b86580639753b862b05275a895b7a58675865386b2658265a5635062))).map Grid.toRows)
private def box30376_9_gram3_run0 : Option (Grid 12) := box30376_9_gram3_run0Rows.map Grid.ofRows
private theorem box30376_9_gram3_run0_eq : (box30376_9_gram1_right.bind (run row30376Orientation.signs 32 0xba40ba20a0b4b0a4a0636082b05240515041b4a040bab4975497a0b4b0a45073a063806370639753b0a26082b052405140ba95b7b4975497a2765073a06380637063ba539753b0a26082b36295b7ba867286328682b5b375b86580639753b862b05275a895b7a58675865386b2658265a5635062)) = box30376_9_gram3_run0 := by decide +kernel

private def box30376_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram3_run0.bind (run row30376Orientation.signs 26 0xba40ba20a0b4b0a4a0636082b05240515041b4a040bab4975497a0b4b0a45073a063806370639753b0a26082b052405140ba95b7))).map Grid.toRows)
private def box30376_9_gram3_run32 : Option (Grid 12) := box30376_9_gram3_run32Rows.map Grid.ofRows
private theorem box30376_9_gram3_run32_eq : (box30376_9_gram3_run0.bind (run row30376Orientation.signs 26 0xba40ba20a0b4b0a4a0636082b05240515041b4a040bab4975497a0b4b0a45073a063806370639753b0a26082b052405140ba95b7)) = box30376_9_gram3_run32 := by decide +kernel

private theorem box30376_9_gram3_run : box30376_9_gram1_right.bind (run row30376Orientation.signs 58 0xba40ba20a0b4b0a4a0636082b05240515041b4a040bab4975497a0b4b0a45073a063806370639753b0a26082b052405140ba95b7b4975497a2765073a06380637063ba539753b0a26082b36295b7ba867286328682b5b375b86580639753b862b05275a895b7a58675865386b2658265a5635062) = box30376_9_gram3_run32 :=
  run_from_eq row30376Orientation.signs 32 26 0xba40ba20a0b4b0a4a0636082b05240515041b4a040bab4975497a0b4b0a45073a063806370639753b0a26082b052405140ba95b7b4975497a2765073a06380637063ba539753b0a26082b36295b7ba867286328682b5b375b86580639753b862b05275a895b7a58675865386b2658265a5635062 box30376_9_gram3_run0_eq (box30376_9_gram3_run32_eq)

def box30376_9_gram3 : Tree 12 := .close 58 0xba40ba20a0b4b0a4a0636082b05240515041b4a040bab4975497a0b4b0a45073a063806370639753b0a26082b052405140ba95b7b4975497a2765073a06380637063ba539753b0a26082b36295b7ba867286328682b5b375b86580639753b862b05275a895b7a58675865386b2658265a5635062
private theorem box30376_9_gram3_checked : box30376_9_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box30376_9_gram3_run (by decide +kernel)

def box30376_9_gram1 : Tree 12 := .split 1 0x5386 5 6 (57336960901233) box30376_9_gram2 box30376_9_gram3
private theorem box30376_9_gram1_checked : box30376_9_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_9_gram1_run box30376_9_gram1_left_eq box30376_9_gram1_right_eq box30376_9_gram2_checked box30376_9_gram3_checked

private def box30376_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram0_right.bind (run row30376Orientation.signs 5 0x65835362215065835062))).map Grid.toRows)
private def box30376_9_gram4_run0 : Option (Grid 12) := box30376_9_gram4_run0Rows.map Grid.ofRows
private theorem box30376_9_gram4_run0_eq : (box30376_9_gram0_right.bind (run row30376Orientation.signs 5 0x65835362215065835062)) = box30376_9_gram4_run0 := by decide +kernel

private theorem box30376_9_gram4_run : box30376_9_gram0_right.bind (run row30376Orientation.signs 5 0x65835362215065835062) = box30376_9_gram4_run0 :=
  box30376_9_gram4_run0_eq

private def box30376_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram4_run0 0 0 5 6 (117470193495479) false).map Grid.toRows)
private def box30376_9_gram4_left : Option (Grid 12) := box30376_9_gram4_leftRows.map Grid.ofRows
private theorem box30376_9_gram4_left_eq : splitChild? row30376Orientation.signs box30376_9_gram4_run0 0 0 5 6 (117470193495479) false = box30376_9_gram4_left := by decide +kernel

private def box30376_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram4_run0 0 0 5 6 (117470193495479) true).map Grid.toRows)
private def box30376_9_gram4_right : Option (Grid 12) := box30376_9_gram4_rightRows.map Grid.ofRows
private theorem box30376_9_gram4_right_eq : splitChild? row30376Orientation.signs box30376_9_gram4_run0 0 0 5 6 (117470193495479) true = box30376_9_gram4_right := by decide +kernel

private def box30376_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram4_left.bind (run row30376Orientation.signs 18 0xb4717120215070a3a06360825062806360828063a1207586a27675835386728632868265))).map Grid.toRows)
private def box30376_9_gram5_run0 : Option (Grid 12) := box30376_9_gram5_run0Rows.map Grid.ofRows
private theorem box30376_9_gram5_run0_eq : (box30376_9_gram4_left.bind (run row30376Orientation.signs 18 0xb4717120215070a3a06360825062806360828063a1207586a27675835386728632868265)) = box30376_9_gram5_run0 := by decide +kernel

private theorem box30376_9_gram5_run : box30376_9_gram4_left.bind (run row30376Orientation.signs 18 0xb4717120215070a3a06360825062806360828063a1207586a27675835386728632868265) = box30376_9_gram5_run0 :=
  box30376_9_gram5_run0_eq

private def box30376_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram5_run0 0 0 5 6 (103324072446424) false).map Grid.toRows)
private def box30376_9_gram5_left : Option (Grid 12) := box30376_9_gram5_leftRows.map Grid.ofRows
private theorem box30376_9_gram5_left_eq : splitChild? row30376Orientation.signs box30376_9_gram5_run0 0 0 5 6 (103324072446424) false = box30376_9_gram5_left := by decide +kernel

private def box30376_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_9_gram5_run0 0 0 5 6 (103324072446424) true).map Grid.toRows)
private def box30376_9_gram5_right : Option (Grid 12) := box30376_9_gram5_rightRows.map Grid.ofRows
private theorem box30376_9_gram5_right_eq : splitChild? row30376Orientation.signs box30376_9_gram5_run0 0 0 5 6 (103324072446424) true = box30376_9_gram5_right := by decide +kernel

private def box30376_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram5_left.bind (run row30376Orientation.signs 18 0xb197719591a4a194a9539753a152712095b791b7a58675865386a2867286b7658265a563))).map Grid.toRows)
private def box30376_9_gram6_run0 : Option (Grid 12) := box30376_9_gram6_run0Rows.map Grid.ofRows
private theorem box30376_9_gram6_run0_eq : (box30376_9_gram5_left.bind (run row30376Orientation.signs 18 0xb197719591a4a194a9539753a152712095b791b7a58675865386a2867286b7658265a563)) = box30376_9_gram6_run0 := by decide +kernel

private theorem box30376_9_gram6_run : box30376_9_gram5_left.bind (run row30376Orientation.signs 18 0xb197719591a4a194a9539753a152712095b791b7a58675865386a2867286b7658265a563) = box30376_9_gram6_run0 :=
  box30376_9_gram6_run0_eq

def box30376_9_gram6 : Tree 12 := .close 18 0xb197719591a4a194a9539753a152712095b791b7a58675865386a2867286b7658265a563
private theorem box30376_9_gram6_checked : box30376_9_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box30376_9_gram6_run (by decide +kernel)

private def box30376_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram5_right.bind (run row30376Orientation.signs 11 0x316464a3643143b96475b375b3653165615353626152))).map Grid.toRows)
private def box30376_9_gram7_run0 : Option (Grid 12) := box30376_9_gram7_run0Rows.map Grid.ofRows
private theorem box30376_9_gram7_run0_eq : (box30376_9_gram5_right.bind (run row30376Orientation.signs 11 0x316464a3643143b96475b375b3653165615353626152)) = box30376_9_gram7_run0 := by decide +kernel

private theorem box30376_9_gram7_run : box30376_9_gram5_right.bind (run row30376Orientation.signs 11 0x316464a3643143b96475b375b3653165615353626152) = box30376_9_gram7_run0 :=
  box30376_9_gram7_run0_eq

def box30376_9_gram7 : Tree 12 := .close 11 0x316464a3643143b96475b375b3653165615353626152
private theorem box30376_9_gram7_checked : box30376_9_gram7.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box30376_9_gram7_run (by decide +kernel)

def box30376_9_gram5 : Tree 12 := .split 18 0xb4717120215070a3a06360825062806360828063a1207586a27675835386728632868265 5 6 (103324072446424) box30376_9_gram6 box30376_9_gram7
private theorem box30376_9_gram5_checked : box30376_9_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box30376_9_gram5_run box30376_9_gram5_left_eq box30376_9_gram5_right_eq box30376_9_gram6_checked box30376_9_gram7_checked

private def box30376_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_9_gram4_right.bind (run row30376Orientation.signs 20 0x31b93185b36591a46583a163a95361536152b3615361215095b7a586538631866185816550626152))).map Grid.toRows)
private def box30376_9_gram8_run0 : Option (Grid 12) := box30376_9_gram8_run0Rows.map Grid.ofRows
private theorem box30376_9_gram8_run0_eq : (box30376_9_gram4_right.bind (run row30376Orientation.signs 20 0x31b93185b36591a46583a163a95361536152b3615361215095b7a586538631866185816550626152)) = box30376_9_gram8_run0 := by decide +kernel

private theorem box30376_9_gram8_run : box30376_9_gram4_right.bind (run row30376Orientation.signs 20 0x31b93185b36591a46583a163a95361536152b3615361215095b7a586538631866185816550626152) = box30376_9_gram8_run0 :=
  box30376_9_gram8_run0_eq

def box30376_9_gram8 : Tree 12 := .close 20 0x31b93185b36591a46583a163a95361536152b3615361215095b7a586538631866185816550626152
private theorem box30376_9_gram8_checked : box30376_9_gram8.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box30376_9_gram8_run (by decide +kernel)

def box30376_9_gram4 : Tree 12 := .split 5 0x65835362215065835062 5 6 (117470193495479) box30376_9_gram5 box30376_9_gram8
private theorem box30376_9_gram4_checked : box30376_9_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_9_gram4_run box30376_9_gram4_left_eq box30376_9_gram4_right_eq box30376_9_gram5_checked box30376_9_gram8_checked

def box30376_9_gram0 : Tree 12 := .split 7 0x72a870a863a76397a086a0836082 5 6 (89177951397369) box30376_9_gram1 box30376_9_gram4
private theorem box30376_9_gram0_checked : box30376_9_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_9_start = true :=
  Tree.checkToFrom_split_eq box30376_9_gram0_run box30376_9_gram0_left_eq box30376_9_gram0_right_eq box30376_9_gram1_checked box30376_9_gram4_checked

def box30376_9 : CoherenceTree 12 := .box box30376_9_gram0

theorem box30376_9_checked : box30376_9.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30376_9_gram0)
    box30376_9_start_eq box30376_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
