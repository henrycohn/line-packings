module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11105_11_start : Option (Grid 12) := box11105_11_startRows.map Grid.ofRows
private theorem box11105_11_start_eq : (some (angleStart row11105Pattern row11105Cuts (207851678114774, 208221114021707))) = box11105_11_start := by decide +kernel

private def box11105_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_start.bind (run row11105Orientation.signs 10 0xb3a72140a3b7b3a7402197baa3b797a472a4a674))).map Grid.toRows)
private def box11105_11_gram0_run0 : Option (Grid 12) := box11105_11_gram0_run0Rows.map Grid.ofRows
private theorem box11105_11_gram0_run0_eq : (box11105_11_start.bind (run row11105Orientation.signs 10 0xb3a72140a3b7b3a7402197baa3b797a472a4a674)) = box11105_11_gram0_run0 := by decide +kernel

private theorem box11105_11_gram0_run : box11105_11_start.bind (run row11105Orientation.signs 10 0xb3a72140a3b7b3a7402197baa3b797a472a4a674) = box11105_11_gram0_run0 :=
  box11105_11_gram0_run0_eq

private def box11105_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram0_run0 0 0 4 5 (117295866032526) false).map Grid.toRows)
private def box11105_11_gram0_left : Option (Grid 12) := box11105_11_gram0_leftRows.map Grid.ofRows
private theorem box11105_11_gram0_left_eq : splitChild? row11105Orientation.signs box11105_11_gram0_run0 0 0 4 5 (117295866032526) false = box11105_11_gram0_left := by decide +kernel

private def box11105_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram0_run0 0 0 4 5 (117295866032526) true).map Grid.toRows)
private def box11105_11_gram0_right : Option (Grid 12) := box11105_11_gram0_rightRows.map Grid.ofRows
private theorem box11105_11_gram0_right_eq : splitChild? row11105Orientation.signs box11105_11_gram0_run0 0 0 4 5 (117295866032526) true = box11105_11_gram0_right := by decide +kernel

private def box11105_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_11_gram1_run0 : Option (Grid 12) := box11105_11_gram1_run0Rows.map Grid.ofRows
private theorem box11105_11_gram1_run0_eq : (box11105_11_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_11_gram1_run0 := by decide +kernel

private theorem box11105_11_gram1_run : box11105_11_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_11_gram1_run0 :=
  box11105_11_gram1_run0_eq

private def box11105_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram1_run0 0 0 6 10 (-117403943073857) false).map Grid.toRows)
private def box11105_11_gram1_left : Option (Grid 12) := box11105_11_gram1_leftRows.map Grid.ofRows
private theorem box11105_11_gram1_left_eq : splitChild? row11105Orientation.signs box11105_11_gram1_run0 0 0 6 10 (-117403943073857) false = box11105_11_gram1_left := by decide +kernel

private def box11105_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram1_run0 0 0 6 10 (-117403943073857) true).map Grid.toRows)
private def box11105_11_gram1_right : Option (Grid 12) := box11105_11_gram1_rightRows.map Grid.ofRows
private theorem box11105_11_gram1_right_eq : splitChild? row11105Orientation.signs box11105_11_gram1_run0 0 0 6 10 (-117403943073857) true = box11105_11_gram1_right := by decide +kernel

private def box11105_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_11_gram2_run0 : Option (Grid 12) := box11105_11_gram2_run0Rows.map Grid.ofRows
private theorem box11105_11_gram2_run0_eq : (box11105_11_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_11_gram2_run0 := by decide +kernel

private theorem box11105_11_gram2_run : box11105_11_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_11_gram2_run0 :=
  box11105_11_gram2_run0_eq

def box11105_11_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_11_gram2_checked : box11105_11_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram2_run (by decide +kernel)

private theorem box11105_11_gram3_run : box11105_11_gram1_right.bind (run row11105Orientation.signs 0 0x0) = box11105_11_gram1_right :=
  run_from_zero row11105Orientation.signs 0 box11105_11_gram1_right

private def box11105_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram1_right 0 0 4 5 (73459977477644) false).map Grid.toRows)
private def box11105_11_gram3_left : Option (Grid 12) := box11105_11_gram3_leftRows.map Grid.ofRows
private theorem box11105_11_gram3_left_eq : splitChild? row11105Orientation.signs box11105_11_gram1_right 0 0 4 5 (73459977477644) false = box11105_11_gram3_left := by decide +kernel

private def box11105_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram1_right 0 0 4 5 (73459977477644) true).map Grid.toRows)
private def box11105_11_gram3_right : Option (Grid 12) := box11105_11_gram3_rightRows.map Grid.ofRows
private theorem box11105_11_gram3_right_eq : splitChild? row11105Orientation.signs box11105_11_gram1_right 0 0 4 5 (73459977477644) true = box11105_11_gram3_right := by decide +kernel

private theorem box11105_11_gram4_run : box11105_11_gram3_left.bind (run row11105Orientation.signs 0 0x0) = box11105_11_gram3_left :=
  run_from_zero row11105Orientation.signs 0 box11105_11_gram3_left

private def box11105_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram3_left 0 0 6 10 (-85979693467454) false).map Grid.toRows)
private def box11105_11_gram4_left : Option (Grid 12) := box11105_11_gram4_leftRows.map Grid.ofRows
private theorem box11105_11_gram4_left_eq : splitChild? row11105Orientation.signs box11105_11_gram3_left 0 0 6 10 (-85979693467454) false = box11105_11_gram4_left := by decide +kernel

private def box11105_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram3_left 0 0 6 10 (-85979693467454) true).map Grid.toRows)
private def box11105_11_gram4_right : Option (Grid 12) := box11105_11_gram4_rightRows.map Grid.ofRows
private theorem box11105_11_gram4_right_eq : splitChild? row11105Orientation.signs box11105_11_gram3_left 0 0 6 10 (-85979693467454) true = box11105_11_gram4_right := by decide +kernel

private def box11105_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram4_left.bind (run row11105Orientation.signs 9 0x72b672a675a4b25497ba76ba74bab4a6a964))).map Grid.toRows)
private def box11105_11_gram5_run0 : Option (Grid 12) := box11105_11_gram5_run0Rows.map Grid.ofRows
private theorem box11105_11_gram5_run0_eq : (box11105_11_gram4_left.bind (run row11105Orientation.signs 9 0x72b672a675a4b25497ba76ba74bab4a6a964)) = box11105_11_gram5_run0 := by decide +kernel

private theorem box11105_11_gram5_run : box11105_11_gram4_left.bind (run row11105Orientation.signs 9 0x72b672a675a4b25497ba76ba74bab4a6a964) = box11105_11_gram5_run0 :=
  box11105_11_gram5_run0_eq

private def box11105_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram5_run0 0 0 4 5 (51542033200203) false).map Grid.toRows)
private def box11105_11_gram5_left : Option (Grid 12) := box11105_11_gram5_leftRows.map Grid.ofRows
private theorem box11105_11_gram5_left_eq : splitChild? row11105Orientation.signs box11105_11_gram5_run0 0 0 4 5 (51542033200203) false = box11105_11_gram5_left := by decide +kernel

private def box11105_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram5_run0 0 0 4 5 (51542033200203) true).map Grid.toRows)
private def box11105_11_gram5_right : Option (Grid 12) := box11105_11_gram5_rightRows.map Grid.ofRows
private theorem box11105_11_gram5_right_eq : splitChild? row11105Orientation.signs box11105_11_gram5_run0 0 0 4 5 (51542033200203) true = box11105_11_gram5_right := by decide +kernel

private def box11105_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram5_left.bind (run row11105Orientation.signs 32 0x97838753534293bab3a95398b3a793a6a37663946372437243212130321042762176937472544372726121303210427672542130321074ba42762176b4a595a475a47254))).map Grid.toRows)
private def box11105_11_gram6_run0 : Option (Grid 12) := box11105_11_gram6_run0Rows.map Grid.ofRows
private theorem box11105_11_gram6_run0_eq : (box11105_11_gram5_left.bind (run row11105Orientation.signs 32 0x97838753534293bab3a95398b3a793a6a37663946372437243212130321042762176937472544372726121303210427672542130321074ba42762176b4a595a475a47254)) = box11105_11_gram6_run0 := by decide +kernel

private def box11105_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram6_run0.bind (run row11105Orientation.signs 2 0x97838753))).map Grid.toRows)
private def box11105_11_gram6_run32 : Option (Grid 12) := box11105_11_gram6_run32Rows.map Grid.ofRows
private theorem box11105_11_gram6_run32_eq : (box11105_11_gram6_run0.bind (run row11105Orientation.signs 2 0x97838753)) = box11105_11_gram6_run32 := by decide +kernel

private theorem box11105_11_gram6_run : box11105_11_gram5_left.bind (run row11105Orientation.signs 34 0x97838753534293bab3a95398b3a793a6a37663946372437243212130321042762176937472544372726121303210427672542130321074ba42762176b4a595a475a47254) = box11105_11_gram6_run32 :=
  run_from_eq row11105Orientation.signs 32 2 0x97838753534293bab3a95398b3a793a6a37663946372437243212130321042762176937472544372726121303210427672542130321074ba42762176b4a595a475a47254 box11105_11_gram6_run0_eq (box11105_11_gram6_run32_eq)

def box11105_11_gram6 : Tree 12 := .close 34 0x97838753534293bab3a95398b3a793a6a37663946372437243212130321042762176937472544372726121303210427672542130321074ba42762176b4a595a475a47254
private theorem box11105_11_gram6_checked : box11105_11_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram6_run (by decide +kernel)

private def box11105_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram5_right.bind (run row11105Orientation.signs 9 0x2130321021303210213032102176725475a4))).map Grid.toRows)
private def box11105_11_gram7_run0 : Option (Grid 12) := box11105_11_gram7_run0Rows.map Grid.ofRows
private theorem box11105_11_gram7_run0_eq : (box11105_11_gram5_right.bind (run row11105Orientation.signs 9 0x2130321021303210213032102176725475a4)) = box11105_11_gram7_run0 := by decide +kernel

private theorem box11105_11_gram7_run : box11105_11_gram5_right.bind (run row11105Orientation.signs 9 0x2130321021303210213032102176725475a4) = box11105_11_gram7_run0 :=
  box11105_11_gram7_run0_eq

private def box11105_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram7_run0 0 0 6 10 (-101691818270656) false).map Grid.toRows)
private def box11105_11_gram7_left : Option (Grid 12) := box11105_11_gram7_leftRows.map Grid.ofRows
private theorem box11105_11_gram7_left_eq : splitChild? row11105Orientation.signs box11105_11_gram7_run0 0 0 6 10 (-101691818270656) false = box11105_11_gram7_left := by decide +kernel

private def box11105_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram7_run0 0 0 6 10 (-101691818270656) true).map Grid.toRows)
private def box11105_11_gram7_right : Option (Grid 12) := box11105_11_gram7_rightRows.map Grid.ofRows
private theorem box11105_11_gram7_right_eq : splitChild? row11105Orientation.signs box11105_11_gram7_run0 0 0 6 10 (-101691818270656) true = box11105_11_gram7_right := by decide +kernel

private def box11105_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram7_left.bind (run row11105Orientation.signs 32 0x7643437243212130321074ba63baa3b9b3a9a6b7b3a7b9a6b4a693a6a37642762176a96472546372754272612130321076baa6b7427621766174725476ba74bab4a672a6))).map Grid.toRows)
private def box11105_11_gram8_run0 : Option (Grid 12) := box11105_11_gram8_run0Rows.map Grid.ofRows
private theorem box11105_11_gram8_run0_eq : (box11105_11_gram7_left.bind (run row11105Orientation.signs 32 0x7643437243212130321074ba63baa3b9b3a9a6b7b3a7b9a6b4a693a6a37642762176a96472546372754272612130321076baa6b7427621766174725476ba74bab4a672a6)) = box11105_11_gram8_run0 := by decide +kernel

private def box11105_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram8_run0.bind (run row11105Orientation.signs 2 0x76434372))).map Grid.toRows)
private def box11105_11_gram8_run32 : Option (Grid 12) := box11105_11_gram8_run32Rows.map Grid.ofRows
private theorem box11105_11_gram8_run32_eq : (box11105_11_gram8_run0.bind (run row11105Orientation.signs 2 0x76434372)) = box11105_11_gram8_run32 := by decide +kernel

private theorem box11105_11_gram8_run : box11105_11_gram7_left.bind (run row11105Orientation.signs 34 0x7643437243212130321074ba63baa3b9b3a9a6b7b3a7b9a6b4a693a6a37642762176a96472546372754272612130321076baa6b7427621766174725476ba74bab4a672a6) = box11105_11_gram8_run32 :=
  run_from_eq row11105Orientation.signs 32 2 0x7643437243212130321074ba63baa3b9b3a9a6b7b3a7b9a6b4a693a6a37642762176a96472546372754272612130321076baa6b7427621766174725476ba74bab4a672a6 box11105_11_gram8_run0_eq (box11105_11_gram8_run32_eq)

def box11105_11_gram8 : Tree 12 := .close 34 0x7643437243212130321074ba63baa3b9b3a9a6b7b3a7b9a6b4a693a6a37642762176a96472546372754272612130321076baa6b7427621766174725476ba74bab4a672a6
private theorem box11105_11_gram8_checked : box11105_11_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram8_run (by decide +kernel)

private def box11105_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram7_right.bind (run row11105Orientation.signs 32 0x947676949783875375425342726143212130321093bab3a95398b3a7a376427621767254637272612130321093bab3a7a376427621767254637272612130321072a64276217675a46174725476ba74bab9a6b4a672a695a4a964))).map Grid.toRows)
private def box11105_11_gram9_run0 : Option (Grid 12) := box11105_11_gram9_run0Rows.map Grid.ofRows
private theorem box11105_11_gram9_run0_eq : (box11105_11_gram7_right.bind (run row11105Orientation.signs 32 0x947676949783875375425342726143212130321093bab3a95398b3a7a376427621767254637272612130321093bab3a7a376427621767254637272612130321072a64276217675a46174725476ba74bab9a6b4a672a695a4a964)) = box11105_11_gram9_run0 := by decide +kernel

private def box11105_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram9_run0.bind (run row11105Orientation.signs 13 0x947676949783875375425342726143212130321093bab3a95398))).map Grid.toRows)
private def box11105_11_gram9_run32 : Option (Grid 12) := box11105_11_gram9_run32Rows.map Grid.ofRows
private theorem box11105_11_gram9_run32_eq : (box11105_11_gram9_run0.bind (run row11105Orientation.signs 13 0x947676949783875375425342726143212130321093bab3a95398)) = box11105_11_gram9_run32 := by decide +kernel

private theorem box11105_11_gram9_run : box11105_11_gram7_right.bind (run row11105Orientation.signs 45 0x947676949783875375425342726143212130321093bab3a95398b3a7a376427621767254637272612130321093bab3a7a376427621767254637272612130321072a64276217675a46174725476ba74bab9a6b4a672a695a4a964) = box11105_11_gram9_run32 :=
  run_from_eq row11105Orientation.signs 32 13 0x947676949783875375425342726143212130321093bab3a95398b3a7a376427621767254637272612130321093bab3a7a376427621767254637272612130321072a64276217675a46174725476ba74bab9a6b4a672a695a4a964 box11105_11_gram9_run0_eq (box11105_11_gram9_run32_eq)

def box11105_11_gram9 : Tree 12 := .close 45 0x947676949783875375425342726143212130321093bab3a95398b3a7a376427621767254637272612130321093bab3a7a376427621767254637272612130321072a64276217675a46174725476ba74bab9a6b4a672a695a4a964
private theorem box11105_11_gram9_checked : box11105_11_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11105_11_gram9_run (by decide +kernel)

def box11105_11_gram7 : Tree 12 := .split 9 0x2130321021303210213032102176725475a4 6 10 (-101691818270656) box11105_11_gram8 box11105_11_gram9
private theorem box11105_11_gram7_checked : box11105_11_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11105_11_gram7_run box11105_11_gram7_left_eq box11105_11_gram7_right_eq box11105_11_gram8_checked box11105_11_gram9_checked

def box11105_11_gram5 : Tree 12 := .split 9 0x72b672a675a4b25497ba76ba74bab4a6a964 4 5 (51542033200203) box11105_11_gram6 box11105_11_gram7
private theorem box11105_11_gram5_checked : box11105_11_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_11_gram5_run box11105_11_gram5_left_eq box11105_11_gram5_right_eq box11105_11_gram6_checked box11105_11_gram7_checked

private def box11105_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram4_right.bind (run row11105Orientation.signs 13 0xa674a174a964976476ba74ba72b6b4a675a4a674b25474bab4a6))).map Grid.toRows)
private def box11105_11_gram10_run0 : Option (Grid 12) := box11105_11_gram10_run0Rows.map Grid.ofRows
private theorem box11105_11_gram10_run0_eq : (box11105_11_gram4_right.bind (run row11105Orientation.signs 13 0xa674a174a964976476ba74ba72b6b4a675a4a674b25474bab4a6)) = box11105_11_gram10_run0 := by decide +kernel

private theorem box11105_11_gram10_run : box11105_11_gram4_right.bind (run row11105Orientation.signs 13 0xa674a174a964976476ba74ba72b6b4a675a4a674b25474bab4a6) = box11105_11_gram10_run0 :=
  box11105_11_gram10_run0_eq

private def box11105_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram10_run0 0 0 4 5 (51542033200203) false).map Grid.toRows)
private def box11105_11_gram10_left : Option (Grid 12) := box11105_11_gram10_leftRows.map Grid.ofRows
private theorem box11105_11_gram10_left_eq : splitChild? row11105Orientation.signs box11105_11_gram10_run0 0 0 4 5 (51542033200203) false = box11105_11_gram10_left := by decide +kernel

private def box11105_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram10_run0 0 0 4 5 (51542033200203) true).map Grid.toRows)
private def box11105_11_gram10_right : Option (Grid 12) := box11105_11_gram10_rightRows.map Grid.ofRows
private theorem box11105_11_gram10_right_eq : splitChild? row11105Orientation.signs box11105_11_gram10_run0 0 0 4 5 (51542033200203) true = box11105_11_gram10_right := by decide +kernel

private def box11105_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram10_left.bind (run row11105Orientation.signs 32 0x97838753534243212130321093bab3a95398a3764276217663944372726193bab3a7a37663947254637243724321213032104276217693747254726121304310321042762176725421303210217695a475a47254))).map Grid.toRows)
private def box11105_11_gram11_run0 : Option (Grid 12) := box11105_11_gram11_run0Rows.map Grid.ofRows
private theorem box11105_11_gram11_run0_eq : (box11105_11_gram10_left.bind (run row11105Orientation.signs 32 0x97838753534243212130321093bab3a95398a3764276217663944372726193bab3a7a37663947254637243724321213032104276217693747254726121304310321042762176725421303210217695a475a47254)) = box11105_11_gram11_run0 := by decide +kernel

private def box11105_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram11_run0.bind (run row11105Orientation.signs 10 0x97838753534243212130321093bab3a95398a376))).map Grid.toRows)
private def box11105_11_gram11_run32 : Option (Grid 12) := box11105_11_gram11_run32Rows.map Grid.ofRows
private theorem box11105_11_gram11_run32_eq : (box11105_11_gram11_run0.bind (run row11105Orientation.signs 10 0x97838753534243212130321093bab3a95398a376)) = box11105_11_gram11_run32 := by decide +kernel

private theorem box11105_11_gram11_run : box11105_11_gram10_left.bind (run row11105Orientation.signs 42 0x97838753534243212130321093bab3a95398a3764276217663944372726193bab3a7a37663947254637243724321213032104276217693747254726121304310321042762176725421303210217695a475a47254) = box11105_11_gram11_run32 :=
  run_from_eq row11105Orientation.signs 32 10 0x97838753534243212130321093bab3a95398a3764276217663944372726193bab3a7a37663947254637243724321213032104276217693747254726121304310321042762176725421303210217695a475a47254 box11105_11_gram11_run0_eq (box11105_11_gram11_run32_eq)

def box11105_11_gram11 : Tree 12 := .close 42 0x97838753534243212130321093bab3a95398a3764276217663944372726193bab3a7a37663947254637243724321213032104276217693747254726121304310321042762176725421303210217695a475a47254
private theorem box11105_11_gram11_checked : box11105_11_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram11_run (by decide +kernel)

private def box11105_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram10_right.bind (run row11105Orientation.signs 10 0x2130321021303210213032102176725475a4a254))).map Grid.toRows)
private def box11105_11_gram12_run0 : Option (Grid 12) := box11105_11_gram12_run0Rows.map Grid.ofRows
private theorem box11105_11_gram12_run0_eq : (box11105_11_gram10_right.bind (run row11105Orientation.signs 10 0x2130321021303210213032102176725475a4a254)) = box11105_11_gram12_run0 := by decide +kernel

private theorem box11105_11_gram12_run : box11105_11_gram10_right.bind (run row11105Orientation.signs 10 0x2130321021303210213032102176725475a4a254) = box11105_11_gram12_run0 :=
  box11105_11_gram12_run0_eq

private def box11105_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram12_run0 0 0 6 10 (-73061939484376) false).map Grid.toRows)
private def box11105_11_gram12_left : Option (Grid 12) := box11105_11_gram12_leftRows.map Grid.ofRows
private theorem box11105_11_gram12_left_eq : splitChild? row11105Orientation.signs box11105_11_gram12_run0 0 0 6 10 (-73061939484376) false = box11105_11_gram12_left := by decide +kernel

private def box11105_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram12_run0 0 0 6 10 (-73061939484376) true).map Grid.toRows)
private def box11105_11_gram12_right : Option (Grid 12) := box11105_11_gram12_rightRows.map Grid.ofRows
private theorem box11105_11_gram12_right_eq : splitChild? row11105Orientation.signs box11105_11_gram12_run0 0 0 6 10 (-73061939484376) true = box11105_11_gram12_right := by decide +kernel

private def box11105_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram12_left.bind (run row11105Orientation.signs 21 0x743243212130321072a642962176a254927393727241213032104276217693a297ba76ba92a672a6a964))).map Grid.toRows)
private def box11105_11_gram13_run0 : Option (Grid 12) := box11105_11_gram13_run0Rows.map Grid.ofRows
private theorem box11105_11_gram13_run0_eq : (box11105_11_gram12_left.bind (run row11105Orientation.signs 21 0x743243212130321072a642962176a254927393727241213032104276217693a297ba76ba92a672a6a964)) = box11105_11_gram13_run0 := by decide +kernel

private theorem box11105_11_gram13_run : box11105_11_gram12_left.bind (run row11105Orientation.signs 21 0x743243212130321072a642962176a254927393727241213032104276217693a297ba76ba92a672a6a964) = box11105_11_gram13_run0 :=
  box11105_11_gram13_run0_eq

def box11105_11_gram13 : Tree 12 := .close 21 0x743243212130321072a642962176a254927393727241213032104276217693a297ba76ba92a672a6a964
private theorem box11105_11_gram13_checked : box11105_11_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram13_run (by decide +kernel)

private def box11105_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram12_right.bind (run row11105Orientation.signs 15 0x87a3a8938793a372937272612130321097ba92a672a6217676a461a4a964))).map Grid.toRows)
private def box11105_11_gram14_run0 : Option (Grid 12) := box11105_11_gram14_run0Rows.map Grid.ofRows
private theorem box11105_11_gram14_run0_eq : (box11105_11_gram12_right.bind (run row11105Orientation.signs 15 0x87a3a8938793a372937272612130321097ba92a672a6217676a461a4a964)) = box11105_11_gram14_run0 := by decide +kernel

private theorem box11105_11_gram14_run : box11105_11_gram12_right.bind (run row11105Orientation.signs 15 0x87a3a8938793a372937272612130321097ba92a672a6217676a461a4a964) = box11105_11_gram14_run0 :=
  box11105_11_gram14_run0_eq

def box11105_11_gram14 : Tree 12 := .close 15 0x87a3a8938793a372937272612130321097ba92a672a6217676a461a4a964
private theorem box11105_11_gram14_checked : box11105_11_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box11105_11_gram14_run (by decide +kernel)

def box11105_11_gram12 : Tree 12 := .split 10 0x2130321021303210213032102176725475a4a254 6 10 (-73061939484376) box11105_11_gram13 box11105_11_gram14
private theorem box11105_11_gram12_checked : box11105_11_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11105_11_gram12_run box11105_11_gram12_left_eq box11105_11_gram12_right_eq box11105_11_gram13_checked box11105_11_gram14_checked

def box11105_11_gram10 : Tree 12 := .split 13 0xa674a174a964976476ba74ba72b6b4a675a4a674b25474bab4a6 4 5 (51542033200203) box11105_11_gram11 box11105_11_gram12
private theorem box11105_11_gram10_checked : box11105_11_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_11_gram10_run box11105_11_gram10_left_eq box11105_11_gram10_right_eq box11105_11_gram11_checked box11105_11_gram12_checked

def box11105_11_gram4 : Tree 12 := .split 0 0x0 6 10 (-85979693467454) box11105_11_gram5 box11105_11_gram10
private theorem box11105_11_gram4_checked : box11105_11_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_11_gram4_run box11105_11_gram4_left_eq box11105_11_gram4_right_eq box11105_11_gram5_checked box11105_11_gram10_checked

private def box11105_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram3_right.bind (run row11105Orientation.signs 1 0x8254))).map Grid.toRows)
private def box11105_11_gram15_run0 : Option (Grid 12) := box11105_11_gram15_run0Rows.map Grid.ofRows
private theorem box11105_11_gram15_run0_eq : (box11105_11_gram3_right.bind (run row11105Orientation.signs 1 0x8254)) = box11105_11_gram15_run0 := by decide +kernel

private theorem box11105_11_gram15_run : box11105_11_gram3_right.bind (run row11105Orientation.signs 1 0x8254) = box11105_11_gram15_run0 :=
  box11105_11_gram15_run0_eq

private def box11105_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram15_run0 0 0 6 10 (-85979693467454) false).map Grid.toRows)
private def box11105_11_gram15_left : Option (Grid 12) := box11105_11_gram15_leftRows.map Grid.ofRows
private theorem box11105_11_gram15_left_eq : splitChild? row11105Orientation.signs box11105_11_gram15_run0 0 0 6 10 (-85979693467454) false = box11105_11_gram15_left := by decide +kernel

private def box11105_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram15_run0 0 0 6 10 (-85979693467454) true).map Grid.toRows)
private def box11105_11_gram15_right : Option (Grid 12) := box11105_11_gram15_rightRows.map Grid.ofRows
private theorem box11105_11_gram15_right_eq : splitChild? row11105Orientation.signs box11105_11_gram15_run0 0 0 6 10 (-85979693467454) true = box11105_11_gram15_right := by decide +kernel

private def box11105_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram15_left.bind (run row11105Orientation.signs 5 0x75a9a17697ba76baa964))).map Grid.toRows)
private def box11105_11_gram16_run0 : Option (Grid 12) := box11105_11_gram16_run0Rows.map Grid.ofRows
private theorem box11105_11_gram16_run0_eq : (box11105_11_gram15_left.bind (run row11105Orientation.signs 5 0x75a9a17697ba76baa964)) = box11105_11_gram16_run0 := by decide +kernel

private theorem box11105_11_gram16_run : box11105_11_gram15_left.bind (run row11105Orientation.signs 5 0x75a9a17697ba76baa964) = box11105_11_gram16_run0 :=
  box11105_11_gram16_run0_eq

private def box11105_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram16_run0 0 0 4 5 (95377921755085) false).map Grid.toRows)
private def box11105_11_gram16_left : Option (Grid 12) := box11105_11_gram16_leftRows.map Grid.ofRows
private theorem box11105_11_gram16_left_eq : splitChild? row11105Orientation.signs box11105_11_gram16_run0 0 0 4 5 (95377921755085) false = box11105_11_gram16_left := by decide +kernel

private def box11105_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram16_run0 0 0 4 5 (95377921755085) true).map Grid.toRows)
private def box11105_11_gram16_right : Option (Grid 12) := box11105_11_gram16_rightRows.map Grid.ofRows
private theorem box11105_11_gram16_right_eq : splitChild? row11105Orientation.signs box11105_11_gram16_run0 0 0 4 5 (95377921755085) true = box11105_11_gram16_right := by decide +kernel

private def box11105_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram16_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_11_gram17_run0 : Option (Grid 12) := box11105_11_gram17_run0Rows.map Grid.ofRows
private theorem box11105_11_gram17_run0_eq : (box11105_11_gram16_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_11_gram17_run0 := by decide +kernel

private theorem box11105_11_gram17_run : box11105_11_gram16_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_11_gram17_run0 :=
  box11105_11_gram17_run0_eq

private def box11105_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram17_run0 0 0 6 10 (-101691818270656) false).map Grid.toRows)
private def box11105_11_gram17_left : Option (Grid 12) := box11105_11_gram17_leftRows.map Grid.ofRows
private theorem box11105_11_gram17_left_eq : splitChild? row11105Orientation.signs box11105_11_gram17_run0 0 0 6 10 (-101691818270656) false = box11105_11_gram17_left := by decide +kernel

private def box11105_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram17_run0 0 0 6 10 (-101691818270656) true).map Grid.toRows)
private def box11105_11_gram17_right : Option (Grid 12) := box11105_11_gram17_rightRows.map Grid.ofRows
private theorem box11105_11_gram17_right_eq : splitChild? row11105Orientation.signs box11105_11_gram17_run0 0 0 6 10 (-101691818270656) true = box11105_11_gram17_right := by decide +kernel

private def box11105_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram17_left.bind (run row11105Orientation.signs 32 0x9873874272612130321097ba76ba74ba93ba84a9b3a9a6b7b3a742b6b9a6b4a6a376b27621766174a964b2547254637272612130321076ba74baa6b763b7b3a742b6b4a621767254a36176baa6b763b772b672a6a17675a46174b25476ba74bab4a6b2a6))).map Grid.toRows)
private def box11105_11_gram18_run0 : Option (Grid 12) := box11105_11_gram18_run0Rows.map Grid.ofRows
private theorem box11105_11_gram18_run0_eq : (box11105_11_gram17_left.bind (run row11105Orientation.signs 32 0x9873874272612130321097ba76ba74ba93ba84a9b3a9a6b7b3a742b6b9a6b4a6a376b27621766174a964b2547254637272612130321076ba74baa6b763b7b3a742b6b4a621767254a36176baa6b763b772b672a6a17675a46174b25476ba74bab4a6b2a6)) = box11105_11_gram18_run0 := by decide +kernel

private def box11105_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram18_run0.bind (run row11105Orientation.signs 18 0x9873874272612130321097ba76ba74ba93ba84a9b3a9a6b7b3a742b6b9a6b4a6a376b276))).map Grid.toRows)
private def box11105_11_gram18_run32 : Option (Grid 12) := box11105_11_gram18_run32Rows.map Grid.ofRows
private theorem box11105_11_gram18_run32_eq : (box11105_11_gram18_run0.bind (run row11105Orientation.signs 18 0x9873874272612130321097ba76ba74ba93ba84a9b3a9a6b7b3a742b6b9a6b4a6a376b276)) = box11105_11_gram18_run32 := by decide +kernel

private theorem box11105_11_gram18_run : box11105_11_gram17_left.bind (run row11105Orientation.signs 50 0x9873874272612130321097ba76ba74ba93ba84a9b3a9a6b7b3a742b6b9a6b4a6a376b27621766174a964b2547254637272612130321076ba74baa6b763b7b3a742b6b4a621767254a36176baa6b763b772b672a6a17675a46174b25476ba74bab4a6b2a6) = box11105_11_gram18_run32 :=
  run_from_eq row11105Orientation.signs 32 18 0x9873874272612130321097ba76ba74ba93ba84a9b3a9a6b7b3a742b6b9a6b4a6a376b27621766174a964b2547254637272612130321076ba74baa6b763b7b3a742b6b4a621767254a36176baa6b763b772b672a6a17675a46174b25476ba74bab4a6b2a6 box11105_11_gram18_run0_eq (box11105_11_gram18_run32_eq)

def box11105_11_gram18 : Tree 12 := .close 50 0x9873874272612130321097ba76ba74ba93ba84a9b3a9a6b7b3a742b6b9a6b4a6a376b27621766174a964b2547254637272612130321076ba74baa6b763b7b3a742b6b4a621767254a36176baa6b763b772b672a6a17675a46174b25476ba74bab4a6b2a6
private theorem box11105_11_gram18_checked : box11105_11_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram18_run (by decide +kernel)

private def box11105_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram17_right.bind (run row11105Orientation.signs 32 0x107371437043437271427042403143212130321072a642762176a254437272612130321072a642762176a25472542130321042762176725472a672a575a4617476ba74bab4a6))).map Grid.toRows)
private def box11105_11_gram19_run0 : Option (Grid 12) := box11105_11_gram19_run0Rows.map Grid.ofRows
private theorem box11105_11_gram19_run0_eq : (box11105_11_gram17_right.bind (run row11105Orientation.signs 32 0x107371437043437271427042403143212130321072a642762176a254437272612130321072a642762176a25472542130321042762176725472a672a575a4617476ba74bab4a6)) = box11105_11_gram19_run0 := by decide +kernel

private def box11105_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram19_run0.bind (run row11105Orientation.signs 3 0x107371437043))).map Grid.toRows)
private def box11105_11_gram19_run32 : Option (Grid 12) := box11105_11_gram19_run32Rows.map Grid.ofRows
private theorem box11105_11_gram19_run32_eq : (box11105_11_gram19_run0.bind (run row11105Orientation.signs 3 0x107371437043)) = box11105_11_gram19_run32 := by decide +kernel

private theorem box11105_11_gram19_run : box11105_11_gram17_right.bind (run row11105Orientation.signs 35 0x107371437043437271427042403143212130321072a642762176a254437272612130321072a642762176a25472542130321042762176725472a672a575a4617476ba74bab4a6) = box11105_11_gram19_run32 :=
  run_from_eq row11105Orientation.signs 32 3 0x107371437043437271427042403143212130321072a642762176a254437272612130321072a642762176a25472542130321042762176725472a672a575a4617476ba74bab4a6 box11105_11_gram19_run0_eq (box11105_11_gram19_run32_eq)

def box11105_11_gram19 : Tree 12 := .close 35 0x107371437043437271427042403143212130321072a642762176a254437272612130321072a642762176a25472542130321042762176725472a672a575a4617476ba74bab4a6
private theorem box11105_11_gram19_checked : box11105_11_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box11105_11_gram19_run (by decide +kernel)

def box11105_11_gram17 : Tree 12 := .split 1 0xa254 6 10 (-101691818270656) box11105_11_gram18 box11105_11_gram19
private theorem box11105_11_gram17_checked : box11105_11_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box11105_11_gram17_run box11105_11_gram17_left_eq box11105_11_gram17_right_eq box11105_11_gram18_checked box11105_11_gram19_checked

private def box11105_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram16_right.bind (run row11105Orientation.signs 9 0x93b5869484528152534242a595a451a48254))).map Grid.toRows)
private def box11105_11_gram20_run0 : Option (Grid 12) := box11105_11_gram20_run0Rows.map Grid.ofRows
private theorem box11105_11_gram20_run0_eq : (box11105_11_gram16_right.bind (run row11105Orientation.signs 9 0x93b5869484528152534242a595a451a48254)) = box11105_11_gram20_run0 := by decide +kernel

private theorem box11105_11_gram20_run : box11105_11_gram16_right.bind (run row11105Orientation.signs 9 0x93b5869484528152534242a595a451a48254) = box11105_11_gram20_run0 :=
  box11105_11_gram20_run0_eq

private def box11105_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram20_run0 0 0 6 10 (-101691818270656) false).map Grid.toRows)
private def box11105_11_gram20_left : Option (Grid 12) := box11105_11_gram20_leftRows.map Grid.ofRows
private theorem box11105_11_gram20_left_eq : splitChild? row11105Orientation.signs box11105_11_gram20_run0 0 0 6 10 (-101691818270656) false = box11105_11_gram20_left := by decide +kernel

private def box11105_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram20_run0 0 0 6 10 (-101691818270656) true).map Grid.toRows)
private def box11105_11_gram20_right : Option (Grid 12) := box11105_11_gram20_rightRows.map Grid.ofRows
private theorem box11105_11_gram20_right_eq : splitChild? row11105Orientation.signs box11105_11_gram20_run0 0 0 6 10 (-101691818270656) true = box11105_11_gram20_right := by decide +kernel

private def box11105_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram20_left.bind (run row11105Orientation.signs 18 0x9783876176ba93baa6b7a3b7b3a7b3956174976476ba74baa3b7b9a6b4a6b39595a4a964))).map Grid.toRows)
private def box11105_11_gram21_run0 : Option (Grid 12) := box11105_11_gram21_run0Rows.map Grid.ofRows
private theorem box11105_11_gram21_run0_eq : (box11105_11_gram20_left.bind (run row11105Orientation.signs 18 0x9783876176ba93baa6b7a3b7b3a7b3956174976476ba74baa3b7b9a6b4a6b39595a4a964)) = box11105_11_gram21_run0 := by decide +kernel

private theorem box11105_11_gram21_run : box11105_11_gram20_left.bind (run row11105Orientation.signs 18 0x9783876176ba93baa6b7a3b7b3a7b3956174976476ba74baa3b7b9a6b4a6b39595a4a964) = box11105_11_gram21_run0 :=
  box11105_11_gram21_run0_eq

def box11105_11_gram21 : Tree 12 := .close 18 0x9783876176ba93baa6b7a3b7b3a7b3956174976476ba74baa3b7b9a6b4a6b39595a4a964
private theorem box11105_11_gram21_checked : box11105_11_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram21_run (by decide +kernel)

private def box11105_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram20_right.bind (run row11105Orientation.signs 28 0x9783876193bab3a9a3b7b3a781b5b3959375b5a475a4b1a451a4b854865497ba76ba74bab8a9a3b7b9a6b4a6a17693b5b39595a465a4a964))).map Grid.toRows)
private def box11105_11_gram22_run0 : Option (Grid 12) := box11105_11_gram22_run0Rows.map Grid.ofRows
private theorem box11105_11_gram22_run0_eq : (box11105_11_gram20_right.bind (run row11105Orientation.signs 28 0x9783876193bab3a9a3b7b3a781b5b3959375b5a475a4b1a451a4b854865497ba76ba74bab8a9a3b7b9a6b4a6a17693b5b39595a465a4a964)) = box11105_11_gram22_run0 := by decide +kernel

private theorem box11105_11_gram22_run : box11105_11_gram20_right.bind (run row11105Orientation.signs 28 0x9783876193bab3a9a3b7b3a781b5b3959375b5a475a4b1a451a4b854865497ba76ba74bab8a9a3b7b9a6b4a6a17693b5b39595a465a4a964) = box11105_11_gram22_run0 :=
  box11105_11_gram22_run0_eq

def box11105_11_gram22 : Tree 12 := .close 28 0x9783876193bab3a9a3b7b3a781b5b3959375b5a475a4b1a451a4b854865497ba76ba74bab8a9a3b7b9a6b4a6a17693b5b39595a465a4a964
private theorem box11105_11_gram22_checked : box11105_11_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box11105_11_gram22_run (by decide +kernel)

def box11105_11_gram20 : Tree 12 := .split 9 0x93b5869484528152534242a595a451a48254 6 10 (-101691818270656) box11105_11_gram21 box11105_11_gram22
private theorem box11105_11_gram20_checked : box11105_11_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box11105_11_gram20_run box11105_11_gram20_left_eq box11105_11_gram20_right_eq box11105_11_gram21_checked box11105_11_gram22_checked

def box11105_11_gram16 : Tree 12 := .split 5 0x75a9a17697ba76baa964 4 5 (95377921755085) box11105_11_gram17 box11105_11_gram20
private theorem box11105_11_gram16_checked : box11105_11_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box11105_11_gram16_run box11105_11_gram16_left_eq box11105_11_gram16_right_eq box11105_11_gram17_checked box11105_11_gram20_checked

private def box11105_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram15_right.bind (run row11105Orientation.signs 18 0x75a965a497ba76ba74bab8a9b9a6b4a6b1a4a674a174a96474bab4a6a67474bab4a6a164))).map Grid.toRows)
private def box11105_11_gram23_run0 : Option (Grid 12) := box11105_11_gram23_run0Rows.map Grid.ofRows
private theorem box11105_11_gram23_run0_eq : (box11105_11_gram15_right.bind (run row11105Orientation.signs 18 0x75a965a497ba76ba74bab8a9b9a6b4a6b1a4a674a174a96474bab4a6a67474bab4a6a164)) = box11105_11_gram23_run0 := by decide +kernel

private theorem box11105_11_gram23_run : box11105_11_gram15_right.bind (run row11105Orientation.signs 18 0x75a965a497ba76ba74bab8a9b9a6b4a6b1a4a674a174a96474bab4a6a67474bab4a6a164) = box11105_11_gram23_run0 :=
  box11105_11_gram23_run0_eq

private def box11105_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram23_run0 0 0 4 5 (95377921755085) false).map Grid.toRows)
private def box11105_11_gram23_left : Option (Grid 12) := box11105_11_gram23_leftRows.map Grid.ofRows
private theorem box11105_11_gram23_left_eq : splitChild? row11105Orientation.signs box11105_11_gram23_run0 0 0 4 5 (95377921755085) false = box11105_11_gram23_left := by decide +kernel

private def box11105_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_11_gram23_run0 0 0 4 5 (95377921755085) true).map Grid.toRows)
private def box11105_11_gram23_right : Option (Grid 12) := box11105_11_gram23_rightRows.map Grid.ofRows
private theorem box11105_11_gram23_right_eq : splitChild? row11105Orientation.signs box11105_11_gram23_run0 0 0 4 5 (95377921755085) true = box11105_11_gram23_right := by decide +kernel

private def box11105_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram23_left.bind (run row11105Orientation.signs 30 0x743243212130321072a6a29642962176a2549273937293427241432121304310321092a6427621762130321072a672542130321021a672a575a4a254))).map Grid.toRows)
private def box11105_11_gram24_run0 : Option (Grid 12) := box11105_11_gram24_run0Rows.map Grid.ofRows
private theorem box11105_11_gram24_run0_eq : (box11105_11_gram23_left.bind (run row11105Orientation.signs 30 0x743243212130321072a6a29642962176a2549273937293427241432121304310321092a6427621762130321072a672542130321021a672a575a4a254)) = box11105_11_gram24_run0 := by decide +kernel

private theorem box11105_11_gram24_run : box11105_11_gram23_left.bind (run row11105Orientation.signs 30 0x743243212130321072a6a29642962176a2549273937293427241432121304310321092a6427621762130321072a672542130321021a672a575a4a254) = box11105_11_gram24_run0 :=
  box11105_11_gram24_run0_eq

def box11105_11_gram24 : Tree 12 := .close 30 0x743243212130321072a6a29642962176a2549273937293427241432121304310321092a6427621762130321072a672542130321021a672a575a4a254
private theorem box11105_11_gram24_checked : box11105_11_gram24.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box11105_11_gram24_run (by decide +kernel)

private def box11105_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram23_right.bind (run row11105Orientation.signs 18 0xb496b976b47676949783876193b581b5b375b5a495a475a451a48694b854865484525342))).map Grid.toRows)
private def box11105_11_gram25_run0 : Option (Grid 12) := box11105_11_gram25_run0Rows.map Grid.ofRows
private theorem box11105_11_gram25_run0_eq : (box11105_11_gram23_right.bind (run row11105Orientation.signs 18 0xb496b976b47676949783876193b581b5b375b5a495a475a451a48694b854865484525342)) = box11105_11_gram25_run0 := by decide +kernel

private theorem box11105_11_gram25_run : box11105_11_gram23_right.bind (run row11105Orientation.signs 18 0xb496b976b47676949783876193b581b5b375b5a495a475a451a48694b854865484525342) = box11105_11_gram25_run0 :=
  box11105_11_gram25_run0_eq

def box11105_11_gram25 : Tree 12 := .close 18 0xb496b976b47676949783876193b581b5b375b5a495a475a451a48694b854865484525342
private theorem box11105_11_gram25_checked : box11105_11_gram25.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box11105_11_gram25_run (by decide +kernel)

def box11105_11_gram23 : Tree 12 := .split 18 0x75a965a497ba76ba74bab8a9b9a6b4a6b1a4a674a174a96474bab4a6a67474bab4a6a164 4 5 (95377921755085) box11105_11_gram24 box11105_11_gram25
private theorem box11105_11_gram23_checked : box11105_11_gram23.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box11105_11_gram23_run box11105_11_gram23_left_eq box11105_11_gram23_right_eq box11105_11_gram24_checked box11105_11_gram25_checked

def box11105_11_gram15 : Tree 12 := .split 1 0x8254 6 10 (-85979693467454) box11105_11_gram16 box11105_11_gram23
private theorem box11105_11_gram15_checked : box11105_11_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_11_gram15_run box11105_11_gram15_left_eq box11105_11_gram15_right_eq box11105_11_gram16_checked box11105_11_gram23_checked

def box11105_11_gram3 : Tree 12 := .split 0 0x0 4 5 (73459977477644) box11105_11_gram4 box11105_11_gram15
private theorem box11105_11_gram3_checked : box11105_11_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_11_gram3_run box11105_11_gram3_left_eq box11105_11_gram3_right_eq box11105_11_gram4_checked box11105_11_gram15_checked

def box11105_11_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-117403943073857) box11105_11_gram2 box11105_11_gram3
private theorem box11105_11_gram1_checked : box11105_11_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_11_gram1_run box11105_11_gram1_left_eq box11105_11_gram1_right_eq box11105_11_gram2_checked box11105_11_gram3_checked

private def box11105_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram0_right.bind (run row11105Orientation.signs 32 0x9783874272412130321097ba93baa9b7a3b7b9a7b3a7b395729492749783874272412130321093baa3b7b3a7b395954221303210a3b7b3959564926472642164845265425342549693b542a595a4825465425342))).map Grid.toRows)
private def box11105_11_gram26_run0 : Option (Grid 12) := box11105_11_gram26_run0Rows.map Grid.ofRows
private theorem box11105_11_gram26_run0_eq : (box11105_11_gram0_right.bind (run row11105Orientation.signs 32 0x9783874272412130321097ba93baa9b7a3b7b9a7b3a7b395729492749783874272412130321093baa3b7b3a7b395954221303210a3b7b3959564926472642164845265425342549693b542a595a4825465425342)) = box11105_11_gram26_run0 := by decide +kernel

private def box11105_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_11_gram26_run0.bind (run row11105Orientation.signs 10 0x9783874272412130321097ba93baa9b7a3b7b9a7))).map Grid.toRows)
private def box11105_11_gram26_run32 : Option (Grid 12) := box11105_11_gram26_run32Rows.map Grid.ofRows
private theorem box11105_11_gram26_run32_eq : (box11105_11_gram26_run0.bind (run row11105Orientation.signs 10 0x9783874272412130321097ba93baa9b7a3b7b9a7)) = box11105_11_gram26_run32 := by decide +kernel

private theorem box11105_11_gram26_run : box11105_11_gram0_right.bind (run row11105Orientation.signs 42 0x9783874272412130321097ba93baa9b7a3b7b9a7b3a7b395729492749783874272412130321093baa3b7b3a7b395954221303210a3b7b3959564926472642164845265425342549693b542a595a4825465425342) = box11105_11_gram26_run32 :=
  run_from_eq row11105Orientation.signs 32 10 0x9783874272412130321097ba93baa9b7a3b7b9a7b3a7b395729492749783874272412130321093baa3b7b3a7b395954221303210a3b7b3959564926472642164845265425342549693b542a595a4825465425342 box11105_11_gram26_run0_eq (box11105_11_gram26_run32_eq)

def box11105_11_gram26 : Tree 12 := .close 42 0x9783874272412130321097ba93baa9b7a3b7b9a7b3a7b395729492749783874272412130321093baa3b7b3a7b395954221303210a3b7b3959564926472642164845265425342549693b542a595a4825465425342
private theorem box11105_11_gram26_checked : box11105_11_gram26.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_11_gram26_run (by decide +kernel)

def box11105_11_gram0 : Tree 12 := .split 10 0xb3a72140a3b7b3a7402197baa3b797a472a4a674 4 5 (117295866032526) box11105_11_gram1 box11105_11_gram26
private theorem box11105_11_gram0_checked : box11105_11_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_11_start = true :=
  Tree.checkToFrom_split_eq box11105_11_gram0_run box11105_11_gram0_left_eq box11105_11_gram0_right_eq box11105_11_gram1_checked box11105_11_gram26_checked

def box11105_11 : CoherenceTree 12 := .box box11105_11_gram0

theorem box11105_11_checked : box11105_11.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11105_11_gram0)
    box11105_11_start_eq box11105_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
