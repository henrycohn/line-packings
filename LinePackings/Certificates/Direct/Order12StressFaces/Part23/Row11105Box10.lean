module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11105_10_start : Option (Grid 12) := box11105_10_startRows.map Grid.ofRows
private theorem box11105_10_start_eq : (some (angleStart row11105Pattern row11105Cuts (207482242207841, 207851678114774))) = box11105_10_start := by decide +kernel

private def box11105_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_start.bind (run row11105Orientation.signs 11 0xb3a72140a3b7b3a74021a3b7b3a797a472a4a674a342))).map Grid.toRows)
private def box11105_10_gram0_run0 : Option (Grid 12) := box11105_10_gram0_run0Rows.map Grid.ofRows
private theorem box11105_10_gram0_run0_eq : (box11105_10_start.bind (run row11105Orientation.signs 11 0xb3a72140a3b7b3a74021a3b7b3a797a472a4a674a342)) = box11105_10_gram0_run0 := by decide +kernel

private theorem box11105_10_gram0_run : box11105_10_start.bind (run row11105Orientation.signs 11 0xb3a72140a3b7b3a74021a3b7b3a797a472a4a674a342) = box11105_10_gram0_run0 :=
  box11105_10_gram0_run0_eq

private def box11105_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram0_run0 0 0 4 5 (117801393450401) false).map Grid.toRows)
private def box11105_10_gram0_left : Option (Grid 12) := box11105_10_gram0_leftRows.map Grid.ofRows
private theorem box11105_10_gram0_left_eq : splitChild? row11105Orientation.signs box11105_10_gram0_run0 0 0 4 5 (117801393450401) false = box11105_10_gram0_left := by decide +kernel

private def box11105_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram0_run0 0 0 4 5 (117801393450401) true).map Grid.toRows)
private def box11105_10_gram0_right : Option (Grid 12) := box11105_10_gram0_rightRows.map Grid.ofRows
private theorem box11105_10_gram0_right_eq : splitChild? row11105Orientation.signs box11105_10_gram0_run0 0 0 4 5 (117801393450401) true = box11105_10_gram0_right := by decide +kernel

private def box11105_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_10_gram1_run0 : Option (Grid 12) := box11105_10_gram1_run0Rows.map Grid.ofRows
private theorem box11105_10_gram1_run0_eq : (box11105_10_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_10_gram1_run0 := by decide +kernel

private theorem box11105_10_gram1_run : box11105_10_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_10_gram1_run0 :=
  box11105_10_gram1_run0_eq

private def box11105_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram1_run0 0 0 6 10 (-116432206954672) false).map Grid.toRows)
private def box11105_10_gram1_left : Option (Grid 12) := box11105_10_gram1_leftRows.map Grid.ofRows
private theorem box11105_10_gram1_left_eq : splitChild? row11105Orientation.signs box11105_10_gram1_run0 0 0 6 10 (-116432206954672) false = box11105_10_gram1_left := by decide +kernel

private def box11105_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram1_run0 0 0 6 10 (-116432206954672) true).map Grid.toRows)
private def box11105_10_gram1_right : Option (Grid 12) := box11105_10_gram1_rightRows.map Grid.ofRows
private theorem box11105_10_gram1_right_eq : splitChild? row11105Orientation.signs box11105_10_gram1_run0 0 0 6 10 (-116432206954672) true = box11105_10_gram1_right := by decide +kernel

private def box11105_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_10_gram2_run0 : Option (Grid 12) := box11105_10_gram2_run0Rows.map Grid.ofRows
private theorem box11105_10_gram2_run0_eq : (box11105_10_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_10_gram2_run0 := by decide +kernel

private theorem box11105_10_gram2_run : box11105_10_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_10_gram2_run0 :=
  box11105_10_gram2_run0_eq

def box11105_10_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_10_gram2_checked : box11105_10_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram2_run (by decide +kernel)

private theorem box11105_10_gram3_run : box11105_10_gram1_right.bind (run row11105Orientation.signs 0 0x0) = box11105_10_gram1_right :=
  run_from_zero row11105Orientation.signs 0 box11105_10_gram1_right

private def box11105_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram1_right 0 0 4 5 (73199786925371) false).map Grid.toRows)
private def box11105_10_gram3_left : Option (Grid 12) := box11105_10_gram3_leftRows.map Grid.ofRows
private theorem box11105_10_gram3_left_eq : splitChild? row11105Orientation.signs box11105_10_gram1_right 0 0 4 5 (73199786925371) false = box11105_10_gram3_left := by decide +kernel

private def box11105_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram1_right 0 0 4 5 (73199786925371) true).map Grid.toRows)
private def box11105_10_gram3_right : Option (Grid 12) := box11105_10_gram3_rightRows.map Grid.ofRows
private theorem box11105_10_gram3_right_eq : splitChild? row11105Orientation.signs box11105_10_gram1_right 0 0 4 5 (73199786925371) true = box11105_10_gram3_right := by decide +kernel

private theorem box11105_10_gram4_run : box11105_10_gram3_left.bind (run row11105Orientation.signs 0 0x0) = box11105_10_gram3_left :=
  run_from_zero row11105Orientation.signs 0 box11105_10_gram3_left

private def box11105_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram3_left 0 0 6 10 (-85052935696197) false).map Grid.toRows)
private def box11105_10_gram4_left : Option (Grid 12) := box11105_10_gram4_leftRows.map Grid.ofRows
private theorem box11105_10_gram4_left_eq : splitChild? row11105Orientation.signs box11105_10_gram3_left 0 0 6 10 (-85052935696197) false = box11105_10_gram4_left := by decide +kernel

private def box11105_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram3_left 0 0 6 10 (-85052935696197) true).map Grid.toRows)
private def box11105_10_gram4_right : Option (Grid 12) := box11105_10_gram4_rightRows.map Grid.ofRows
private theorem box11105_10_gram4_right_eq : splitChild? row11105Orientation.signs box11105_10_gram3_left 0 0 6 10 (-85052935696197) true = box11105_10_gram4_right := by decide +kernel

private def box11105_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram4_left.bind (run row11105Orientation.signs 8 0x72b672a675a4b25497ba76bab4a6a964))).map Grid.toRows)
private def box11105_10_gram5_run0 : Option (Grid 12) := box11105_10_gram5_run0Rows.map Grid.ofRows
private theorem box11105_10_gram5_run0_eq : (box11105_10_gram4_left.bind (run row11105Orientation.signs 8 0x72b672a675a4b25497ba76bab4a6a964)) = box11105_10_gram5_run0 := by decide +kernel

private theorem box11105_10_gram5_run : box11105_10_gram4_left.bind (run row11105Orientation.signs 8 0x72b672a675a4b25497ba76bab4a6a964) = box11105_10_gram5_run0 :=
  box11105_10_gram5_run0_eq

private def box11105_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram5_run0 0 0 4 5 (50898983662856) false).map Grid.toRows)
private def box11105_10_gram5_left : Option (Grid 12) := box11105_10_gram5_leftRows.map Grid.ofRows
private theorem box11105_10_gram5_left_eq : splitChild? row11105Orientation.signs box11105_10_gram5_run0 0 0 4 5 (50898983662856) false = box11105_10_gram5_left := by decide +kernel

private def box11105_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram5_run0 0 0 4 5 (50898983662856) true).map Grid.toRows)
private def box11105_10_gram5_right : Option (Grid 12) := box11105_10_gram5_rightRows.map Grid.ofRows
private theorem box11105_10_gram5_right_eq : splitChild? row11105Orientation.signs box11105_10_gram5_run0 0 0 4 5 (50898983662856) true = box11105_10_gram5_right := by decide +kernel

private def box11105_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram5_left.bind (run row11105Orientation.signs 24 0x9783875393bab3a95398b3a793a6a3726372726121303210217675a4a25472542130321074ba42762176b4a595a47254))).map Grid.toRows)
private def box11105_10_gram6_run0 : Option (Grid 12) := box11105_10_gram6_run0Rows.map Grid.ofRows
private theorem box11105_10_gram6_run0_eq : (box11105_10_gram5_left.bind (run row11105Orientation.signs 24 0x9783875393bab3a95398b3a793a6a3726372726121303210217675a4a25472542130321074ba42762176b4a595a47254)) = box11105_10_gram6_run0 := by decide +kernel

private theorem box11105_10_gram6_run : box11105_10_gram5_left.bind (run row11105Orientation.signs 24 0x9783875393bab3a95398b3a793a6a3726372726121303210217675a4a25472542130321074ba42762176b4a595a47254) = box11105_10_gram6_run0 :=
  box11105_10_gram6_run0_eq

def box11105_10_gram6 : Tree 12 := .close 24 0x9783875393bab3a95398b3a793a6a3726372726121303210217675a4a25472542130321074ba42762176b4a595a47254
private theorem box11105_10_gram6_checked : box11105_10_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram6_run (by decide +kernel)

private def box11105_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram5_right.bind (run row11105Orientation.signs 7 0x2130321021303210217672548254))).map Grid.toRows)
private def box11105_10_gram7_run0 : Option (Grid 12) := box11105_10_gram7_run0Rows.map Grid.ofRows
private theorem box11105_10_gram7_run0_eq : (box11105_10_gram5_right.bind (run row11105Orientation.signs 7 0x2130321021303210217672548254)) = box11105_10_gram7_run0 := by decide +kernel

private theorem box11105_10_gram7_run : box11105_10_gram5_right.bind (run row11105Orientation.signs 7 0x2130321021303210217672548254) = box11105_10_gram7_run0 :=
  box11105_10_gram7_run0_eq

private def box11105_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram7_run0 0 0 6 10 (-100742571325435) false).map Grid.toRows)
private def box11105_10_gram7_left : Option (Grid 12) := box11105_10_gram7_leftRows.map Grid.ofRows
private theorem box11105_10_gram7_left_eq : splitChild? row11105Orientation.signs box11105_10_gram7_run0 0 0 6 10 (-100742571325435) false = box11105_10_gram7_left := by decide +kernel

private def box11105_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram7_run0 0 0 6 10 (-100742571325435) true).map Grid.toRows)
private def box11105_10_gram7_right : Option (Grid 12) := box11105_10_gram7_rightRows.map Grid.ofRows
private theorem box11105_10_gram7_right_eq : splitChild? row11105Orientation.signs box11105_10_gram7_run0 0 0 6 10 (-100742571325435) true = box11105_10_gram7_right := by decide +kernel

private def box11105_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram7_left.bind (run row11105Orientation.signs 25 0x43212130321043baa3b7b3a7b3a6a3764276217663747254637243727261432121303210427621766174725476ba74bab4a6))).map Grid.toRows)
private def box11105_10_gram8_run0 : Option (Grid 12) := box11105_10_gram8_run0Rows.map Grid.ofRows
private theorem box11105_10_gram8_run0_eq : (box11105_10_gram7_left.bind (run row11105Orientation.signs 25 0x43212130321043baa3b7b3a7b3a6a3764276217663747254637243727261432121303210427621766174725476ba74bab4a6)) = box11105_10_gram8_run0 := by decide +kernel

private theorem box11105_10_gram8_run : box11105_10_gram7_left.bind (run row11105Orientation.signs 25 0x43212130321043baa3b7b3a7b3a6a3764276217663747254637243727261432121303210427621766174725476ba74bab4a6) = box11105_10_gram8_run0 :=
  box11105_10_gram8_run0_eq

def box11105_10_gram8 : Tree 12 := .close 25 0x43212130321043baa3b7b3a7b3a6a3764276217663747254637243727261432121303210427621766174725476ba74bab4a6
private theorem box11105_10_gram8_checked : box11105_10_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram8_run (by decide +kernel)

private def box11105_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram7_right.bind (run row11105Orientation.signs 32 0x7432326143212130321063ba72a9a3b7b3a7b3a692a6a3764276217661a4619463749174a2547254a154978371636372874275425142726143212130321093bab3a963a9b3a793a691a6a376427621767254a1546372754251427261213032104276a17621766174725476ba74ba84a9b9a6b4a672a6a964))).map Grid.toRows)
private def box11105_10_gram9_run0 : Option (Grid 12) := box11105_10_gram9_run0Rows.map Grid.ofRows
private theorem box11105_10_gram9_run0_eq : (box11105_10_gram7_right.bind (run row11105Orientation.signs 32 0x7432326143212130321063ba72a9a3b7b3a7b3a692a6a3764276217661a4619463749174a2547254a154978371636372874275425142726143212130321093bab3a963a9b3a793a691a6a376427621767254a1546372754251427261213032104276a17621766174725476ba74ba84a9b9a6b4a672a6a964)) = box11105_10_gram9_run0 := by decide +kernel

private def box11105_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram9_run0.bind (run row11105Orientation.signs 28 0x7432326143212130321063ba72a9a3b7b3a7b3a692a6a3764276217661a4619463749174a2547254a1549783716363728742754251427261))).map Grid.toRows)
private def box11105_10_gram9_run32 : Option (Grid 12) := box11105_10_gram9_run32Rows.map Grid.ofRows
private theorem box11105_10_gram9_run32_eq : (box11105_10_gram9_run0.bind (run row11105Orientation.signs 28 0x7432326143212130321063ba72a9a3b7b3a7b3a692a6a3764276217661a4619463749174a2547254a1549783716363728742754251427261)) = box11105_10_gram9_run32 := by decide +kernel

private theorem box11105_10_gram9_run : box11105_10_gram7_right.bind (run row11105Orientation.signs 60 0x7432326143212130321063ba72a9a3b7b3a7b3a692a6a3764276217661a4619463749174a2547254a154978371636372874275425142726143212130321093bab3a963a9b3a793a691a6a376427621767254a1546372754251427261213032104276a17621766174725476ba74ba84a9b9a6b4a672a6a964) = box11105_10_gram9_run32 :=
  run_from_eq row11105Orientation.signs 32 28 0x7432326143212130321063ba72a9a3b7b3a7b3a692a6a3764276217661a4619463749174a2547254a154978371636372874275425142726143212130321093bab3a963a9b3a793a691a6a376427621767254a1546372754251427261213032104276a17621766174725476ba74ba84a9b9a6b4a672a6a964 box11105_10_gram9_run0_eq (box11105_10_gram9_run32_eq)

def box11105_10_gram9 : Tree 12 := .close 60 0x7432326143212130321063ba72a9a3b7b3a7b3a692a6a3764276217661a4619463749174a2547254a154978371636372874275425142726143212130321093bab3a963a9b3a793a691a6a376427621767254a1546372754251427261213032104276a17621766174725476ba74ba84a9b9a6b4a672a6a964
private theorem box11105_10_gram9_checked : box11105_10_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11105_10_gram9_run (by decide +kernel)

def box11105_10_gram7 : Tree 12 := .split 7 0x2130321021303210217672548254 6 10 (-100742571325435) box11105_10_gram8 box11105_10_gram9
private theorem box11105_10_gram7_checked : box11105_10_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11105_10_gram7_run box11105_10_gram7_left_eq box11105_10_gram7_right_eq box11105_10_gram8_checked box11105_10_gram9_checked

def box11105_10_gram5 : Tree 12 := .split 8 0x72b672a675a4b25497ba76bab4a6a964 4 5 (50898983662856) box11105_10_gram6 box11105_10_gram7
private theorem box11105_10_gram5_checked : box11105_10_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_10_gram5_run box11105_10_gram5_left_eq box11105_10_gram5_right_eq box11105_10_gram6_checked box11105_10_gram7_checked

private def box11105_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram4_right.bind (run row11105Orientation.signs 15 0x97ba76baa674a96474ba72b6b4a691a675a4b1a4a674b25474bab4a6a164))).map Grid.toRows)
private def box11105_10_gram10_run0 : Option (Grid 12) := box11105_10_gram10_run0Rows.map Grid.ofRows
private theorem box11105_10_gram10_run0_eq : (box11105_10_gram4_right.bind (run row11105Orientation.signs 15 0x97ba76baa674a96474ba72b6b4a691a675a4b1a4a674b25474bab4a6a164)) = box11105_10_gram10_run0 := by decide +kernel

private theorem box11105_10_gram10_run : box11105_10_gram4_right.bind (run row11105Orientation.signs 15 0x97ba76baa674a96474ba72b6b4a691a675a4b1a4a674b25474bab4a6a164) = box11105_10_gram10_run0 :=
  box11105_10_gram10_run0_eq

private def box11105_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram10_run0 0 0 4 5 (50898983662856) false).map Grid.toRows)
private def box11105_10_gram10_left : Option (Grid 12) := box11105_10_gram10_leftRows.map Grid.ofRows
private theorem box11105_10_gram10_left_eq : splitChild? row11105Orientation.signs box11105_10_gram10_run0 0 0 4 5 (50898983662856) false = box11105_10_gram10_left := by decide +kernel

private def box11105_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram10_run0 0 0 4 5 (50898983662856) true).map Grid.toRows)
private def box11105_10_gram10_right : Option (Grid 12) := box11105_10_gram10_rightRows.map Grid.ofRows
private theorem box11105_10_gram10_right_eq : splitChild? row11105Orientation.signs box11105_10_gram10_run0 0 0 4 5 (50898983662856) true = box11105_10_gram10_right := by decide +kernel

private def box11105_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram10_left.bind (run row11105Orientation.signs 32 0x97838753534243212130321093bab3a95398b3a793a6a37642762176639493747254637243727261432121304310321042762176725421303210217695a475a47254))).map Grid.toRows)
private def box11105_10_gram11_run0 : Option (Grid 12) := box11105_10_gram11_run0Rows.map Grid.ofRows
private theorem box11105_10_gram11_run0_eq : (box11105_10_gram10_left.bind (run row11105Orientation.signs 32 0x97838753534243212130321093bab3a95398b3a793a6a37642762176639493747254637243727261432121304310321042762176725421303210217695a475a47254)) = box11105_10_gram11_run0 := by decide +kernel

private def box11105_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram11_run0.bind (run row11105Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11105_10_gram11_run32 : Option (Grid 12) := box11105_10_gram11_run32Rows.map Grid.ofRows
private theorem box11105_10_gram11_run32_eq : (box11105_10_gram11_run0.bind (run row11105Orientation.signs 1 0x9783)) = box11105_10_gram11_run32 := by decide +kernel

private theorem box11105_10_gram11_run : box11105_10_gram10_left.bind (run row11105Orientation.signs 33 0x97838753534243212130321093bab3a95398b3a793a6a37642762176639493747254637243727261432121304310321042762176725421303210217695a475a47254) = box11105_10_gram11_run32 :=
  run_from_eq row11105Orientation.signs 32 1 0x97838753534243212130321093bab3a95398b3a793a6a37642762176639493747254637243727261432121304310321042762176725421303210217695a475a47254 box11105_10_gram11_run0_eq (box11105_10_gram11_run32_eq)

def box11105_10_gram11 : Tree 12 := .close 33 0x97838753534243212130321093bab3a95398b3a793a6a37642762176639493747254637243727261432121304310321042762176725421303210217695a475a47254
private theorem box11105_10_gram11_checked : box11105_10_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram11_run (by decide +kernel)

private def box11105_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram10_right.bind (run row11105Orientation.signs 13 0x2130321021303210637221303210b2962194725492a675a4a254))).map Grid.toRows)
private def box11105_10_gram12_run0 : Option (Grid 12) := box11105_10_gram12_run0Rows.map Grid.ofRows
private theorem box11105_10_gram12_run0_eq : (box11105_10_gram10_right.bind (run row11105Orientation.signs 13 0x2130321021303210637221303210b2962194725492a675a4a254)) = box11105_10_gram12_run0 := by decide +kernel

private theorem box11105_10_gram12_run : box11105_10_gram10_right.bind (run row11105Orientation.signs 13 0x2130321021303210637221303210b2962194725492a675a4a254) = box11105_10_gram12_run0 :=
  box11105_10_gram12_run0_eq

private def box11105_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram12_run0 0 0 6 10 (-72112678002366) false).map Grid.toRows)
private def box11105_10_gram12_left : Option (Grid 12) := box11105_10_gram12_leftRows.map Grid.ofRows
private theorem box11105_10_gram12_left_eq : splitChild? row11105Orientation.signs box11105_10_gram12_run0 0 0 6 10 (-72112678002366) false = box11105_10_gram12_left := by decide +kernel

private def box11105_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram12_run0 0 0 6 10 (-72112678002366) true).map Grid.toRows)
private def box11105_10_gram12_right : Option (Grid 12) := box11105_10_gram12_rightRows.map Grid.ofRows
private theorem box11105_10_gram12_right_eq : splitChild? row11105Orientation.signs box11105_10_gram12_run0 0 0 6 10 (-72112678002366) true = box11105_10_gram12_right := by decide +kernel

private def box11105_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram12_left.bind (run row11105Orientation.signs 15 0x743243212130321042762176726172412130321076ba42b621b6b2a672a6))).map Grid.toRows)
private def box11105_10_gram13_run0 : Option (Grid 12) := box11105_10_gram13_run0Rows.map Grid.ofRows
private theorem box11105_10_gram13_run0_eq : (box11105_10_gram12_left.bind (run row11105Orientation.signs 15 0x743243212130321042762176726172412130321076ba42b621b6b2a672a6)) = box11105_10_gram13_run0 := by decide +kernel

private theorem box11105_10_gram13_run : box11105_10_gram12_left.bind (run row11105Orientation.signs 15 0x743243212130321042762176726172412130321076ba42b621b6b2a672a6) = box11105_10_gram13_run0 :=
  box11105_10_gram13_run0_eq

def box11105_10_gram13 : Tree 12 := .close 15 0x743243212130321042762176726172412130321076ba42b621b6b2a672a6
private theorem box11105_10_gram13_checked : box11105_10_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram13_run (by decide +kernel)

private def box11105_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram12_right.bind (run row11105Orientation.signs 13 0x973272612130321097ba93baa9b6b9a692a672a6217676a4a361))).map Grid.toRows)
private def box11105_10_gram14_run0 : Option (Grid 12) := box11105_10_gram14_run0Rows.map Grid.ofRows
private theorem box11105_10_gram14_run0_eq : (box11105_10_gram12_right.bind (run row11105Orientation.signs 13 0x973272612130321097ba93baa9b6b9a692a672a6217676a4a361)) = box11105_10_gram14_run0 := by decide +kernel

private theorem box11105_10_gram14_run : box11105_10_gram12_right.bind (run row11105Orientation.signs 13 0x973272612130321097ba93baa9b6b9a692a672a6217676a4a361) = box11105_10_gram14_run0 :=
  box11105_10_gram14_run0_eq

def box11105_10_gram14 : Tree 12 := .close 13 0x973272612130321097ba93baa9b6b9a692a672a6217676a4a361
private theorem box11105_10_gram14_checked : box11105_10_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11105_10_gram14_run (by decide +kernel)

def box11105_10_gram12 : Tree 12 := .split 13 0x2130321021303210637221303210b2962194725492a675a4a254 6 10 (-72112678002366) box11105_10_gram13 box11105_10_gram14
private theorem box11105_10_gram12_checked : box11105_10_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box11105_10_gram12_run box11105_10_gram12_left_eq box11105_10_gram12_right_eq box11105_10_gram13_checked box11105_10_gram14_checked

def box11105_10_gram10 : Tree 12 := .split 15 0x97ba76baa674a96474ba72b6b4a691a675a4b1a4a674b25474bab4a6a164 4 5 (50898983662856) box11105_10_gram11 box11105_10_gram12
private theorem box11105_10_gram10_checked : box11105_10_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_10_gram10_run box11105_10_gram10_left_eq box11105_10_gram10_right_eq box11105_10_gram11_checked box11105_10_gram12_checked

def box11105_10_gram4 : Tree 12 := .split 0 0x0 6 10 (-85052935696197) box11105_10_gram5 box11105_10_gram10
private theorem box11105_10_gram4_checked : box11105_10_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_10_gram4_run box11105_10_gram4_left_eq box11105_10_gram4_right_eq box11105_10_gram5_checked box11105_10_gram10_checked

private def box11105_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram3_right.bind (run row11105Orientation.signs 1 0x8254))).map Grid.toRows)
private def box11105_10_gram15_run0 : Option (Grid 12) := box11105_10_gram15_run0Rows.map Grid.ofRows
private theorem box11105_10_gram15_run0_eq : (box11105_10_gram3_right.bind (run row11105Orientation.signs 1 0x8254)) = box11105_10_gram15_run0 := by decide +kernel

private theorem box11105_10_gram15_run : box11105_10_gram3_right.bind (run row11105Orientation.signs 1 0x8254) = box11105_10_gram15_run0 :=
  box11105_10_gram15_run0_eq

private def box11105_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram15_run0 0 0 6 10 (-85052935696197) false).map Grid.toRows)
private def box11105_10_gram15_left : Option (Grid 12) := box11105_10_gram15_leftRows.map Grid.ofRows
private theorem box11105_10_gram15_left_eq : splitChild? row11105Orientation.signs box11105_10_gram15_run0 0 0 6 10 (-85052935696197) false = box11105_10_gram15_left := by decide +kernel

private def box11105_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram15_run0 0 0 6 10 (-85052935696197) true).map Grid.toRows)
private def box11105_10_gram15_right : Option (Grid 12) := box11105_10_gram15_rightRows.map Grid.ofRows
private theorem box11105_10_gram15_right_eq : splitChild? row11105Orientation.signs box11105_10_gram15_run0 0 0 6 10 (-85052935696197) true = box11105_10_gram15_right := by decide +kernel

private def box11105_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram15_left.bind (run row11105Orientation.signs 2 0xa17676ba))).map Grid.toRows)
private def box11105_10_gram16_run0 : Option (Grid 12) := box11105_10_gram16_run0Rows.map Grid.ofRows
private theorem box11105_10_gram16_run0_eq : (box11105_10_gram15_left.bind (run row11105Orientation.signs 2 0xa17676ba)) = box11105_10_gram16_run0 := by decide +kernel

private theorem box11105_10_gram16_run : box11105_10_gram15_left.bind (run row11105Orientation.signs 2 0xa17676ba) = box11105_10_gram16_run0 :=
  box11105_10_gram16_run0_eq

private def box11105_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram16_run0 0 0 4 5 (95500590187886) false).map Grid.toRows)
private def box11105_10_gram16_left : Option (Grid 12) := box11105_10_gram16_leftRows.map Grid.ofRows
private theorem box11105_10_gram16_left_eq : splitChild? row11105Orientation.signs box11105_10_gram16_run0 0 0 4 5 (95500590187886) false = box11105_10_gram16_left := by decide +kernel

private def box11105_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram16_run0 0 0 4 5 (95500590187886) true).map Grid.toRows)
private def box11105_10_gram16_right : Option (Grid 12) := box11105_10_gram16_rightRows.map Grid.ofRows
private theorem box11105_10_gram16_right_eq : splitChild? row11105Orientation.signs box11105_10_gram16_run0 0 0 4 5 (95500590187886) true = box11105_10_gram16_right := by decide +kernel

private def box11105_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram16_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_10_gram17_run0 : Option (Grid 12) := box11105_10_gram17_run0Rows.map Grid.ofRows
private theorem box11105_10_gram17_run0_eq : (box11105_10_gram16_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_10_gram17_run0 := by decide +kernel

private theorem box11105_10_gram17_run : box11105_10_gram16_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_10_gram17_run0 :=
  box11105_10_gram17_run0_eq

private def box11105_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram17_run0 0 0 6 10 (-100742571325435) false).map Grid.toRows)
private def box11105_10_gram17_left : Option (Grid 12) := box11105_10_gram17_leftRows.map Grid.ofRows
private theorem box11105_10_gram17_left_eq : splitChild? row11105Orientation.signs box11105_10_gram17_run0 0 0 6 10 (-100742571325435) false = box11105_10_gram17_left := by decide +kernel

private def box11105_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram17_run0 0 0 6 10 (-100742571325435) true).map Grid.toRows)
private def box11105_10_gram17_right : Option (Grid 12) := box11105_10_gram17_rightRows.map Grid.ofRows
private theorem box11105_10_gram17_right_eq : splitChild? row11105Orientation.signs box11105_10_gram17_run0 0 0 6 10 (-100742571325435) true = box11105_10_gram17_right := by decide +kernel

private def box11105_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram17_left.bind (run row11105Orientation.signs 32 0x9783874272612130321097ba74ba93ba84a9b9a6b4a6a37642762176a9647254a361726176baa6b763b772b642b672a6a17675a46174b25476ba74bab4a6b2a663a2))).map Grid.toRows)
private def box11105_10_gram18_run0 : Option (Grid 12) := box11105_10_gram18_run0Rows.map Grid.ofRows
private theorem box11105_10_gram18_run0_eq : (box11105_10_gram17_left.bind (run row11105Orientation.signs 32 0x9783874272612130321097ba74ba93ba84a9b9a6b4a6a37642762176a9647254a361726176baa6b763b772b642b672a6a17675a46174b25476ba74bab4a6b2a663a2)) = box11105_10_gram18_run0 := by decide +kernel

private def box11105_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram18_run0.bind (run row11105Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11105_10_gram18_run32 : Option (Grid 12) := box11105_10_gram18_run32Rows.map Grid.ofRows
private theorem box11105_10_gram18_run32_eq : (box11105_10_gram18_run0.bind (run row11105Orientation.signs 1 0x9783)) = box11105_10_gram18_run32 := by decide +kernel

private theorem box11105_10_gram18_run : box11105_10_gram17_left.bind (run row11105Orientation.signs 33 0x9783874272612130321097ba74ba93ba84a9b9a6b4a6a37642762176a9647254a361726176baa6b763b772b642b672a6a17675a46174b25476ba74bab4a6b2a663a2) = box11105_10_gram18_run32 :=
  run_from_eq row11105Orientation.signs 32 1 0x9783874272612130321097ba74ba93ba84a9b9a6b4a6a37642762176a9647254a361726176baa6b763b772b642b672a6a17675a46174b25476ba74bab4a6b2a663a2 box11105_10_gram18_run0_eq (box11105_10_gram18_run32_eq)

def box11105_10_gram18 : Tree 12 := .close 33 0x9783874272612130321097ba74ba93ba84a9b9a6b4a6a37642762176a9647254a361726176baa6b763b772b642b672a6a17675a46174b25476ba74bab4a6b2a663a2
private theorem box11105_10_gram18_checked : box11105_10_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram18_run (by decide +kernel)

private def box11105_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram17_right.bind (run row11105Orientation.signs 26 0x10737043437271427042432140212130321072a642762176a25472612130321072a642762176725472a672a575a476ba74bab4a6))).map Grid.toRows)
private def box11105_10_gram19_run0 : Option (Grid 12) := box11105_10_gram19_run0Rows.map Grid.ofRows
private theorem box11105_10_gram19_run0_eq : (box11105_10_gram17_right.bind (run row11105Orientation.signs 26 0x10737043437271427042432140212130321072a642762176a25472612130321072a642762176725472a672a575a476ba74bab4a6)) = box11105_10_gram19_run0 := by decide +kernel

private theorem box11105_10_gram19_run : box11105_10_gram17_right.bind (run row11105Orientation.signs 26 0x10737043437271427042432140212130321072a642762176a25472612130321072a642762176725472a672a575a476ba74bab4a6) = box11105_10_gram19_run0 :=
  box11105_10_gram19_run0_eq

def box11105_10_gram19 : Tree 12 := .close 26 0x10737043437271427042432140212130321072a642762176a25472612130321072a642762176725472a672a575a476ba74bab4a6
private theorem box11105_10_gram19_checked : box11105_10_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box11105_10_gram19_run (by decide +kernel)

def box11105_10_gram17 : Tree 12 := .split 1 0xa254 6 10 (-100742571325435) box11105_10_gram18 box11105_10_gram19
private theorem box11105_10_gram17_checked : box11105_10_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box11105_10_gram17_run box11105_10_gram17_left_eq box11105_10_gram17_right_eq box11105_10_gram18_checked box11105_10_gram19_checked

private def box11105_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram16_right.bind (run row11105Orientation.signs 11 0x93b58694865484528152534242a595a465a451a48254))).map Grid.toRows)
private def box11105_10_gram20_run0 : Option (Grid 12) := box11105_10_gram20_run0Rows.map Grid.ofRows
private theorem box11105_10_gram20_run0_eq : (box11105_10_gram16_right.bind (run row11105Orientation.signs 11 0x93b58694865484528152534242a595a465a451a48254)) = box11105_10_gram20_run0 := by decide +kernel

private theorem box11105_10_gram20_run : box11105_10_gram16_right.bind (run row11105Orientation.signs 11 0x93b58694865484528152534242a595a465a451a48254) = box11105_10_gram20_run0 :=
  box11105_10_gram20_run0_eq

private def box11105_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram20_run0 0 0 6 10 (-100742571325435) false).map Grid.toRows)
private def box11105_10_gram20_left : Option (Grid 12) := box11105_10_gram20_leftRows.map Grid.ofRows
private theorem box11105_10_gram20_left_eq : splitChild? row11105Orientation.signs box11105_10_gram20_run0 0 0 6 10 (-100742571325435) false = box11105_10_gram20_left := by decide +kernel

private def box11105_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram20_run0 0 0 6 10 (-100742571325435) true).map Grid.toRows)
private def box11105_10_gram20_right : Option (Grid 12) := box11105_10_gram20_rightRows.map Grid.ofRows
private theorem box11105_10_gram20_right_eq : splitChild? row11105Orientation.signs box11105_10_gram20_run0 0 0 6 10 (-100742571325435) true = box11105_10_gram20_right := by decide +kernel

private def box11105_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram20_left.bind (run row11105Orientation.signs 25 0x9873876176ba93baa6b7a3b7b3a7a39793b5b3956174976486549783876176ba74baa3b7b9a6b4a693b5b39595a465a4a964))).map Grid.toRows)
private def box11105_10_gram21_run0 : Option (Grid 12) := box11105_10_gram21_run0Rows.map Grid.ofRows
private theorem box11105_10_gram21_run0_eq : (box11105_10_gram20_left.bind (run row11105Orientation.signs 25 0x9873876176ba93baa6b7a3b7b3a7a39793b5b3956174976486549783876176ba74baa3b7b9a6b4a693b5b39595a465a4a964)) = box11105_10_gram21_run0 := by decide +kernel

private theorem box11105_10_gram21_run : box11105_10_gram20_left.bind (run row11105Orientation.signs 25 0x9873876176ba93baa6b7a3b7b3a7a39793b5b3956174976486549783876176ba74baa3b7b9a6b4a693b5b39595a465a4a964) = box11105_10_gram21_run0 :=
  box11105_10_gram21_run0_eq

def box11105_10_gram21 : Tree 12 := .close 25 0x9873876176ba93baa6b7a3b7b3a7a39793b5b3956174976486549783876176ba74baa3b7b9a6b4a693b5b39595a465a4a964
private theorem box11105_10_gram21_checked : box11105_10_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram21_run (by decide +kernel)

private def box11105_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram20_right.bind (run row11105Orientation.signs 23 0x9783876181b59375b5a475a4b1a451a46174b85486549783876197ba76ba74bab8a9b4a693b595a465a4a964a164))).map Grid.toRows)
private def box11105_10_gram22_run0 : Option (Grid 12) := box11105_10_gram22_run0Rows.map Grid.ofRows
private theorem box11105_10_gram22_run0_eq : (box11105_10_gram20_right.bind (run row11105Orientation.signs 23 0x9783876181b59375b5a475a4b1a451a46174b85486549783876197ba76ba74bab8a9b4a693b595a465a4a964a164)) = box11105_10_gram22_run0 := by decide +kernel

private theorem box11105_10_gram22_run : box11105_10_gram20_right.bind (run row11105Orientation.signs 23 0x9783876181b59375b5a475a4b1a451a46174b85486549783876197ba76ba74bab8a9b4a693b595a465a4a964a164) = box11105_10_gram22_run0 :=
  box11105_10_gram22_run0_eq

def box11105_10_gram22 : Tree 12 := .close 23 0x9783876181b59375b5a475a4b1a451a46174b85486549783876197ba76ba74bab8a9b4a693b595a465a4a964a164
private theorem box11105_10_gram22_checked : box11105_10_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box11105_10_gram22_run (by decide +kernel)

def box11105_10_gram20 : Tree 12 := .split 11 0x93b58694865484528152534242a595a465a451a48254 6 10 (-100742571325435) box11105_10_gram21 box11105_10_gram22
private theorem box11105_10_gram20_checked : box11105_10_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box11105_10_gram20_run box11105_10_gram20_left_eq box11105_10_gram20_right_eq box11105_10_gram21_checked box11105_10_gram22_checked

def box11105_10_gram16 : Tree 12 := .split 2 0xa17676ba 4 5 (95500590187886) box11105_10_gram17 box11105_10_gram20
private theorem box11105_10_gram16_checked : box11105_10_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box11105_10_gram16_run box11105_10_gram16_left_eq box11105_10_gram16_right_eq box11105_10_gram17_checked box11105_10_gram20_checked

private def box11105_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram15_right.bind (run row11105Orientation.signs 17 0x97ba76ba74bab8a975a9b4a665a4a96451a4a674a17497ba74bab9a6b4a6a964a164))).map Grid.toRows)
private def box11105_10_gram23_run0 : Option (Grid 12) := box11105_10_gram23_run0Rows.map Grid.ofRows
private theorem box11105_10_gram23_run0_eq : (box11105_10_gram15_right.bind (run row11105Orientation.signs 17 0x97ba76ba74bab8a975a9b4a665a4a96451a4a674a17497ba74bab9a6b4a6a964a164)) = box11105_10_gram23_run0 := by decide +kernel

private theorem box11105_10_gram23_run : box11105_10_gram15_right.bind (run row11105Orientation.signs 17 0x97ba76ba74bab8a975a9b4a665a4a96451a4a674a17497ba74bab9a6b4a6a964a164) = box11105_10_gram23_run0 :=
  box11105_10_gram23_run0_eq

private def box11105_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram23_run0 0 0 4 5 (95500590187886) false).map Grid.toRows)
private def box11105_10_gram23_left : Option (Grid 12) := box11105_10_gram23_leftRows.map Grid.ofRows
private theorem box11105_10_gram23_left_eq : splitChild? row11105Orientation.signs box11105_10_gram23_run0 0 0 4 5 (95500590187886) false = box11105_10_gram23_left := by decide +kernel

private def box11105_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_10_gram23_run0 0 0 4 5 (95500590187886) true).map Grid.toRows)
private def box11105_10_gram23_right : Option (Grid 12) := box11105_10_gram23_rightRows.map Grid.ofRows
private theorem box11105_10_gram23_right_eq : splitChild? row11105Orientation.signs box11105_10_gram23_run0 0 0 4 5 (95500590187886) true = box11105_10_gram23_right := by decide +kernel

private def box11105_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram23_left.bind (run row11105Orientation.signs 25 0x973272612130321092a672a62176a2549342724143212130321072a642762176725443a22130321092a621a672a575a4a254))).map Grid.toRows)
private def box11105_10_gram24_run0 : Option (Grid 12) := box11105_10_gram24_run0Rows.map Grid.ofRows
private theorem box11105_10_gram24_run0_eq : (box11105_10_gram23_left.bind (run row11105Orientation.signs 25 0x973272612130321092a672a62176a2549342724143212130321072a642762176725443a22130321092a621a672a575a4a254)) = box11105_10_gram24_run0 := by decide +kernel

private theorem box11105_10_gram24_run : box11105_10_gram23_left.bind (run row11105Orientation.signs 25 0x973272612130321092a672a62176a2549342724143212130321072a642762176725443a22130321092a621a672a575a4a254) = box11105_10_gram24_run0 :=
  box11105_10_gram24_run0_eq

def box11105_10_gram24 : Tree 12 := .close 25 0x973272612130321092a672a62176a2549342724143212130321072a642762176725443a22130321092a621a672a575a4a254
private theorem box11105_10_gram24_checked : box11105_10_gram24.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11105_10_gram24_run (by decide +kernel)

private def box11105_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram23_right.bind (run row11105Orientation.signs 18 0x947676949783876193b581b5b375b5a495a475a4b1a451a48694b8548654a15484525342))).map Grid.toRows)
private def box11105_10_gram25_run0 : Option (Grid 12) := box11105_10_gram25_run0Rows.map Grid.ofRows
private theorem box11105_10_gram25_run0_eq : (box11105_10_gram23_right.bind (run row11105Orientation.signs 18 0x947676949783876193b581b5b375b5a495a475a4b1a451a48694b8548654a15484525342)) = box11105_10_gram25_run0 := by decide +kernel

private theorem box11105_10_gram25_run : box11105_10_gram23_right.bind (run row11105Orientation.signs 18 0x947676949783876193b581b5b375b5a495a475a4b1a451a48694b8548654a15484525342) = box11105_10_gram25_run0 :=
  box11105_10_gram25_run0_eq

def box11105_10_gram25 : Tree 12 := .close 18 0x947676949783876193b581b5b375b5a495a475a4b1a451a48694b8548654a15484525342
private theorem box11105_10_gram25_checked : box11105_10_gram25.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11105_10_gram25_run (by decide +kernel)

def box11105_10_gram23 : Tree 12 := .split 17 0x97ba76ba74bab8a975a9b4a665a4a96451a4a674a17497ba74bab9a6b4a6a964a164 4 5 (95500590187886) box11105_10_gram24 box11105_10_gram25
private theorem box11105_10_gram23_checked : box11105_10_gram23.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box11105_10_gram23_run box11105_10_gram23_left_eq box11105_10_gram23_right_eq box11105_10_gram24_checked box11105_10_gram25_checked

def box11105_10_gram15 : Tree 12 := .split 1 0x8254 6 10 (-85052935696197) box11105_10_gram16 box11105_10_gram23
private theorem box11105_10_gram15_checked : box11105_10_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_10_gram15_run box11105_10_gram15_left_eq box11105_10_gram15_right_eq box11105_10_gram16_checked box11105_10_gram23_checked

def box11105_10_gram3 : Tree 12 := .split 0 0x0 4 5 (73199786925371) box11105_10_gram4 box11105_10_gram15
private theorem box11105_10_gram3_checked : box11105_10_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_10_gram3_run box11105_10_gram3_left_eq box11105_10_gram3_right_eq box11105_10_gram4_checked box11105_10_gram15_checked

def box11105_10_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-116432206954672) box11105_10_gram2 box11105_10_gram3
private theorem box11105_10_gram1_checked : box11105_10_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_10_gram1_run box11105_10_gram1_left_eq box11105_10_gram1_right_eq box11105_10_gram2_checked box11105_10_gram3_checked

private def box11105_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_10_gram0_right.bind (run row11105Orientation.signs 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254))).map Grid.toRows)
private def box11105_10_gram26_run0 : Option (Grid 12) := box11105_10_gram26_run0Rows.map Grid.ofRows
private theorem box11105_10_gram26_run0_eq : (box11105_10_gram0_right.bind (run row11105Orientation.signs 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254)) = box11105_10_gram26_run0 := by decide +kernel

private theorem box11105_10_gram26_run : box11105_10_gram0_right.bind (run row11105Orientation.signs 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254) = box11105_10_gram26_run0 :=
  box11105_10_gram26_run0_eq

def box11105_10_gram26 : Tree 12 := .close 19 0xba979783874272412130321097ba93b5b3959542213032109264726421648452534242a58254
private theorem box11105_10_gram26_checked : box11105_10_gram26.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_10_gram26_run (by decide +kernel)

def box11105_10_gram0 : Tree 12 := .split 11 0xb3a72140a3b7b3a74021a3b7b3a797a472a4a674a342 4 5 (117801393450401) box11105_10_gram1 box11105_10_gram26
private theorem box11105_10_gram0_checked : box11105_10_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_10_start = true :=
  Tree.checkToFrom_split_eq box11105_10_gram0_run box11105_10_gram0_left_eq box11105_10_gram0_right_eq box11105_10_gram1_checked box11105_10_gram26_checked

def box11105_10 : CoherenceTree 12 := .box box11105_10_gram0

theorem box11105_10_checked : box11105_10.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11105_10_gram0)
    box11105_10_start_eq box11105_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
