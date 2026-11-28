module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11105_7_start : Option (Grid 12) := box11105_7_startRows.map Grid.ofRows
private theorem box11105_7_start_eq : (some (angleStart row11105Pattern row11105Cuts (206373934487043, 206743370393976))) = box11105_7_start := by decide +kernel

private def box11105_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_start.bind (run row11105Orientation.signs 8 0x2140b3a74021a3b7b3a797a472a4a674))).map Grid.toRows)
private def box11105_7_gram0_run0 : Option (Grid 12) := box11105_7_gram0_run0Rows.map Grid.ofRows
private theorem box11105_7_gram0_run0_eq : (box11105_7_start.bind (run row11105Orientation.signs 8 0x2140b3a74021a3b7b3a797a472a4a674)) = box11105_7_gram0_run0 := by decide +kernel

private theorem box11105_7_gram0_run : box11105_7_start.bind (run row11105Orientation.signs 8 0x2140b3a74021a3b7b3a797a472a4a674) = box11105_7_gram0_run0 :=
  box11105_7_gram0_run0_eq

private def box11105_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram0_run0 0 0 4 5 (116139792878994) false).map Grid.toRows)
private def box11105_7_gram0_left : Option (Grid 12) := box11105_7_gram0_leftRows.map Grid.ofRows
private theorem box11105_7_gram0_left_eq : splitChild? row11105Orientation.signs box11105_7_gram0_run0 0 0 4 5 (116139792878994) false = box11105_7_gram0_left := by decide +kernel

private def box11105_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram0_run0 0 0 4 5 (116139792878994) true).map Grid.toRows)
private def box11105_7_gram0_right : Option (Grid 12) := box11105_7_gram0_rightRows.map Grid.ofRows
private theorem box11105_7_gram0_right_eq : splitChild? row11105Orientation.signs box11105_7_gram0_run0 0 0 4 5 (116139792878994) true = box11105_7_gram0_right := by decide +kernel

private def box11105_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_7_gram1_run0 : Option (Grid 12) := box11105_7_gram1_run0Rows.map Grid.ofRows
private theorem box11105_7_gram1_run0_eq : (box11105_7_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_7_gram1_run0 := by decide +kernel

private theorem box11105_7_gram1_run : box11105_7_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_7_gram1_run0 :=
  box11105_7_gram1_run0_eq

private def box11105_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram1_run0 0 0 6 10 (-113538007822838) false).map Grid.toRows)
private def box11105_7_gram1_left : Option (Grid 12) := box11105_7_gram1_leftRows.map Grid.ofRows
private theorem box11105_7_gram1_left_eq : splitChild? row11105Orientation.signs box11105_7_gram1_run0 0 0 6 10 (-113538007822838) false = box11105_7_gram1_left := by decide +kernel

private def box11105_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram1_run0 0 0 6 10 (-113538007822838) true).map Grid.toRows)
private def box11105_7_gram1_right : Option (Grid 12) := box11105_7_gram1_rightRows.map Grid.ofRows
private theorem box11105_7_gram1_right_eq : splitChild? row11105Orientation.signs box11105_7_gram1_run0 0 0 6 10 (-113538007822838) true = box11105_7_gram1_right := by decide +kernel

private def box11105_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_7_gram2_run0 : Option (Grid 12) := box11105_7_gram2_run0Rows.map Grid.ofRows
private theorem box11105_7_gram2_run0_eq : (box11105_7_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_7_gram2_run0 := by decide +kernel

private theorem box11105_7_gram2_run : box11105_7_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_7_gram2_run0 :=
  box11105_7_gram2_run0_eq

def box11105_7_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_7_gram2_checked : box11105_7_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_7_gram2_run (by decide +kernel)

private def box11105_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram1_right.bind (run row11105Orientation.signs 2 0x74bab4a6))).map Grid.toRows)
private def box11105_7_gram3_run0 : Option (Grid 12) := box11105_7_gram3_run0Rows.map Grid.ofRows
private theorem box11105_7_gram3_run0_eq : (box11105_7_gram1_right.bind (run row11105Orientation.signs 2 0x74bab4a6)) = box11105_7_gram3_run0 := by decide +kernel

private theorem box11105_7_gram3_run : box11105_7_gram1_right.bind (run row11105Orientation.signs 2 0x74bab4a6) = box11105_7_gram3_run0 :=
  box11105_7_gram3_run0_eq

private def box11105_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram3_run0 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box11105_7_gram3_left : Option (Grid 12) := box11105_7_gram3_leftRows.map Grid.ofRows
private theorem box11105_7_gram3_left_eq : splitChild? row11105Orientation.signs box11105_7_gram3_run0 0 0 4 5 (70838004121503) false = box11105_7_gram3_left := by decide +kernel

private def box11105_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram3_run0 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box11105_7_gram3_right : Option (Grid 12) := box11105_7_gram3_rightRows.map Grid.ofRows
private theorem box11105_7_gram3_right_eq : splitChild? row11105Orientation.signs box11105_7_gram3_run0 0 0 4 5 (70838004121503) true = box11105_7_gram3_right := by decide +kernel

private def box11105_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram3_left.bind (run row11105Orientation.signs 11 0x2130321021303210213032102174725472b675a4b254))).map Grid.toRows)
private def box11105_7_gram4_run0 : Option (Grid 12) := box11105_7_gram4_run0Rows.map Grid.ofRows
private theorem box11105_7_gram4_run0_eq : (box11105_7_gram3_left.bind (run row11105Orientation.signs 11 0x2130321021303210213032102174725472b675a4b254)) = box11105_7_gram4_run0 := by decide +kernel

private theorem box11105_7_gram4_run : box11105_7_gram3_left.bind (run row11105Orientation.signs 11 0x2130321021303210213032102174725472b675a4b254) = box11105_7_gram4_run0 :=
  box11105_7_gram4_run0_eq

private def box11105_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram4_run0 0 0 6 10 (-82283084241189) false).map Grid.toRows)
private def box11105_7_gram4_left : Option (Grid 12) := box11105_7_gram4_leftRows.map Grid.ofRows
private theorem box11105_7_gram4_left_eq : splitChild? row11105Orientation.signs box11105_7_gram4_run0 0 0 6 10 (-82283084241189) false = box11105_7_gram4_left := by decide +kernel

private def box11105_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram4_run0 0 0 6 10 (-82283084241189) true).map Grid.toRows)
private def box11105_7_gram4_right : Option (Grid 12) := box11105_7_gram4_rightRows.map Grid.ofRows
private theorem box11105_7_gram4_right_eq : splitChild? row11105Orientation.signs box11105_7_gram4_run0 0 0 6 10 (-82283084241189) true = box11105_7_gram4_right := by decide +kernel

private def box11105_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram4_left.bind (run row11105Orientation.signs 32 0x9783874093bab3a9b3a7a37663946372437270327261403143212130321042762176725443727542726172412130321072a62176725497ba76ba74ba84a9b4a6a964))).map Grid.toRows)
private def box11105_7_gram5_run0 : Option (Grid 12) := box11105_7_gram5_run0Rows.map Grid.ofRows
private theorem box11105_7_gram5_run0_eq : (box11105_7_gram4_left.bind (run row11105Orientation.signs 32 0x9783874093bab3a9b3a7a37663946372437270327261403143212130321042762176725443727542726172412130321072a62176725497ba76ba74ba84a9b4a6a964)) = box11105_7_gram5_run0 := by decide +kernel

private def box11105_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram5_run0.bind (run row11105Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11105_7_gram5_run32 : Option (Grid 12) := box11105_7_gram5_run32Rows.map Grid.ofRows
private theorem box11105_7_gram5_run32_eq : (box11105_7_gram5_run0.bind (run row11105Orientation.signs 1 0x9783)) = box11105_7_gram5_run32 := by decide +kernel

private theorem box11105_7_gram5_run : box11105_7_gram4_left.bind (run row11105Orientation.signs 33 0x9783874093bab3a9b3a7a37663946372437270327261403143212130321042762176725443727542726172412130321072a62176725497ba76ba74ba84a9b4a6a964) = box11105_7_gram5_run32 :=
  run_from_eq row11105Orientation.signs 32 1 0x9783874093bab3a9b3a7a37663946372437270327261403143212130321042762176725443727542726172412130321072a62176725497ba76ba74ba84a9b4a6a964 box11105_7_gram5_run0_eq (box11105_7_gram5_run32_eq)

def box11105_7_gram5 : Tree 12 := .close 33 0x9783874093bab3a9b3a7a37663946372437270327261403143212130321042762176725443727542726172412130321072a62176725497ba76ba74ba84a9b4a6a964
private theorem box11105_7_gram5_checked : box11105_7_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box11105_7_gram5_run (by decide +kernel)

private def box11105_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram4_right.bind (run row11105Orientation.signs 32 0xba979783874097ba93ba84a9b3a9b3a7a3766394a9644372704270327261403143212130321093a642762176a67463724372726172412130321076ba74bab4a62176a67472542130321074bab4a6217676a4))).map Grid.toRows)
private def box11105_7_gram6_run0 : Option (Grid 12) := box11105_7_gram6_run0Rows.map Grid.ofRows
private theorem box11105_7_gram6_run0_eq : (box11105_7_gram4_right.bind (run row11105Orientation.signs 32 0xba979783874097ba93ba84a9b3a9b3a7a3766394a9644372704270327261403143212130321093a642762176a67463724372726172412130321076ba74bab4a62176a67472542130321074bab4a6217676a4)) = box11105_7_gram6_run0 := by decide +kernel

private def box11105_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram6_run0.bind (run row11105Orientation.signs 9 0xba979783874097ba93ba84a9b3a9b3a7a376))).map Grid.toRows)
private def box11105_7_gram6_run32 : Option (Grid 12) := box11105_7_gram6_run32Rows.map Grid.ofRows
private theorem box11105_7_gram6_run32_eq : (box11105_7_gram6_run0.bind (run row11105Orientation.signs 9 0xba979783874097ba93ba84a9b3a9b3a7a376)) = box11105_7_gram6_run32 := by decide +kernel

private theorem box11105_7_gram6_run : box11105_7_gram4_right.bind (run row11105Orientation.signs 41 0xba979783874097ba93ba84a9b3a9b3a7a3766394a9644372704270327261403143212130321093a642762176a67463724372726172412130321076ba74bab4a62176a67472542130321074bab4a6217676a4) = box11105_7_gram6_run32 :=
  run_from_eq row11105Orientation.signs 32 9 0xba979783874097ba93ba84a9b3a9b3a7a3766394a9644372704270327261403143212130321093a642762176a67463724372726172412130321076ba74bab4a62176a67472542130321074bab4a6217676a4 box11105_7_gram6_run0_eq (box11105_7_gram6_run32_eq)

def box11105_7_gram6 : Tree 12 := .close 41 0xba979783874097ba93ba84a9b3a9b3a7a3766394a9644372704270327261403143212130321093a642762176a67463724372726172412130321076ba74bab4a62176a67472542130321074bab4a6217676a4
private theorem box11105_7_gram6_checked : box11105_7_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box11105_7_gram6_run (by decide +kernel)

def box11105_7_gram4 : Tree 12 := .split 11 0x2130321021303210213032102174725472b675a4b254 6 10 (-82283084241189) box11105_7_gram5 box11105_7_gram6
private theorem box11105_7_gram4_checked : box11105_7_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_7_gram4_run box11105_7_gram4_left_eq box11105_7_gram4_right_eq box11105_7_gram5_checked box11105_7_gram6_checked

private def box11105_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram3_right.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_7_gram7_run0 : Option (Grid 12) := box11105_7_gram7_run0Rows.map Grid.ofRows
private theorem box11105_7_gram7_run0_eq : (box11105_7_gram3_right.bind (run row11105Orientation.signs 1 0xa254)) = box11105_7_gram7_run0 := by decide +kernel

private theorem box11105_7_gram7_run : box11105_7_gram3_right.bind (run row11105Orientation.signs 1 0xa254) = box11105_7_gram7_run0 :=
  box11105_7_gram7_run0_eq

private def box11105_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram7_run0 0 0 6 10 (-82283084241189) false).map Grid.toRows)
private def box11105_7_gram7_left : Option (Grid 12) := box11105_7_gram7_leftRows.map Grid.ofRows
private theorem box11105_7_gram7_left_eq : splitChild? row11105Orientation.signs box11105_7_gram7_run0 0 0 6 10 (-82283084241189) false = box11105_7_gram7_left := by decide +kernel

private def box11105_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram7_run0 0 0 6 10 (-82283084241189) true).map Grid.toRows)
private def box11105_7_gram7_right : Option (Grid 12) := box11105_7_gram7_rightRows.map Grid.ofRows
private theorem box11105_7_gram7_right_eq : splitChild? row11105Orientation.signs box11105_7_gram7_run0 0 0 6 10 (-82283084241189) true = box11105_7_gram7_right := by decide +kernel

private def box11105_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram7_left.bind (run row11105Orientation.signs 2 0xa17676ba))).map Grid.toRows)
private def box11105_7_gram8_run0 : Option (Grid 12) := box11105_7_gram8_run0Rows.map Grid.ofRows
private theorem box11105_7_gram8_run0_eq : (box11105_7_gram7_left.bind (run row11105Orientation.signs 2 0xa17676ba)) = box11105_7_gram8_run0 := by decide +kernel

private theorem box11105_7_gram8_run : box11105_7_gram7_left.bind (run row11105Orientation.signs 2 0xa17676ba) = box11105_7_gram8_run0 :=
  box11105_7_gram8_run0_eq

private def box11105_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram8_run0 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box11105_7_gram8_left : Option (Grid 12) := box11105_7_gram8_leftRows.map Grid.ofRows
private theorem box11105_7_gram8_left_eq : splitChild? row11105Orientation.signs box11105_7_gram8_run0 0 0 4 5 (93488898500248) false = box11105_7_gram8_left := by decide +kernel

private def box11105_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram8_run0 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box11105_7_gram8_right : Option (Grid 12) := box11105_7_gram8_rightRows.map Grid.ofRows
private theorem box11105_7_gram8_right_eq : splitChild? row11105Orientation.signs box11105_7_gram8_run0 0 0 4 5 (93488898500248) true = box11105_7_gram8_right := by decide +kernel

private def box11105_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram8_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_7_gram9_run0 : Option (Grid 12) := box11105_7_gram9_run0Rows.map Grid.ofRows
private theorem box11105_7_gram9_run0_eq : (box11105_7_gram8_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_7_gram9_run0 := by decide +kernel

private theorem box11105_7_gram9_run : box11105_7_gram8_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_7_gram9_run0 :=
  box11105_7_gram9_run0_eq

private def box11105_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram9_run0 0 0 6 10 (-97910546032014) false).map Grid.toRows)
private def box11105_7_gram9_left : Option (Grid 12) := box11105_7_gram9_leftRows.map Grid.ofRows
private theorem box11105_7_gram9_left_eq : splitChild? row11105Orientation.signs box11105_7_gram9_run0 0 0 6 10 (-97910546032014) false = box11105_7_gram9_left := by decide +kernel

private def box11105_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram9_run0 0 0 6 10 (-97910546032014) true).map Grid.toRows)
private def box11105_7_gram9_right : Option (Grid 12) := box11105_7_gram9_rightRows.map Grid.ofRows
private theorem box11105_7_gram9_right_eq : splitChild? row11105Orientation.signs box11105_7_gram9_run0 0 0 6 10 (-97910546032014) true = box11105_7_gram9_right := by decide +kernel

private def box11105_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram9_left.bind (run row11105Orientation.signs 20 0x743243212130321042b6b2a672a62176a2547254a6b772b642b675a46174b25476ba74bab4a6b2a6))).map Grid.toRows)
private def box11105_7_gram10_run0 : Option (Grid 12) := box11105_7_gram10_run0Rows.map Grid.ofRows
private theorem box11105_7_gram10_run0_eq : (box11105_7_gram9_left.bind (run row11105Orientation.signs 20 0x743243212130321042b6b2a672a62176a2547254a6b772b642b675a46174b25476ba74bab4a6b2a6)) = box11105_7_gram10_run0 := by decide +kernel

private theorem box11105_7_gram10_run : box11105_7_gram9_left.bind (run row11105Orientation.signs 20 0x743243212130321042b6b2a672a62176a2547254a6b772b642b675a46174b25476ba74bab4a6b2a6) = box11105_7_gram10_run0 :=
  box11105_7_gram10_run0_eq

def box11105_7_gram10 : Tree 12 := .close 20 0x743243212130321042b6b2a672a62176a2547254a6b772b642b675a46174b25476ba74bab4a6b2a6
private theorem box11105_7_gram10_checked : box11105_7_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box11105_7_gram10_run (by decide +kernel)

private def box11105_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram9_right.bind (run row11105Orientation.signs 23 0x978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b9a6b4a692a6a964))).map Grid.toRows)
private def box11105_7_gram11_run0 : Option (Grid 12) := box11105_7_gram11_run0Rows.map Grid.ofRows
private theorem box11105_7_gram11_run0_eq : (box11105_7_gram9_right.bind (run row11105Orientation.signs 23 0x978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b9a6b4a692a6a964)) = box11105_7_gram11_run0 := by decide +kernel

private theorem box11105_7_gram11_run : box11105_7_gram9_right.bind (run row11105Orientation.signs 23 0x978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b9a6b4a692a6a964) = box11105_7_gram11_run0 :=
  box11105_7_gram11_run0_eq

def box11105_7_gram11 : Tree 12 := .close 23 0x978393a2a372874272612130321042b621b6b2a672a67296b1a4617497ba76ba74ba84a9b2a9b9a6b4a692a6a964
private theorem box11105_7_gram11_checked : box11105_7_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box11105_7_gram11_run (by decide +kernel)

def box11105_7_gram9 : Tree 12 := .split 1 0xa254 6 10 (-97910546032014) box11105_7_gram10 box11105_7_gram11
private theorem box11105_7_gram9_checked : box11105_7_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box11105_7_gram9_run box11105_7_gram9_left_eq box11105_7_gram9_right_eq box11105_7_gram10_checked box11105_7_gram11_checked

private def box11105_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram8_right.bind (run row11105Orientation.signs 10 0x8671876193b58152534195a451a4869482548452))).map Grid.toRows)
private def box11105_7_gram12_run0 : Option (Grid 12) := box11105_7_gram12_run0Rows.map Grid.ofRows
private theorem box11105_7_gram12_run0_eq : (box11105_7_gram8_right.bind (run row11105Orientation.signs 10 0x8671876193b58152534195a451a4869482548452)) = box11105_7_gram12_run0 := by decide +kernel

private theorem box11105_7_gram12_run : box11105_7_gram8_right.bind (run row11105Orientation.signs 10 0x8671876193b58152534195a451a4869482548452) = box11105_7_gram12_run0 :=
  box11105_7_gram12_run0_eq

private def box11105_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram12_run0 0 0 6 10 (-97910546032014) false).map Grid.toRows)
private def box11105_7_gram12_left : Option (Grid 12) := box11105_7_gram12_leftRows.map Grid.ofRows
private theorem box11105_7_gram12_left_eq : splitChild? row11105Orientation.signs box11105_7_gram12_run0 0 0 6 10 (-97910546032014) false = box11105_7_gram12_left := by decide +kernel

private def box11105_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram12_run0 0 0 6 10 (-97910546032014) true).map Grid.toRows)
private def box11105_7_gram12_right : Option (Grid 12) := box11105_7_gram12_rightRows.map Grid.ofRows
private theorem box11105_7_gram12_right_eq : splitChild? row11105Orientation.signs box11105_7_gram12_run0 0 0 6 10 (-97910546032014) true = box11105_7_gram12_right := by decide +kernel

private def box11105_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram12_left.bind (run row11105Orientation.signs 8 0x9783876197ba76bab9a693b595a4a964))).map Grid.toRows)
private def box11105_7_gram13_run0 : Option (Grid 12) := box11105_7_gram13_run0Rows.map Grid.ofRows
private theorem box11105_7_gram13_run0_eq : (box11105_7_gram12_left.bind (run row11105Orientation.signs 8 0x9783876197ba76bab9a693b595a4a964)) = box11105_7_gram13_run0 := by decide +kernel

private theorem box11105_7_gram13_run : box11105_7_gram12_left.bind (run row11105Orientation.signs 8 0x9783876197ba76bab9a693b595a4a964) = box11105_7_gram13_run0 :=
  box11105_7_gram13_run0_eq

def box11105_7_gram13 : Tree 12 := .close 8 0x9783876197ba76bab9a693b595a4a964
private theorem box11105_7_gram13_checked : box11105_7_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box11105_7_gram13_run (by decide +kernel)

private def box11105_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram12_right.bind (run row11105Orientation.signs 13 0x947676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964))).map Grid.toRows)
private def box11105_7_gram14_run0 : Option (Grid 12) := box11105_7_gram14_run0Rows.map Grid.ofRows
private theorem box11105_7_gram14_run0_eq : (box11105_7_gram12_right.bind (run row11105Orientation.signs 13 0x947676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964)) = box11105_7_gram14_run0 := by decide +kernel

private theorem box11105_7_gram14_run : box11105_7_gram12_right.bind (run row11105Orientation.signs 13 0x947676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964) = box11105_7_gram14_run0 :=
  box11105_7_gram14_run0_eq

def box11105_7_gram14 : Tree 12 := .close 13 0x947676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964
private theorem box11105_7_gram14_checked : box11105_7_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box11105_7_gram14_run (by decide +kernel)

def box11105_7_gram12 : Tree 12 := .split 10 0x8671876193b58152534195a451a4869482548452 6 10 (-97910546032014) box11105_7_gram13 box11105_7_gram14
private theorem box11105_7_gram12_checked : box11105_7_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11105_7_gram12_run box11105_7_gram12_left_eq box11105_7_gram12_right_eq box11105_7_gram13_checked box11105_7_gram14_checked

def box11105_7_gram8 : Tree 12 := .split 2 0xa17676ba 4 5 (93488898500248) box11105_7_gram9 box11105_7_gram12
private theorem box11105_7_gram8_checked : box11105_7_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box11105_7_gram8_run box11105_7_gram8_left_eq box11105_7_gram8_right_eq box11105_7_gram9_checked box11105_7_gram12_checked

private def box11105_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram7_right.bind (run row11105Orientation.signs 13 0x76ba75a972a575a4a67474bab4a6a674976474bab4a6a17676a4))).map Grid.toRows)
private def box11105_7_gram15_run0 : Option (Grid 12) := box11105_7_gram15_run0Rows.map Grid.ofRows
private theorem box11105_7_gram15_run0_eq : (box11105_7_gram7_right.bind (run row11105Orientation.signs 13 0x76ba75a972a575a4a67474bab4a6a674976474bab4a6a17676a4)) = box11105_7_gram15_run0 := by decide +kernel

private theorem box11105_7_gram15_run : box11105_7_gram7_right.bind (run row11105Orientation.signs 13 0x76ba75a972a575a4a67474bab4a6a674976474bab4a6a17676a4) = box11105_7_gram15_run0 :=
  box11105_7_gram15_run0_eq

private def box11105_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram15_run0 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box11105_7_gram15_left : Option (Grid 12) := box11105_7_gram15_leftRows.map Grid.ofRows
private theorem box11105_7_gram15_left_eq : splitChild? row11105Orientation.signs box11105_7_gram15_run0 0 0 4 5 (93488898500248) false = box11105_7_gram15_left := by decide +kernel

private def box11105_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_7_gram15_run0 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box11105_7_gram15_right : Option (Grid 12) := box11105_7_gram15_rightRows.map Grid.ofRows
private theorem box11105_7_gram15_right_eq : splitChild? row11105Orientation.signs box11105_7_gram15_run0 0 0 4 5 (93488898500248) true = box11105_7_gram15_right := by decide +kernel

private def box11105_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram15_left.bind (run row11105Orientation.signs 17 0x10737043439293724372716270427261724140212130321092a672a62176a2547254))).map Grid.toRows)
private def box11105_7_gram16_run0 : Option (Grid 12) := box11105_7_gram16_run0Rows.map Grid.ofRows
private theorem box11105_7_gram16_run0_eq : (box11105_7_gram15_left.bind (run row11105Orientation.signs 17 0x10737043439293724372716270427261724140212130321092a672a62176a2547254)) = box11105_7_gram16_run0 := by decide +kernel

private theorem box11105_7_gram16_run : box11105_7_gram15_left.bind (run row11105Orientation.signs 17 0x10737043439293724372716270427261724140212130321092a672a62176a2547254) = box11105_7_gram16_run0 :=
  box11105_7_gram16_run0_eq

def box11105_7_gram16 : Tree 12 := .close 17 0x10737043439293724372716270427261724140212130321092a672a62176a2547254
private theorem box11105_7_gram16_checked : box11105_7_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11105_7_gram16_run (by decide +kernel)

private def box11105_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram15_right.bind (run row11105Orientation.signs 20 0x74537543439293725372437275627261724153212130321092a672a6217672a575a465a451a4a254))).map Grid.toRows)
private def box11105_7_gram17_run0 : Option (Grid 12) := box11105_7_gram17_run0Rows.map Grid.ofRows
private theorem box11105_7_gram17_run0_eq : (box11105_7_gram15_right.bind (run row11105Orientation.signs 20 0x74537543439293725372437275627261724153212130321092a672a6217672a575a465a451a4a254)) = box11105_7_gram17_run0 := by decide +kernel

private theorem box11105_7_gram17_run : box11105_7_gram15_right.bind (run row11105Orientation.signs 20 0x74537543439293725372437275627261724153212130321092a672a6217672a575a465a451a4a254) = box11105_7_gram17_run0 :=
  box11105_7_gram17_run0_eq

def box11105_7_gram17 : Tree 12 := .close 20 0x74537543439293725372437275627261724153212130321092a672a6217672a575a465a451a4a254
private theorem box11105_7_gram17_checked : box11105_7_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11105_7_gram17_run (by decide +kernel)

def box11105_7_gram15 : Tree 12 := .split 13 0x76ba75a972a575a4a67474bab4a6a674976474bab4a6a17676a4 4 5 (93488898500248) box11105_7_gram16 box11105_7_gram17
private theorem box11105_7_gram15_checked : box11105_7_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box11105_7_gram15_run box11105_7_gram15_left_eq box11105_7_gram15_right_eq box11105_7_gram16_checked box11105_7_gram17_checked

def box11105_7_gram7 : Tree 12 := .split 1 0xa254 6 10 (-82283084241189) box11105_7_gram8 box11105_7_gram15
private theorem box11105_7_gram7_checked : box11105_7_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_7_gram7_run box11105_7_gram7_left_eq box11105_7_gram7_right_eq box11105_7_gram8_checked box11105_7_gram15_checked

def box11105_7_gram3 : Tree 12 := .split 2 0x74bab4a6 4 5 (70838004121503) box11105_7_gram4 box11105_7_gram7
private theorem box11105_7_gram3_checked : box11105_7_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_7_gram3_run box11105_7_gram3_left_eq box11105_7_gram3_right_eq box11105_7_gram4_checked box11105_7_gram7_checked

def box11105_7_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-113538007822838) box11105_7_gram2 box11105_7_gram3
private theorem box11105_7_gram1_checked : box11105_7_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_7_gram1_run box11105_7_gram1_left_eq box11105_7_gram1_right_eq box11105_7_gram2_checked box11105_7_gram3_checked

private def box11105_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_7_gram0_right.bind (run row11105Orientation.signs 26 0xba979783874272412130321097ba93baa3b7b3a7b395954221303210a3b7b3959264726421648452534293b542a595a482545342))).map Grid.toRows)
private def box11105_7_gram18_run0 : Option (Grid 12) := box11105_7_gram18_run0Rows.map Grid.ofRows
private theorem box11105_7_gram18_run0_eq : (box11105_7_gram0_right.bind (run row11105Orientation.signs 26 0xba979783874272412130321097ba93baa3b7b3a7b395954221303210a3b7b3959264726421648452534293b542a595a482545342)) = box11105_7_gram18_run0 := by decide +kernel

private theorem box11105_7_gram18_run : box11105_7_gram0_right.bind (run row11105Orientation.signs 26 0xba979783874272412130321097ba93baa3b7b3a7b395954221303210a3b7b3959264726421648452534293b542a595a482545342) = box11105_7_gram18_run0 :=
  box11105_7_gram18_run0_eq

def box11105_7_gram18 : Tree 12 := .close 26 0xba979783874272412130321097ba93baa3b7b3a7b395954221303210a3b7b3959264726421648452534293b542a595a482545342
private theorem box11105_7_gram18_checked : box11105_7_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_7_gram18_run (by decide +kernel)

def box11105_7_gram0 : Tree 12 := .split 8 0x2140b3a74021a3b7b3a797a472a4a674 4 5 (116139792878994) box11105_7_gram1 box11105_7_gram18
private theorem box11105_7_gram0_checked : box11105_7_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_7_start = true :=
  Tree.checkToFrom_split_eq box11105_7_gram0_run box11105_7_gram0_left_eq box11105_7_gram0_right_eq box11105_7_gram1_checked box11105_7_gram18_checked

def box11105_7 : CoherenceTree 12 := .box box11105_7_gram0

theorem box11105_7_checked : box11105_7.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11105_7_gram0)
    box11105_7_start_eq box11105_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
