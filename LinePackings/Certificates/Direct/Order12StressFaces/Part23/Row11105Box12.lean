module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11105_12_start : Option (Grid 12) := box11105_12_startRows.map Grid.ofRows
private theorem box11105_12_start_eq : (some (angleStart row11105Pattern row11105Cuts (208221114021707, 208590549928640))) = box11105_12_start := by decide +kernel

private def box11105_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_start.bind (run row11105Orientation.signs 10 0x2140a3b7b3a74021214097baa3b797a472a4a674))).map Grid.toRows)
private def box11105_12_gram0_run0 : Option (Grid 12) := box11105_12_gram0_run0Rows.map Grid.ofRows
private theorem box11105_12_gram0_run0_eq : (box11105_12_start.bind (run row11105Orientation.signs 10 0x2140a3b7b3a74021214097baa3b797a472a4a674)) = box11105_12_gram0_run0 := by decide +kernel

private theorem box11105_12_gram0_run : box11105_12_start.bind (run row11105Orientation.signs 10 0x2140a3b7b3a74021214097baa3b797a472a4a674) = box11105_12_gram0_run0 :=
  box11105_12_gram0_run0_eq

private def box11105_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram0_run0 0 0 4 5 (116782903970615) false).map Grid.toRows)
private def box11105_12_gram0_left : Option (Grid 12) := box11105_12_gram0_leftRows.map Grid.ofRows
private theorem box11105_12_gram0_left_eq : splitChild? row11105Orientation.signs box11105_12_gram0_run0 0 0 4 5 (116782903970615) false = box11105_12_gram0_left := by decide +kernel

private def box11105_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram0_run0 0 0 4 5 (116782903970615) true).map Grid.toRows)
private def box11105_12_gram0_right : Option (Grid 12) := box11105_12_gram0_rightRows.map Grid.ofRows
private theorem box11105_12_gram0_right_eq : splitChild? row11105Orientation.signs box11105_12_gram0_run0 0 0 4 5 (116782903970615) true = box11105_12_gram0_right := by decide +kernel

private def box11105_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram0_left.bind (run row11105Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box11105_12_gram1_run0 : Option (Grid 12) := box11105_12_gram1_run0Rows.map Grid.ofRows
private theorem box11105_12_gram1_run0_eq : (box11105_12_gram0_left.bind (run row11105Orientation.signs 1 0x76ba)) = box11105_12_gram1_run0 := by decide +kernel

private theorem box11105_12_gram1_run : box11105_12_gram0_left.bind (run row11105Orientation.signs 1 0x76ba) = box11105_12_gram1_run0 :=
  box11105_12_gram1_run0_eq

private def box11105_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram1_run0 0 0 6 10 (-118378778415149) false).map Grid.toRows)
private def box11105_12_gram1_left : Option (Grid 12) := box11105_12_gram1_leftRows.map Grid.ofRows
private theorem box11105_12_gram1_left_eq : splitChild? row11105Orientation.signs box11105_12_gram1_run0 0 0 6 10 (-118378778415149) false = box11105_12_gram1_left := by decide +kernel

private def box11105_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram1_run0 0 0 6 10 (-118378778415149) true).map Grid.toRows)
private def box11105_12_gram1_right : Option (Grid 12) := box11105_12_gram1_rightRows.map Grid.ofRows
private theorem box11105_12_gram1_right_eq : splitChild? row11105Orientation.signs box11105_12_gram1_run0 0 0 6 10 (-118378778415149) true = box11105_12_gram1_right := by decide +kernel

private def box11105_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_12_gram2_run0 : Option (Grid 12) := box11105_12_gram2_run0Rows.map Grid.ofRows
private theorem box11105_12_gram2_run0_eq : (box11105_12_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_12_gram2_run0 := by decide +kernel

private theorem box11105_12_gram2_run : box11105_12_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_12_gram2_run0 :=
  box11105_12_gram2_run0_eq

def box11105_12_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_12_gram2_checked : box11105_12_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram2_run (by decide +kernel)

private theorem box11105_12_gram3_run : box11105_12_gram1_right.bind (run row11105Orientation.signs 0 0x0) = box11105_12_gram1_right :=
  run_from_zero row11105Orientation.signs 0 box11105_12_gram1_right

private def box11105_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram1_right 0 0 4 5 (73717760738191) false).map Grid.toRows)
private def box11105_12_gram3_left : Option (Grid 12) := box11105_12_gram3_leftRows.map Grid.ofRows
private theorem box11105_12_gram3_left_eq : splitChild? row11105Orientation.signs box11105_12_gram1_right 0 0 4 5 (73717760738191) false = box11105_12_gram3_left := by decide +kernel

private def box11105_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram1_right 0 0 4 5 (73717760738191) true).map Grid.toRows)
private def box11105_12_gram3_right : Option (Grid 12) := box11105_12_gram3_rightRows.map Grid.ofRows
private theorem box11105_12_gram3_right_eq : splitChild? row11105Orientation.signs box11105_12_gram1_right 0 0 4 5 (73717760738191) true = box11105_12_gram3_right := by decide +kernel

private theorem box11105_12_gram4_run : box11105_12_gram3_left.bind (run row11105Orientation.signs 0 0x0) = box11105_12_gram3_left :=
  run_from_zero row11105Orientation.signs 0 box11105_12_gram3_left

private def box11105_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram3_left 0 0 6 10 (-86907994105656) false).map Grid.toRows)
private def box11105_12_gram4_left : Option (Grid 12) := box11105_12_gram4_leftRows.map Grid.ofRows
private theorem box11105_12_gram4_left_eq : splitChild? row11105Orientation.signs box11105_12_gram3_left 0 0 6 10 (-86907994105656) false = box11105_12_gram4_left := by decide +kernel

private def box11105_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram3_left 0 0 6 10 (-86907994105656) true).map Grid.toRows)
private def box11105_12_gram4_right : Option (Grid 12) := box11105_12_gram4_rightRows.map Grid.ofRows
private theorem box11105_12_gram4_right_eq : splitChild? row11105Orientation.signs box11105_12_gram3_left 0 0 6 10 (-86907994105656) true = box11105_12_gram4_right := by decide +kernel

private def box11105_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram4_left.bind (run row11105Orientation.signs 4 0x72b697ba76baa964))).map Grid.toRows)
private def box11105_12_gram5_run0 : Option (Grid 12) := box11105_12_gram5_run0Rows.map Grid.ofRows
private theorem box11105_12_gram5_run0_eq : (box11105_12_gram4_left.bind (run row11105Orientation.signs 4 0x72b697ba76baa964)) = box11105_12_gram5_run0 := by decide +kernel

private theorem box11105_12_gram5_run : box11105_12_gram4_left.bind (run row11105Orientation.signs 4 0x72b697ba76baa964) = box11105_12_gram5_run0 :=
  box11105_12_gram5_run0_eq

private def box11105_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram5_run0 0 0 4 5 (52185189121979) false).map Grid.toRows)
private def box11105_12_gram5_left : Option (Grid 12) := box11105_12_gram5_leftRows.map Grid.ofRows
private theorem box11105_12_gram5_left_eq : splitChild? row11105Orientation.signs box11105_12_gram5_run0 0 0 4 5 (52185189121979) false = box11105_12_gram5_left := by decide +kernel

private def box11105_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram5_run0 0 0 4 5 (52185189121979) true).map Grid.toRows)
private def box11105_12_gram5_right : Option (Grid 12) := box11105_12_gram5_rightRows.map Grid.ofRows
private theorem box11105_12_gram5_right_eq : splitChild? row11105Orientation.signs box11105_12_gram5_run0 0 0 4 5 (52185189121979) true = box11105_12_gram5_right := by decide +kernel

private def box11105_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram5_left.bind (run row11105Orientation.signs 32 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a342432121303210427621767254437272612130321042762176725472612130321042762176725472612130321042762176725421303210427621767254213032104276217675a4725474bab4a595a475a4))).map Grid.toRows)
private def box11105_12_gram6_run0 : Option (Grid 12) := box11105_12_gram6_run0Rows.map Grid.ofRows
private theorem box11105_12_gram6_run0_eq : (box11105_12_gram5_left.bind (run row11105Orientation.signs 32 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a342432121303210427621767254437272612130321042762176725472612130321042762176725472612130321042762176725421303210427621767254213032104276217675a4725474bab4a595a475a4)) = box11105_12_gram6_run0 := by decide +kernel

private def box11105_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram6_run0.bind (run row11105Orientation.signs 32 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a34243212130321042762176725443727261))).map Grid.toRows)
private def box11105_12_gram6_run32 : Option (Grid 12) := box11105_12_gram6_run32Rows.map Grid.ofRows
private theorem box11105_12_gram6_run32_eq : (box11105_12_gram6_run0.bind (run row11105Orientation.signs 32 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a34243212130321042762176725443727261)) = box11105_12_gram6_run32 := by decide +kernel

private def box11105_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram6_run32.bind (run row11105Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box11105_12_gram6_run64 : Option (Grid 12) := box11105_12_gram6_run64Rows.map Grid.ofRows
private theorem box11105_12_gram6_run64_eq : (box11105_12_gram6_run32.bind (run row11105Orientation.signs 1 0xa7b6)) = box11105_12_gram6_run64 := by decide +kernel

private theorem box11105_12_gram6_run : box11105_12_gram5_left.bind (run row11105Orientation.signs 65 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a342432121303210427621767254437272612130321042762176725472612130321042762176725472612130321042762176725421303210427621767254213032104276217675a4725474bab4a595a475a4) = box11105_12_gram6_run64 :=
  run_from_eq row11105Orientation.signs 32 33 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a342432121303210427621767254437272612130321042762176725472612130321042762176725472612130321042762176725421303210427621767254213032104276217675a4725474bab4a595a475a4 box11105_12_gram6_run0_eq (run_from_eq row11105Orientation.signs 32 1 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a34243212130321042762176725443727261 box11105_12_gram6_run32_eq (box11105_12_gram6_run64_eq))

def box11105_12_gram6 : Tree 12 := .close 65 0xa7b676949783875393ba5398b3a7a37663946372437243212130321093bab3a7a3764276217663949374725463724372a342432121303210427621767254437272612130321042762176725472612130321042762176725472612130321042762176725421303210427621767254213032104276217675a4725474bab4a595a475a4
private theorem box11105_12_gram6_checked : box11105_12_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram6_run (by decide +kernel)

private def box11105_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254))).map Grid.toRows)
private def box11105_12_gram7_run0 : Option (Grid 12) := box11105_12_gram7_run0Rows.map Grid.ofRows
private theorem box11105_12_gram7_run0_eq : (box11105_12_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254)) = box11105_12_gram7_run0 := by decide +kernel

private theorem box11105_12_gram7_run : box11105_12_gram5_right.bind (run row11105Orientation.signs 3 0x72a575a4a254) = box11105_12_gram7_run0 :=
  box11105_12_gram7_run0_eq

private def box11105_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram7_run0 0 0 6 10 (-102643386260403) false).map Grid.toRows)
private def box11105_12_gram7_left : Option (Grid 12) := box11105_12_gram7_leftRows.map Grid.ofRows
private theorem box11105_12_gram7_left_eq : splitChild? row11105Orientation.signs box11105_12_gram7_run0 0 0 6 10 (-102643386260403) false = box11105_12_gram7_left := by decide +kernel

private def box11105_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram7_run0 0 0 6 10 (-102643386260403) true).map Grid.toRows)
private def box11105_12_gram7_right : Option (Grid 12) := box11105_12_gram7_rightRows.map Grid.ofRows
private theorem box11105_12_gram7_right_eq : splitChild? row11105Orientation.signs box11105_12_gram7_run0 0 0 6 10 (-102643386260403) true = box11105_12_gram7_right := by decide +kernel

private def box11105_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram7_left.bind (run row11105Orientation.signs 29 0xa67363212130321076ba63ba63a9a6b7a3b7b3a793a6a3762176a964b372637272612130321076baa6b772a621766174b254725476ba74bab4a6))).map Grid.toRows)
private def box11105_12_gram8_run0 : Option (Grid 12) := box11105_12_gram8_run0Rows.map Grid.ofRows
private theorem box11105_12_gram8_run0_eq : (box11105_12_gram7_left.bind (run row11105Orientation.signs 29 0xa67363212130321076ba63ba63a9a6b7a3b7b3a793a6a3762176a964b372637272612130321076baa6b772a621766174b254725476ba74bab4a6)) = box11105_12_gram8_run0 := by decide +kernel

private theorem box11105_12_gram8_run : box11105_12_gram7_left.bind (run row11105Orientation.signs 29 0xa67363212130321076ba63ba63a9a6b7a3b7b3a793a6a3762176a964b372637272612130321076baa6b772a621766174b254725476ba74bab4a6) = box11105_12_gram8_run0 :=
  box11105_12_gram8_run0_eq

def box11105_12_gram8 : Tree 12 := .close 29 0xa67363212130321076ba63ba63a9a6b7a3b7b3a793a6a3762176a964b372637272612130321076baa6b772a621766174b254725476ba74bab4a6
private theorem box11105_12_gram8_checked : box11105_12_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram8_run (by decide +kernel)

private def box11105_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram7_right.bind (run row11105Orientation.signs 32 0x9783875393ba5398a3b793bab3a9b3a793a6a376637272612130321021767254213032104276217672542130321072a64276217675a4725497ba76ba74bab9a6b4a672a695a4a964))).map Grid.toRows)
private def box11105_12_gram9_run0 : Option (Grid 12) := box11105_12_gram9_run0Rows.map Grid.ofRows
private theorem box11105_12_gram9_run0_eq : (box11105_12_gram7_right.bind (run row11105Orientation.signs 32 0x9783875393ba5398a3b793bab3a9b3a793a6a376637272612130321021767254213032104276217672542130321072a64276217675a4725497ba76ba74bab9a6b4a672a695a4a964)) = box11105_12_gram9_run0 := by decide +kernel

private def box11105_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram9_run0.bind (run row11105Orientation.signs 4 0x9783875393ba5398))).map Grid.toRows)
private def box11105_12_gram9_run32 : Option (Grid 12) := box11105_12_gram9_run32Rows.map Grid.ofRows
private theorem box11105_12_gram9_run32_eq : (box11105_12_gram9_run0.bind (run row11105Orientation.signs 4 0x9783875393ba5398)) = box11105_12_gram9_run32 := by decide +kernel

private theorem box11105_12_gram9_run : box11105_12_gram7_right.bind (run row11105Orientation.signs 36 0x9783875393ba5398a3b793bab3a9b3a793a6a376637272612130321021767254213032104276217672542130321072a64276217675a4725497ba76ba74bab9a6b4a672a695a4a964) = box11105_12_gram9_run32 :=
  run_from_eq row11105Orientation.signs 32 4 0x9783875393ba5398a3b793bab3a9b3a793a6a376637272612130321021767254213032104276217672542130321072a64276217675a4725497ba76ba74bab9a6b4a672a695a4a964 box11105_12_gram9_run0_eq (box11105_12_gram9_run32_eq)

def box11105_12_gram9 : Tree 12 := .close 36 0x9783875393ba5398a3b793bab3a9b3a793a6a376637272612130321021767254213032104276217672542130321072a64276217675a4725497ba76ba74bab9a6b4a672a695a4a964
private theorem box11105_12_gram9_checked : box11105_12_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11105_12_gram9_run (by decide +kernel)

def box11105_12_gram7 : Tree 12 := .split 3 0x72a575a4a254 6 10 (-102643386260403) box11105_12_gram8 box11105_12_gram9
private theorem box11105_12_gram7_checked : box11105_12_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11105_12_gram7_run box11105_12_gram7_left_eq box11105_12_gram7_right_eq box11105_12_gram8_checked box11105_12_gram9_checked

def box11105_12_gram5 : Tree 12 := .split 4 0x72b697ba76baa964 4 5 (52185189121979) box11105_12_gram6 box11105_12_gram7
private theorem box11105_12_gram5_checked : box11105_12_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_12_gram5_run box11105_12_gram5_left_eq box11105_12_gram5_right_eq box11105_12_gram6_checked box11105_12_gram7_checked

private def box11105_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram4_right.bind (run row11105Orientation.signs 11 0xa96476baa67474ba72b6b4a6a674b25474bab4a6a164))).map Grid.toRows)
private def box11105_12_gram10_run0 : Option (Grid 12) := box11105_12_gram10_run0Rows.map Grid.ofRows
private theorem box11105_12_gram10_run0_eq : (box11105_12_gram4_right.bind (run row11105Orientation.signs 11 0xa96476baa67474ba72b6b4a6a674b25474bab4a6a164)) = box11105_12_gram10_run0 := by decide +kernel

private theorem box11105_12_gram10_run : box11105_12_gram4_right.bind (run row11105Orientation.signs 11 0xa96476baa67474ba72b6b4a6a674b25474bab4a6a164) = box11105_12_gram10_run0 :=
  box11105_12_gram10_run0_eq

private def box11105_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram10_run0 0 0 4 5 (52185189121979) false).map Grid.toRows)
private def box11105_12_gram10_left : Option (Grid 12) := box11105_12_gram10_leftRows.map Grid.ofRows
private theorem box11105_12_gram10_left_eq : splitChild? row11105Orientation.signs box11105_12_gram10_run0 0 0 4 5 (52185189121979) false = box11105_12_gram10_left := by decide +kernel

private def box11105_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram10_run0 0 0 4 5 (52185189121979) true).map Grid.toRows)
private def box11105_12_gram10_right : Option (Grid 12) := box11105_12_gram10_rightRows.map Grid.ofRows
private theorem box11105_12_gram10_right_eq : splitChild? row11105Orientation.signs box11105_12_gram10_run0 0 0 4 5 (52185189121979) true = box11105_12_gram10_right := by decide +kernel

private def box11105_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram10_left.bind (run row11105Orientation.signs 32 0x93bab3a76372a36132102176725463722130321042762176725472612130321042762176725472612130321042762176725472612130321042767261213032102176725442767254213032104276217672542130321042762176725475a4))).map Grid.toRows)
private def box11105_12_gram11_run0 : Option (Grid 12) := box11105_12_gram11_run0Rows.map Grid.ofRows
private theorem box11105_12_gram11_run0_eq : (box11105_12_gram10_left.bind (run row11105Orientation.signs 32 0x93bab3a76372a36132102176725463722130321042762176725472612130321042762176725472612130321042762176725472612130321042767261213032102176725442767254213032104276217672542130321042762176725475a4)) = box11105_12_gram11_run0 := by decide +kernel

private def box11105_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram11_run0.bind (run row11105Orientation.signs 15 0x93bab3a76372a36132102176725463722130321042762176725472612130))).map Grid.toRows)
private def box11105_12_gram11_run32 : Option (Grid 12) := box11105_12_gram11_run32Rows.map Grid.ofRows
private theorem box11105_12_gram11_run32_eq : (box11105_12_gram11_run0.bind (run row11105Orientation.signs 15 0x93bab3a76372a36132102176725463722130321042762176725472612130)) = box11105_12_gram11_run32 := by decide +kernel

private theorem box11105_12_gram11_run : box11105_12_gram10_left.bind (run row11105Orientation.signs 47 0x93bab3a76372a36132102176725463722130321042762176725472612130321042762176725472612130321042762176725472612130321042767261213032102176725442767254213032104276217672542130321042762176725475a4) = box11105_12_gram11_run32 :=
  run_from_eq row11105Orientation.signs 32 15 0x93bab3a76372a36132102176725463722130321042762176725472612130321042762176725472612130321042762176725472612130321042767261213032102176725442767254213032104276217672542130321042762176725475a4 box11105_12_gram11_run0_eq (box11105_12_gram11_run32_eq)

private def box11105_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram11_run32 0 0 6 10 (-74012145196784) false).map Grid.toRows)
private def box11105_12_gram11_left : Option (Grid 12) := box11105_12_gram11_leftRows.map Grid.ofRows
private theorem box11105_12_gram11_left_eq : splitChild? row11105Orientation.signs box11105_12_gram11_run32 0 0 6 10 (-74012145196784) false = box11105_12_gram11_left := by decide +kernel

private def box11105_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram11_run32 0 0 6 10 (-74012145196784) true).map Grid.toRows)
private def box11105_12_gram11_right : Option (Grid 12) := box11105_12_gram11_rightRows.map Grid.ofRows
private theorem box11105_12_gram11_right_eq : splitChild? row11105Orientation.signs box11105_12_gram11_run32 0 0 6 10 (-74012145196784) true = box11105_12_gram11_right := by decide +kernel

private def box11105_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram11_left.bind (run row11105Orientation.signs 9 0xba979783875393ba5398b3a795a4a964a361))).map Grid.toRows)
private def box11105_12_gram12_run0 : Option (Grid 12) := box11105_12_gram12_run0Rows.map Grid.ofRows
private theorem box11105_12_gram12_run0_eq : (box11105_12_gram11_left.bind (run row11105Orientation.signs 9 0xba979783875393ba5398b3a795a4a964a361)) = box11105_12_gram12_run0 := by decide +kernel

private theorem box11105_12_gram12_run : box11105_12_gram11_left.bind (run row11105Orientation.signs 9 0xba979783875393ba5398b3a795a4a964a361) = box11105_12_gram12_run0 :=
  box11105_12_gram12_run0_eq

def box11105_12_gram12 : Tree 12 := .close 9 0xba979783875393ba5398b3a795a4a964a361
private theorem box11105_12_gram12_checked : box11105_12_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram12_run (by decide +kernel)

private def box11105_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram11_right.bind (run row11105Orientation.signs 12 0x9783875397ba93bab3a95398b3a7a9b6a37676a495a4a964))).map Grid.toRows)
private def box11105_12_gram13_run0 : Option (Grid 12) := box11105_12_gram13_run0Rows.map Grid.ofRows
private theorem box11105_12_gram13_run0_eq : (box11105_12_gram11_right.bind (run row11105Orientation.signs 12 0x9783875397ba93bab3a95398b3a7a9b6a37676a495a4a964)) = box11105_12_gram13_run0 := by decide +kernel

private theorem box11105_12_gram13_run : box11105_12_gram11_right.bind (run row11105Orientation.signs 12 0x9783875397ba93bab3a95398b3a7a9b6a37676a495a4a964) = box11105_12_gram13_run0 :=
  box11105_12_gram13_run0_eq

def box11105_12_gram13 : Tree 12 := .close 12 0x9783875397ba93bab3a95398b3a7a9b6a37676a495a4a964
private theorem box11105_12_gram13_checked : box11105_12_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box11105_12_gram13_run (by decide +kernel)

def box11105_12_gram11 : Tree 12 := .split 47 0x93bab3a76372a36132102176725463722130321042762176725472612130321042762176725472612130321042762176725472612130321042767261213032102176725442767254213032104276217672542130321042762176725475a4 6 10 (-74012145196784) box11105_12_gram12 box11105_12_gram13
private theorem box11105_12_gram11_checked : box11105_12_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box11105_12_gram11_run box11105_12_gram11_left_eq box11105_12_gram11_right_eq box11105_12_gram12_checked box11105_12_gram13_checked

private def box11105_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram10_right.bind (run row11105Orientation.signs 6 0x213032102176725475a4a254))).map Grid.toRows)
private def box11105_12_gram14_run0 : Option (Grid 12) := box11105_12_gram14_run0Rows.map Grid.ofRows
private theorem box11105_12_gram14_run0_eq : (box11105_12_gram10_right.bind (run row11105Orientation.signs 6 0x213032102176725475a4a254)) = box11105_12_gram14_run0 := by decide +kernel

private theorem box11105_12_gram14_run : box11105_12_gram10_right.bind (run row11105Orientation.signs 6 0x213032102176725475a4a254) = box11105_12_gram14_run0 :=
  box11105_12_gram14_run0_eq

private def box11105_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram14_run0 0 0 6 10 (-74012145196784) false).map Grid.toRows)
private def box11105_12_gram14_left : Option (Grid 12) := box11105_12_gram14_leftRows.map Grid.ofRows
private theorem box11105_12_gram14_left_eq : splitChild? row11105Orientation.signs box11105_12_gram14_run0 0 0 6 10 (-74012145196784) false = box11105_12_gram14_left := by decide +kernel

private def box11105_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram14_run0 0 0 6 10 (-74012145196784) true).map Grid.toRows)
private def box11105_12_gram14_right : Option (Grid 12) := box11105_12_gram14_rightRows.map Grid.ofRows
private theorem box11105_12_gram14_right_eq : splitChild? row11105Orientation.signs box11105_12_gram14_run0 0 0 6 10 (-74012145196784) true = box11105_12_gram14_right := by decide +kernel

private def box11105_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram14_left.bind (run row11105Orientation.signs 30 0x107371437043437271427042403143212130321072a642762176a2544372713272612130321072a642762176a2542130321072a64276217676ba72a6))).map Grid.toRows)
private def box11105_12_gram15_run0 : Option (Grid 12) := box11105_12_gram15_run0Rows.map Grid.ofRows
private theorem box11105_12_gram15_run0_eq : (box11105_12_gram14_left.bind (run row11105Orientation.signs 30 0x107371437043437271427042403143212130321072a642762176a2544372713272612130321072a642762176a2542130321072a64276217676ba72a6)) = box11105_12_gram15_run0 := by decide +kernel

private theorem box11105_12_gram15_run : box11105_12_gram14_left.bind (run row11105Orientation.signs 30 0x107371437043437271427042403143212130321072a642762176a2544372713272612130321072a642762176a2542130321072a64276217676ba72a6) = box11105_12_gram15_run0 :=
  box11105_12_gram15_run0_eq

def box11105_12_gram15 : Tree 12 := .close 30 0x107371437043437271427042403143212130321072a642762176a2544372713272612130321072a642762176a2542130321072a64276217676ba72a6
private theorem box11105_12_gram15_checked : box11105_12_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram15_run (by decide +kernel)

private def box11105_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram14_right.bind (run row11105Orientation.signs 22 0x3120329792a672a6a2962176a6749764a25492739372321097ba74baa9b6b9a6b4a692a672a64276217676a4))).map Grid.toRows)
private def box11105_12_gram16_run0 : Option (Grid 12) := box11105_12_gram16_run0Rows.map Grid.ofRows
private theorem box11105_12_gram16_run0_eq : (box11105_12_gram14_right.bind (run row11105Orientation.signs 22 0x3120329792a672a6a2962176a6749764a25492739372321097ba74baa9b6b9a6b4a692a672a64276217676a4)) = box11105_12_gram16_run0 := by decide +kernel

private theorem box11105_12_gram16_run : box11105_12_gram14_right.bind (run row11105Orientation.signs 22 0x3120329792a672a6a2962176a6749764a25492739372321097ba74baa9b6b9a6b4a692a672a64276217676a4) = box11105_12_gram16_run0 :=
  box11105_12_gram16_run0_eq

def box11105_12_gram16 : Tree 12 := .close 22 0x3120329792a672a6a2962176a6749764a25492739372321097ba74baa9b6b9a6b4a692a672a64276217676a4
private theorem box11105_12_gram16_checked : box11105_12_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11105_12_gram16_run (by decide +kernel)

def box11105_12_gram14 : Tree 12 := .split 6 0x213032102176725475a4a254 6 10 (-74012145196784) box11105_12_gram15 box11105_12_gram16
private theorem box11105_12_gram14_checked : box11105_12_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box11105_12_gram14_run box11105_12_gram14_left_eq box11105_12_gram14_right_eq box11105_12_gram15_checked box11105_12_gram16_checked

def box11105_12_gram10 : Tree 12 := .split 11 0xa96476baa67474ba72b6b4a6a674b25474bab4a6a164 4 5 (52185189121979) box11105_12_gram11 box11105_12_gram14
private theorem box11105_12_gram10_checked : box11105_12_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_12_gram10_run box11105_12_gram10_left_eq box11105_12_gram10_right_eq box11105_12_gram11_checked box11105_12_gram14_checked

def box11105_12_gram4 : Tree 12 := .split 0 0x0 6 10 (-86907994105656) box11105_12_gram5 box11105_12_gram10
private theorem box11105_12_gram4_checked : box11105_12_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_12_gram4_run box11105_12_gram4_left_eq box11105_12_gram4_right_eq box11105_12_gram5_checked box11105_12_gram10_checked

private theorem box11105_12_gram17_run : box11105_12_gram3_right.bind (run row11105Orientation.signs 0 0x0) = box11105_12_gram3_right :=
  run_from_zero row11105Orientation.signs 0 box11105_12_gram3_right

private def box11105_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram3_right 0 0 6 10 (-86907994105656) false).map Grid.toRows)
private def box11105_12_gram17_left : Option (Grid 12) := box11105_12_gram17_leftRows.map Grid.ofRows
private theorem box11105_12_gram17_left_eq : splitChild? row11105Orientation.signs box11105_12_gram3_right 0 0 6 10 (-86907994105656) false = box11105_12_gram17_left := by decide +kernel

private def box11105_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram3_right 0 0 6 10 (-86907994105656) true).map Grid.toRows)
private def box11105_12_gram17_right : Option (Grid 12) := box11105_12_gram17_rightRows.map Grid.ofRows
private theorem box11105_12_gram17_right_eq : splitChild? row11105Orientation.signs box11105_12_gram3_right 0 0 6 10 (-86907994105656) true = box11105_12_gram17_right := by decide +kernel

private def box11105_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram17_left.bind (run row11105Orientation.signs 3 0xa17676baa964))).map Grid.toRows)
private def box11105_12_gram18_run0 : Option (Grid 12) := box11105_12_gram18_run0Rows.map Grid.ofRows
private theorem box11105_12_gram18_run0_eq : (box11105_12_gram17_left.bind (run row11105Orientation.signs 3 0xa17676baa964)) = box11105_12_gram18_run0 := by decide +kernel

private theorem box11105_12_gram18_run : box11105_12_gram17_left.bind (run row11105Orientation.signs 3 0xa17676baa964) = box11105_12_gram18_run0 :=
  box11105_12_gram18_run0_eq

private def box11105_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram18_run0 0 0 4 5 (95250332354403) false).map Grid.toRows)
private def box11105_12_gram18_left : Option (Grid 12) := box11105_12_gram18_leftRows.map Grid.ofRows
private theorem box11105_12_gram18_left_eq : splitChild? row11105Orientation.signs box11105_12_gram18_run0 0 0 4 5 (95250332354403) false = box11105_12_gram18_left := by decide +kernel

private def box11105_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram18_run0 0 0 4 5 (95250332354403) true).map Grid.toRows)
private def box11105_12_gram18_right : Option (Grid 12) := box11105_12_gram18_rightRows.map Grid.ofRows
private theorem box11105_12_gram18_right_eq : splitChild? row11105Orientation.signs box11105_12_gram18_run0 0 0 4 5 (95250332354403) true = box11105_12_gram18_right := by decide +kernel

private def box11105_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram18_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_12_gram19_run0 : Option (Grid 12) := box11105_12_gram19_run0Rows.map Grid.ofRows
private theorem box11105_12_gram19_run0_eq : (box11105_12_gram18_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_12_gram19_run0 := by decide +kernel

private theorem box11105_12_gram19_run : box11105_12_gram18_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_12_gram19_run0 :=
  box11105_12_gram19_run0_eq

private def box11105_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram19_run0 0 0 6 10 (-102643386260403) false).map Grid.toRows)
private def box11105_12_gram19_left : Option (Grid 12) := box11105_12_gram19_leftRows.map Grid.ofRows
private theorem box11105_12_gram19_left_eq : splitChild? row11105Orientation.signs box11105_12_gram19_run0 0 0 6 10 (-102643386260403) false = box11105_12_gram19_left := by decide +kernel

private def box11105_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram19_run0 0 0 6 10 (-102643386260403) true).map Grid.toRows)
private def box11105_12_gram19_right : Option (Grid 12) := box11105_12_gram19_rightRows.map Grid.ofRows
private theorem box11105_12_gram19_right_eq : splitChild? row11105Orientation.signs box11105_12_gram19_run0 0 0 6 10 (-102643386260403) true = box11105_12_gram19_right := by decide +kernel

private def box11105_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram19_left.bind (run row11105Orientation.signs 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2))).map Grid.toRows)
private def box11105_12_gram20_run0 : Option (Grid 12) := box11105_12_gram20_run0Rows.map Grid.ofRows
private theorem box11105_12_gram20_run0_eq : (box11105_12_gram19_left.bind (run row11105Orientation.signs 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2)) = box11105_12_gram20_run0 := by decide +kernel

private theorem box11105_12_gram20_run : box11105_12_gram19_left.bind (run row11105Orientation.signs 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2) = box11105_12_gram20_run0 :=
  box11105_12_gram20_run0_eq

def box11105_12_gram20 : Tree 12 := .close 17 0x978397ba93ba87a9b3a9b3a7b9a697a6a376a96476baa6b763b776baa6b776ba63a2
private theorem box11105_12_gram20_checked : box11105_12_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram20_run (by decide +kernel)

private def box11105_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram19_right.bind (run row11105Orientation.signs 32 0x8097907487a3a893978387537043a3724372754253429042704272619031403143212130321093bab3a772a691a6a3769276427621766394a25493a263724372726143212130321092a672a642762176a25443a22130321072a642762176a25472542130321042762176725472a672a575a497ba76ba74bab4a6))).map Grid.toRows)
private def box11105_12_gram21_run0 : Option (Grid 12) := box11105_12_gram21_run0Rows.map Grid.ofRows
private theorem box11105_12_gram21_run0_eq : (box11105_12_gram19_right.bind (run row11105Orientation.signs 32 0x8097907487a3a893978387537043a3724372754253429042704272619031403143212130321093bab3a772a691a6a3769276427621766394a25493a263724372726143212130321092a672a642762176a25443a22130321072a642762176a25472542130321042762176725472a672a575a497ba76ba74bab4a6)) = box11105_12_gram21_run0 := by decide +kernel

private def box11105_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram21_run0.bind (run row11105Orientation.signs 29 0x8097907487a3a893978387537043a3724372754253429042704272619031403143212130321093bab3a772a691a6a3769276427621766394a254))).map Grid.toRows)
private def box11105_12_gram21_run32 : Option (Grid 12) := box11105_12_gram21_run32Rows.map Grid.ofRows
private theorem box11105_12_gram21_run32_eq : (box11105_12_gram21_run0.bind (run row11105Orientation.signs 29 0x8097907487a3a893978387537043a3724372754253429042704272619031403143212130321093bab3a772a691a6a3769276427621766394a254)) = box11105_12_gram21_run32 := by decide +kernel

private theorem box11105_12_gram21_run : box11105_12_gram19_right.bind (run row11105Orientation.signs 61 0x8097907487a3a893978387537043a3724372754253429042704272619031403143212130321093bab3a772a691a6a3769276427621766394a25493a263724372726143212130321092a672a642762176a25443a22130321072a642762176a25472542130321042762176725472a672a575a497ba76ba74bab4a6) = box11105_12_gram21_run32 :=
  run_from_eq row11105Orientation.signs 32 29 0x8097907487a3a893978387537043a3724372754253429042704272619031403143212130321093bab3a772a691a6a3769276427621766394a25493a263724372726143212130321092a672a642762176a25443a22130321072a642762176a25472542130321042762176725472a672a575a497ba76ba74bab4a6 box11105_12_gram21_run0_eq (box11105_12_gram21_run32_eq)

def box11105_12_gram21 : Tree 12 := .close 61 0x8097907487a3a893978387537043a3724372754253429042704272619031403143212130321093bab3a772a691a6a3769276427621766394a25493a263724372726143212130321092a672a642762176a25443a22130321072a642762176a25472542130321042762176725472a672a575a497ba76ba74bab4a6
private theorem box11105_12_gram21_checked : box11105_12_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box11105_12_gram21_run (by decide +kernel)

def box11105_12_gram19 : Tree 12 := .split 1 0xa254 6 10 (-102643386260403) box11105_12_gram20 box11105_12_gram21
private theorem box11105_12_gram19_checked : box11105_12_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box11105_12_gram19_run box11105_12_gram19_left_eq box11105_12_gram19_right_eq box11105_12_gram20_checked box11105_12_gram21_checked

private def box11105_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram18_right.bind (run row11105Orientation.signs 9 0x93b5869484528152534242a595a451a48254))).map Grid.toRows)
private def box11105_12_gram22_run0 : Option (Grid 12) := box11105_12_gram22_run0Rows.map Grid.ofRows
private theorem box11105_12_gram22_run0_eq : (box11105_12_gram18_right.bind (run row11105Orientation.signs 9 0x93b5869484528152534242a595a451a48254)) = box11105_12_gram22_run0 := by decide +kernel

private theorem box11105_12_gram22_run : box11105_12_gram18_right.bind (run row11105Orientation.signs 9 0x93b5869484528152534242a595a451a48254) = box11105_12_gram22_run0 :=
  box11105_12_gram22_run0_eq

private def box11105_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram22_run0 0 0 6 10 (-102643386260403) false).map Grid.toRows)
private def box11105_12_gram22_left : Option (Grid 12) := box11105_12_gram22_leftRows.map Grid.ofRows
private theorem box11105_12_gram22_left_eq : splitChild? row11105Orientation.signs box11105_12_gram22_run0 0 0 6 10 (-102643386260403) false = box11105_12_gram22_left := by decide +kernel

private def box11105_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram22_run0 0 0 6 10 (-102643386260403) true).map Grid.toRows)
private def box11105_12_gram22_right : Option (Grid 12) := box11105_12_gram22_rightRows.map Grid.ofRows
private theorem box11105_12_gram22_right_eq : splitChild? row11105Orientation.signs box11105_12_gram22_run0 0 0 6 10 (-102643386260403) true = box11105_12_gram22_right := by decide +kernel

private def box11105_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram22_left.bind (run row11105Orientation.signs 21 0x64979783876176ba93baa6b7a3b7b3a7b3956174865476ba74baa3b7b9a6b4a693b5b39595a465a4a964))).map Grid.toRows)
private def box11105_12_gram23_run0 : Option (Grid 12) := box11105_12_gram23_run0Rows.map Grid.ofRows
private theorem box11105_12_gram23_run0_eq : (box11105_12_gram22_left.bind (run row11105Orientation.signs 21 0x64979783876176ba93baa6b7a3b7b3a7b3956174865476ba74baa3b7b9a6b4a693b5b39595a465a4a964)) = box11105_12_gram23_run0 := by decide +kernel

private theorem box11105_12_gram23_run : box11105_12_gram22_left.bind (run row11105Orientation.signs 21 0x64979783876176ba93baa6b7a3b7b3a7b3956174865476ba74baa3b7b9a6b4a693b5b39595a465a4a964) = box11105_12_gram23_run0 :=
  box11105_12_gram23_run0_eq

def box11105_12_gram23 : Tree 12 := .close 21 0x64979783876176ba93baa6b7a3b7b3a7b3956174865476ba74baa3b7b9a6b4a693b5b39595a465a4a964
private theorem box11105_12_gram23_checked : box11105_12_gram23.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram23_run (by decide +kernel)

private def box11105_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram22_right.bind (run row11105Orientation.signs 26 0x9783876181b59375b1a451a4869497838761b8a98496a17675a4b8548654815297ba76ba74bab4a693b595a465a451a4a964a164))).map Grid.toRows)
private def box11105_12_gram24_run0 : Option (Grid 12) := box11105_12_gram24_run0Rows.map Grid.ofRows
private theorem box11105_12_gram24_run0_eq : (box11105_12_gram22_right.bind (run row11105Orientation.signs 26 0x9783876181b59375b1a451a4869497838761b8a98496a17675a4b8548654815297ba76ba74bab4a693b595a465a451a4a964a164)) = box11105_12_gram24_run0 := by decide +kernel

private theorem box11105_12_gram24_run : box11105_12_gram22_right.bind (run row11105Orientation.signs 26 0x9783876181b59375b1a451a4869497838761b8a98496a17675a4b8548654815297ba76ba74bab4a693b595a465a451a4a964a164) = box11105_12_gram24_run0 :=
  box11105_12_gram24_run0_eq

def box11105_12_gram24 : Tree 12 := .close 26 0x9783876181b59375b1a451a4869497838761b8a98496a17675a4b8548654815297ba76ba74bab4a693b595a465a451a4a964a164
private theorem box11105_12_gram24_checked : box11105_12_gram24.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box11105_12_gram24_run (by decide +kernel)

def box11105_12_gram22 : Tree 12 := .split 9 0x93b5869484528152534242a595a451a48254 6 10 (-102643386260403) box11105_12_gram23 box11105_12_gram24
private theorem box11105_12_gram22_checked : box11105_12_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box11105_12_gram22_run box11105_12_gram22_left_eq box11105_12_gram22_right_eq box11105_12_gram23_checked box11105_12_gram24_checked

def box11105_12_gram18 : Tree 12 := .split 3 0xa17676baa964 4 5 (95250332354403) box11105_12_gram19 box11105_12_gram22
private theorem box11105_12_gram18_checked : box11105_12_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box11105_12_gram18_run box11105_12_gram18_left_eq box11105_12_gram18_right_eq box11105_12_gram19_checked box11105_12_gram22_checked

private def box11105_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram17_right.bind (run row11105Orientation.signs 16 0x97ba76ba74baa964b4a691a6b1a451a4a674a174976474bab8a9b9a6b4a6a164))).map Grid.toRows)
private def box11105_12_gram25_run0 : Option (Grid 12) := box11105_12_gram25_run0Rows.map Grid.ofRows
private theorem box11105_12_gram25_run0_eq : (box11105_12_gram17_right.bind (run row11105Orientation.signs 16 0x97ba76ba74baa964b4a691a6b1a451a4a674a174976474bab8a9b9a6b4a6a164)) = box11105_12_gram25_run0 := by decide +kernel

private theorem box11105_12_gram25_run : box11105_12_gram17_right.bind (run row11105Orientation.signs 16 0x97ba76ba74baa964b4a691a6b1a451a4a674a174976474bab8a9b9a6b4a6a164) = box11105_12_gram25_run0 :=
  box11105_12_gram25_run0_eq

private def box11105_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram25_run0 0 0 4 5 (95250332354403) false).map Grid.toRows)
private def box11105_12_gram25_left : Option (Grid 12) := box11105_12_gram25_leftRows.map Grid.ofRows
private theorem box11105_12_gram25_left_eq : splitChild? row11105Orientation.signs box11105_12_gram25_run0 0 0 4 5 (95250332354403) false = box11105_12_gram25_left := by decide +kernel

private def box11105_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_12_gram25_run0 0 0 4 5 (95250332354403) true).map Grid.toRows)
private def box11105_12_gram25_right : Option (Grid 12) := box11105_12_gram25_rightRows.map Grid.ofRows
private theorem box11105_12_gram25_right_eq : splitChild? row11105Orientation.signs box11105_12_gram25_run0 0 0 4 5 (95250332354403) true = box11105_12_gram25_right := by decide +kernel

private def box11105_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram25_left.bind (run row11105Orientation.signs 32 0x9174978391738753714393724372754291427142973272617241532143212130321092a672a642962176a2549273934272414321213032104276217643722130321072a6219472542130321092a621a672a575a4a254))).map Grid.toRows)
private def box11105_12_gram26_run0 : Option (Grid 12) := box11105_12_gram26_run0Rows.map Grid.ofRows
private theorem box11105_12_gram26_run0_eq : (box11105_12_gram25_left.bind (run row11105Orientation.signs 32 0x9174978391738753714393724372754291427142973272617241532143212130321092a672a642962176a2549273934272414321213032104276217643722130321072a6219472542130321092a621a672a575a4a254)) = box11105_12_gram26_run0 := by decide +kernel

private def box11105_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram26_run0.bind (run row11105Orientation.signs 11 0x91749783917387537143937243727542914271429732))).map Grid.toRows)
private def box11105_12_gram26_run32 : Option (Grid 12) := box11105_12_gram26_run32Rows.map Grid.ofRows
private theorem box11105_12_gram26_run32_eq : (box11105_12_gram26_run0.bind (run row11105Orientation.signs 11 0x91749783917387537143937243727542914271429732)) = box11105_12_gram26_run32 := by decide +kernel

private theorem box11105_12_gram26_run : box11105_12_gram25_left.bind (run row11105Orientation.signs 43 0x9174978391738753714393724372754291427142973272617241532143212130321092a672a642962176a2549273934272414321213032104276217643722130321072a6219472542130321092a621a672a575a4a254) = box11105_12_gram26_run32 :=
  run_from_eq row11105Orientation.signs 32 11 0x9174978391738753714393724372754291427142973272617241532143212130321092a672a642962176a2549273934272414321213032104276217643722130321072a6219472542130321092a621a672a575a4a254 box11105_12_gram26_run0_eq (box11105_12_gram26_run32_eq)

def box11105_12_gram26 : Tree 12 := .close 43 0x9174978391738753714393724372754291427142973272617241532143212130321092a672a642962176a2549273934272414321213032104276217643722130321072a6219472542130321092a621a672a575a4a254
private theorem box11105_12_gram26_checked : box11105_12_gram26.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box11105_12_gram26_run (by decide +kernel)

private def box11105_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram25_right.bind (run row11105Orientation.signs 32 0x9783876193bab3a9a3b793b581b5b395b3759375b1a48694a1549783b8538452513286718761534121303210217693b581b572a542a5b5a495a475a451a48694b854a254845243525342))).map Grid.toRows)
private def box11105_12_gram27_run0 : Option (Grid 12) := box11105_12_gram27_run0Rows.map Grid.ofRows
private theorem box11105_12_gram27_run0_eq : (box11105_12_gram25_right.bind (run row11105Orientation.signs 32 0x9783876193bab3a9a3b793b581b5b395b3759375b1a48694a1549783b8538452513286718761534121303210217693b581b572a542a5b5a495a475a451a48694b854a254845243525342)) = box11105_12_gram27_run0 := by decide +kernel

private def box11105_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram27_run0.bind (run row11105Orientation.signs 5 0x9783876193bab3a9a3b7))).map Grid.toRows)
private def box11105_12_gram27_run32 : Option (Grid 12) := box11105_12_gram27_run32Rows.map Grid.ofRows
private theorem box11105_12_gram27_run32_eq : (box11105_12_gram27_run0.bind (run row11105Orientation.signs 5 0x9783876193bab3a9a3b7)) = box11105_12_gram27_run32 := by decide +kernel

private theorem box11105_12_gram27_run : box11105_12_gram25_right.bind (run row11105Orientation.signs 37 0x9783876193bab3a9a3b793b581b5b395b3759375b1a48694a1549783b8538452513286718761534121303210217693b581b572a542a5b5a495a475a451a48694b854a254845243525342) = box11105_12_gram27_run32 :=
  run_from_eq row11105Orientation.signs 32 5 0x9783876193bab3a9a3b793b581b5b395b3759375b1a48694a1549783b8538452513286718761534121303210217693b581b572a542a5b5a495a475a451a48694b854a254845243525342 box11105_12_gram27_run0_eq (box11105_12_gram27_run32_eq)

def box11105_12_gram27 : Tree 12 := .close 37 0x9783876193bab3a9a3b793b581b5b395b3759375b1a48694a1549783b8538452513286718761534121303210217693b581b572a542a5b5a495a475a451a48694b854a254845243525342
private theorem box11105_12_gram27_checked : box11105_12_gram27.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box11105_12_gram27_run (by decide +kernel)

def box11105_12_gram25 : Tree 12 := .split 16 0x97ba76ba74baa964b4a691a6b1a451a4a674a174976474bab8a9b9a6b4a6a164 4 5 (95250332354403) box11105_12_gram26 box11105_12_gram27
private theorem box11105_12_gram25_checked : box11105_12_gram25.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box11105_12_gram25_run box11105_12_gram25_left_eq box11105_12_gram25_right_eq box11105_12_gram26_checked box11105_12_gram27_checked

def box11105_12_gram17 : Tree 12 := .split 0 0x0 6 10 (-86907994105656) box11105_12_gram18 box11105_12_gram25
private theorem box11105_12_gram17_checked : box11105_12_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_12_gram17_run box11105_12_gram17_left_eq box11105_12_gram17_right_eq box11105_12_gram18_checked box11105_12_gram25_checked

def box11105_12_gram3 : Tree 12 := .split 0 0x0 4 5 (73717760738191) box11105_12_gram4 box11105_12_gram17
private theorem box11105_12_gram3_checked : box11105_12_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_12_gram3_run box11105_12_gram3_left_eq box11105_12_gram3_right_eq box11105_12_gram4_checked box11105_12_gram17_checked

def box11105_12_gram1 : Tree 12 := .split 1 0x76ba 6 10 (-118378778415149) box11105_12_gram2 box11105_12_gram3
private theorem box11105_12_gram1_checked : box11105_12_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_12_gram1_run box11105_12_gram1_left_eq box11105_12_gram1_right_eq box11105_12_gram2_checked box11105_12_gram3_checked

private def box11105_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram0_right.bind (run row11105Orientation.signs 32 0x76a4a694769497838742a9b7a6b7b9a772b676949783874272412130321076ba93baa3b7b3a7b395a6422130321093baa3b7b3a7b395a254954221303210a3b7b29693b5b3959564926472642164845265425342549693b542a595a46574925482545342))).map Grid.toRows)
private def box11105_12_gram28_run0 : Option (Grid 12) := box11105_12_gram28_run0Rows.map Grid.ofRows
private theorem box11105_12_gram28_run0_eq : (box11105_12_gram0_right.bind (run row11105Orientation.signs 32 0x76a4a694769497838742a9b7a6b7b9a772b676949783874272412130321076ba93baa3b7b3a7b395a6422130321093baa3b7b3a7b395a254954221303210a3b7b29693b5b3959564926472642164845265425342549693b542a595a46574925482545342)) = box11105_12_gram28_run0 := by decide +kernel

private def box11105_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_12_gram28_run0.bind (run row11105Orientation.signs 18 0x76a4a694769497838742a9b7a6b7b9a772b676949783874272412130321076ba93baa3b7))).map Grid.toRows)
private def box11105_12_gram28_run32 : Option (Grid 12) := box11105_12_gram28_run32Rows.map Grid.ofRows
private theorem box11105_12_gram28_run32_eq : (box11105_12_gram28_run0.bind (run row11105Orientation.signs 18 0x76a4a694769497838742a9b7a6b7b9a772b676949783874272412130321076ba93baa3b7)) = box11105_12_gram28_run32 := by decide +kernel

private theorem box11105_12_gram28_run : box11105_12_gram0_right.bind (run row11105Orientation.signs 50 0x76a4a694769497838742a9b7a6b7b9a772b676949783874272412130321076ba93baa3b7b3a7b395a6422130321093baa3b7b3a7b395a254954221303210a3b7b29693b5b3959564926472642164845265425342549693b542a595a46574925482545342) = box11105_12_gram28_run32 :=
  run_from_eq row11105Orientation.signs 32 18 0x76a4a694769497838742a9b7a6b7b9a772b676949783874272412130321076ba93baa3b7b3a7b395a6422130321093baa3b7b3a7b395a254954221303210a3b7b29693b5b3959564926472642164845265425342549693b542a595a46574925482545342 box11105_12_gram28_run0_eq (box11105_12_gram28_run32_eq)

def box11105_12_gram28 : Tree 12 := .close 50 0x76a4a694769497838742a9b7a6b7b9a772b676949783874272412130321076ba93baa3b7b3a7b395a6422130321093baa3b7b3a7b395a254954221303210a3b7b29693b5b3959564926472642164845265425342549693b542a595a46574925482545342
private theorem box11105_12_gram28_checked : box11105_12_gram28.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_12_gram28_run (by decide +kernel)

def box11105_12_gram0 : Tree 12 := .split 10 0x2140a3b7b3a74021214097baa3b797a472a4a674 4 5 (116782903970615) box11105_12_gram1 box11105_12_gram28
private theorem box11105_12_gram0_checked : box11105_12_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_12_start = true :=
  Tree.checkToFrom_split_eq box11105_12_gram0_run box11105_12_gram0_left_eq box11105_12_gram0_right_eq box11105_12_gram1_checked box11105_12_gram28_checked

def box11105_12 : CoherenceTree 12 := .box box11105_12_gram0

theorem box11105_12_checked : box11105_12.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11105_12_gram0)
    box11105_12_start_eq box11105_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
