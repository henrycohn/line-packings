module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box16963_3_start : Option (Grid 12) := box16963_3_startRows.map Grid.ofRows
private theorem box16963_3_start_eq : (some (angleStart row16963Pattern row16963Cuts (207482242207841, 207851678114774))) = box16963_3_start := by decide +kernel

private def box16963_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_start.bind (run row16963Orientation.signs 7 0xa264a7426542a041402121403210))).map Grid.toRows)
private def box16963_3_gram0_run0 : Option (Grid 12) := box16963_3_gram0_run0Rows.map Grid.ofRows
private theorem box16963_3_gram0_run0_eq : (box16963_3_start.bind (run row16963Orientation.signs 7 0xa264a7426542a041402121403210)) = box16963_3_gram0_run0 := by decide +kernel

private theorem box16963_3_gram0_run : box16963_3_start.bind (run row16963Orientation.signs 7 0xa264a7426542a041402121403210) = box16963_3_gram0_run0 :=
  box16963_3_gram0_run0_eq

private def box16963_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_3_gram0_run0 0 0 0 4 (69426939212290) false).map Grid.toRows)
private def box16963_3_gram0_left : Option (Grid 12) := box16963_3_gram0_leftRows.map Grid.ofRows
private theorem box16963_3_gram0_left_eq : splitChild? row16963Orientation.signs box16963_3_gram0_run0 0 0 0 4 (69426939212290) false = box16963_3_gram0_left := by decide +kernel

private def box16963_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_3_gram0_run0 0 0 0 4 (69426939212290) true).map Grid.toRows)
private def box16963_3_gram0_right : Option (Grid 12) := box16963_3_gram0_rightRows.map Grid.ofRows
private theorem box16963_3_gram0_right_eq : splitChild? row16963Orientation.signs box16963_3_gram0_run0 0 0 0 4 (69426939212290) true = box16963_3_gram0_right := by decide +kernel

private def box16963_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram0_left.bind (run row16963Orientation.signs 6 0x94609260a096607270427064))).map Grid.toRows)
private def box16963_3_gram1_run0 : Option (Grid 12) := box16963_3_gram1_run0Rows.map Grid.ofRows
private theorem box16963_3_gram1_run0_eq : (box16963_3_gram0_left.bind (run row16963Orientation.signs 6 0x94609260a096607270427064)) = box16963_3_gram1_run0 := by decide +kernel

private theorem box16963_3_gram1_run : box16963_3_gram0_left.bind (run row16963Orientation.signs 6 0x94609260a096607270427064) = box16963_3_gram1_run0 :=
  box16963_3_gram1_run0_eq

private def box16963_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_3_gram1_run0 0 0 0 4 (46916329038270) false).map Grid.toRows)
private def box16963_3_gram1_left : Option (Grid 12) := box16963_3_gram1_leftRows.map Grid.ofRows
private theorem box16963_3_gram1_left_eq : splitChild? row16963Orientation.signs box16963_3_gram1_run0 0 0 0 4 (46916329038270) false = box16963_3_gram1_left := by decide +kernel

private def box16963_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_3_gram1_run0 0 0 0 4 (46916329038270) true).map Grid.toRows)
private def box16963_3_gram1_right : Option (Grid 12) := box16963_3_gram1_rightRows.map Grid.ofRows
private theorem box16963_3_gram1_right_eq : splitChild? row16963Orientation.signs box16963_3_gram1_run0 0 0 0 4 (46916329038270) true = box16963_3_gram1_right := by decide +kernel

private def box16963_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram1_left.bind (run row16963Orientation.signs 32 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310b0a6a2b5b2a5a094b042a0429460a140b097a276a2b5b4a5b2a5a794a094904354a294606340a276a2b5b2a5a794a29460727042432194609240324021404310))).map Grid.toRows)
private def box16963_3_gram2_run0 : Option (Grid 12) := box16963_3_gram2_run0Rows.map Grid.ofRows
private theorem box16963_3_gram2_run0_eq : (box16963_3_gram1_left.bind (run row16963Orientation.signs 32 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310b0a6a2b5b2a5a094b042a0429460a140b097a276a2b5b4a5b2a5a794a094904354a294606340a276a2b5b2a5a794a29460727042432194609240324021404310)) = box16963_3_gram2_run0 := by decide +kernel

private def box16963_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram2_run0.bind (run row16963Orientation.signs 32 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310))).map Grid.toRows)
private def box16963_3_gram2_run32 : Option (Grid 12) := box16963_3_gram2_run32Rows.map Grid.ofRows
private theorem box16963_3_gram2_run32_eq : (box16963_3_gram2_run0.bind (run row16963Orientation.signs 32 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310)) = box16963_3_gram2_run32 := by decide +kernel

private def box16963_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram2_run32.bind (run row16963Orientation.signs 14 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394))).map Grid.toRows)
private def box16963_3_gram2_run64 : Option (Grid 12) := box16963_3_gram2_run64Rows.map Grid.ofRows
private theorem box16963_3_gram2_run64_eq : (box16963_3_gram2_run32.bind (run row16963Orientation.signs 14 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394)) = box16963_3_gram2_run64 := by decide +kernel

private theorem box16963_3_gram2_run : box16963_3_gram1_left.bind (run row16963Orientation.signs 78 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310b0a6a2b5b2a5a094b042a0429460a140b097a276a2b5b4a5b2a5a794a094904354a294606340a276a2b5b2a5a794a29460727042432194609240324021404310) = box16963_3_gram2_run64 :=
  run_from_eq row16963Orientation.signs 32 46 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310b0a6a2b5b2a5a094b042a0429460a140b097a276a2b5b4a5b2a5a794a094904354a294606340a276a2b5b2a5a794a29460727042432194609240324021404310 box16963_3_gram2_run0_eq (run_from_eq row16963Orientation.signs 32 14 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310 box16963_3_gram2_run32_eq (box16963_3_gram2_run64_eq))

def box16963_3_gram2 : Tree 12 := .close 78 0x732032a973b8a397b38797a6a276a2b5b7a5b2a5738592a4a7945394b762a762956275626542b3427342534294a094604360a940a640a31054ba63a992a690a6a276a2b5b4a5b2a5904365b254a2a042b490a640a24092405320a310b0a6a2b5b2a5a094b042a0429460a140b097a276a2b5b4a5b2a5a794a094904354a294606340a276a2b5b2a5a794a29460727042432194609240324021404310
private theorem box16963_3_gram2_checked : box16963_3_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box16963_3_gram2_run (by decide +kernel)

private def box16963_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram1_right.bind (run row16963Orientation.signs 32 0xb182b172b132b7818271b321b2a5b1a2b762a142a276a2b5b2a5a794a1749460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310))).map Grid.toRows)
private def box16963_3_gram3_run0 : Option (Grid 12) := box16963_3_gram3_run0Rows.map Grid.ofRows
private theorem box16963_3_gram3_run0_eq : (box16963_3_gram1_right.bind (run row16963Orientation.signs 32 0xb182b172b132b7818271b321b2a5b1a2b762a142a276a2b5b2a5a794a1749460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310)) = box16963_3_gram3_run0 := by decide +kernel

private def box16963_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram3_run0.bind (run row16963Orientation.signs 3 0xb182b172b132))).map Grid.toRows)
private def box16963_3_gram3_run32 : Option (Grid 12) := box16963_3_gram3_run32Rows.map Grid.ofRows
private theorem box16963_3_gram3_run32_eq : (box16963_3_gram3_run0.bind (run row16963Orientation.signs 3 0xb182b172b132)) = box16963_3_gram3_run32 := by decide +kernel

private theorem box16963_3_gram3_run : box16963_3_gram1_right.bind (run row16963Orientation.signs 35 0xb182b172b132b7818271b321b2a5b1a2b762a142a276a2b5b2a5a794a1749460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310) = box16963_3_gram3_run32 :=
  run_from_eq row16963Orientation.signs 32 3 0xb182b172b132b7818271b321b2a5b1a2b762a142a276a2b5b2a5a794a1749460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310 box16963_3_gram3_run0_eq (box16963_3_gram3_run32_eq)

def box16963_3_gram3 : Tree 12 := .close 35 0xb182b172b132b7818271b321b2a5b1a2b762a142a276a2b5b2a5a794a1749460b186a276a2b5b2a5a794a2947164924390436142946092609043617260727042324021404310
private theorem box16963_3_gram3_checked : box16963_3_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box16963_3_gram3_run (by decide +kernel)

def box16963_3_gram1 : Tree 12 := .split 6 0x94609260a096607270427064 0 4 (46916329038270) box16963_3_gram2 box16963_3_gram3
private theorem box16963_3_gram1_checked : box16963_3_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_3_gram1_run box16963_3_gram1_left_eq box16963_3_gram1_right_eq box16963_3_gram2_checked box16963_3_gram3_checked

private def box16963_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram0_right.bind (run row16963Orientation.signs 18 0x507671646582614270428271214040212140716461424021214070646172604240212140))).map Grid.toRows)
private def box16963_3_gram4_run0 : Option (Grid 12) := box16963_3_gram4_run0Rows.map Grid.ofRows
private theorem box16963_3_gram4_run0_eq : (box16963_3_gram0_right.bind (run row16963Orientation.signs 18 0x507671646582614270428271214040212140716461424021214070646172604240212140)) = box16963_3_gram4_run0 := by decide +kernel

private theorem box16963_3_gram4_run : box16963_3_gram0_right.bind (run row16963Orientation.signs 18 0x507671646582614270428271214040212140716461424021214070646172604240212140) = box16963_3_gram4_run0 :=
  box16963_3_gram4_run0_eq

private def box16963_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_3_gram4_run0 0 0 0 4 (85810957517450) false).map Grid.toRows)
private def box16963_3_gram4_left : Option (Grid 12) := box16963_3_gram4_leftRows.map Grid.ofRows
private theorem box16963_3_gram4_left_eq : splitChild? row16963Orientation.signs box16963_3_gram4_run0 0 0 0 4 (85810957517450) false = box16963_3_gram4_left := by decide +kernel

private def box16963_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_3_gram4_run0 0 0 0 4 (85810957517450) true).map Grid.toRows)
private def box16963_3_gram4_right : Option (Grid 12) := box16963_3_gram4_rightRows.map Grid.ofRows
private theorem box16963_3_gram4_right_eq : splitChild? row16963Orientation.signs box16963_3_gram4_run0 0 0 0 4 (85810957517450) true = box16963_3_gram4_right := by decide +kernel

private def box16963_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram4_left.bind (run row16963Orientation.signs 14 0x42a5a294924354329460532053876072734270425340324054204310))).map Grid.toRows)
private def box16963_3_gram5_run0 : Option (Grid 12) := box16963_3_gram5_run0Rows.map Grid.ofRows
private theorem box16963_3_gram5_run0_eq : (box16963_3_gram4_left.bind (run row16963Orientation.signs 14 0x42a5a294924354329460532053876072734270425340324054204310)) = box16963_3_gram5_run0 := by decide +kernel

private theorem box16963_3_gram5_run : box16963_3_gram4_left.bind (run row16963Orientation.signs 14 0x42a5a294924354329460532053876072734270425340324054204310) = box16963_3_gram5_run0 :=
  box16963_3_gram5_run0_eq

def box16963_3_gram5 : Tree 12 := .close 14 0x42a5a294924354329460532053876072734270425340324054204310
private theorem box16963_3_gram5_checked : box16963_3_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box16963_3_gram5_run (by decide +kernel)

private def box16963_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_3_gram4_right.bind (run row16963Orientation.signs 28 0x8043847280528432827182515170214051204310321050767164806365825182634261427042604281328271402132402140512043103210))).map Grid.toRows)
private def box16963_3_gram6_run0 : Option (Grid 12) := box16963_3_gram6_run0Rows.map Grid.ofRows
private theorem box16963_3_gram6_run0_eq : (box16963_3_gram4_right.bind (run row16963Orientation.signs 28 0x8043847280528432827182515170214051204310321050767164806365825182634261427042604281328271402132402140512043103210)) = box16963_3_gram6_run0 := by decide +kernel

private theorem box16963_3_gram6_run : box16963_3_gram4_right.bind (run row16963Orientation.signs 28 0x8043847280528432827182515170214051204310321050767164806365825182634261427042604281328271402132402140512043103210) = box16963_3_gram6_run0 :=
  box16963_3_gram6_run0_eq

def box16963_3_gram6 : Tree 12 := .close 28 0x8043847280528432827182515170214051204310321050767164806365825182634261427042604281328271402132402140512043103210
private theorem box16963_3_gram6_checked : box16963_3_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box16963_3_gram6_run (by decide +kernel)

def box16963_3_gram4 : Tree 12 := .split 18 0x507671646582614270428271214040212140716461424021214070646172604240212140 0 4 (85810957517450) box16963_3_gram5 box16963_3_gram6
private theorem box16963_3_gram4_checked : box16963_3_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_3_gram4_run box16963_3_gram4_left_eq box16963_3_gram4_right_eq box16963_3_gram5_checked box16963_3_gram6_checked

def box16963_3_gram0 : Tree 12 := .split 7 0xa264a7426542a041402121403210 0 4 (69426939212290) box16963_3_gram1 box16963_3_gram4
private theorem box16963_3_gram0_checked : box16963_3_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_3_start = true :=
  Tree.checkToFrom_split_eq box16963_3_gram0_run box16963_3_gram0_left_eq box16963_3_gram0_right_eq box16963_3_gram1_checked box16963_3_gram4_checked

def box16963_3 : CoherenceTree 12 := .box box16963_3_gram0

theorem box16963_3_checked : box16963_3.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box16963_3_gram0)
    box16963_3_start_eq box16963_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
