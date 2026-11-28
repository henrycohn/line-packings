module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10526_10_start : Option (Grid 12) := box10526_10_startRows.map Grid.ofRows
private theorem box10526_10_start_eq : (some (angleStart row10526Pattern row10526Cuts (207482242207841, 207851678114774))) = box10526_10_start := by decide +kernel

private def box10526_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_start.bind (run row10526Orientation.signs 5 0x21303260a08372636032))).map Grid.toRows)
private def box10526_10_gram0_run0 : Option (Grid 12) := box10526_10_gram0_run0Rows.map Grid.ofRows
private theorem box10526_10_gram0_run0_eq : (box10526_10_start.bind (run row10526Orientation.signs 5 0x21303260a08372636032)) = box10526_10_gram0_run0 := by decide +kernel

private theorem box10526_10_gram0_run : box10526_10_start.bind (run row10526Orientation.signs 5 0x21303260a08372636032) = box10526_10_gram0_run0 :=
  box10526_10_gram0_run0_eq

private def box10526_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram0_run0 0 0 4 7 (-114965182942013) false).map Grid.toRows)
private def box10526_10_gram0_left : Option (Grid 12) := box10526_10_gram0_leftRows.map Grid.ofRows
private theorem box10526_10_gram0_left_eq : splitChild? row10526Orientation.signs box10526_10_gram0_run0 0 0 4 7 (-114965182942013) false = box10526_10_gram0_left := by decide +kernel

private def box10526_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram0_run0 0 0 4 7 (-114965182942013) true).map Grid.toRows)
private def box10526_10_gram0_right : Option (Grid 12) := box10526_10_gram0_rightRows.map Grid.ofRows
private theorem box10526_10_gram0_right_eq : splitChild? row10526Orientation.signs box10526_10_gram0_run0 0 0 4 7 (-114965182942013) true = box10526_10_gram0_right := by decide +kernel

private def box10526_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram0_left.bind (run row10526Orientation.signs 1 0x75b4))).map Grid.toRows)
private def box10526_10_gram1_run0 : Option (Grid 12) := box10526_10_gram1_run0Rows.map Grid.ofRows
private theorem box10526_10_gram1_run0_eq : (box10526_10_gram0_left.bind (run row10526Orientation.signs 1 0x75b4)) = box10526_10_gram1_run0 := by decide +kernel

private theorem box10526_10_gram1_run : box10526_10_gram0_left.bind (run row10526Orientation.signs 1 0x75b4) = box10526_10_gram1_run0 :=
  box10526_10_gram1_run0_eq

private def box10526_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram1_run0 0 0 3 4 (89245232715220) false).map Grid.toRows)
private def box10526_10_gram1_left : Option (Grid 12) := box10526_10_gram1_leftRows.map Grid.ofRows
private theorem box10526_10_gram1_left_eq : splitChild? row10526Orientation.signs box10526_10_gram1_run0 0 0 3 4 (89245232715220) false = box10526_10_gram1_left := by decide +kernel

private def box10526_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram1_run0 0 0 3 4 (89245232715220) true).map Grid.toRows)
private def box10526_10_gram1_right : Option (Grid 12) := box10526_10_gram1_rightRows.map Grid.ofRows
private theorem box10526_10_gram1_right_eq : splitChild? row10526Orientation.signs box10526_10_gram1_run0 0 0 3 4 (89245232715220) true = box10526_10_gram1_right := by decide +kernel

private def box10526_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram1_left.bind (run row10526Orientation.signs 25 0xb47153b7b374b1834380b3748043a04140314380a18381438043403143808043403143808043403143804031438080434031))).map Grid.toRows)
private def box10526_10_gram2_run0 : Option (Grid 12) := box10526_10_gram2_run0Rows.map Grid.ofRows
private theorem box10526_10_gram2_run0_eq : (box10526_10_gram1_left.bind (run row10526Orientation.signs 25 0xb47153b7b374b1834380b3748043a04140314380a18381438043403143808043403143808043403143804031438080434031)) = box10526_10_gram2_run0 := by decide +kernel

private theorem box10526_10_gram2_run : box10526_10_gram1_left.bind (run row10526Orientation.signs 25 0xb47153b7b374b1834380b3748043a04140314380a18381438043403143808043403143808043403143804031438080434031) = box10526_10_gram2_run0 :=
  box10526_10_gram2_run0_eq

private def box10526_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram2_run0 0 0 4 7 (-135276441093165) false).map Grid.toRows)
private def box10526_10_gram2_left : Option (Grid 12) := box10526_10_gram2_leftRows.map Grid.ofRows
private theorem box10526_10_gram2_left_eq : splitChild? row10526Orientation.signs box10526_10_gram2_run0 0 0 4 7 (-135276441093165) false = box10526_10_gram2_left := by decide +kernel

private def box10526_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram2_run0 0 0 4 7 (-135276441093165) true).map Grid.toRows)
private def box10526_10_gram2_right : Option (Grid 12) := box10526_10_gram2_rightRows.map Grid.ofRows
private theorem box10526_10_gram2_right_eq : splitChild? row10526Orientation.signs box10526_10_gram2_run0 0 0 4 7 (-135276441093165) true = box10526_10_gram2_right := by decide +kernel

private def box10526_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174))).map Grid.toRows)
private def box10526_10_gram3_run0 : Option (Grid 12) := box10526_10_gram3_run0Rows.map Grid.ofRows
private theorem box10526_10_gram3_run0_eq : (box10526_10_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174)) = box10526_10_gram3_run0 := by decide +kernel

private theorem box10526_10_gram3_run : box10526_10_gram2_left.bind (run row10526Orientation.signs 3 0xb831b374b174) = box10526_10_gram3_run0 :=
  box10526_10_gram3_run0_eq

def box10526_10_gram3 : Tree 12 := .close 3 0xb831b374b174
private theorem box10526_10_gram3_checked : box10526_10_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_10_gram3_run (by decide +kernel)

private def box10526_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974))).map Grid.toRows)
private def box10526_10_gram4_run0 : Option (Grid 12) := box10526_10_gram4_run0Rows.map Grid.ofRows
private theorem box10526_10_gram4_run0_eq : (box10526_10_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974)) = box10526_10_gram4_run0 := by decide +kernel

private theorem box10526_10_gram4_run : box10526_10_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974) = box10526_10_gram4_run0 :=
  box10526_10_gram4_run0_eq

private def box10526_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram4_run0 0 0 3 4 (70556020217960) false).map Grid.toRows)
private def box10526_10_gram4_left : Option (Grid 12) := box10526_10_gram4_leftRows.map Grid.ofRows
private theorem box10526_10_gram4_left_eq : splitChild? row10526Orientation.signs box10526_10_gram4_run0 0 0 3 4 (70556020217960) false = box10526_10_gram4_left := by decide +kernel

private def box10526_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram4_run0 0 0 3 4 (70556020217960) true).map Grid.toRows)
private def box10526_10_gram4_right : Option (Grid 12) := box10526_10_gram4_rightRows.map Grid.ofRows
private theorem box10526_10_gram4_right_eq : splitChild? row10526Orientation.signs box10526_10_gram4_run0 0 0 3 4 (70556020217960) true = box10526_10_gram4_right := by decide +kernel

private def box10526_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram4_left.bind (run row10526Orientation.signs 32 0xba80ba50a840a0b5b0a550b454a3b043a043506243818031b480ba40a3b753b7ba946084b374b07465a364838143b043a04380437041b4804380ba4063b8b6a7a6947694b0746483708340838743b643b043a04380434031))).map Grid.toRows)
private def box10526_10_gram5_run0 : Option (Grid 12) := box10526_10_gram5_run0Rows.map Grid.ofRows
private theorem box10526_10_gram5_run0_eq : (box10526_10_gram4_left.bind (run row10526Orientation.signs 32 0xba80ba50a840a0b5b0a550b454a3b043a043506243818031b480ba40a3b753b7ba946084b374b07465a364838143b043a04380437041b4804380ba4063b8b6a7a6947694b0746483708340838743b643b043a04380434031)) = box10526_10_gram5_run0 := by decide +kernel

private def box10526_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram5_run0.bind (run row10526Orientation.signs 12 0xba80ba50a840a0b5b0a550b454a3b043a043506243818031))).map Grid.toRows)
private def box10526_10_gram5_run32 : Option (Grid 12) := box10526_10_gram5_run32Rows.map Grid.ofRows
private theorem box10526_10_gram5_run32_eq : (box10526_10_gram5_run0.bind (run row10526Orientation.signs 12 0xba80ba50a840a0b5b0a550b454a3b043a043506243818031)) = box10526_10_gram5_run32 := by decide +kernel

private theorem box10526_10_gram5_run : box10526_10_gram4_left.bind (run row10526Orientation.signs 44 0xba80ba50a840a0b5b0a550b454a3b043a043506243818031b480ba40a3b753b7ba946084b374b07465a364838143b043a04380437041b4804380ba4063b8b6a7a6947694b0746483708340838743b643b043a04380434031) = box10526_10_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 12 0xba80ba50a840a0b5b0a550b454a3b043a043506243818031b480ba40a3b753b7ba946084b374b07465a364838143b043a04380437041b4804380ba4063b8b6a7a6947694b0746483708340838743b643b043a04380434031 box10526_10_gram5_run0_eq (box10526_10_gram5_run32_eq)

def box10526_10_gram5 : Tree 12 := .close 44 0xba80ba50a840a0b5b0a550b454a3b043a043506243818031b480ba40a3b753b7ba946084b374b07465a364838143b043a04380437041b4804380ba4063b8b6a7a6947694b0746483708340838743b643b043a04380434031
private theorem box10526_10_gram5_checked : box10526_10_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_10_gram5_run (by decide +kernel)

private def box10526_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram4_right.bind (run row10526Orientation.signs 32 0xb05454a3506254b0b480534060b8b0a553b450b465a354a3b643a0435062ba405340a3b7608465a354a35062b480ba40a3b7a6876487ba9487b365a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031))).map Grid.toRows)
private def box10526_10_gram6_run0 : Option (Grid 12) := box10526_10_gram6_run0Rows.map Grid.ofRows
private theorem box10526_10_gram6_run0_eq : (box10526_10_gram4_right.bind (run row10526Orientation.signs 32 0xb05454a3506254b0b480534060b8b0a553b450b465a354a3b643a0435062ba405340a3b7608465a354a35062b480ba40a3b7a6876487ba9487b365a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031)) = box10526_10_gram6_run0 := by decide +kernel

private def box10526_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram6_run0.bind (run row10526Orientation.signs 14 0xb05454a3506254b0b480534060b8b0a553b450b465a354a3b643a043))).map Grid.toRows)
private def box10526_10_gram6_run32 : Option (Grid 12) := box10526_10_gram6_run32Rows.map Grid.ofRows
private theorem box10526_10_gram6_run32_eq : (box10526_10_gram6_run0.bind (run row10526Orientation.signs 14 0xb05454a3506254b0b480534060b8b0a553b450b465a354a3b643a043)) = box10526_10_gram6_run32 := by decide +kernel

private theorem box10526_10_gram6_run : box10526_10_gram4_right.bind (run row10526Orientation.signs 46 0xb05454a3506254b0b480534060b8b0a553b450b465a354a3b643a0435062ba405340a3b7608465a354a35062b480ba40a3b7a6876487ba9487b365a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031) = box10526_10_gram6_run32 :=
  run_from_eq row10526Orientation.signs 32 14 0xb05454a3506254b0b480534060b8b0a553b450b465a354a3b643a0435062ba405340a3b7608465a354a35062b480ba40a3b7a6876487ba9487b365a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031 box10526_10_gram6_run0_eq (box10526_10_gram6_run32_eq)

def box10526_10_gram6 : Tree 12 := .close 46 0xb05454a3506254b0b480534060b8b0a553b450b465a354a3b643a0435062ba405340a3b7608465a354a35062b480ba40a3b7a6876487ba9487b365a3b043b480ba4053b7a687a6946084b374b07464838743b043a043804370434031
private theorem box10526_10_gram6_checked : box10526_10_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_10_gram6_run (by decide +kernel)

def box10526_10_gram4 : Tree 12 := .split 3 0x54a7ba94a974 3 4 (70556020217960) box10526_10_gram5 box10526_10_gram6
private theorem box10526_10_gram4_checked : box10526_10_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_10_gram4_run box10526_10_gram4_left_eq box10526_10_gram4_right_eq box10526_10_gram5_checked box10526_10_gram6_checked

def box10526_10_gram2 : Tree 12 := .split 25 0xb47153b7b374b1834380b3748043a04140314380a18381438043403143808043403143808043403143804031438080434031 4 7 (-135276441093165) box10526_10_gram3 box10526_10_gram4
private theorem box10526_10_gram2_checked : box10526_10_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_10_gram2_run box10526_10_gram2_left_eq box10526_10_gram2_right_eq box10526_10_gram3_checked box10526_10_gram4_checked

private def box10526_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram1_right.bind (run row10526Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10526_10_gram7_run0 : Option (Grid 12) := box10526_10_gram7_run0Rows.map Grid.ofRows
private theorem box10526_10_gram7_run0_eq : (box10526_10_gram1_right.bind (run row10526Orientation.signs 1 0x7043)) = box10526_10_gram7_run0 := by decide +kernel

private theorem box10526_10_gram7_run : box10526_10_gram1_right.bind (run row10526Orientation.signs 1 0x7043) = box10526_10_gram7_run0 :=
  box10526_10_gram7_run0_eq

def box10526_10_gram7 : Tree 12 := .close 1 0x7043
private theorem box10526_10_gram7_checked : box10526_10_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_10_gram7_run (by decide +kernel)

def box10526_10_gram1 : Tree 12 := .split 1 0x75b4 3 4 (89245232715220) box10526_10_gram2 box10526_10_gram7
private theorem box10526_10_gram1_checked : box10526_10_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_10_gram1_run box10526_10_gram1_left_eq box10526_10_gram1_right_eq box10526_10_gram2_checked box10526_10_gram7_checked

private def box10526_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram0_right.bind (run row10526Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438043104031))).map Grid.toRows)
private def box10526_10_gram8_run0 : Option (Grid 12) := box10526_10_gram8_run0Rows.map Grid.ofRows
private theorem box10526_10_gram8_run0_eq : (box10526_10_gram0_right.bind (run row10526Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438043104031)) = box10526_10_gram8_run0 := by decide +kernel

private theorem box10526_10_gram8_run : box10526_10_gram0_right.bind (run row10526Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438043104031) = box10526_10_gram8_run0 :=
  box10526_10_gram8_run0_eq

private def box10526_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram8_run0 0 0 3 4 (96372400788563) false).map Grid.toRows)
private def box10526_10_gram8_left : Option (Grid 12) := box10526_10_gram8_leftRows.map Grid.ofRows
private theorem box10526_10_gram8_left_eq : splitChild? row10526Orientation.signs box10526_10_gram8_run0 0 0 3 4 (96372400788563) false = box10526_10_gram8_left := by decide +kernel

private def box10526_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram8_run0 0 0 3 4 (96372400788563) true).map Grid.toRows)
private def box10526_10_gram8_right : Option (Grid 12) := box10526_10_gram8_rightRows.map Grid.ofRows
private theorem box10526_10_gram8_right_eq : splitChild? row10526Orientation.signs box10526_10_gram8_run0 0 0 3 4 (96372400788563) true = box10526_10_gram8_right := by decide +kernel

private def box10526_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram8_left.bind (run row10526Orientation.signs 21 0x60327691a0414031438040314380326076b9618460846483a183b6438143603240314380b38464834031))).map Grid.toRows)
private def box10526_10_gram9_run0 : Option (Grid 12) := box10526_10_gram9_run0Rows.map Grid.ofRows
private theorem box10526_10_gram9_run0_eq : (box10526_10_gram8_left.bind (run row10526Orientation.signs 21 0x60327691a0414031438040314380326076b9618460846483a183b6438143603240314380b38464834031)) = box10526_10_gram9_run0 := by decide +kernel

private theorem box10526_10_gram9_run : box10526_10_gram8_left.bind (run row10526Orientation.signs 21 0x60327691a0414031438040314380326076b9618460846483a183b6438143603240314380b38464834031) = box10526_10_gram9_run0 :=
  box10526_10_gram9_run0_eq

private def box10526_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram9_run0 0 0 4 7 (-69685450903132) false).map Grid.toRows)
private def box10526_10_gram9_left : Option (Grid 12) := box10526_10_gram9_leftRows.map Grid.ofRows
private theorem box10526_10_gram9_left_eq : splitChild? row10526Orientation.signs box10526_10_gram9_run0 0 0 4 7 (-69685450903132) false = box10526_10_gram9_left := by decide +kernel

private def box10526_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram9_run0 0 0 4 7 (-69685450903132) true).map Grid.toRows)
private def box10526_10_gram9_right : Option (Grid 12) := box10526_10_gram9_rightRows.map Grid.ofRows
private theorem box10526_10_gram9_right_eq : splitChild? row10526Orientation.signs box10526_10_gram9_run0 0 0 4 7 (-69685450903132) true = box10526_10_gram9_right := by decide +kernel

private def box10526_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram9_left.bind (run row10526Orientation.signs 1 0xa974))).map Grid.toRows)
private def box10526_10_gram10_run0 : Option (Grid 12) := box10526_10_gram10_run0Rows.map Grid.ofRows
private theorem box10526_10_gram10_run0_eq : (box10526_10_gram9_left.bind (run row10526Orientation.signs 1 0xa974)) = box10526_10_gram10_run0 := by decide +kernel

private theorem box10526_10_gram10_run : box10526_10_gram9_left.bind (run row10526Orientation.signs 1 0xa974) = box10526_10_gram10_run0 :=
  box10526_10_gram10_run0_eq

private def box10526_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram10_run0 0 0 3 4 (72986266317584) false).map Grid.toRows)
private def box10526_10_gram10_left : Option (Grid 12) := box10526_10_gram10_leftRows.map Grid.ofRows
private theorem box10526_10_gram10_left_eq : splitChild? row10526Orientation.signs box10526_10_gram10_run0 0 0 3 4 (72986266317584) false = box10526_10_gram10_left := by decide +kernel

private def box10526_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram10_run0 0 0 3 4 (72986266317584) true).map Grid.toRows)
private def box10526_10_gram10_right : Option (Grid 12) := box10526_10_gram10_rightRows.map Grid.ofRows
private theorem box10526_10_gram10_right_eq : splitChild? row10526Orientation.signs box10526_10_gram10_run0 0 0 3 4 (72986266317584) true = box10526_10_gram10_right := by decide +kernel

private def box10526_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram10_left.bind (run row10526Orientation.signs 32 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b08460847083874380314380647076403240213042108143a0437043603276918031438032402130429670a460846483618392638143a0438043421093a44083b073))).map Grid.toRows)
private def box10526_10_gram11_run0 : Option (Grid 12) := box10526_10_gram11_run0Rows.map Grid.ofRows
private theorem box10526_10_gram11_run0_eq : (box10526_10_gram10_left.bind (run row10526Orientation.signs 32 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b08460847083874380314380647076403240213042108143a0437043603276918031438032402130429670a460846483618392638143a0438043421093a44083b073)) = box10526_10_gram11_run0 := by decide +kernel

private def box10526_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram11_run0.bind (run row10526Orientation.signs 32 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b084))).map Grid.toRows)
private def box10526_10_gram11_run32 : Option (Grid 12) := box10526_10_gram11_run32Rows.map Grid.ofRows
private theorem box10526_10_gram11_run32_eq : (box10526_10_gram11_run0.bind (run row10526Orientation.signs 32 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b084)) = box10526_10_gram11_run32 := by decide +kernel

private def box10526_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram11_run32.bind (run row10526Orientation.signs 20 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263))).map Grid.toRows)
private def box10526_10_gram11_run64 : Option (Grid 12) := box10526_10_gram11_run64Rows.map Grid.ofRows
private theorem box10526_10_gram11_run64_eq : (box10526_10_gram11_run32.bind (run row10526Orientation.signs 20 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263)) = box10526_10_gram11_run64 := by decide +kernel

private theorem box10526_10_gram11_run : box10526_10_gram10_left.bind (run row10526Orientation.signs 84 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b08460847083874380314380647076403240213042108143a0437043603276918031438032402130429670a460846483618392638143a0438043421093a44083b073) = box10526_10_gram11_run64 :=
  run_from_eq row10526Orientation.signs 32 52 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b08460847083874380314380647076403240213042108143a0437043603276918031438032402130429670a460846483618392638143a0438043421093a44083b073 box10526_10_gram11_run0_eq (run_from_eq row10526Orientation.signs 32 20 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b084 box10526_10_gram11_run32_eq (box10526_10_gram11_run64_eq))

def box10526_10_gram11 : Tree 12 := .close 84 0xa82082a6a2b5b2a5a263a643b2438243a043a062a632643242a04380ba40a8403240a2b5b3844263a643b243b042423180316470ba40b24032402130426370638143b043a043603242314380324021304210429664709260324021304210429690a4a694b384b08460847083874380314380647076403240213042108143a0437043603276918031438032402130429670a460846483618392638143a0438043421093a44083b073
private theorem box10526_10_gram11_checked : box10526_10_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box10526_10_gram11_run (by decide +kernel)

private def box10526_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram10_right.bind (run row10526Orientation.signs 10 0x2130326060323260604342a36483b07370434031))).map Grid.toRows)
private def box10526_10_gram12_run0 : Option (Grid 12) := box10526_10_gram12_run0Rows.map Grid.ofRows
private theorem box10526_10_gram12_run0_eq : (box10526_10_gram10_right.bind (run row10526Orientation.signs 10 0x2130326060323260604342a36483b07370434031)) = box10526_10_gram12_run0 := by decide +kernel

private theorem box10526_10_gram12_run : box10526_10_gram10_right.bind (run row10526Orientation.signs 10 0x2130326060323260604342a36483b07370434031) = box10526_10_gram12_run0 :=
  box10526_10_gram12_run0_eq

private def box10526_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram12_run0 0 0 4 7 (-92325316922573) false).map Grid.toRows)
private def box10526_10_gram12_left : Option (Grid 12) := box10526_10_gram12_leftRows.map Grid.ofRows
private theorem box10526_10_gram12_left_eq : splitChild? row10526Orientation.signs box10526_10_gram12_run0 0 0 4 7 (-92325316922573) false = box10526_10_gram12_left := by decide +kernel

private def box10526_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram12_run0 0 0 4 7 (-92325316922573) true).map Grid.toRows)
private def box10526_10_gram12_right : Option (Grid 12) := box10526_10_gram12_rightRows.map Grid.ofRows
private theorem box10526_10_gram12_right_eq : splitChild? row10526Orientation.signs box10526_10_gram12_run0 0 0 4 7 (-92325316922573) true = box10526_10_gram12_right := by decide +kernel

private def box10526_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374))).map Grid.toRows)
private def box10526_10_gram13_run0 : Option (Grid 12) := box10526_10_gram13_run0Rows.map Grid.ofRows
private theorem box10526_10_gram13_run0_eq : (box10526_10_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374)) = box10526_10_gram13_run0 := by decide +kernel

private theorem box10526_10_gram13_run : box10526_10_gram12_left.bind (run row10526Orientation.signs 2 0xa974b374) = box10526_10_gram13_run0 :=
  box10526_10_gram13_run0_eq

private def box10526_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram13_run0 0 0 3 4 (84679333553073) false).map Grid.toRows)
private def box10526_10_gram13_left : Option (Grid 12) := box10526_10_gram13_leftRows.map Grid.ofRows
private theorem box10526_10_gram13_left_eq : splitChild? row10526Orientation.signs box10526_10_gram13_run0 0 0 3 4 (84679333553073) false = box10526_10_gram13_left := by decide +kernel

private def box10526_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram13_run0 0 0 3 4 (84679333553073) true).map Grid.toRows)
private def box10526_10_gram13_right : Option (Grid 12) := box10526_10_gram13_rightRows.map Grid.ofRows
private theorem box10526_10_gram13_right_eq : splitChild? row10526Orientation.signs box10526_10_gram13_run0 0 0 3 4 (84679333553073) true = box10526_10_gram13_right := by decide +kernel

private def box10526_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram13_left.bind (run row10526Orientation.signs 21 0x423142102130324042107691213091a4a143ba4032404210618460846483a1838143b043a04380434031))).map Grid.toRows)
private def box10526_10_gram14_run0 : Option (Grid 12) := box10526_10_gram14_run0Rows.map Grid.ofRows
private theorem box10526_10_gram14_run0_eq : (box10526_10_gram13_left.bind (run row10526Orientation.signs 21 0x423142102130324042107691213091a4a143ba4032404210618460846483a1838143b043a04380434031)) = box10526_10_gram14_run0 := by decide +kernel

private theorem box10526_10_gram14_run : box10526_10_gram13_left.bind (run row10526Orientation.signs 21 0x423142102130324042107691213091a4a143ba4032404210618460846483a1838143b043a04380434031) = box10526_10_gram14_run0 :=
  box10526_10_gram14_run0_eq

private def box10526_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram14_run0 0 0 4 7 (-103645249932293) false).map Grid.toRows)
private def box10526_10_gram14_left : Option (Grid 12) := box10526_10_gram14_leftRows.map Grid.ofRows
private theorem box10526_10_gram14_left_eq : splitChild? row10526Orientation.signs box10526_10_gram14_run0 0 0 4 7 (-103645249932293) false = box10526_10_gram14_left := by decide +kernel

private def box10526_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram14_run0 0 0 4 7 (-103645249932293) true).map Grid.toRows)
private def box10526_10_gram14_right : Option (Grid 12) := box10526_10_gram14_rightRows.map Grid.ofRows
private theorem box10526_10_gram14_right_eq : splitChild? row10526Orientation.signs box10526_10_gram14_run0 0 0 4 7 (-103645249932293) true = box10526_10_gram14_right := by decide +kernel

private def box10526_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram14_left.bind (run row10526Orientation.signs 32 0x20a882a680a6a286a086a2b5ba94a69464a382a360a2a06282a0b240a620a3b7b9a74296a2b5a69460846032423164709260ba40a840b2403240429690a4ba94a07470436032769142313290b48092302130b9a770b493a491a490a4a974a374a174b07470433240))).map Grid.toRows)
private def box10526_10_gram15_run0 : Option (Grid 12) := box10526_10_gram15_run0Rows.map Grid.ofRows
private theorem box10526_10_gram15_run0_eq : (box10526_10_gram14_left.bind (run row10526Orientation.signs 32 0x20a882a680a6a286a086a2b5ba94a69464a382a360a2a06282a0b240a620a3b7b9a74296a2b5a69460846032423164709260ba40a840b2403240429690a4ba94a07470436032769142313290b48092302130b9a770b493a491a490a4a974a374a174b07470433240)) = box10526_10_gram15_run0 := by decide +kernel

private def box10526_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram15_run0.bind (run row10526Orientation.signs 20 0x20a882a680a6a286a086a2b5ba94a69464a382a360a2a06282a0b240a620a3b7b9a74296a2b5a694))).map Grid.toRows)
private def box10526_10_gram15_run32 : Option (Grid 12) := box10526_10_gram15_run32Rows.map Grid.ofRows
private theorem box10526_10_gram15_run32_eq : (box10526_10_gram15_run0.bind (run row10526Orientation.signs 20 0x20a882a680a6a286a086a2b5ba94a69464a382a360a2a06282a0b240a620a3b7b9a74296a2b5a694)) = box10526_10_gram15_run32 := by decide +kernel

private theorem box10526_10_gram15_run : box10526_10_gram14_left.bind (run row10526Orientation.signs 52 0x20a882a680a6a286a086a2b5ba94a69464a382a360a2a06282a0b240a620a3b7b9a74296a2b5a69460846032423164709260ba40a840b2403240429690a4ba94a07470436032769142313290b48092302130b9a770b493a491a490a4a974a374a174b07470433240) = box10526_10_gram15_run32 :=
  run_from_eq row10526Orientation.signs 32 20 0x20a882a680a6a286a086a2b5ba94a69464a382a360a2a06282a0b240a620a3b7b9a74296a2b5a69460846032423164709260ba40a840b2403240429690a4ba94a07470436032769142313290b48092302130b9a770b493a491a490a4a974a374a174b07470433240 box10526_10_gram15_run0_eq (box10526_10_gram15_run32_eq)

def box10526_10_gram15 : Tree 12 := .close 52 0x20a882a680a6a286a086a2b5ba94a69464a382a360a2a06282a0b240a620a3b7b9a74296a2b5a69460846032423164709260ba40a840b2403240429690a4ba94a07470436032769142313290b48092302130b9a770b493a491a490a4a974a374a174b07470433240
private theorem box10526_10_gram15_checked : box10526_10_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box10526_10_gram15_run (by decide +kernel)

private def box10526_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram14_right.bind (run row10526Orientation.signs 32 0x32b772a6a2b5b2a5a694a26364707260b2403240a3974276a69460849374637460327691423172903290647061709260764093a491a490a4ba74a974a374a1746174a074607471437043))).map Grid.toRows)
private def box10526_10_gram16_run0 : Option (Grid 12) := box10526_10_gram16_run0Rows.map Grid.ofRows
private theorem box10526_10_gram16_run0_eq : (box10526_10_gram14_right.bind (run row10526Orientation.signs 32 0x32b772a6a2b5b2a5a694a26364707260b2403240a3974276a69460849374637460327691423172903290647061709260764093a491a490a4ba74a974a374a1746174a074607471437043)) = box10526_10_gram16_run0 := by decide +kernel

private def box10526_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram16_run0.bind (run row10526Orientation.signs 5 0x32b772a6a2b5b2a5a694))).map Grid.toRows)
private def box10526_10_gram16_run32 : Option (Grid 12) := box10526_10_gram16_run32Rows.map Grid.ofRows
private theorem box10526_10_gram16_run32_eq : (box10526_10_gram16_run0.bind (run row10526Orientation.signs 5 0x32b772a6a2b5b2a5a694)) = box10526_10_gram16_run32 := by decide +kernel

private theorem box10526_10_gram16_run : box10526_10_gram14_right.bind (run row10526Orientation.signs 37 0x32b772a6a2b5b2a5a694a26364707260b2403240a3974276a69460849374637460327691423172903290647061709260764093a491a490a4ba74a974a374a1746174a074607471437043) = box10526_10_gram16_run32 :=
  run_from_eq row10526Orientation.signs 32 5 0x32b772a6a2b5b2a5a694a26364707260b2403240a3974276a69460849374637460327691423172903290647061709260764093a491a490a4ba74a974a374a1746174a074607471437043 box10526_10_gram16_run0_eq (box10526_10_gram16_run32_eq)

def box10526_10_gram16 : Tree 12 := .close 37 0x32b772a6a2b5b2a5a694a26364707260b2403240a3974276a69460849374637460327691423172903290647061709260764093a491a490a4ba74a974a374a1746174a074607471437043
private theorem box10526_10_gram16_checked : box10526_10_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box10526_10_gram16_run (by decide +kernel)

def box10526_10_gram14 : Tree 12 := .split 21 0x423142102130324042107691213091a4a143ba4032404210618460846483a1838143b043a04380434031 4 7 (-103645249932293) box10526_10_gram15 box10526_10_gram16
private theorem box10526_10_gram14_checked : box10526_10_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box10526_10_gram14_run box10526_10_gram14_left_eq box10526_10_gram14_right_eq box10526_10_gram15_checked box10526_10_gram16_checked

private def box10526_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram13_right.bind (run row10526Orientation.signs 32 0x432032a8a3b782a6a2b5a6944263a63264324231b24032402130a6204286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210b07442a36483b043a043804370434031))).map Grid.toRows)
private def box10526_10_gram17_run0 : Option (Grid 12) := box10526_10_gram17_run0Rows.map Grid.ofRows
private theorem box10526_10_gram17_run0_eq : (box10526_10_gram13_right.bind (run row10526Orientation.signs 32 0x432032a8a3b782a6a2b5a6944263a63264324231b24032402130a6204286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210b07442a36483b043a043804370434031)) = box10526_10_gram17_run0 := by decide +kernel

private def box10526_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram17_run0.bind (run row10526Orientation.signs 23 0x432032a8a3b782a6a2b5a6944263a63264324231b24032402130a6204286a2b56432423182a0b240324021304286))).map Grid.toRows)
private def box10526_10_gram17_run32 : Option (Grid 12) := box10526_10_gram17_run32Rows.map Grid.ofRows
private theorem box10526_10_gram17_run32_eq : (box10526_10_gram17_run0.bind (run row10526Orientation.signs 23 0x432032a8a3b782a6a2b5a6944263a63264324231b24032402130a6204286a2b56432423182a0b240324021304286)) = box10526_10_gram17_run32 := by decide +kernel

private theorem box10526_10_gram17_run : box10526_10_gram13_right.bind (run row10526Orientation.signs 55 0x432032a8a3b782a6a2b5a6944263a63264324231b24032402130a6204286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210b07442a36483b043a043804370434031) = box10526_10_gram17_run32 :=
  run_from_eq row10526Orientation.signs 32 23 0x432032a8a3b782a6a2b5a6944263a63264324231b24032402130a6204286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210b07442a36483b043a043804370434031 box10526_10_gram17_run0_eq (box10526_10_gram17_run32_eq)

def box10526_10_gram17 : Tree 12 := .close 55 0x432032a8a3b782a6a2b5a6944263a63264324231b24032402130a6204286a2b56432423182a0b240324021304286a2b582a3423182a0ba40a840b24032402130a3b7a2b542a3a0434231ba40b24032402130a3b74231b480ba4032404210b07442a36483b043a043804370434031
private theorem box10526_10_gram17_checked : box10526_10_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box10526_10_gram17_run (by decide +kernel)

def box10526_10_gram13 : Tree 12 := .split 2 0xa974b374 3 4 (84679333553073) box10526_10_gram14 box10526_10_gram17
private theorem box10526_10_gram13_checked : box10526_10_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box10526_10_gram13_run box10526_10_gram13_left_eq box10526_10_gram13_right_eq box10526_10_gram14_checked box10526_10_gram17_checked

private def box10526_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram12_right.bind (run row10526Orientation.signs 6 0x769191a4a174a197a9747143))).map Grid.toRows)
private def box10526_10_gram18_run0 : Option (Grid 12) := box10526_10_gram18_run0Rows.map Grid.ofRows
private theorem box10526_10_gram18_run0_eq : (box10526_10_gram12_right.bind (run row10526Orientation.signs 6 0x769191a4a174a197a9747143)) = box10526_10_gram18_run0 := by decide +kernel

private theorem box10526_10_gram18_run : box10526_10_gram12_right.bind (run row10526Orientation.signs 6 0x769191a4a174a197a9747143) = box10526_10_gram18_run0 :=
  box10526_10_gram18_run0_eq

private def box10526_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram18_run0 0 0 3 4 (84679333553073) false).map Grid.toRows)
private def box10526_10_gram18_left : Option (Grid 12) := box10526_10_gram18_leftRows.map Grid.ofRows
private theorem box10526_10_gram18_left_eq : splitChild? row10526Orientation.signs box10526_10_gram18_run0 0 0 3 4 (84679333553073) false = box10526_10_gram18_left := by decide +kernel

private def box10526_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_10_gram18_run0 0 0 3 4 (84679333553073) true).map Grid.toRows)
private def box10526_10_gram18_right : Option (Grid 12) := box10526_10_gram18_rightRows.map Grid.ofRows
private theorem box10526_10_gram18_right_eq : splitChild? row10526Orientation.signs box10526_10_gram18_run0 0 0 3 4 (84679333553073) true = box10526_10_gram18_right := by decide +kernel

private def box10526_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram18_left.bind (run row10526Orientation.signs 29 0xb2a5a263a643b24342603260ba40a3764276a076a694637460747263a643764360326470764032404210a694b374a374b074a043704360434031))).map Grid.toRows)
private def box10526_10_gram19_run0 : Option (Grid 12) := box10526_10_gram19_run0Rows.map Grid.ofRows
private theorem box10526_10_gram19_run0_eq : (box10526_10_gram18_left.bind (run row10526Orientation.signs 29 0xb2a5a263a643b24342603260ba40a3764276a076a694637460747263a643764360326470764032404210a694b374a374b074a043704360434031)) = box10526_10_gram19_run0 := by decide +kernel

private theorem box10526_10_gram19_run : box10526_10_gram18_left.bind (run row10526Orientation.signs 29 0xb2a5a263a643b24342603260ba40a3764276a076a694637460747263a643764360326470764032404210a694b374a374b074a043704360434031) = box10526_10_gram19_run0 :=
  box10526_10_gram19_run0_eq

def box10526_10_gram19 : Tree 12 := .close 29 0xb2a5a263a643b24342603260ba40a3764276a076a694637460747263a643764360326470764032404210a694b374a374b074a043704360434031
private theorem box10526_10_gram19_checked : box10526_10_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box10526_10_gram19_run (by decide +kernel)

private def box10526_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram18_right.bind (run row10526Orientation.signs 32 0x82b782a672a6a286a2b5b2a5a694a263a632643282a042a04260b24072403240a2b5a6944263423164707640b24032402130632042766084ba7472638743603242316470ba40a8408740764032404210a374b074a074607442a3a043804370434031))).map Grid.toRows)
private def box10526_10_gram20_run0 : Option (Grid 12) := box10526_10_gram20_run0Rows.map Grid.ofRows
private theorem box10526_10_gram20_run0_eq : (box10526_10_gram18_right.bind (run row10526Orientation.signs 32 0x82b782a672a6a286a2b5b2a5a694a263a632643282a042a04260b24072403240a2b5a6944263423164707640b24032402130632042766084ba7472638743603242316470ba40a8408740764032404210a374b074a074607442a3a043804370434031)) = box10526_10_gram20_run0 := by decide +kernel

private def box10526_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram20_run0.bind (run row10526Orientation.signs 17 0x82b782a672a6a286a2b5b2a5a694a263a632643282a042a04260b24072403240a2b5))).map Grid.toRows)
private def box10526_10_gram20_run32 : Option (Grid 12) := box10526_10_gram20_run32Rows.map Grid.ofRows
private theorem box10526_10_gram20_run32_eq : (box10526_10_gram20_run0.bind (run row10526Orientation.signs 17 0x82b782a672a6a286a2b5b2a5a694a263a632643282a042a04260b24072403240a2b5)) = box10526_10_gram20_run32 := by decide +kernel

private theorem box10526_10_gram20_run : box10526_10_gram18_right.bind (run row10526Orientation.signs 49 0x82b782a672a6a286a2b5b2a5a694a263a632643282a042a04260b24072403240a2b5a6944263423164707640b24032402130632042766084ba7472638743603242316470ba40a8408740764032404210a374b074a074607442a3a043804370434031) = box10526_10_gram20_run32 :=
  run_from_eq row10526Orientation.signs 32 17 0x82b782a672a6a286a2b5b2a5a694a263a632643282a042a04260b24072403240a2b5a6944263423164707640b24032402130632042766084ba7472638743603242316470ba40a8408740764032404210a374b074a074607442a3a043804370434031 box10526_10_gram20_run0_eq (box10526_10_gram20_run32_eq)

def box10526_10_gram20 : Tree 12 := .close 49 0x82b782a672a6a286a2b5b2a5a694a263a632643282a042a04260b24072403240a2b5a6944263423164707640b24032402130632042766084ba7472638743603242316470ba40a8408740764032404210a374b074a074607442a3a043804370434031
private theorem box10526_10_gram20_checked : box10526_10_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box10526_10_gram20_run (by decide +kernel)

def box10526_10_gram18 : Tree 12 := .split 6 0x769191a4a174a197a9747143 3 4 (84679333553073) box10526_10_gram19 box10526_10_gram20
private theorem box10526_10_gram18_checked : box10526_10_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box10526_10_gram18_run box10526_10_gram18_left_eq box10526_10_gram18_right_eq box10526_10_gram19_checked box10526_10_gram20_checked

def box10526_10_gram12 : Tree 12 := .split 10 0x2130326060323260604342a36483b07370434031 4 7 (-92325316922573) box10526_10_gram13 box10526_10_gram18
private theorem box10526_10_gram12_checked : box10526_10_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_10_gram12_run box10526_10_gram12_left_eq box10526_10_gram12_right_eq box10526_10_gram13_checked box10526_10_gram18_checked

def box10526_10_gram10 : Tree 12 := .split 1 0xa974 3 4 (72986266317584) box10526_10_gram11 box10526_10_gram12
private theorem box10526_10_gram10_checked : box10526_10_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_10_gram10_run box10526_10_gram10_left_eq box10526_10_gram10_right_eq box10526_10_gram11_checked box10526_10_gram12_checked

private def box10526_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram9_right.bind (run row10526Orientation.signs 30 0x763076106197709691a490a4a1746174a074907460747183607370637643a043769164706170874074a9a197a09790a4a97490746074706376437043))).map Grid.toRows)
private def box10526_10_gram21_run0 : Option (Grid 12) := box10526_10_gram21_run0Rows.map Grid.ofRows
private theorem box10526_10_gram21_run0_eq : (box10526_10_gram9_right.bind (run row10526Orientation.signs 30 0x763076106197709691a490a4a1746174a074907460747183607370637643a043769164706170874074a9a197a09790a4a97490746074706376437043)) = box10526_10_gram21_run0 := by decide +kernel

private theorem box10526_10_gram21_run : box10526_10_gram9_right.bind (run row10526Orientation.signs 30 0x763076106197709691a490a4a1746174a074907460747183607370637643a043769164706170874074a9a197a09790a4a97490746074706376437043) = box10526_10_gram21_run0 :=
  box10526_10_gram21_run0_eq

def box10526_10_gram21 : Tree 12 := .close 30 0x763076106197709691a490a4a1746174a074907460747183607370637643a043769164706170874074a9a197a09790a4a97490746074706376437043
private theorem box10526_10_gram21_checked : box10526_10_gram21.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_10_gram21_run (by decide +kernel)

def box10526_10_gram9 : Tree 12 := .split 21 0x60327691a0414031438040314380326076b9618460846483a183b6438143603240314380b38464834031 4 7 (-69685450903132) box10526_10_gram10 box10526_10_gram21
private theorem box10526_10_gram9_checked : box10526_10_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_10_gram9_run box10526_10_gram9_left_eq box10526_10_gram9_right_eq box10526_10_gram10_checked box10526_10_gram21_checked

private def box10526_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram8_right.bind (run row10526Orientation.signs 32 0x4310408660848043603240316480324064204310428660848043643260324231403182a042a0a8408240324021304310a0438043a04142314031324021304310423140313240213043104210a1838143403132604310608442a3649340314310))).map Grid.toRows)
private def box10526_10_gram22_run0 : Option (Grid 12) := box10526_10_gram22_run0Rows.map Grid.ofRows
private theorem box10526_10_gram22_run0_eq : (box10526_10_gram8_right.bind (run row10526Orientation.signs 32 0x4310408660848043603240316480324064204310428660848043643260324231403182a042a0a8408240324021304310a0438043a04142314031324021304310423140313240213043104210a1838143403132604310608442a3649340314310)) = box10526_10_gram22_run0 := by decide +kernel

private def box10526_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_10_gram22_run0.bind (run row10526Orientation.signs 16 0x4310408660848043603240316480324064204310428660848043643260324231))).map Grid.toRows)
private def box10526_10_gram22_run32 : Option (Grid 12) := box10526_10_gram22_run32Rows.map Grid.ofRows
private theorem box10526_10_gram22_run32_eq : (box10526_10_gram22_run0.bind (run row10526Orientation.signs 16 0x4310408660848043603240316480324064204310428660848043643260324231)) = box10526_10_gram22_run32 := by decide +kernel

private theorem box10526_10_gram22_run : box10526_10_gram8_right.bind (run row10526Orientation.signs 48 0x4310408660848043603240316480324064204310428660848043643260324231403182a042a0a8408240324021304310a0438043a04142314031324021304310423140313240213043104210a1838143403132604310608442a3649340314310) = box10526_10_gram22_run32 :=
  run_from_eq row10526Orientation.signs 32 16 0x4310408660848043603240316480324064204310428660848043643260324231403182a042a0a8408240324021304310a0438043a04142314031324021304310423140313240213043104210a1838143403132604310608442a3649340314310 box10526_10_gram22_run0_eq (box10526_10_gram22_run32_eq)

def box10526_10_gram22 : Tree 12 := .close 48 0x4310408660848043603240316480324064204310428660848043643260324231403182a042a0a8408240324021304310a0438043a04142314031324021304310423140313240213043104210a1838143403132604310608442a3649340314310
private theorem box10526_10_gram22_checked : box10526_10_gram22.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_10_gram22_run (by decide +kernel)

def box10526_10_gram8 : Tree 12 := .split 16 0x4031438043104031438043104031438043104031438043104031438043104031 3 4 (96372400788563) box10526_10_gram9 box10526_10_gram22
private theorem box10526_10_gram8_checked : box10526_10_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_10_gram8_run box10526_10_gram8_left_eq box10526_10_gram8_right_eq box10526_10_gram9_checked box10526_10_gram22_checked

def box10526_10_gram0 : Tree 12 := .split 5 0x21303260a08372636032 4 7 (-114965182942013) box10526_10_gram1 box10526_10_gram8
private theorem box10526_10_gram0_checked : box10526_10_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_10_start = true :=
  Tree.checkToFrom_split_eq box10526_10_gram0_run box10526_10_gram0_left_eq box10526_10_gram0_right_eq box10526_10_gram1_checked box10526_10_gram8_checked

def box10526_10 : CoherenceTree 12 := .box box10526_10_gram0

theorem box10526_10_checked : box10526_10.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10526_10_gram0)
    box10526_10_start_eq box10526_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
