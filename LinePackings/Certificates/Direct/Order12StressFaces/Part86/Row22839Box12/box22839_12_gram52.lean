module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12.Bounds

/-! # Gram checks for row 22839 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_12_gram52_run : box22839_12_gram51_left.bind (run row22839Orientation.signs 0 0x0) = box22839_12_gram51_left :=
  run_from_zero row22839Orientation.signs 0 box22839_12_gram51_left

private def box22839_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram51_left 0 0 0 5 (191504010354591) false).map Grid.toRows)
private def box22839_12_gram52_left : Option (Grid 12) := box22839_12_gram52_leftRows.map Grid.ofRows
private theorem box22839_12_gram52_left_eq : splitChild? row22839Orientation.signs box22839_12_gram51_left 0 0 0 5 (191504010354591) false = box22839_12_gram52_left := by decide +kernel

private def box22839_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram51_left 0 0 0 5 (191504010354591) true).map Grid.toRows)
private def box22839_12_gram52_right : Option (Grid 12) := box22839_12_gram52_rightRows.map Grid.ofRows
private theorem box22839_12_gram52_right_eq : splitChild? row22839Orientation.signs box22839_12_gram51_left 0 0 0 5 (191504010354591) true = box22839_12_gram52_right := by decide +kernel

private def box22839_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram52_left.bind (run row22839Orientation.signs 6 0x649060527532805165405310))).map Grid.toRows)
private def box22839_12_gram53_run0 : Option (Grid 12) := box22839_12_gram53_run0Rows.map Grid.ofRows
private theorem box22839_12_gram53_run0_eq : (box22839_12_gram52_left.bind (run row22839Orientation.signs 6 0x649060527532805165405310)) = box22839_12_gram53_run0 := by decide +kernel

private theorem box22839_12_gram53_run : box22839_12_gram52_left.bind (run row22839Orientation.signs 6 0x649060527532805165405310) = box22839_12_gram53_run0 :=
  box22839_12_gram53_run0_eq

private def box22839_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram53_run0 0 0 4 5 (124026240472461) false).map Grid.toRows)
private def box22839_12_gram53_left : Option (Grid 12) := box22839_12_gram53_leftRows.map Grid.ofRows
private theorem box22839_12_gram53_left_eq : splitChild? row22839Orientation.signs box22839_12_gram53_run0 0 0 4 5 (124026240472461) false = box22839_12_gram53_left := by decide +kernel

private def box22839_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram53_run0 0 0 4 5 (124026240472461) true).map Grid.toRows)
private def box22839_12_gram53_right : Option (Grid 12) := box22839_12_gram53_rightRows.map Grid.ofRows
private theorem box22839_12_gram53_right_eq : splitChild? row22839Orientation.signs box22839_12_gram53_run0 0 0 4 5 (124026240472461) true = box22839_12_gram53_right := by decide +kernel

private def box22839_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram53_left.bind (run row22839Orientation.signs 14 0xa154b062b460a587b265b06285716540b2657154a743435140516540))).map Grid.toRows)
private def box22839_12_gram54_run0 : Option (Grid 12) := box22839_12_gram54_run0Rows.map Grid.ofRows
private theorem box22839_12_gram54_run0_eq : (box22839_12_gram53_left.bind (run row22839Orientation.signs 14 0xa154b062b460a587b265b06285716540b2657154a743435140516540)) = box22839_12_gram54_run0 := by decide +kernel

private theorem box22839_12_gram54_run : box22839_12_gram53_left.bind (run row22839Orientation.signs 14 0xa154b062b460a587b265b06285716540b2657154a743435140516540) = box22839_12_gram54_run0 :=
  box22839_12_gram54_run0_eq

private def box22839_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram54_run0 0 0 0 5 (182960740567566) false).map Grid.toRows)
private def box22839_12_gram54_left : Option (Grid 12) := box22839_12_gram54_leftRows.map Grid.ofRows
private theorem box22839_12_gram54_left_eq : splitChild? row22839Orientation.signs box22839_12_gram54_run0 0 0 0 5 (182960740567566) false = box22839_12_gram54_left := by decide +kernel

private def box22839_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram54_run0 0 0 0 5 (182960740567566) true).map Grid.toRows)
private def box22839_12_gram54_right : Option (Grid 12) := box22839_12_gram54_rightRows.map Grid.ofRows
private theorem box22839_12_gram54_right_eq : splitChild? row22839Orientation.signs box22839_12_gram54_run0 0 0 0 5 (182960740567566) true = box22839_12_gram54_right := by decide +kernel

private def box22839_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram54_left.bind (run row22839Orientation.signs 32 0xb48585b4b8a4b854b4a0b46084bab8958475b054a0548573985360527532a0516490b960b460954065403210b9a67385a574b0548573a7436052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_12_gram55_run0 : Option (Grid 12) := box22839_12_gram55_run0Rows.map Grid.ofRows
private theorem box22839_12_gram55_run0_eq : (box22839_12_gram54_left.bind (run row22839Orientation.signs 32 0xb48585b4b8a4b854b4a0b46084bab8958475b054a0548573985360527532a0516490b960b460954065403210b9a67385a574b0548573a7436052753273514351405185313250215065405310)) = box22839_12_gram55_run0 := by decide +kernel

private def box22839_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram55_run0.bind (run row22839Orientation.signs 6 0xb48585b4b8a4b854b4a0b460))).map Grid.toRows)
private def box22839_12_gram55_run32 : Option (Grid 12) := box22839_12_gram55_run32Rows.map Grid.ofRows
private theorem box22839_12_gram55_run32_eq : (box22839_12_gram55_run0.bind (run row22839Orientation.signs 6 0xb48585b4b8a4b854b4a0b460)) = box22839_12_gram55_run32 := by decide +kernel

private theorem box22839_12_gram55_run : box22839_12_gram54_left.bind (run row22839Orientation.signs 38 0xb48585b4b8a4b854b4a0b46084bab8958475b054a0548573985360527532a0516490b960b460954065403210b9a67385a574b0548573a7436052753273514351405185313250215065405310) = box22839_12_gram55_run32 :=
  run_from_eq row22839Orientation.signs 32 6 0xb48585b4b8a4b854b4a0b46084bab8958475b054a0548573985360527532a0516490b960b460954065403210b9a67385a574b0548573a7436052753273514351405185313250215065405310 box22839_12_gram55_run0_eq (box22839_12_gram55_run32_eq)

def box22839_12_gram55 : Tree 12 := .close 38 0xb48585b4b8a4b854b4a0b46084bab8958475b054a0548573985360527532a0516490b960b460954065403210b9a67385a574b0548573a7436052753273514351405185313250215065405310
private theorem box22839_12_gram55_checked : box22839_12_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram55_run (by decide +kernel)

private def box22839_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram54_right.bind (run row22839Orientation.signs 28 0xb485b8a485748541b46084bab4a8b895b8a48574b0549853b960b46084bab8958475b054b960b4609540b9a6b05498534051853195405310))).map Grid.toRows)
private def box22839_12_gram56_run0 : Option (Grid 12) := box22839_12_gram56_run0Rows.map Grid.ofRows
private theorem box22839_12_gram56_run0_eq : (box22839_12_gram54_right.bind (run row22839Orientation.signs 28 0xb485b8a485748541b46084bab4a8b895b8a48574b0549853b960b46084bab8958475b054b960b4609540b9a6b05498534051853195405310)) = box22839_12_gram56_run0 := by decide +kernel

private theorem box22839_12_gram56_run : box22839_12_gram54_right.bind (run row22839Orientation.signs 28 0xb485b8a485748541b46084bab4a8b895b8a48574b0549853b960b46084bab8958475b054b960b4609540b9a6b05498534051853195405310) = box22839_12_gram56_run0 :=
  box22839_12_gram56_run0_eq

def box22839_12_gram56 : Tree 12 := .close 28 0xb485b8a485748541b46084bab4a8b895b8a48574b0549853b960b46084bab8958475b054b960b4609540b9a6b05498534051853195405310
private theorem box22839_12_gram56_checked : box22839_12_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram56_run (by decide +kernel)

def box22839_12_gram54 : Tree 12 := .split 14 0xa154b062b460a587b265b06285716540b2657154a743435140516540 0 5 (182960740567566) box22839_12_gram55 box22839_12_gram56
private theorem box22839_12_gram54_checked : box22839_12_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram54_run box22839_12_gram54_left_eq box22839_12_gram54_right_eq box22839_12_gram55_checked box22839_12_gram56_checked

private def box22839_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram53_right.bind (run row22839Orientation.signs 3 0xb154b4604051))).map Grid.toRows)
private def box22839_12_gram57_run0 : Option (Grid 12) := box22839_12_gram57_run0Rows.map Grid.ofRows
private theorem box22839_12_gram57_run0_eq : (box22839_12_gram53_right.bind (run row22839Orientation.signs 3 0xb154b4604051)) = box22839_12_gram57_run0 := by decide +kernel

private theorem box22839_12_gram57_run : box22839_12_gram53_right.bind (run row22839Orientation.signs 3 0xb154b4604051) = box22839_12_gram57_run0 :=
  box22839_12_gram57_run0_eq

private def box22839_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram57_run0 0 0 0 5 (182960740567566) false).map Grid.toRows)
private def box22839_12_gram57_left : Option (Grid 12) := box22839_12_gram57_leftRows.map Grid.ofRows
private theorem box22839_12_gram57_left_eq : splitChild? row22839Orientation.signs box22839_12_gram57_run0 0 0 0 5 (182960740567566) false = box22839_12_gram57_left := by decide +kernel

private def box22839_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram57_run0 0 0 0 5 (182960740567566) true).map Grid.toRows)
private def box22839_12_gram57_right : Option (Grid 12) := box22839_12_gram57_rightRows.map Grid.ofRows
private theorem box22839_12_gram57_right_eq : splitChild? row22839Orientation.signs box22839_12_gram57_run0 0 0 0 5 (182960740567566) true = box22839_12_gram57_right := by decide +kernel

private def box22839_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram57_left.bind (run row22839Orientation.signs 25 0x8574854184bab895b8a485739853b960b4608430b9a673858475b05485736490b4609540605273514351b051405185315310))).map Grid.toRows)
private def box22839_12_gram58_run0 : Option (Grid 12) := box22839_12_gram58_run0Rows.map Grid.ofRows
private theorem box22839_12_gram58_run0_eq : (box22839_12_gram57_left.bind (run row22839Orientation.signs 25 0x8574854184bab895b8a485739853b960b4608430b9a673858475b05485736490b4609540605273514351b051405185315310)) = box22839_12_gram58_run0 := by decide +kernel

private theorem box22839_12_gram58_run : box22839_12_gram57_left.bind (run row22839Orientation.signs 25 0x8574854184bab895b8a485739853b960b4608430b9a673858475b05485736490b4609540605273514351b051405185315310) = box22839_12_gram58_run0 :=
  box22839_12_gram58_run0_eq

def box22839_12_gram58 : Tree 12 := .close 25 0x8574854184bab895b8a485739853b960b4608430b9a673858475b05485736490b4609540605273514351b051405185315310
private theorem box22839_12_gram58_checked : box22839_12_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram58_run (by decide +kernel)

private def box22839_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram57_right.bind (run row22839Orientation.signs 32 0x54838543854184bab895b8a485748541b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b265b043954065409240b3547154425375327351435140518531425032505310))).map Grid.toRows)
private def box22839_12_gram59_run0 : Option (Grid 12) := box22839_12_gram59_run0Rows.map Grid.ofRows
private theorem box22839_12_gram59_run0_eq : (box22839_12_gram57_right.bind (run row22839Orientation.signs 32 0x54838543854184bab895b8a485748541b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b265b043954065409240b3547154425375327351435140518531425032505310)) = box22839_12_gram59_run0 := by decide +kernel

private def box22839_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram59_run0.bind (run row22839Orientation.signs 7 0x54838543854184bab895b8a48574))).map Grid.toRows)
private def box22839_12_gram59_run32 : Option (Grid 12) := box22839_12_gram59_run32Rows.map Grid.ofRows
private theorem box22839_12_gram59_run32_eq : (box22839_12_gram59_run0.bind (run row22839Orientation.signs 7 0x54838543854184bab895b8a48574)) = box22839_12_gram59_run32 := by decide +kernel

private theorem box22839_12_gram59_run : box22839_12_gram57_right.bind (run row22839Orientation.signs 39 0x54838543854184bab895b8a485748541b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b265b043954065409240b3547154425375327351435140518531425032505310) = box22839_12_gram59_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0x54838543854184bab895b8a485748541b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b265b043954065409240b3547154425375327351435140518531425032505310 box22839_12_gram59_run0_eq (box22839_12_gram59_run32_eq)

def box22839_12_gram59 : Tree 12 := .close 39 0x54838543854184bab895b8a485748541b960b46084bab895b054b960b460b9a6b0549853b0528571b460b2958475b265b043954065409240b3547154425375327351435140518531425032505310
private theorem box22839_12_gram59_checked : box22839_12_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram59_run (by decide +kernel)

def box22839_12_gram57 : Tree 12 := .split 3 0xb154b4604051 0 5 (182960740567566) box22839_12_gram58 box22839_12_gram59
private theorem box22839_12_gram57_checked : box22839_12_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram57_run box22839_12_gram57_left_eq box22839_12_gram57_right_eq box22839_12_gram58_checked box22839_12_gram59_checked

def box22839_12_gram53 : Tree 12 := .split 6 0x649060527532805165405310 4 5 (124026240472461) box22839_12_gram54 box22839_12_gram57
private theorem box22839_12_gram53_checked : box22839_12_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram53_run box22839_12_gram53_left_eq box22839_12_gram53_right_eq box22839_12_gram54_checked box22839_12_gram57_checked

private def box22839_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram52_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_12_gram60_run0 : Option (Grid 12) := box22839_12_gram60_run0Rows.map Grid.ofRows
private theorem box22839_12_gram60_run0_eq : (box22839_12_gram52_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_12_gram60_run0 := by decide +kernel

private theorem box22839_12_gram60_run : box22839_12_gram52_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_12_gram60_run0 :=
  box22839_12_gram60_run0_eq

private def box22839_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram60_run0 0 0 4 5 (124026240472461) false).map Grid.toRows)
private def box22839_12_gram60_left : Option (Grid 12) := box22839_12_gram60_leftRows.map Grid.ofRows
private theorem box22839_12_gram60_left_eq : splitChild? row22839Orientation.signs box22839_12_gram60_run0 0 0 4 5 (124026240472461) false = box22839_12_gram60_left := by decide +kernel

private def box22839_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram60_run0 0 0 4 5 (124026240472461) true).map Grid.toRows)
private def box22839_12_gram60_right : Option (Grid 12) := box22839_12_gram60_rightRows.map Grid.ofRows
private theorem box22839_12_gram60_right_eq : splitChild? row22839Orientation.signs box22839_12_gram60_run0 0 0 4 5 (124026240472461) true = box22839_12_gram60_right := by decide +kernel

private theorem box22839_12_gram61_run : box22839_12_gram60_left.bind (run row22839Orientation.signs 0 0x0) = box22839_12_gram60_left :=
  run_from_zero row22839Orientation.signs 0 box22839_12_gram60_left

private def box22839_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram60_left 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22839_12_gram61_left : Option (Grid 12) := box22839_12_gram61_leftRows.map Grid.ofRows
private theorem box22839_12_gram61_left_eq : splitChild? row22839Orientation.signs box22839_12_gram60_left 0 0 0 5 (200047280141615) false = box22839_12_gram61_left := by decide +kernel

private def box22839_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram60_left 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22839_12_gram61_right : Option (Grid 12) := box22839_12_gram61_rightRows.map Grid.ofRows
private theorem box22839_12_gram61_right_eq : splitChild? row22839Orientation.signs box22839_12_gram60_left 0 0 0 5 (200047280141615) true = box22839_12_gram61_right := by decide +kernel

private def box22839_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram61_left.bind (run row22839Orientation.signs 13 0xb354b0436490b460b354a0436052753243514051853165405310))).map Grid.toRows)
private def box22839_12_gram62_run0 : Option (Grid 12) := box22839_12_gram62_run0Rows.map Grid.ofRows
private theorem box22839_12_gram62_run0_eq : (box22839_12_gram61_left.bind (run row22839Orientation.signs 13 0xb354b0436490b460b354a0436052753243514051853165405310)) = box22839_12_gram62_run0 := by decide +kernel

private theorem box22839_12_gram62_run : box22839_12_gram61_left.bind (run row22839Orientation.signs 13 0xb354b0436490b460b354a0436052753243514051853165405310) = box22839_12_gram62_run0 :=
  box22839_12_gram62_run0_eq

private def box22839_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram62_run0 0 0 4 5 (119252919750371) false).map Grid.toRows)
private def box22839_12_gram62_left : Option (Grid 12) := box22839_12_gram62_leftRows.map Grid.ofRows
private theorem box22839_12_gram62_left_eq : splitChild? row22839Orientation.signs box22839_12_gram62_run0 0 0 4 5 (119252919750371) false = box22839_12_gram62_left := by decide +kernel

private def box22839_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram62_run0 0 0 4 5 (119252919750371) true).map Grid.toRows)
private def box22839_12_gram62_right : Option (Grid 12) := box22839_12_gram62_rightRows.map Grid.ofRows
private theorem box22839_12_gram62_right_eq : splitChild? row22839Orientation.signs box22839_12_gram62_run0 0 0 4 5 (119252919750371) true = box22839_12_gram62_right := by decide +kernel

private def box22839_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram62_left.bind (run row22839Orientation.signs 32 0x854384bab8958475b8a4857498538541b960b46084bab8958574b054b960b46084bab895b054b960b460b095b054b043b460b354b043b460b9a6b3549853b0438571b460a64095408475b3547154b04343514051))).map Grid.toRows)
private def box22839_12_gram63_run0 : Option (Grid 12) := box22839_12_gram63_run0Rows.map Grid.ofRows
private theorem box22839_12_gram63_run0_eq : (box22839_12_gram62_left.bind (run row22839Orientation.signs 32 0x854384bab8958475b8a4857498538541b960b46084bab8958574b054b960b46084bab895b054b960b460b095b054b043b460b354b043b460b9a6b3549853b0438571b460a64095408475b3547154b04343514051)) = box22839_12_gram63_run0 := by decide +kernel

private def box22839_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram63_run0.bind (run row22839Orientation.signs 10 0x854384bab8958475b8a4857498538541b960b460))).map Grid.toRows)
private def box22839_12_gram63_run32 : Option (Grid 12) := box22839_12_gram63_run32Rows.map Grid.ofRows
private theorem box22839_12_gram63_run32_eq : (box22839_12_gram63_run0.bind (run row22839Orientation.signs 10 0x854384bab8958475b8a4857498538541b960b460)) = box22839_12_gram63_run32 := by decide +kernel

private theorem box22839_12_gram63_run : box22839_12_gram62_left.bind (run row22839Orientation.signs 42 0x854384bab8958475b8a4857498538541b960b46084bab8958574b054b960b46084bab895b054b960b460b095b054b043b460b354b043b460b9a6b3549853b0438571b460a64095408475b3547154b04343514051) = box22839_12_gram63_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0x854384bab8958475b8a4857498538541b960b46084bab8958574b054b960b46084bab895b054b960b460b095b054b043b460b354b043b460b9a6b3549853b0438571b460a64095408475b3547154b04343514051 box22839_12_gram63_run0_eq (box22839_12_gram63_run32_eq)

def box22839_12_gram63 : Tree 12 := .close 42 0x854384bab8958475b8a4857498538541b960b46084bab8958574b054b960b46084bab895b054b960b460b095b054b043b460b354b043b460b9a6b3549853b0438571b460a64095408475b3547154b04343514051
private theorem box22839_12_gram63_checked : box22839_12_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram63_run (by decide +kernel)

private def box22839_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram62_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b04385719541b4958475b35471549543914343514051b4609540))).map Grid.toRows)
private def box22839_12_gram64_run0 : Option (Grid 12) := box22839_12_gram64_run0Rows.map Grid.ofRows
private theorem box22839_12_gram64_run0_eq : (box22839_12_gram62_right.bind (run row22839Orientation.signs 32 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b04385719541b4958475b35471549543914343514051b4609540)) = box22839_12_gram64_run0 := by decide +kernel

private def box22839_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram64_run0.bind (run row22839Orientation.signs 3 0x84ba8475b8a4))).map Grid.toRows)
private def box22839_12_gram64_run32 : Option (Grid 12) := box22839_12_gram64_run32Rows.map Grid.ofRows
private theorem box22839_12_gram64_run32_eq : (box22839_12_gram64_run0.bind (run row22839Orientation.signs 3 0x84ba8475b8a4)) = box22839_12_gram64_run32 := by decide +kernel

private theorem box22839_12_gram64_run : box22839_12_gram62_right.bind (run row22839Orientation.signs 35 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b04385719541b4958475b35471549543914343514051b4609540) = box22839_12_gram64_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b04385719541b4958475b35471549543914343514051b4609540 box22839_12_gram64_run0_eq (box22839_12_gram64_run32_eq)

def box22839_12_gram64 : Tree 12 := .close 35 0x84ba8475b8a4b8548541b46084bab4a8b895b8a48574b054b960b46084bab895b054b960b460b9a6b0549853b04385719541b4958475b35471549543914343514051b4609540
private theorem box22839_12_gram64_checked : box22839_12_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram64_run (by decide +kernel)

def box22839_12_gram62 : Tree 12 := .split 13 0xb354b0436490b460b354a0436052753243514051853165405310 4 5 (119252919750371) box22839_12_gram63 box22839_12_gram64
private theorem box22839_12_gram62_checked : box22839_12_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram62_run box22839_12_gram62_left_eq box22839_12_gram62_right_eq box22839_12_gram63_checked box22839_12_gram64_checked

private def box22839_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram61_right.bind (run row22839Orientation.signs 8 0xb9a6a640a04375324351405132505310))).map Grid.toRows)
private def box22839_12_gram65_run0 : Option (Grid 12) := box22839_12_gram65_run0Rows.map Grid.ofRows
private theorem box22839_12_gram65_run0_eq : (box22839_12_gram61_right.bind (run row22839Orientation.signs 8 0xb9a6a640a04375324351405132505310)) = box22839_12_gram65_run0 := by decide +kernel

private theorem box22839_12_gram65_run : box22839_12_gram61_right.bind (run row22839Orientation.signs 8 0xb9a6a640a04375324351405132505310) = box22839_12_gram65_run0 :=
  box22839_12_gram65_run0_eq

private def box22839_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram65_run0 0 0 4 5 (119252919750371) false).map Grid.toRows)
private def box22839_12_gram65_left : Option (Grid 12) := box22839_12_gram65_leftRows.map Grid.ofRows
private theorem box22839_12_gram65_left_eq : splitChild? row22839Orientation.signs box22839_12_gram65_run0 0 0 4 5 (119252919750371) false = box22839_12_gram65_left := by decide +kernel

private def box22839_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram65_run0 0 0 4 5 (119252919750371) true).map Grid.toRows)
private def box22839_12_gram65_right : Option (Grid 12) := box22839_12_gram65_rightRows.map Grid.ofRows
private theorem box22839_12_gram65_right_eq : splitChild? row22839Orientation.signs box22839_12_gram65_run0 0 0 4 5 (119252919750371) true = box22839_12_gram65_right := by decide +kernel

private def box22839_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram65_left.bind (run row22839Orientation.signs 32 0x854384bab8958475b8a48574985384538541b960b46084bab8958574b0548541b960b46084bab895b095b054b960b460b095b054b960b460b095b0549853b0438571954164909540b495b354715495439143904343514051))).map Grid.toRows)
private def box22839_12_gram66_run0 : Option (Grid 12) := box22839_12_gram66_run0Rows.map Grid.ofRows
private theorem box22839_12_gram66_run0_eq : (box22839_12_gram65_left.bind (run row22839Orientation.signs 32 0x854384bab8958475b8a48574985384538541b960b46084bab8958574b0548541b960b46084bab895b095b054b960b460b095b054b960b460b095b0549853b0438571954164909540b495b354715495439143904343514051)) = box22839_12_gram66_run0 := by decide +kernel

private def box22839_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram66_run0.bind (run row22839Orientation.signs 12 0x854384bab8958475b8a48574985384538541b960b46084ba))).map Grid.toRows)
private def box22839_12_gram66_run32 : Option (Grid 12) := box22839_12_gram66_run32Rows.map Grid.ofRows
private theorem box22839_12_gram66_run32_eq : (box22839_12_gram66_run0.bind (run row22839Orientation.signs 12 0x854384bab8958475b8a48574985384538541b960b46084ba)) = box22839_12_gram66_run32 := by decide +kernel

private theorem box22839_12_gram66_run : box22839_12_gram65_left.bind (run row22839Orientation.signs 44 0x854384bab8958475b8a48574985384538541b960b46084bab8958574b0548541b960b46084bab895b095b054b960b460b095b054b960b460b095b0549853b0438571954164909540b495b354715495439143904343514051) = box22839_12_gram66_run32 :=
  run_from_eq row22839Orientation.signs 32 12 0x854384bab8958475b8a48574985384538541b960b46084bab8958574b0548541b960b46084bab895b095b054b960b460b095b054b960b460b095b0549853b0438571954164909540b495b354715495439143904343514051 box22839_12_gram66_run0_eq (box22839_12_gram66_run32_eq)

def box22839_12_gram66 : Tree 12 := .close 44 0x854384bab8958475b8a48574985384538541b960b46084bab8958574b0548541b960b46084bab895b095b054b960b460b095b054b960b460b095b0549853b0438571954164909540b495b354715495439143904343514051
private theorem box22839_12_gram66_checked : box22839_12_gram66.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram66_run (by decide +kernel)

private def box22839_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram65_right.bind (run row22839Orientation.signs 32 0x854384bab8958475b8a48574985384538541b96084bab8958574b0548541b960b46084bab895b054b960b460b054b460b0549853b043857164909540b495b35471549543904343514051))).map Grid.toRows)
private def box22839_12_gram67_run0 : Option (Grid 12) := box22839_12_gram67_run0Rows.map Grid.ofRows
private theorem box22839_12_gram67_run0_eq : (box22839_12_gram65_right.bind (run row22839Orientation.signs 32 0x854384bab8958475b8a48574985384538541b96084bab8958574b0548541b960b46084bab895b054b960b460b054b460b0549853b043857164909540b495b35471549543904343514051)) = box22839_12_gram67_run0 := by decide +kernel

private def box22839_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram67_run0.bind (run row22839Orientation.signs 5 0x854384bab8958475b8a4))).map Grid.toRows)
private def box22839_12_gram67_run32 : Option (Grid 12) := box22839_12_gram67_run32Rows.map Grid.ofRows
private theorem box22839_12_gram67_run32_eq : (box22839_12_gram67_run0.bind (run row22839Orientation.signs 5 0x854384bab8958475b8a4)) = box22839_12_gram67_run32 := by decide +kernel

private theorem box22839_12_gram67_run : box22839_12_gram65_right.bind (run row22839Orientation.signs 37 0x854384bab8958475b8a48574985384538541b96084bab8958574b0548541b960b46084bab895b054b960b460b054b460b0549853b043857164909540b495b35471549543904343514051) = box22839_12_gram67_run32 :=
  run_from_eq row22839Orientation.signs 32 5 0x854384bab8958475b8a48574985384538541b96084bab8958574b0548541b960b46084bab895b054b960b460b054b460b0549853b043857164909540b495b35471549543904343514051 box22839_12_gram67_run0_eq (box22839_12_gram67_run32_eq)

def box22839_12_gram67 : Tree 12 := .close 37 0x854384bab8958475b8a48574985384538541b96084bab8958574b0548541b960b46084bab895b054b960b460b054b460b0549853b043857164909540b495b35471549543904343514051
private theorem box22839_12_gram67_checked : box22839_12_gram67.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram67_run (by decide +kernel)

def box22839_12_gram65 : Tree 12 := .split 8 0xb9a6a640a04375324351405132505310 4 5 (119252919750371) box22839_12_gram66 box22839_12_gram67
private theorem box22839_12_gram65_checked : box22839_12_gram65.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram65_run box22839_12_gram65_left_eq box22839_12_gram65_right_eq box22839_12_gram66_checked box22839_12_gram67_checked

def box22839_12_gram61 : Tree 12 := .split 0 0x0 0 5 (200047280141615) box22839_12_gram62 box22839_12_gram65
private theorem box22839_12_gram61_checked : box22839_12_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram61_run box22839_12_gram61_left_eq box22839_12_gram61_right_eq box22839_12_gram62_checked box22839_12_gram65_checked

private def box22839_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram60_right.bind (run row22839Orientation.signs 4 0x9541a15491434351))).map Grid.toRows)
private def box22839_12_gram68_run0 : Option (Grid 12) := box22839_12_gram68_run0Rows.map Grid.ofRows
private theorem box22839_12_gram68_run0_eq : (box22839_12_gram60_right.bind (run row22839Orientation.signs 4 0x9541a15491434351)) = box22839_12_gram68_run0 := by decide +kernel

private theorem box22839_12_gram68_run : box22839_12_gram60_right.bind (run row22839Orientation.signs 4 0x9541a15491434351) = box22839_12_gram68_run0 :=
  box22839_12_gram68_run0_eq

private def box22839_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram68_run0 0 0 0 5 (200047280141615) false).map Grid.toRows)
private def box22839_12_gram68_left : Option (Grid 12) := box22839_12_gram68_leftRows.map Grid.ofRows
private theorem box22839_12_gram68_left_eq : splitChild? row22839Orientation.signs box22839_12_gram68_run0 0 0 0 5 (200047280141615) false = box22839_12_gram68_left := by decide +kernel

private def box22839_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram68_run0 0 0 0 5 (200047280141615) true).map Grid.toRows)
private def box22839_12_gram68_right : Option (Grid 12) := box22839_12_gram68_rightRows.map Grid.ofRows
private theorem box22839_12_gram68_right_eq : splitChild? row22839Orientation.signs box22839_12_gram68_run0 0 0 0 5 (200047280141615) true = box22839_12_gram68_right := by decide +kernel

private def box22839_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram68_left.bind (run row22839Orientation.signs 18 0xb354b043b460b354b052b460b9a6b2959543605243514051853192313250215065405310))).map Grid.toRows)
private def box22839_12_gram69_run0 : Option (Grid 12) := box22839_12_gram69_run0Rows.map Grid.ofRows
private theorem box22839_12_gram69_run0_eq : (box22839_12_gram68_left.bind (run row22839Orientation.signs 18 0xb354b043b460b354b052b460b9a6b2959543605243514051853192313250215065405310)) = box22839_12_gram69_run0 := by decide +kernel

private theorem box22839_12_gram69_run : box22839_12_gram68_left.bind (run row22839Orientation.signs 18 0xb354b043b460b354b052b460b9a6b2959543605243514051853192313250215065405310) = box22839_12_gram69_run0 :=
  box22839_12_gram69_run0_eq

private def box22839_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram69_run0 0 0 4 5 (128799561194550) false).map Grid.toRows)
private def box22839_12_gram69_left : Option (Grid 12) := box22839_12_gram69_leftRows.map Grid.ofRows
private theorem box22839_12_gram69_left_eq : splitChild? row22839Orientation.signs box22839_12_gram69_run0 0 0 4 5 (128799561194550) false = box22839_12_gram69_left := by decide +kernel

private def box22839_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram69_run0 0 0 4 5 (128799561194550) true).map Grid.toRows)
private def box22839_12_gram69_right : Option (Grid 12) := box22839_12_gram69_rightRows.map Grid.ofRows
private theorem box22839_12_gram69_right_eq : splitChild? row22839Orientation.signs box22839_12_gram69_run0 0 0 4 5 (128799561194550) true = box22839_12_gram69_right := by decide +kernel

private def box22839_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram69_left.bind (run row22839Orientation.signs 28 0x84ba8475b8a4b8548541b46084bab895b054b960b460b095b0549853857195416490b960b460954084757154b0549143b043904343514051))).map Grid.toRows)
private def box22839_12_gram70_run0 : Option (Grid 12) := box22839_12_gram70_run0Rows.map Grid.ofRows
private theorem box22839_12_gram70_run0_eq : (box22839_12_gram69_left.bind (run row22839Orientation.signs 28 0x84ba8475b8a4b8548541b46084bab895b054b960b460b095b0549853857195416490b960b460954084757154b0549143b043904343514051)) = box22839_12_gram70_run0 := by decide +kernel

private theorem box22839_12_gram70_run : box22839_12_gram69_left.bind (run row22839Orientation.signs 28 0x84ba8475b8a4b8548541b46084bab895b054b960b460b095b0549853857195416490b960b460954084757154b0549143b043904343514051) = box22839_12_gram70_run0 :=
  box22839_12_gram70_run0_eq

def box22839_12_gram70 : Tree 12 := .close 28 0x84ba8475b8a4b8548541b46084bab895b054b960b460b095b0549853857195416490b960b460954084757154b0549143b043904343514051
private theorem box22839_12_gram70_checked : box22839_12_gram70.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram70_run (by decide +kernel)

private def box22839_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram69_right.bind (run row22839Orientation.signs 24 0x84ba8475b8a4b8548541b46084bab895b054b960b460b054985395416490b4608475b0549143b043904343514051b460))).map Grid.toRows)
private def box22839_12_gram71_run0 : Option (Grid 12) := box22839_12_gram71_run0Rows.map Grid.ofRows
private theorem box22839_12_gram71_run0_eq : (box22839_12_gram69_right.bind (run row22839Orientation.signs 24 0x84ba8475b8a4b8548541b46084bab895b054b960b460b054985395416490b4608475b0549143b043904343514051b460)) = box22839_12_gram71_run0 := by decide +kernel

private theorem box22839_12_gram71_run : box22839_12_gram69_right.bind (run row22839Orientation.signs 24 0x84ba8475b8a4b8548541b46084bab895b054b960b460b054985395416490b4608475b0549143b043904343514051b460) = box22839_12_gram71_run0 :=
  box22839_12_gram71_run0_eq

def box22839_12_gram71 : Tree 12 := .close 24 0x84ba8475b8a4b8548541b46084bab895b054b960b460b054985395416490b4608475b0549143b043904343514051b460
private theorem box22839_12_gram71_checked : box22839_12_gram71.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram71_run (by decide +kernel)

def box22839_12_gram69 : Tree 12 := .split 18 0xb354b043b460b354b052b460b9a6b2959543605243514051853192313250215065405310 4 5 (128799561194550) box22839_12_gram70 box22839_12_gram71
private theorem box22839_12_gram69_checked : box22839_12_gram69.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram69_run box22839_12_gram69_left_eq box22839_12_gram69_right_eq box22839_12_gram70_checked box22839_12_gram71_checked

private def box22839_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram68_right.bind (run row22839Orientation.signs 32 0x84baa587b8959785a78485749853b96084bab8958574b0549853b46084bab895b0958574b054b960b46084bab895b095b054b960b460b095b05498537532b960b4603210b0958475b054b960b460b095b054b043b9a6b354a0416490b495954390434351405121505310))).map Grid.toRows)
private def box22839_12_gram72_run0 : Option (Grid 12) := box22839_12_gram72_run0Rows.map Grid.ofRows
private theorem box22839_12_gram72_run0_eq : (box22839_12_gram68_right.bind (run row22839Orientation.signs 32 0x84baa587b8959785a78485749853b96084bab8958574b0549853b46084bab895b0958574b054b960b46084bab895b095b054b960b460b095b05498537532b960b4603210b0958475b054b960b460b095b054b043b9a6b354a0416490b495954390434351405121505310)) = box22839_12_gram72_run0 := by decide +kernel

private def box22839_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram72_run0.bind (run row22839Orientation.signs 21 0x84baa587b8959785a78485749853b96084bab8958574b0549853b46084bab895b0958574b054b960b460))).map Grid.toRows)
private def box22839_12_gram72_run32 : Option (Grid 12) := box22839_12_gram72_run32Rows.map Grid.ofRows
private theorem box22839_12_gram72_run32_eq : (box22839_12_gram72_run0.bind (run row22839Orientation.signs 21 0x84baa587b8959785a78485749853b96084bab8958574b0549853b46084bab895b0958574b054b960b460)) = box22839_12_gram72_run32 := by decide +kernel

private theorem box22839_12_gram72_run : box22839_12_gram68_right.bind (run row22839Orientation.signs 53 0x84baa587b8959785a78485749853b96084bab8958574b0549853b46084bab895b0958574b054b960b46084bab895b095b054b960b460b095b05498537532b960b4603210b0958475b054b960b460b095b054b043b9a6b354a0416490b495954390434351405121505310) = box22839_12_gram72_run32 :=
  run_from_eq row22839Orientation.signs 32 21 0x84baa587b8959785a78485749853b96084bab8958574b0549853b46084bab895b0958574b054b960b46084bab895b095b054b960b460b095b05498537532b960b4603210b0958475b054b960b460b095b054b043b9a6b354a0416490b495954390434351405121505310 box22839_12_gram72_run0_eq (box22839_12_gram72_run32_eq)

private def box22839_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram72_run32 0 0 4 5 (128799561194550) false).map Grid.toRows)
private def box22839_12_gram72_left : Option (Grid 12) := box22839_12_gram72_leftRows.map Grid.ofRows
private theorem box22839_12_gram72_left_eq : splitChild? row22839Orientation.signs box22839_12_gram72_run32 0 0 4 5 (128799561194550) false = box22839_12_gram72_left := by decide +kernel

private def box22839_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_12_gram72_run32 0 0 4 5 (128799561194550) true).map Grid.toRows)
private def box22839_12_gram72_right : Option (Grid 12) := box22839_12_gram72_rightRows.map Grid.ofRows
private theorem box22839_12_gram72_right_eq : splitChild? row22839Orientation.signs box22839_12_gram72_run32 0 0 4 5 (128799561194550) true = box22839_12_gram72_right := by decide +kernel

private def box22839_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram72_left.bind (run row22839Orientation.signs 27 0x804384bab8a4b8548541b4a0843084baa0b9a098b895b095a974a05498538053b960b460809585749754b05495439043435140519541))).map Grid.toRows)
private def box22839_12_gram73_run0 : Option (Grid 12) := box22839_12_gram73_run0Rows.map Grid.ofRows
private theorem box22839_12_gram73_run0_eq : (box22839_12_gram72_left.bind (run row22839Orientation.signs 27 0x804384bab8a4b8548541b4a0843084baa0b9a098b895b095a974a05498538053b960b460809585749754b05495439043435140519541)) = box22839_12_gram73_run0 := by decide +kernel

private theorem box22839_12_gram73_run : box22839_12_gram72_left.bind (run row22839Orientation.signs 27 0x804384bab8a4b8548541b4a0843084baa0b9a098b895b095a974a05498538053b960b460809585749754b05495439043435140519541) = box22839_12_gram73_run0 :=
  box22839_12_gram73_run0_eq

def box22839_12_gram73 : Tree 12 := .close 27 0x804384bab8a4b8548541b4a0843084baa0b9a098b895b095a974a05498538053b960b460809585749754b05495439043435140519541
private theorem box22839_12_gram73_checked : box22839_12_gram73.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box22839_12_gram73_run (by decide +kernel)

private def box22839_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram72_right.bind (run row22839Orientation.signs 32 0x804380428451824084ba8574b854845342538541b4a0b460324084bab8a9a098b895b0958095a97485749754b054a05498534253954390438271435140519541b460))).map Grid.toRows)
private def box22839_12_gram74_run0 : Option (Grid 12) := box22839_12_gram74_run0Rows.map Grid.ofRows
private theorem box22839_12_gram74_run0_eq : (box22839_12_gram72_right.bind (run row22839Orientation.signs 32 0x804380428451824084ba8574b854845342538541b4a0b460324084bab8a9a098b895b0958095a97485749754b054a05498534253954390438271435140519541b460)) = box22839_12_gram74_run0 := by decide +kernel

private def box22839_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_12_gram74_run0.bind (run row22839Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22839_12_gram74_run32 : Option (Grid 12) := box22839_12_gram74_run32Rows.map Grid.ofRows
private theorem box22839_12_gram74_run32_eq : (box22839_12_gram74_run0.bind (run row22839Orientation.signs 1 0x8043)) = box22839_12_gram74_run32 := by decide +kernel

private theorem box22839_12_gram74_run : box22839_12_gram72_right.bind (run row22839Orientation.signs 33 0x804380428451824084ba8574b854845342538541b4a0b460324084bab8a9a098b895b0958095a97485749754b054a05498534253954390438271435140519541b460) = box22839_12_gram74_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0x804380428451824084ba8574b854845342538541b4a0b460324084bab8a9a098b895b0958095a97485749754b054a05498534253954390438271435140519541b460 box22839_12_gram74_run0_eq (box22839_12_gram74_run32_eq)

def box22839_12_gram74 : Tree 12 := .close 33 0x804380428451824084ba8574b854845342538541b4a0b460324084bab8a9a098b895b0958095a97485749754b054a05498534253954390438271435140519541b460
private theorem box22839_12_gram74_checked : box22839_12_gram74.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box22839_12_gram74_run (by decide +kernel)

def box22839_12_gram72 : Tree 12 := .split 53 0x84baa587b8959785a78485749853b96084bab8958574b0549853b46084bab895b0958574b054b960b46084bab895b095b054b960b460b095b05498537532b960b4603210b0958475b054b960b460b095b054b043b9a6b354a0416490b495954390434351405121505310 4 5 (128799561194550) box22839_12_gram73 box22839_12_gram74
private theorem box22839_12_gram72_checked : box22839_12_gram72.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram72_run box22839_12_gram72_left_eq box22839_12_gram72_right_eq box22839_12_gram73_checked box22839_12_gram74_checked

def box22839_12_gram68 : Tree 12 := .split 4 0x9541a15491434351 0 5 (200047280141615) box22839_12_gram69 box22839_12_gram72
private theorem box22839_12_gram68_checked : box22839_12_gram68.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram68_run box22839_12_gram68_left_eq box22839_12_gram68_right_eq box22839_12_gram69_checked box22839_12_gram72_checked

def box22839_12_gram60 : Tree 12 := .split 1 0x5310 4 5 (124026240472461) box22839_12_gram61 box22839_12_gram68
private theorem box22839_12_gram60_checked : box22839_12_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box22839_12_gram60_run box22839_12_gram60_left_eq box22839_12_gram60_right_eq box22839_12_gram61_checked box22839_12_gram68_checked

def box22839_12_gram52 : Tree 12 := .split 0 0x0 0 5 (191504010354591) box22839_12_gram53 box22839_12_gram60
theorem box22839_12_gram52_checked : box22839_12_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box22839_12_gram52_run box22839_12_gram52_left_eq box22839_12_gram52_right_eq box22839_12_gram53_checked box22839_12_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
