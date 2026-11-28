module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram31_right.bind (run row14881Orientation.signs 8 0xb397978387b3b397978387b3b397b973))).map Grid.toRows)
private def box14881_13_gram59_run0 : Option (Grid 12) := box14881_13_gram59_run0Rows.map Grid.ofRows
private theorem box14881_13_gram59_run0_eq : (box14881_13_gram31_right.bind (run row14881Orientation.signs 8 0xb397978387b3b397978387b3b397b973)) = box14881_13_gram59_run0 := by decide +kernel

private theorem box14881_13_gram59_run : box14881_13_gram31_right.bind (run row14881Orientation.signs 8 0xb397978387b3b397978387b3b397b973) = box14881_13_gram59_run0 :=
  box14881_13_gram59_run0_eq

private def box14881_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram59_run0 0 0 1 11 (115517735626313) false).map Grid.toRows)
private def box14881_13_gram59_left : Option (Grid 12) := box14881_13_gram59_leftRows.map Grid.ofRows
private theorem box14881_13_gram59_left_eq : splitChild? row14881Orientation.signs box14881_13_gram59_run0 0 0 1 11 (115517735626313) false = box14881_13_gram59_left := by decide +kernel

private def box14881_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram59_run0 0 0 1 11 (115517735626313) true).map Grid.toRows)
private def box14881_13_gram59_right : Option (Grid 12) := box14881_13_gram59_rightRows.map Grid.ofRows
private theorem box14881_13_gram59_right_eq : splitChild? row14881Orientation.signs box14881_13_gram59_run0 0 0 1 11 (115517735626313) true = box14881_13_gram59_right := by decide +kernel

private theorem box14881_13_gram60_run : box14881_13_gram59_left.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram59_left :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram59_left

private def box14881_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram59_left 0 0 1 11 (108242619008312) false).map Grid.toRows)
private def box14881_13_gram60_left : Option (Grid 12) := box14881_13_gram60_leftRows.map Grid.ofRows
private theorem box14881_13_gram60_left_eq : splitChild? row14881Orientation.signs box14881_13_gram59_left 0 0 1 11 (108242619008312) false = box14881_13_gram60_left := by decide +kernel

private def box14881_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram59_left 0 0 1 11 (108242619008312) true).map Grid.toRows)
private def box14881_13_gram60_right : Option (Grid 12) := box14881_13_gram60_rightRows.map Grid.ofRows
private theorem box14881_13_gram60_right_eq : splitChild? row14881Orientation.signs box14881_13_gram59_left 0 0 1 11 (108242619008312) true = box14881_13_gram60_right := by decide +kernel

private def box14881_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram60_left.bind (run row14881Orientation.signs 1 0xb931))).map Grid.toRows)
private def box14881_13_gram61_run0 : Option (Grid 12) := box14881_13_gram61_run0Rows.map Grid.ofRows
private theorem box14881_13_gram61_run0_eq : (box14881_13_gram60_left.bind (run row14881Orientation.signs 1 0xb931)) = box14881_13_gram61_run0 := by decide +kernel

private theorem box14881_13_gram61_run : box14881_13_gram60_left.bind (run row14881Orientation.signs 1 0xb931) = box14881_13_gram61_run0 :=
  box14881_13_gram61_run0_eq

def box14881_13_gram61 : Tree 12 := .close 1 0xb931
private theorem box14881_13_gram61_checked : box14881_13_gram61.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram61_run (by decide +kernel)

private theorem box14881_13_gram62_run : box14881_13_gram60_right.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram60_right :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram60_right

private def box14881_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram60_right 0 0 3 11 (-71804904932692) false).map Grid.toRows)
private def box14881_13_gram62_left : Option (Grid 12) := box14881_13_gram62_leftRows.map Grid.ofRows
private theorem box14881_13_gram62_left_eq : splitChild? row14881Orientation.signs box14881_13_gram60_right 0 0 3 11 (-71804904932692) false = box14881_13_gram62_left := by decide +kernel

private def box14881_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram60_right 0 0 3 11 (-71804904932692) true).map Grid.toRows)
private def box14881_13_gram62_right : Option (Grid 12) := box14881_13_gram62_rightRows.map Grid.ofRows
private theorem box14881_13_gram62_right_eq : splitChild? row14881Orientation.signs box14881_13_gram60_right 0 0 3 11 (-71804904932692) true = box14881_13_gram62_right := by decide +kernel

private def box14881_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram62_left.bind (run row14881Orientation.signs 6 0xb0975193978353b887b395b3))).map Grid.toRows)
private def box14881_13_gram63_run0 : Option (Grid 12) := box14881_13_gram63_run0Rows.map Grid.ofRows
private theorem box14881_13_gram63_run0_eq : (box14881_13_gram62_left.bind (run row14881Orientation.signs 6 0xb0975193978353b887b395b3)) = box14881_13_gram63_run0 := by decide +kernel

private theorem box14881_13_gram63_run : box14881_13_gram62_left.bind (run row14881Orientation.signs 6 0xb0975193978353b887b395b3) = box14881_13_gram63_run0 :=
  box14881_13_gram63_run0_eq

private def box14881_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram63_run0 0 0 1 11 (111880177317312) false).map Grid.toRows)
private def box14881_13_gram63_left : Option (Grid 12) := box14881_13_gram63_leftRows.map Grid.ofRows
private theorem box14881_13_gram63_left_eq : splitChild? row14881Orientation.signs box14881_13_gram63_run0 0 0 1 11 (111880177317312) false = box14881_13_gram63_left := by decide +kernel

private def box14881_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram63_run0 0 0 1 11 (111880177317312) true).map Grid.toRows)
private def box14881_13_gram63_right : Option (Grid 12) := box14881_13_gram63_rightRows.map Grid.ofRows
private theorem box14881_13_gram63_right_eq : splitChild? row14881Orientation.signs box14881_13_gram63_run0 0 0 1 11 (111880177317312) true = box14881_13_gram63_right := by decide +kernel

private def box14881_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram63_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_13_gram64_run0 : Option (Grid 12) := box14881_13_gram64_run0Rows.map Grid.ofRows
private theorem box14881_13_gram64_run0_eq : (box14881_13_gram63_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_13_gram64_run0 := by decide +kernel

private theorem box14881_13_gram64_run : box14881_13_gram63_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_13_gram64_run0 :=
  box14881_13_gram64_run0_eq

def box14881_13_gram64 : Tree 12 := .close 2 0xb081b031
private theorem box14881_13_gram64_checked : box14881_13_gram64.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram64_run (by decide +kernel)

private def box14881_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram63_right.bind (run row14881Orientation.signs 2 0x74b154b1))).map Grid.toRows)
private def box14881_13_gram65_run0 : Option (Grid 12) := box14881_13_gram65_run0Rows.map Grid.ofRows
private theorem box14881_13_gram65_run0_eq : (box14881_13_gram63_right.bind (run row14881Orientation.signs 2 0x74b154b1)) = box14881_13_gram65_run0 := by decide +kernel

private theorem box14881_13_gram65_run : box14881_13_gram63_right.bind (run row14881Orientation.signs 2 0x74b154b1) = box14881_13_gram65_run0 :=
  box14881_13_gram65_run0_eq

private def box14881_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram65_run0 0 0 3 11 (-74708066743475) false).map Grid.toRows)
private def box14881_13_gram65_left : Option (Grid 12) := box14881_13_gram65_leftRows.map Grid.ofRows
private theorem box14881_13_gram65_left_eq : splitChild? row14881Orientation.signs box14881_13_gram65_run0 0 0 3 11 (-74708066743475) false = box14881_13_gram65_left := by decide +kernel

private def box14881_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram65_run0 0 0 3 11 (-74708066743475) true).map Grid.toRows)
private def box14881_13_gram65_right : Option (Grid 12) := box14881_13_gram65_rightRows.map Grid.ofRows
private theorem box14881_13_gram65_right_eq : splitChild? row14881Orientation.signs box14881_13_gram65_run0 0 0 3 11 (-74708066743475) true = box14881_13_gram65_right := by decide +kernel

private def box14881_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram65_left.bind (run row14881Orientation.signs 32 0x42b994a642636453653242b1213064a996b794a64276b67563756453b632653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253659292b042b032b096b7b2957295b675659294b092b06397b29595b375b354b37481b08192b053b896b7b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_13_gram66_run0 : Option (Grid 12) := box14881_13_gram66_run0Rows.map Grid.ofRows
private theorem box14881_13_gram66_run0_eq : (box14881_13_gram65_left.bind (run row14881Orientation.signs 32 0x42b994a642636453653242b1213064a996b794a64276b67563756453b632653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253659292b042b032b096b7b2957295b675659294b092b06397b29595b375b354b37481b08192b053b896b7b295928587b395b392b3b093b983b07343b1)) = box14881_13_gram66_run0 := by decide +kernel

private def box14881_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram66_run0.bind (run row14881Orientation.signs 29 0x42b994a642636453653242b1213064a996b794a64276b67563756453b632653232b064a996b7b6756375b653b253653232b06375b253653232b0))).map Grid.toRows)
private def box14881_13_gram66_run32 : Option (Grid 12) := box14881_13_gram66_run32Rows.map Grid.ofRows
private theorem box14881_13_gram66_run32_eq : (box14881_13_gram66_run0.bind (run row14881Orientation.signs 29 0x42b994a642636453653242b1213064a996b794a64276b67563756453b632653232b064a996b7b6756375b653b253653232b06375b253653232b0)) = box14881_13_gram66_run32 := by decide +kernel

private theorem box14881_13_gram66_run : box14881_13_gram65_left.bind (run row14881Orientation.signs 61 0x42b994a642636453653242b1213064a996b794a64276b67563756453b632653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253659292b042b032b096b7b2957295b675659294b092b06397b29595b375b354b37481b08192b053b896b7b295928587b395b392b3b093b983b07343b1) = box14881_13_gram66_run32 :=
  run_from_eq row14881Orientation.signs 32 29 0x42b994a642636453653242b1213064a996b794a64276b67563756453b632653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253659292b042b032b096b7b2957295b675659294b092b06397b29595b375b354b37481b08192b053b896b7b295928587b395b392b3b093b983b07343b1 box14881_13_gram66_run0_eq (box14881_13_gram66_run32_eq)

def box14881_13_gram66 : Tree 12 := .close 61 0x42b994a642636453653242b1213064a996b794a64276b67563756453b632653232b064a996b7b6756375b653b253653232b06375b253653232b06375b253659292b042b032b096b7b2957295b675659294b092b06397b29595b375b354b37481b08192b053b896b7b295928587b395b392b3b093b983b07343b1
private theorem box14881_13_gram66_checked : box14881_13_gram66.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram66_run (by decide +kernel)

private def box14881_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram65_right.bind (run row14881Orientation.signs 5 0x918787b391b381b3b983))).map Grid.toRows)
private def box14881_13_gram67_run0 : Option (Grid 12) := box14881_13_gram67_run0Rows.map Grid.ofRows
private theorem box14881_13_gram67_run0_eq : (box14881_13_gram65_right.bind (run row14881Orientation.signs 5 0x918787b391b381b3b983)) = box14881_13_gram67_run0 := by decide +kernel

private theorem box14881_13_gram67_run : box14881_13_gram65_right.bind (run row14881Orientation.signs 5 0x918787b391b381b3b983) = box14881_13_gram67_run0 :=
  box14881_13_gram67_run0_eq

def box14881_13_gram67 : Tree 12 := .close 5 0x918787b391b381b3b983
private theorem box14881_13_gram67_checked : box14881_13_gram67.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram67_run (by decide +kernel)

def box14881_13_gram65 : Tree 12 := .split 2 0x74b154b1 3 11 (-74708066743475) box14881_13_gram66 box14881_13_gram67
private theorem box14881_13_gram65_checked : box14881_13_gram65.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram65_run box14881_13_gram65_left_eq box14881_13_gram65_right_eq box14881_13_gram66_checked box14881_13_gram67_checked

def box14881_13_gram63 : Tree 12 := .split 6 0xb0975193978353b887b395b3 1 11 (111880177317312) box14881_13_gram64 box14881_13_gram65
private theorem box14881_13_gram63_checked : box14881_13_gram63.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram63_run box14881_13_gram63_left_eq box14881_13_gram63_right_eq box14881_13_gram64_checked box14881_13_gram65_checked

private def box14881_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram62_right.bind (run row14881Orientation.signs 2 0xb973b931))).map Grid.toRows)
private def box14881_13_gram68_run0 : Option (Grid 12) := box14881_13_gram68_run0Rows.map Grid.ofRows
private theorem box14881_13_gram68_run0_eq : (box14881_13_gram62_right.bind (run row14881Orientation.signs 2 0xb973b931)) = box14881_13_gram68_run0 := by decide +kernel

private theorem box14881_13_gram68_run : box14881_13_gram62_right.bind (run row14881Orientation.signs 2 0xb973b931) = box14881_13_gram68_run0 :=
  box14881_13_gram68_run0_eq

def box14881_13_gram68 : Tree 12 := .close 2 0xb973b931
private theorem box14881_13_gram68_checked : box14881_13_gram68.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram68_run (by decide +kernel)

def box14881_13_gram62 : Tree 12 := .split 0 0x0 3 11 (-71804904932692) box14881_13_gram63 box14881_13_gram68
private theorem box14881_13_gram62_checked : box14881_13_gram62.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram62_run box14881_13_gram62_left_eq box14881_13_gram62_right_eq box14881_13_gram63_checked box14881_13_gram68_checked

def box14881_13_gram60 : Tree 12 := .split 0 0x0 1 11 (108242619008312) box14881_13_gram61 box14881_13_gram62
private theorem box14881_13_gram60_checked : box14881_13_gram60.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram60_run box14881_13_gram60_left_eq box14881_13_gram60_right_eq box14881_13_gram61_checked box14881_13_gram62_checked

private theorem box14881_13_gram69_run : box14881_13_gram59_right.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram59_right :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram59_right

private def box14881_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram59_right 0 0 1 11 (122792852244314) false).map Grid.toRows)
private def box14881_13_gram69_left : Option (Grid 12) := box14881_13_gram69_leftRows.map Grid.ofRows
private theorem box14881_13_gram69_left_eq : splitChild? row14881Orientation.signs box14881_13_gram59_right 0 0 1 11 (122792852244314) false = box14881_13_gram69_left := by decide +kernel

private def box14881_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram59_right 0 0 1 11 (122792852244314) true).map Grid.toRows)
private def box14881_13_gram69_right : Option (Grid 12) := box14881_13_gram69_rightRows.map Grid.ofRows
private theorem box14881_13_gram69_right_eq : splitChild? row14881Orientation.signs box14881_13_gram59_right 0 0 1 11 (122792852244314) true = box14881_13_gram69_right := by decide +kernel

private def box14881_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram69_left.bind (run row14881Orientation.signs 2 0x54b151b8))).map Grid.toRows)
private def box14881_13_gram70_run0 : Option (Grid 12) := box14881_13_gram70_run0Rows.map Grid.ofRows
private theorem box14881_13_gram70_run0_eq : (box14881_13_gram69_left.bind (run row14881Orientation.signs 2 0x54b151b8)) = box14881_13_gram70_run0 := by decide +kernel

private theorem box14881_13_gram70_run : box14881_13_gram69_left.bind (run row14881Orientation.signs 2 0x54b151b8) = box14881_13_gram70_run0 :=
  box14881_13_gram70_run0_eq

private def box14881_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram70_run0 0 0 3 11 (-71804904932692) false).map Grid.toRows)
private def box14881_13_gram70_left : Option (Grid 12) := box14881_13_gram70_leftRows.map Grid.ofRows
private theorem box14881_13_gram70_left_eq : splitChild? row14881Orientation.signs box14881_13_gram70_run0 0 0 3 11 (-71804904932692) false = box14881_13_gram70_left := by decide +kernel

private def box14881_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram70_run0 0 0 3 11 (-71804904932692) true).map Grid.toRows)
private def box14881_13_gram70_right : Option (Grid 12) := box14881_13_gram70_rightRows.map Grid.ofRows
private theorem box14881_13_gram70_right_eq : splitChild? row14881Orientation.signs box14881_13_gram70_run0 0 0 3 11 (-71804904932692) true = box14881_13_gram70_right := by decide +kernel

private def box14881_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram70_left.bind (run row14881Orientation.signs 3 0x94b053b8b097))).map Grid.toRows)
private def box14881_13_gram71_run0 : Option (Grid 12) := box14881_13_gram71_run0Rows.map Grid.ofRows
private theorem box14881_13_gram71_run0_eq : (box14881_13_gram70_left.bind (run row14881Orientation.signs 3 0x94b053b8b097)) = box14881_13_gram71_run0 := by decide +kernel

private theorem box14881_13_gram71_run : box14881_13_gram70_left.bind (run row14881Orientation.signs 3 0x94b053b8b097) = box14881_13_gram71_run0 :=
  box14881_13_gram71_run0_eq

private def box14881_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram71_run0 0 0 1 11 (119155293935313) false).map Grid.toRows)
private def box14881_13_gram71_left : Option (Grid 12) := box14881_13_gram71_leftRows.map Grid.ofRows
private theorem box14881_13_gram71_left_eq : splitChild? row14881Orientation.signs box14881_13_gram71_run0 0 0 1 11 (119155293935313) false = box14881_13_gram71_left := by decide +kernel

private def box14881_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram71_run0 0 0 1 11 (119155293935313) true).map Grid.toRows)
private def box14881_13_gram71_right : Option (Grid 12) := box14881_13_gram71_rightRows.map Grid.ofRows
private theorem box14881_13_gram71_right_eq : splitChild? row14881Orientation.signs box14881_13_gram71_run0 0 0 1 11 (119155293935313) true = box14881_13_gram71_right := by decide +kernel

private def box14881_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram71_left.bind (run row14881Orientation.signs 1 0x74b1))).map Grid.toRows)
private def box14881_13_gram72_run0 : Option (Grid 12) := box14881_13_gram72_run0Rows.map Grid.ofRows
private theorem box14881_13_gram72_run0_eq : (box14881_13_gram71_left.bind (run row14881Orientation.signs 1 0x74b1)) = box14881_13_gram72_run0 := by decide +kernel

private theorem box14881_13_gram72_run : box14881_13_gram71_left.bind (run row14881Orientation.signs 1 0x74b1) = box14881_13_gram72_run0 :=
  box14881_13_gram72_run0_eq

private def box14881_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram72_run0 0 0 3 11 (-74708066743475) false).map Grid.toRows)
private def box14881_13_gram72_left : Option (Grid 12) := box14881_13_gram72_leftRows.map Grid.ofRows
private theorem box14881_13_gram72_left_eq : splitChild? row14881Orientation.signs box14881_13_gram72_run0 0 0 3 11 (-74708066743475) false = box14881_13_gram72_left := by decide +kernel

private def box14881_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram72_run0 0 0 3 11 (-74708066743475) true).map Grid.toRows)
private def box14881_13_gram72_right : Option (Grid 12) := box14881_13_gram72_rightRows.map Grid.ofRows
private theorem box14881_13_gram72_right_eq : splitChild? row14881Orientation.signs box14881_13_gram72_run0 0 0 3 11 (-74708066743475) true = box14881_13_gram72_right := by decide +kernel

private def box14881_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram72_left.bind (run row14881Orientation.signs 32 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b2957453605292b06397b29595b375b354b39783507392b053b896b7b295928587b395b394b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_13_gram73_run0 : Option (Grid 12) := box14881_13_gram73_run0Rows.map Grid.ofRows
private theorem box14881_13_gram73_run0_eq : (box14881_13_gram72_left.bind (run row14881Orientation.signs 32 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b2957453605292b06397b29595b375b354b39783507392b053b896b7b295928587b395b394b392b3b093b983b07343b1)) = box14881_13_gram73_run0 := by decide +kernel

private def box14881_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram73_run0.bind (run row14881Orientation.signs 32 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b0))).map Grid.toRows)
private def box14881_13_gram73_run32 : Option (Grid 12) := box14881_13_gram73_run32Rows.map Grid.ofRows
private theorem box14881_13_gram73_run32_eq : (box14881_13_gram73_run0.bind (run row14881Orientation.signs 32 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b0)) = box14881_13_gram73_run32 := by decide +kernel

private def box14881_13_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram73_run32.bind (run row14881Orientation.signs 19 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b65364536532))).map Grid.toRows)
private def box14881_13_gram73_run64 : Option (Grid 12) := box14881_13_gram73_run64Rows.map Grid.ofRows
private theorem box14881_13_gram73_run64_eq : (box14881_13_gram73_run32.bind (run row14881Orientation.signs 19 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b65364536532)) = box14881_13_gram73_run64 := by decide +kernel

private theorem box14881_13_gram73_run : box14881_13_gram72_left.bind (run row14881Orientation.signs 83 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b2957453605292b06397b29595b375b354b39783507392b053b896b7b295928587b395b394b392b3b093b983b07343b1) = box14881_13_gram73_run64 :=
  run_from_eq row14881Orientation.signs 32 51 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b2957453605292b06397b29595b375b354b39783507392b053b896b7b295928587b395b394b392b3b093b983b07343b1 box14881_13_gram73_run0_eq (run_from_eq row14881Orientation.signs 32 19 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b0 box14881_13_gram73_run32_eq (box14881_13_gram73_run64_eq))

private def box14881_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram73_run64 0 0 1 11 (117336514780813) false).map Grid.toRows)
private def box14881_13_gram73_left : Option (Grid 12) := box14881_13_gram73_leftRows.map Grid.ofRows
private theorem box14881_13_gram73_left_eq : splitChild? row14881Orientation.signs box14881_13_gram73_run64 0 0 1 11 (117336514780813) false = box14881_13_gram73_left := by decide +kernel

private def box14881_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram73_run64 0 0 1 11 (117336514780813) true).map Grid.toRows)
private def box14881_13_gram73_right : Option (Grid 12) := box14881_13_gram73_rightRows.map Grid.ofRows
private theorem box14881_13_gram73_right_eq : splitChild? row14881Orientation.signs box14881_13_gram73_run64 0 0 1 11 (117336514780813) true = box14881_13_gram73_right := by decide +kernel

private def box14881_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram73_left.bind (run row14881Orientation.signs 15 0x957696a494b3645343b26532321064a994a6427621b494b354b343b12130))).map Grid.toRows)
private def box14881_13_gram74_run0 : Option (Grid 12) := box14881_13_gram74_run0Rows.map Grid.ofRows
private theorem box14881_13_gram74_run0_eq : (box14881_13_gram73_left.bind (run row14881Orientation.signs 15 0x957696a494b3645343b26532321064a994a6427621b494b354b343b12130)) = box14881_13_gram74_run0 := by decide +kernel

private theorem box14881_13_gram74_run : box14881_13_gram73_left.bind (run row14881Orientation.signs 15 0x957696a494b3645343b26532321064a994a6427621b494b354b343b12130) = box14881_13_gram74_run0 :=
  box14881_13_gram74_run0_eq

def box14881_13_gram74 : Tree 12 := .close 15 0x957696a494b3645343b26532321064a994a6427621b494b354b343b12130
private theorem box14881_13_gram74_checked : box14881_13_gram74.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram74_run (by decide +kernel)

private def box14881_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram73_right.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354636453914343626342653242b161802130321064a996b786b794a6427621b496a494b354b3b65374536453653274b143b1608161802130))).map Grid.toRows)
private def box14881_13_gram75_run0 : Option (Grid 12) := box14881_13_gram75_run0Rows.map Grid.ofRows
private theorem box14881_13_gram75_run0_eq : (box14881_13_gram73_right.bind (run row14881Orientation.signs 32 0x5164615454b351b35193657354636453914343626342653242b161802130321064a996b786b794a6427621b496a494b354b3b65374536453653274b143b1608161802130)) = box14881_13_gram75_run0 := by decide +kernel

private def box14881_13_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram75_run0.bind (run row14881Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box14881_13_gram75_run32 : Option (Grid 12) := box14881_13_gram75_run32Rows.map Grid.ofRows
private theorem box14881_13_gram75_run32_eq : (box14881_13_gram75_run0.bind (run row14881Orientation.signs 2 0x51646154)) = box14881_13_gram75_run32 := by decide +kernel

private theorem box14881_13_gram75_run : box14881_13_gram73_right.bind (run row14881Orientation.signs 34 0x5164615454b351b35193657354636453914343626342653242b161802130321064a996b786b794a6427621b496a494b354b3b65374536453653274b143b1608161802130) = box14881_13_gram75_run32 :=
  run_from_eq row14881Orientation.signs 32 2 0x5164615454b351b35193657354636453914343626342653242b161802130321064a996b786b794a6427621b496a494b354b3b65374536453653274b143b1608161802130 box14881_13_gram75_run0_eq (box14881_13_gram75_run32_eq)

def box14881_13_gram75 : Tree 12 := .close 34 0x5164615454b351b35193657354636453914343626342653242b161802130321064a996b786b794a6427621b496a494b354b3b65374536453653274b143b1608161802130
private theorem box14881_13_gram75_checked : box14881_13_gram75.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram75_run (by decide +kernel)

def box14881_13_gram73 : Tree 12 := .split 83 0x64a996b794a642767295637561b46084b6536453653264a996b786b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b2536532637565326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b2957453605292b06397b29595b375b354b39783507392b053b896b7b295928587b395b394b392b3b093b983b07343b1 1 11 (117336514780813) box14881_13_gram74 box14881_13_gram75
private theorem box14881_13_gram73_checked : box14881_13_gram73.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram73_run box14881_13_gram73_left_eq box14881_13_gram73_right_eq box14881_13_gram74_checked box14881_13_gram75_checked

private def box14881_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram72_right.bind (run row14881Orientation.signs 32 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b295605292b06397b097b29595b354b397835073745394b192b075b853b896b753b7b295928587b395b354b392b3b983b083b973b07343b1))).map Grid.toRows)
private def box14881_13_gram76_run0 : Option (Grid 12) := box14881_13_gram76_run0Rows.map Grid.ofRows
private theorem box14881_13_gram76_run0_eq : (box14881_13_gram72_right.bind (run row14881Orientation.signs 32 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b295605292b06397b097b29595b354b397835073745394b192b075b853b896b753b7b295928587b395b354b392b3b983b083b973b07343b1)) = box14881_13_gram76_run0 := by decide +kernel

private def box14881_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram76_run0.bind (run row14881Orientation.signs 32 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253))).map Grid.toRows)
private def box14881_13_gram76_run32 : Option (Grid 12) := box14881_13_gram76_run32Rows.map Grid.ofRows
private theorem box14881_13_gram76_run32_eq : (box14881_13_gram76_run0.bind (run row14881Orientation.signs 32 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253)) = box14881_13_gram76_run32 := by decide +kernel

private def box14881_13_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram76_run32.bind (run row14881Orientation.signs 28 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b7))).map Grid.toRows)
private def box14881_13_gram76_run64 : Option (Grid 12) := box14881_13_gram76_run64Rows.map Grid.ofRows
private theorem box14881_13_gram76_run64_eq : (box14881_13_gram76_run32.bind (run row14881Orientation.signs 28 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b7)) = box14881_13_gram76_run64 := by decide +kernel

private theorem box14881_13_gram76_run : box14881_13_gram72_right.bind (run row14881Orientation.signs 92 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b295605292b06397b097b29595b354b397835073745394b192b075b853b896b753b7b295928587b395b354b392b3b983b083b973b07343b1) = box14881_13_gram76_run64 :=
  run_from_eq row14881Orientation.signs 32 60 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b295605292b06397b097b29595b354b397835073745394b192b075b853b896b753b7b295928587b395b354b392b3b983b083b973b07343b1 box14881_13_gram76_run0_eq (run_from_eq row14881Orientation.signs 32 28 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253 box14881_13_gram76_run32_eq (box14881_13_gram76_run64_eq))

def box14881_13_gram76 : Tree 12 := .close 92 0xb164b673b65364536342653242b161802130321064a996b786b794a6427621767295b675637561b46084645365326180213064a996b786b794a6b675637561b46084b6536453653232b064a996b786b7b6756375b653b253653232b06375b25365326375653232b06375b253659292b032b096b7b675b253659292b042b032b0b295605292b06397b097b29595b354b397835073745394b192b075b853b896b753b7b295928587b395b354b392b3b983b083b973b07343b1
private theorem box14881_13_gram76_checked : box14881_13_gram76.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram76_run (by decide +kernel)

def box14881_13_gram72 : Tree 12 := .split 1 0x74b1 3 11 (-74708066743475) box14881_13_gram73 box14881_13_gram76
private theorem box14881_13_gram72_checked : box14881_13_gram72.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram72_run box14881_13_gram72_left_eq box14881_13_gram72_right_eq box14881_13_gram73_checked box14881_13_gram76_checked

private def box14881_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram71_right.bind (run row14881Orientation.signs 2 0x74b1b041))).map Grid.toRows)
private def box14881_13_gram77_run0 : Option (Grid 12) := box14881_13_gram77_run0Rows.map Grid.ofRows
private theorem box14881_13_gram77_run0_eq : (box14881_13_gram71_right.bind (run row14881Orientation.signs 2 0x74b1b041)) = box14881_13_gram77_run0 := by decide +kernel

private theorem box14881_13_gram77_run : box14881_13_gram71_right.bind (run row14881Orientation.signs 2 0x74b1b041) = box14881_13_gram77_run0 :=
  box14881_13_gram77_run0_eq

private def box14881_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram77_run0 0 0 3 11 (-74708066743475) false).map Grid.toRows)
private def box14881_13_gram77_left : Option (Grid 12) := box14881_13_gram77_leftRows.map Grid.ofRows
private theorem box14881_13_gram77_left_eq : splitChild? row14881Orientation.signs box14881_13_gram77_run0 0 0 3 11 (-74708066743475) false = box14881_13_gram77_left := by decide +kernel

private def box14881_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram77_run0 0 0 3 11 (-74708066743475) true).map Grid.toRows)
private def box14881_13_gram77_right : Option (Grid 12) := box14881_13_gram77_rightRows.map Grid.ofRows
private theorem box14881_13_gram77_right_eq : splitChild? row14881Orientation.signs box14881_13_gram77_run0 0 0 3 11 (-74708066743475) true = box14881_13_gram77_right := by decide +kernel

private def box14881_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram77_left.bind (run row14881Orientation.signs 32 0x431043b940b994a696a46453653264a996b794a6b67596756375b6536453653232b06375b253653232b06375b253659292b032b096b794b7b6757453b253659292b032b06397b29595b375b354b3978392b053b896b7b295928587b395b392b3b98343b1b031))).map Grid.toRows)
private def box14881_13_gram78_run0 : Option (Grid 12) := box14881_13_gram78_run0Rows.map Grid.ofRows
private theorem box14881_13_gram78_run0_eq : (box14881_13_gram77_left.bind (run row14881Orientation.signs 32 0x431043b940b994a696a46453653264a996b794a6b67596756375b6536453653232b06375b253653232b06375b253659292b032b096b794b7b6757453b253659292b032b06397b29595b375b354b3978392b053b896b7b295928587b395b392b3b98343b1b031)) = box14881_13_gram78_run0 := by decide +kernel

private def box14881_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram78_run0.bind (run row14881Orientation.signs 19 0x431043b940b994a696a46453653264a996b794a6b67596756375b6536453653232b06375b253))).map Grid.toRows)
private def box14881_13_gram78_run32 : Option (Grid 12) := box14881_13_gram78_run32Rows.map Grid.ofRows
private theorem box14881_13_gram78_run32_eq : (box14881_13_gram78_run0.bind (run row14881Orientation.signs 19 0x431043b940b994a696a46453653264a996b794a6b67596756375b6536453653232b06375b253)) = box14881_13_gram78_run32 := by decide +kernel

private theorem box14881_13_gram78_run : box14881_13_gram77_left.bind (run row14881Orientation.signs 51 0x431043b940b994a696a46453653264a996b794a6b67596756375b6536453653232b06375b253653232b06375b253659292b032b096b794b7b6757453b253659292b032b06397b29595b375b354b3978392b053b896b7b295928587b395b392b3b98343b1b031) = box14881_13_gram78_run32 :=
  run_from_eq row14881Orientation.signs 32 19 0x431043b940b994a696a46453653264a996b794a6b67596756375b6536453653232b06375b253653232b06375b253659292b032b096b794b7b6757453b253659292b032b06397b29595b375b354b3978392b053b896b7b295928587b395b392b3b98343b1b031 box14881_13_gram78_run0_eq (box14881_13_gram78_run32_eq)

def box14881_13_gram78 : Tree 12 := .close 51 0x431043b940b994a696a46453653264a996b794a6b67596756375b6536453653232b06375b253653232b06375b253659292b032b096b794b7b6757453b253659292b032b06397b29595b375b354b3978392b053b896b7b295928587b395b392b3b98343b1b031
private theorem box14881_13_gram78_checked : box14881_13_gram78.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram78_run (by decide +kernel)

private def box14881_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram77_right.bind (run row14881Orientation.signs 32 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b032b096b794b7b295b6757453659292b042b0b097b29595b354b3978392b075b853b896b753b76397b2959285b67597b387b395b375b392b3b983b973b07343b1))).map Grid.toRows)
private def box14881_13_gram79_run0 : Option (Grid 12) := box14881_13_gram79_run0Rows.map Grid.ofRows
private theorem box14881_13_gram79_run0_eq : (box14881_13_gram77_right.bind (run row14881Orientation.signs 32 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b032b096b794b7b295b6757453659292b042b0b097b29595b354b3978392b075b853b896b753b76397b2959285b67597b387b395b375b392b3b983b973b07343b1)) = box14881_13_gram79_run0 := by decide +kernel

private def box14881_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram79_run0.bind (run row14881Orientation.signs 32 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b0))).map Grid.toRows)
private def box14881_13_gram79_run32 : Option (Grid 12) := box14881_13_gram79_run32Rows.map Grid.ofRows
private theorem box14881_13_gram79_run32_eq : (box14881_13_gram79_run0.bind (run row14881Orientation.signs 32 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b0)) = box14881_13_gram79_run32 := by decide +kernel

private def box14881_13_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram79_run32.bind (run row14881Orientation.signs 10 0x42b994a642766453653242b1213064a996b794a6))).map Grid.toRows)
private def box14881_13_gram79_run64 : Option (Grid 12) := box14881_13_gram79_run64Rows.map Grid.ofRows
private theorem box14881_13_gram79_run64_eq : (box14881_13_gram79_run32.bind (run row14881Orientation.signs 10 0x42b994a642766453653242b1213064a996b794a6)) = box14881_13_gram79_run64 := by decide +kernel

private theorem box14881_13_gram79_run : box14881_13_gram77_right.bind (run row14881Orientation.signs 74 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b032b096b794b7b295b6757453659292b042b0b097b29595b354b3978392b075b853b896b753b76397b2959285b67597b387b395b375b392b3b983b973b07343b1) = box14881_13_gram79_run64 :=
  run_from_eq row14881Orientation.signs 32 42 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b032b096b794b7b295b6757453659292b042b0b097b29595b354b3978392b075b853b896b753b76397b2959285b67597b387b395b375b392b3b983b973b07343b1 box14881_13_gram79_run0_eq (run_from_eq row14881Orientation.signs 32 10 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b0 box14881_13_gram79_run32_eq (box14881_13_gram79_run64_eq))

def box14881_13_gram79 : Tree 12 := .close 74 0x42b994a642766453653242b1213064a996b794a6b6756375b6536453653232b064a996b77295b6756375b653b253653292b032b06375b253653232b063b7b6756375b253653232b063b7b6756375b253659292b032b096b794b7b295b6757453659292b042b0b097b29595b354b3978392b075b853b896b753b76397b2959285b67597b387b395b375b392b3b983b973b07343b1
private theorem box14881_13_gram79_checked : box14881_13_gram79.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram79_run (by decide +kernel)

def box14881_13_gram77 : Tree 12 := .split 2 0x74b1b041 3 11 (-74708066743475) box14881_13_gram78 box14881_13_gram79
private theorem box14881_13_gram77_checked : box14881_13_gram77.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram77_run box14881_13_gram77_left_eq box14881_13_gram77_right_eq box14881_13_gram78_checked box14881_13_gram79_checked

def box14881_13_gram71 : Tree 12 := .split 3 0x94b053b8b097 1 11 (119155293935313) box14881_13_gram72 box14881_13_gram77
private theorem box14881_13_gram71_checked : box14881_13_gram71.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram71_run box14881_13_gram71_left_eq box14881_13_gram71_right_eq box14881_13_gram72_checked box14881_13_gram77_checked

private def box14881_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram70_right.bind (run row14881Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14881_13_gram80_run0 : Option (Grid 12) := box14881_13_gram80_run0Rows.map Grid.ofRows
private theorem box14881_13_gram80_run0_eq : (box14881_13_gram70_right.bind (run row14881Orientation.signs 1 0x87b3)) = box14881_13_gram80_run0 := by decide +kernel

private theorem box14881_13_gram80_run : box14881_13_gram70_right.bind (run row14881Orientation.signs 1 0x87b3) = box14881_13_gram80_run0 :=
  box14881_13_gram80_run0_eq

def box14881_13_gram80 : Tree 12 := .close 1 0x87b3
private theorem box14881_13_gram80_checked : box14881_13_gram80.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram80_run (by decide +kernel)

def box14881_13_gram70 : Tree 12 := .split 2 0x54b151b8 3 11 (-71804904932692) box14881_13_gram71 box14881_13_gram80
private theorem box14881_13_gram70_checked : box14881_13_gram70.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram70_run box14881_13_gram70_left_eq box14881_13_gram70_right_eq box14881_13_gram71_checked box14881_13_gram80_checked

private def box14881_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram69_right.bind (run row14881Orientation.signs 2 0x54b151b8))).map Grid.toRows)
private def box14881_13_gram81_run0 : Option (Grid 12) := box14881_13_gram81_run0Rows.map Grid.ofRows
private theorem box14881_13_gram81_run0_eq : (box14881_13_gram69_right.bind (run row14881Orientation.signs 2 0x54b151b8)) = box14881_13_gram81_run0 := by decide +kernel

private theorem box14881_13_gram81_run : box14881_13_gram69_right.bind (run row14881Orientation.signs 2 0x54b151b8) = box14881_13_gram81_run0 :=
  box14881_13_gram81_run0_eq

private def box14881_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram81_run0 0 0 3 11 (-71804904932692) false).map Grid.toRows)
private def box14881_13_gram81_left : Option (Grid 12) := box14881_13_gram81_leftRows.map Grid.ofRows
private theorem box14881_13_gram81_left_eq : splitChild? row14881Orientation.signs box14881_13_gram81_run0 0 0 3 11 (-71804904932692) false = box14881_13_gram81_left := by decide +kernel

private def box14881_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram81_run0 0 0 3 11 (-71804904932692) true).map Grid.toRows)
private def box14881_13_gram81_right : Option (Grid 12) := box14881_13_gram81_rightRows.map Grid.ofRows
private theorem box14881_13_gram81_right_eq : splitChild? row14881Orientation.signs box14881_13_gram81_run0 0 0 3 11 (-71804904932692) true = box14881_13_gram81_right := by decide +kernel

private def box14881_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram81_left.bind (run row14881Orientation.signs 15 0x6397b29595b354b3978375b853b8a598928587b395b392b371b3b98343b1))).map Grid.toRows)
private def box14881_13_gram82_run0 : Option (Grid 12) := box14881_13_gram82_run0Rows.map Grid.ofRows
private theorem box14881_13_gram82_run0_eq : (box14881_13_gram81_left.bind (run row14881Orientation.signs 15 0x6397b29595b354b3978375b853b8a598928587b395b392b371b3b98343b1)) = box14881_13_gram82_run0 := by decide +kernel

private theorem box14881_13_gram82_run : box14881_13_gram81_left.bind (run row14881Orientation.signs 15 0x6397b29595b354b3978375b853b8a598928587b395b392b371b3b98343b1) = box14881_13_gram82_run0 :=
  box14881_13_gram82_run0_eq

private def box14881_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram82_run0 0 0 1 11 (126430410553315) false).map Grid.toRows)
private def box14881_13_gram82_left : Option (Grid 12) := box14881_13_gram82_leftRows.map Grid.ofRows
private theorem box14881_13_gram82_left_eq : splitChild? row14881Orientation.signs box14881_13_gram82_run0 0 0 1 11 (126430410553315) false = box14881_13_gram82_left := by decide +kernel

private def box14881_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram82_run0 0 0 1 11 (126430410553315) true).map Grid.toRows)
private def box14881_13_gram82_right : Option (Grid 12) := box14881_13_gram82_rightRows.map Grid.ofRows
private theorem box14881_13_gram82_right_eq : splitChild? row14881Orientation.signs box14881_13_gram82_run0 0 0 1 11 (126430410553315) true = box14881_13_gram82_right := by decide +kernel

private def box14881_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram82_left.bind (run row14881Orientation.signs 32 0x847174b994a696a46453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b29592b094b7b295745392b0948054b374b143b140b1b031))).map Grid.toRows)
private def box14881_13_gram83_run0 : Option (Grid 12) := box14881_13_gram83_run0Rows.map Grid.ofRows
private theorem box14881_13_gram83_run0_eq : (box14881_13_gram82_left.bind (run row14881Orientation.signs 32 0x847174b994a696a46453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b29592b094b7b295745392b0948054b374b143b140b1b031)) = box14881_13_gram83_run0 := by decide +kernel

private def box14881_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram83_run0.bind (run row14881Orientation.signs 19 0x847174b994a696a46453653264a996b794a696756375b6536453653264a996b7b6756375b653))).map Grid.toRows)
private def box14881_13_gram83_run32 : Option (Grid 12) := box14881_13_gram83_run32Rows.map Grid.ofRows
private theorem box14881_13_gram83_run32_eq : (box14881_13_gram83_run0.bind (run row14881Orientation.signs 19 0x847174b994a696a46453653264a996b794a696756375b6536453653264a996b7b6756375b653)) = box14881_13_gram83_run32 := by decide +kernel

private theorem box14881_13_gram83_run : box14881_13_gram82_left.bind (run row14881Orientation.signs 51 0x847174b994a696a46453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b29592b094b7b295745392b0948054b374b143b140b1b031) = box14881_13_gram83_run32 :=
  run_from_eq row14881Orientation.signs 32 19 0x847174b994a696a46453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b29592b094b7b295745392b0948054b374b143b140b1b031 box14881_13_gram83_run0_eq (box14881_13_gram83_run32_eq)

def box14881_13_gram83 : Tree 12 := .close 51 0x847174b994a696a46453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b29592b094b7b295745392b0948054b374b143b140b1b031
private theorem box14881_13_gram83_checked : box14881_13_gram83.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram83_run (by decide +kernel)

private def box14881_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram82_right.bind (run row14881Orientation.signs 32 0x42a992b772a6a276a795a29592b3b2537253a543a592a276a795a395a2954253a543a59292b032b0a295a39492b3b253725332b0948094b7b295a5748073a75374b1425192b074b354b371b351b390b370b3745343b140b1b031))).map Grid.toRows)
private def box14881_13_gram84_run0 : Option (Grid 12) := box14881_13_gram84_run0Rows.map Grid.ofRows
private theorem box14881_13_gram84_run0_eq : (box14881_13_gram82_right.bind (run row14881Orientation.signs 32 0x42a992b772a6a276a795a29592b3b2537253a543a592a276a795a395a2954253a543a59292b032b0a295a39492b3b253725332b0948094b7b295a5748073a75374b1425192b074b354b371b351b390b370b3745343b140b1b031)) = box14881_13_gram84_run0 := by decide +kernel

private def box14881_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram84_run0.bind (run row14881Orientation.signs 13 0x42a992b772a6a276a795a29592b3b2537253a543a592a276a795))).map Grid.toRows)
private def box14881_13_gram84_run32 : Option (Grid 12) := box14881_13_gram84_run32Rows.map Grid.ofRows
private theorem box14881_13_gram84_run32_eq : (box14881_13_gram84_run0.bind (run row14881Orientation.signs 13 0x42a992b772a6a276a795a29592b3b2537253a543a592a276a795)) = box14881_13_gram84_run32 := by decide +kernel

private theorem box14881_13_gram84_run : box14881_13_gram82_right.bind (run row14881Orientation.signs 45 0x42a992b772a6a276a795a29592b3b2537253a543a592a276a795a395a2954253a543a59292b032b0a295a39492b3b253725332b0948094b7b295a5748073a75374b1425192b074b354b371b351b390b370b3745343b140b1b031) = box14881_13_gram84_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0x42a992b772a6a276a795a29592b3b2537253a543a592a276a795a395a2954253a543a59292b032b0a295a39492b3b253725332b0948094b7b295a5748073a75374b1425192b074b354b371b351b390b370b3745343b140b1b031 box14881_13_gram84_run0_eq (box14881_13_gram84_run32_eq)

def box14881_13_gram84 : Tree 12 := .close 45 0x42a992b772a6a276a795a29592b3b2537253a543a592a276a795a395a2954253a543a59292b032b0a295a39492b3b253725332b0948094b7b295a5748073a75374b1425192b074b354b371b351b390b370b3745343b140b1b031
private theorem box14881_13_gram84_checked : box14881_13_gram84.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram84_run (by decide +kernel)

def box14881_13_gram82 : Tree 12 := .split 15 0x6397b29595b354b3978375b853b8a598928587b395b392b371b3b98343b1 1 11 (126430410553315) box14881_13_gram83 box14881_13_gram84
private theorem box14881_13_gram82_checked : box14881_13_gram82.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram82_run box14881_13_gram82_left_eq box14881_13_gram82_right_eq box14881_13_gram83_checked box14881_13_gram84_checked

private def box14881_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram81_right.bind (run row14881Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14881_13_gram85_run0 : Option (Grid 12) := box14881_13_gram85_run0Rows.map Grid.ofRows
private theorem box14881_13_gram85_run0_eq : (box14881_13_gram81_right.bind (run row14881Orientation.signs 1 0x87b3)) = box14881_13_gram85_run0 := by decide +kernel

private theorem box14881_13_gram85_run : box14881_13_gram81_right.bind (run row14881Orientation.signs 1 0x87b3) = box14881_13_gram85_run0 :=
  box14881_13_gram85_run0_eq

def box14881_13_gram85 : Tree 12 := .close 1 0x87b3
private theorem box14881_13_gram85_checked : box14881_13_gram85.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram85_run (by decide +kernel)

def box14881_13_gram81 : Tree 12 := .split 2 0x54b151b8 3 11 (-71804904932692) box14881_13_gram82 box14881_13_gram85
private theorem box14881_13_gram81_checked : box14881_13_gram81.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram81_run box14881_13_gram81_left_eq box14881_13_gram81_right_eq box14881_13_gram82_checked box14881_13_gram85_checked

def box14881_13_gram69 : Tree 12 := .split 0 0x0 1 11 (122792852244314) box14881_13_gram70 box14881_13_gram81
private theorem box14881_13_gram69_checked : box14881_13_gram69.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram69_run box14881_13_gram69_left_eq box14881_13_gram69_right_eq box14881_13_gram70_checked box14881_13_gram81_checked

def box14881_13_gram59 : Tree 12 := .split 8 0xb397978387b3b397978387b3b397b973 1 11 (115517735626313) box14881_13_gram60 box14881_13_gram69
theorem box14881_13_gram59_checked : box14881_13_gram59.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram59_run box14881_13_gram59_left_eq box14881_13_gram59_right_eq box14881_13_gram60_checked box14881_13_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
