module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_15_gram60_run : box14881_15_gram34_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram34_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram34_right

private def box14881_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram34_right 0 0 3 11 (-87942233648182) false).map Grid.toRows)
private def box14881_15_gram60_left : Option (Grid 12) := box14881_15_gram60_leftRows.map Grid.ofRows
private theorem box14881_15_gram60_left_eq : splitChild? row14881Orientation.signs box14881_15_gram34_right 0 0 3 11 (-87942233648182) false = box14881_15_gram60_left := by decide +kernel

private def box14881_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram34_right 0 0 3 11 (-87942233648182) true).map Grid.toRows)
private def box14881_15_gram60_right : Option (Grid 12) := box14881_15_gram60_rightRows.map Grid.ofRows
private theorem box14881_15_gram60_right_eq : splitChild? row14881Orientation.signs box14881_15_gram34_right 0 0 3 11 (-87942233648182) true = box14881_15_gram60_right := by decide +kernel

private def box14881_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram60_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_15_gram61_run0 : Option (Grid 12) := box14881_15_gram61_run0Rows.map Grid.ofRows
private theorem box14881_15_gram61_run0_eq : (box14881_15_gram60_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_15_gram61_run0 := by decide +kernel

private theorem box14881_15_gram61_run : box14881_15_gram60_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_15_gram61_run0 :=
  box14881_15_gram61_run0_eq

def box14881_15_gram61 : Tree 12 := .close 1 0xb031
private theorem box14881_15_gram61_checked : box14881_15_gram61.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram61_run (by decide +kernel)

private def box14881_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram60_right.bind (run row14881Orientation.signs 8 0x95b375b351b3978353b8a59887b3b983))).map Grid.toRows)
private def box14881_15_gram62_run0 : Option (Grid 12) := box14881_15_gram62_run0Rows.map Grid.ofRows
private theorem box14881_15_gram62_run0_eq : (box14881_15_gram60_right.bind (run row14881Orientation.signs 8 0x95b375b351b3978353b8a59887b3b983)) = box14881_15_gram62_run0 := by decide +kernel

private theorem box14881_15_gram62_run : box14881_15_gram60_right.bind (run row14881Orientation.signs 8 0x95b375b351b3978353b8a59887b3b983) = box14881_15_gram62_run0 :=
  box14881_15_gram62_run0_eq

private def box14881_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram62_run0 0 0 1 11 (121448250303376) false).map Grid.toRows)
private def box14881_15_gram62_left : Option (Grid 12) := box14881_15_gram62_leftRows.map Grid.ofRows
private theorem box14881_15_gram62_left_eq : splitChild? row14881Orientation.signs box14881_15_gram62_run0 0 0 1 11 (121448250303376) false = box14881_15_gram62_left := by decide +kernel

private def box14881_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram62_run0 0 0 1 11 (121448250303376) true).map Grid.toRows)
private def box14881_15_gram62_right : Option (Grid 12) := box14881_15_gram62_rightRows.map Grid.ofRows
private theorem box14881_15_gram62_right_eq : splitChild? row14881Orientation.signs box14881_15_gram62_run0 0 0 1 11 (121448250303376) true = box14881_15_gram62_right := by decide +kernel

private def box14881_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram62_left.bind (run row14881Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box14881_15_gram63_run0 : Option (Grid 12) := box14881_15_gram63_run0Rows.map Grid.ofRows
private theorem box14881_15_gram63_run0_eq : (box14881_15_gram62_left.bind (run row14881Orientation.signs 1 0x54b1)) = box14881_15_gram63_run0 := by decide +kernel

private theorem box14881_15_gram63_run : box14881_15_gram62_left.bind (run row14881Orientation.signs 1 0x54b1) = box14881_15_gram63_run0 :=
  box14881_15_gram63_run0_eq

private def box14881_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram63_run0 0 0 3 11 (-83659096370889) false).map Grid.toRows)
private def box14881_15_gram63_left : Option (Grid 12) := box14881_15_gram63_leftRows.map Grid.ofRows
private theorem box14881_15_gram63_left_eq : splitChild? row14881Orientation.signs box14881_15_gram63_run0 0 0 3 11 (-83659096370889) false = box14881_15_gram63_left := by decide +kernel

private def box14881_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram63_run0 0 0 3 11 (-83659096370889) true).map Grid.toRows)
private def box14881_15_gram63_right : Option (Grid 12) := box14881_15_gram63_rightRows.map Grid.ofRows
private theorem box14881_15_gram63_right_eq : splitChild? row14881Orientation.signs box14881_15_gram63_run0 0 0 3 11 (-83659096370889) true = box14881_15_gram63_right := by decide +kernel

private def box14881_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram63_left.bind (run row14881Orientation.signs 32 0x9276967596a47264426364537253653242b121b064a996b7b6756375b653b253653232b06375b253659292b042b032b094b76397b29595b375b354b3978392b053b896b7b295928597b387b395b374b392b3b983745343b1b031))).map Grid.toRows)
private def box14881_15_gram64_run0 : Option (Grid 12) := box14881_15_gram64_run0Rows.map Grid.ofRows
private theorem box14881_15_gram64_run0_eq : (box14881_15_gram63_left.bind (run row14881Orientation.signs 32 0x9276967596a47264426364537253653242b121b064a996b7b6756375b653b253653232b06375b253659292b042b032b094b76397b29595b375b354b3978392b053b896b7b295928597b387b395b374b392b3b983745343b1b031)) = box14881_15_gram64_run0 := by decide +kernel

private def box14881_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram64_run0.bind (run row14881Orientation.signs 13 0x9276967596a47264426364537253653242b121b064a996b7b675))).map Grid.toRows)
private def box14881_15_gram64_run32 : Option (Grid 12) := box14881_15_gram64_run32Rows.map Grid.ofRows
private theorem box14881_15_gram64_run32_eq : (box14881_15_gram64_run0.bind (run row14881Orientation.signs 13 0x9276967596a47264426364537253653242b121b064a996b7b675)) = box14881_15_gram64_run32 := by decide +kernel

private theorem box14881_15_gram64_run : box14881_15_gram63_left.bind (run row14881Orientation.signs 45 0x9276967596a47264426364537253653242b121b064a996b7b6756375b653b253653232b06375b253659292b042b032b094b76397b29595b375b354b3978392b053b896b7b295928597b387b395b374b392b3b983745343b1b031) = box14881_15_gram64_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0x9276967596a47264426364537253653242b121b064a996b7b6756375b653b253653232b06375b253659292b042b032b094b76397b29595b375b354b3978392b053b896b7b295928597b387b395b374b392b3b983745343b1b031 box14881_15_gram64_run0_eq (box14881_15_gram64_run32_eq)

def box14881_15_gram64 : Tree 12 := .close 45 0x9276967596a47264426364537253653242b121b064a996b7b6756375b653b253653232b06375b253659292b042b032b094b76397b29595b375b354b3978392b053b896b7b295928597b387b395b374b392b3b983745343b1b031
private theorem box14881_15_gram64_checked : box14881_15_gram64.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram64_run (by decide +kernel)

private def box14881_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram63_right.bind (run row14881Orientation.signs 32 0x6375b25365326375653232b06375b25365326375653232b06375b25365326375659292b032b096b7b25342b032b0b2957295b67592b06397b29595b375b39783657392b053b8b295928587b395b392b3b983b031))).map Grid.toRows)
private def box14881_15_gram65_run0 : Option (Grid 12) := box14881_15_gram65_run0Rows.map Grid.ofRows
private theorem box14881_15_gram65_run0_eq : (box14881_15_gram63_right.bind (run row14881Orientation.signs 32 0x6375b25365326375653232b06375b25365326375653232b06375b25365326375659292b032b096b7b25342b032b0b2957295b67592b06397b29595b375b39783657392b053b8b295928587b395b392b3b983b031)) = box14881_15_gram65_run0 := by decide +kernel

private def box14881_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram65_run0.bind (run row14881Orientation.signs 10 0x6375b25365326375653232b06375b25365326375))).map Grid.toRows)
private def box14881_15_gram65_run32 : Option (Grid 12) := box14881_15_gram65_run32Rows.map Grid.ofRows
private theorem box14881_15_gram65_run32_eq : (box14881_15_gram65_run0.bind (run row14881Orientation.signs 10 0x6375b25365326375653232b06375b25365326375)) = box14881_15_gram65_run32 := by decide +kernel

private theorem box14881_15_gram65_run : box14881_15_gram63_right.bind (run row14881Orientation.signs 42 0x6375b25365326375653232b06375b25365326375653232b06375b25365326375659292b032b096b7b25342b032b0b2957295b67592b06397b29595b375b39783657392b053b8b295928587b395b392b3b983b031) = box14881_15_gram65_run32 :=
  run_from_eq row14881Orientation.signs 32 10 0x6375b25365326375653232b06375b25365326375653232b06375b25365326375659292b032b096b7b25342b032b0b2957295b67592b06397b29595b375b39783657392b053b8b295928587b395b392b3b983b031 box14881_15_gram65_run0_eq (box14881_15_gram65_run32_eq)

private def box14881_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram65_run32 0 0 1 11 (117977398621390) false).map Grid.toRows)
private def box14881_15_gram65_left : Option (Grid 12) := box14881_15_gram65_leftRows.map Grid.ofRows
private theorem box14881_15_gram65_left_eq : splitChild? row14881Orientation.signs box14881_15_gram65_run32 0 0 1 11 (117977398621390) false = box14881_15_gram65_left := by decide +kernel

private def box14881_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram65_run32 0 0 1 11 (117977398621390) true).map Grid.toRows)
private def box14881_15_gram65_right : Option (Grid 12) := box14881_15_gram65_rightRows.map Grid.ofRows
private theorem box14881_15_gram65_right_eq : splitChild? row14881Orientation.signs box14881_15_gram65_run32 0 0 1 11 (117977398621390) true = box14881_15_gram65_right := by decide +kernel

private def box14881_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram65_left.bind (run row14881Orientation.signs 32 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b03132b0))).map Grid.toRows)
private def box14881_15_gram66_run0 : Option (Grid 12) := box14881_15_gram66_run0Rows.map Grid.ofRows
private theorem box14881_15_gram66_run0_eq : (box14881_15_gram65_left.bind (run row14881Orientation.signs 32 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b03132b0)) = box14881_15_gram66_run0 := by decide +kernel

private def box14881_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram66_run0.bind (run row14881Orientation.signs 32 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375))).map Grid.toRows)
private def box14881_15_gram66_run32 : Option (Grid 12) := box14881_15_gram66_run32Rows.map Grid.ofRows
private theorem box14881_15_gram66_run32_eq : (box14881_15_gram66_run0.bind (run row14881Orientation.signs 32 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375)) = box14881_15_gram66_run32 := by decide +kernel

private def box14881_15_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram66_run32.bind (run row14881Orientation.signs 14 0x976596a494b3657364536342653242b12130321043b964a996b794a6))).map Grid.toRows)
private def box14881_15_gram66_run64 : Option (Grid 12) := box14881_15_gram66_run64Rows.map Grid.ofRows
private theorem box14881_15_gram66_run64_eq : (box14881_15_gram66_run32.bind (run row14881Orientation.signs 14 0x976596a494b3657364536342653242b12130321043b964a996b794a6)) = box14881_15_gram66_run64 := by decide +kernel

private theorem box14881_15_gram66_run : box14881_15_gram65_left.bind (run row14881Orientation.signs 78 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b03132b0) = box14881_15_gram66_run64 :=
  run_from_eq row14881Orientation.signs 32 46 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b03132b0 box14881_15_gram66_run0_eq (run_from_eq row14881Orientation.signs 32 14 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375 box14881_15_gram66_run32_eq (box14881_15_gram66_run64_eq))

def box14881_15_gram66 : Tree 12 := .close 78 0x976596a494b3657364536342653242b12130321043b964a996b794a64276637521b496a44263b6536453653264a996b794a64276637596a4b6536453653232b0213064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b03132b0
private theorem box14881_15_gram66_checked : box14881_15_gram66.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram66_run (by decide +kernel)

private def box14881_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram65_right.bind (run row14881Orientation.signs 17 0x64a996b794a6b675967596a4b6536453653232b064a996b794b354b3b65343b1b031))).map Grid.toRows)
private def box14881_15_gram67_run0 : Option (Grid 12) := box14881_15_gram67_run0Rows.map Grid.ofRows
private theorem box14881_15_gram67_run0_eq : (box14881_15_gram65_right.bind (run row14881Orientation.signs 17 0x64a996b794a6b675967596a4b6536453653232b064a996b794b354b3b65343b1b031)) = box14881_15_gram67_run0 := by decide +kernel

private theorem box14881_15_gram67_run : box14881_15_gram65_right.bind (run row14881Orientation.signs 17 0x64a996b794a6b675967596a4b6536453653232b064a996b794b354b3b65343b1b031) = box14881_15_gram67_run0 :=
  box14881_15_gram67_run0_eq

def box14881_15_gram67 : Tree 12 := .close 17 0x64a996b794a6b675967596a4b6536453653232b064a996b794b354b3b65343b1b031
private theorem box14881_15_gram67_checked : box14881_15_gram67.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram67_run (by decide +kernel)

def box14881_15_gram65 : Tree 12 := .split 42 0x6375b25365326375653232b06375b25365326375653232b06375b25365326375659292b032b096b7b25342b032b0b2957295b67592b06397b29595b375b39783657392b053b8b295928587b395b392b3b983b031 1 11 (117977398621390) box14881_15_gram66 box14881_15_gram67
private theorem box14881_15_gram65_checked : box14881_15_gram65.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram65_run box14881_15_gram65_left_eq box14881_15_gram65_right_eq box14881_15_gram66_checked box14881_15_gram67_checked

def box14881_15_gram63 : Tree 12 := .split 1 0x54b1 3 11 (-83659096370889) box14881_15_gram64 box14881_15_gram65
private theorem box14881_15_gram63_checked : box14881_15_gram63.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram63_run box14881_15_gram63_left_eq box14881_15_gram63_right_eq box14881_15_gram64_checked box14881_15_gram65_checked

private def box14881_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram62_right.bind (run row14881Orientation.signs 22 0x40a9a076a795a753a5436052603294b032b0b250a0b4a39494b354b390b370b350b3948350b243b140b1b031))).map Grid.toRows)
private def box14881_15_gram68_run0 : Option (Grid 12) := box14881_15_gram68_run0Rows.map Grid.ofRows
private theorem box14881_15_gram68_run0_eq : (box14881_15_gram62_right.bind (run row14881Orientation.signs 22 0x40a9a076a795a753a5436052603294b032b0b250a0b4a39494b354b390b370b350b3948350b243b140b1b031)) = box14881_15_gram68_run0 := by decide +kernel

private theorem box14881_15_gram68_run : box14881_15_gram62_right.bind (run row14881Orientation.signs 22 0x40a9a076a795a753a5436052603294b032b0b250a0b4a39494b354b390b370b350b3948350b243b140b1b031) = box14881_15_gram68_run0 :=
  box14881_15_gram68_run0_eq

def box14881_15_gram68 : Tree 12 := .close 22 0x40a9a076a795a753a5436052603294b032b0b250a0b4a39494b354b390b370b350b3948350b243b140b1b031
private theorem box14881_15_gram68_checked : box14881_15_gram68.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram68_run (by decide +kernel)

def box14881_15_gram62 : Tree 12 := .split 8 0x95b375b351b3978353b8a59887b3b983 1 11 (121448250303376) box14881_15_gram63 box14881_15_gram68
private theorem box14881_15_gram62_checked : box14881_15_gram62.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram62_run box14881_15_gram62_left_eq box14881_15_gram62_right_eq box14881_15_gram63_checked box14881_15_gram68_checked

def box14881_15_gram60 : Tree 12 := .split 0 0x0 3 11 (-87942233648182) box14881_15_gram61 box14881_15_gram62
theorem box14881_15_gram60_checked : box14881_15_gram60.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram60_run box14881_15_gram60_left_eq box14881_15_gram60_right_eq box14881_15_gram61_checked box14881_15_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
