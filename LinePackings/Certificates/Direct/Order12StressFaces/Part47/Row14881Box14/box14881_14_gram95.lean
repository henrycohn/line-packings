module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram73_right.bind (run row14881Orientation.signs 2 0x54b151b8))).map Grid.toRows)
private def box14881_14_gram95_run0 : Option (Grid 12) := box14881_14_gram95_run0Rows.map Grid.ofRows
private theorem box14881_14_gram95_run0_eq : (box14881_14_gram73_right.bind (run row14881Orientation.signs 2 0x54b151b8)) = box14881_14_gram95_run0 := by decide +kernel

private theorem box14881_14_gram95_run : box14881_14_gram73_right.bind (run row14881Orientation.signs 2 0x54b151b8) = box14881_14_gram95_run0 :=
  box14881_14_gram95_run0_eq

private def box14881_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram95_run0 0 0 3 11 (-72769371740371) false).map Grid.toRows)
private def box14881_14_gram95_left : Option (Grid 12) := box14881_14_gram95_leftRows.map Grid.ofRows
private theorem box14881_14_gram95_left_eq : splitChild? row14881Orientation.signs box14881_14_gram95_run0 0 0 3 11 (-72769371740371) false = box14881_14_gram95_left := by decide +kernel

private def box14881_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram95_run0 0 0 3 11 (-72769371740371) true).map Grid.toRows)
private def box14881_14_gram95_right : Option (Grid 12) := box14881_14_gram95_rightRows.map Grid.ofRows
private theorem box14881_14_gram95_right_eq : splitChild? row14881Orientation.signs box14881_14_gram95_run0 0 0 3 11 (-72769371740371) true = box14881_14_gram95_right := by decide +kernel

private def box14881_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram95_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b295b675658292b086b7b295425192b094806397b29595b354b351b39783408175b853b8928587b395b394b392b381b3b98343b1b031))).map Grid.toRows)
private def box14881_14_gram96_run0 : Option (Grid 12) := box14881_14_gram96_run0Rows.map Grid.ofRows
private theorem box14881_14_gram96_run0_eq : (box14881_14_gram95_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b295b675658292b086b7b295425192b094806397b29595b354b351b39783408175b853b8928587b395b394b392b381b3b98343b1b031)) = box14881_14_gram96_run0 := by decide +kernel

private def box14881_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram96_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b2536592))).map Grid.toRows)
private def box14881_14_gram96_run32 : Option (Grid 12) := box14881_14_gram96_run32Rows.map Grid.ofRows
private theorem box14881_14_gram96_run32_eq : (box14881_14_gram96_run0.bind (run row14881Orientation.signs 32 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b2536592)) = box14881_14_gram96_run32 := by decide +kernel

private def box14881_14_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram96_run32.bind (run row14881Orientation.signs 4 0x64a996b794a6b675))).map Grid.toRows)
private def box14881_14_gram96_run64 : Option (Grid 12) := box14881_14_gram96_run64Rows.map Grid.ofRows
private theorem box14881_14_gram96_run64_eq : (box14881_14_gram96_run32.bind (run row14881Orientation.signs 4 0x64a996b794a6b675)) = box14881_14_gram96_run64 := by decide +kernel

private theorem box14881_14_gram96_run : box14881_14_gram95_left.bind (run row14881Orientation.signs 68 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b295b675658292b086b7b295425192b094806397b29595b354b351b39783408175b853b8928587b395b394b392b381b3b98343b1b031) = box14881_14_gram96_run64 :=
  run_from_eq row14881Orientation.signs 32 36 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b295b675658292b086b7b295425192b094806397b29595b354b351b39783408175b853b8928587b395b394b392b381b3b98343b1b031 box14881_14_gram96_run0_eq (run_from_eq row14881Orientation.signs 32 4 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b2536592 box14881_14_gram96_run32_eq (box14881_14_gram96_run64_eq))

private def box14881_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram96_run64 0 0 1 11 (125677105364934) false).map Grid.toRows)
private def box14881_14_gram96_left : Option (Grid 12) := box14881_14_gram96_leftRows.map Grid.ofRows
private theorem box14881_14_gram96_left_eq : splitChild? row14881Orientation.signs box14881_14_gram96_run64 0 0 1 11 (125677105364934) false = box14881_14_gram96_left := by decide +kernel

private def box14881_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram96_run64 0 0 1 11 (125677105364934) true).map Grid.toRows)
private def box14881_14_gram96_right : Option (Grid 12) := box14881_14_gram96_rightRows.map Grid.ofRows
private theorem box14881_14_gram96_right_eq : splitChild? row14881Orientation.signs box14881_14_gram96_run64 0 0 1 11 (125677105364934) true = box14881_14_gram96_right := by decide +kernel

private def box14881_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram96_left.bind (run row14881Orientation.signs 21 0x421040b994a621b496a442636453653242b1213064a996b794a6427694b354b3b65374536453725343b1))).map Grid.toRows)
private def box14881_14_gram97_run0 : Option (Grid 12) := box14881_14_gram97_run0Rows.map Grid.ofRows
private theorem box14881_14_gram97_run0_eq : (box14881_14_gram96_left.bind (run row14881Orientation.signs 21 0x421040b994a621b496a442636453653242b1213064a996b794a6427694b354b3b65374536453725343b1)) = box14881_14_gram97_run0 := by decide +kernel

private theorem box14881_14_gram97_run : box14881_14_gram96_left.bind (run row14881Orientation.signs 21 0x421040b994a621b496a442636453653242b1213064a996b794a6427694b354b3b65374536453725343b1) = box14881_14_gram97_run0 :=
  box14881_14_gram97_run0_eq

def box14881_14_gram97 : Tree 12 := .close 21 0x421040b994a621b496a442636453653242b1213064a996b794a6427694b354b3b65374536453725343b1
private theorem box14881_14_gram97_checked : box14881_14_gram97.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram97_run (by decide +kernel)

private def box14881_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram96_right.bind (run row14881Orientation.signs 12 0x64a996b794b794a696a494b374b3b65374536453653243b1))).map Grid.toRows)
private def box14881_14_gram98_run0 : Option (Grid 12) := box14881_14_gram98_run0Rows.map Grid.ofRows
private theorem box14881_14_gram98_run0_eq : (box14881_14_gram96_right.bind (run row14881Orientation.signs 12 0x64a996b794b794a696a494b374b3b65374536453653243b1)) = box14881_14_gram98_run0 := by decide +kernel

private theorem box14881_14_gram98_run : box14881_14_gram96_right.bind (run row14881Orientation.signs 12 0x64a996b794b794a696a494b374b3b65374536453653243b1) = box14881_14_gram98_run0 :=
  box14881_14_gram98_run0_eq

def box14881_14_gram98 : Tree 12 := .close 12 0x64a996b794b794a696a494b374b3b65374536453653243b1
private theorem box14881_14_gram98_checked : box14881_14_gram98.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram98_run (by decide +kernel)

def box14881_14_gram96 : Tree 12 := .split 68 0x64a996b794a6b6756375b6536453653232b064a996b7b6756375b653b25365326375653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b032b0b25332b096b7b295b675658292b086b7b295425192b094806397b29595b354b351b39783408175b853b8928587b395b394b392b381b3b98343b1b031 1 11 (125677105364934) box14881_14_gram97 box14881_14_gram98
private theorem box14881_14_gram96_checked : box14881_14_gram96.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram96_run box14881_14_gram96_left_eq box14881_14_gram96_right_eq box14881_14_gram97_checked box14881_14_gram98_checked

private def box14881_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram95_right.bind (run row14881Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14881_14_gram99_run0 : Option (Grid 12) := box14881_14_gram99_run0Rows.map Grid.ofRows
private theorem box14881_14_gram99_run0_eq : (box14881_14_gram95_right.bind (run row14881Orientation.signs 1 0x87b3)) = box14881_14_gram99_run0 := by decide +kernel

private theorem box14881_14_gram99_run : box14881_14_gram95_right.bind (run row14881Orientation.signs 1 0x87b3) = box14881_14_gram99_run0 :=
  box14881_14_gram99_run0_eq

def box14881_14_gram99 : Tree 12 := .close 1 0x87b3
private theorem box14881_14_gram99_checked : box14881_14_gram99.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram99_run (by decide +kernel)

def box14881_14_gram95 : Tree 12 := .split 2 0x54b151b8 3 11 (-72769371740371) box14881_14_gram96 box14881_14_gram99
theorem box14881_14_gram95_checked : box14881_14_gram95.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram95_run box14881_14_gram95_left_eq box14881_14_gram95_right_eq box14881_14_gram96_checked box14881_14_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
