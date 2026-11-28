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
private def box14881_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram73_left.bind (run row14881Orientation.signs 2 0x54b151b8))).map Grid.toRows)
private def box14881_14_gram74_run0 : Option (Grid 12) := box14881_14_gram74_run0Rows.map Grid.ofRows
private theorem box14881_14_gram74_run0_eq : (box14881_14_gram73_left.bind (run row14881Orientation.signs 2 0x54b151b8)) = box14881_14_gram74_run0 := by decide +kernel

private theorem box14881_14_gram74_run : box14881_14_gram73_left.bind (run row14881Orientation.signs 2 0x54b151b8) = box14881_14_gram74_run0 :=
  box14881_14_gram74_run0_eq

private def box14881_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram74_run0 0 0 3 11 (-72769371740371) false).map Grid.toRows)
private def box14881_14_gram74_left : Option (Grid 12) := box14881_14_gram74_leftRows.map Grid.ofRows
private theorem box14881_14_gram74_left_eq : splitChild? row14881Orientation.signs box14881_14_gram74_run0 0 0 3 11 (-72769371740371) false = box14881_14_gram74_left := by decide +kernel

private def box14881_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram74_run0 0 0 3 11 (-72769371740371) true).map Grid.toRows)
private def box14881_14_gram74_right : Option (Grid 12) := box14881_14_gram74_rightRows.map Grid.ofRows
private theorem box14881_14_gram74_right_eq : splitChild? row14881Orientation.signs box14881_14_gram74_run0 0 0 3 11 (-72769371740371) true = box14881_14_gram74_right := by decide +kernel

private def box14881_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram74_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box14881_14_gram75_run0 : Option (Grid 12) := box14881_14_gram75_run0Rows.map Grid.ofRows
private theorem box14881_14_gram75_run0_eq : (box14881_14_gram74_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_14_gram75_run0 := by decide +kernel

private theorem box14881_14_gram75_run : box14881_14_gram74_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_14_gram75_run0 :=
  box14881_14_gram75_run0_eq

private def box14881_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram75_run0 0 0 1 11 (118568393300304) false).map Grid.toRows)
private def box14881_14_gram75_left : Option (Grid 12) := box14881_14_gram75_leftRows.map Grid.ofRows
private theorem box14881_14_gram75_left_eq : splitChild? row14881Orientation.signs box14881_14_gram75_run0 0 0 1 11 (118568393300304) false = box14881_14_gram75_left := by decide +kernel

private def box14881_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram75_run0 0 0 1 11 (118568393300304) true).map Grid.toRows)
private def box14881_14_gram75_right : Option (Grid 12) := box14881_14_gram75_rightRows.map Grid.ofRows
private theorem box14881_14_gram75_right_eq : splitChild? row14881Orientation.signs box14881_14_gram75_run0 0 0 1 11 (118568393300304) true = box14881_14_gram75_right := by decide +kernel

private theorem box14881_14_gram76_run : box14881_14_gram75_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram75_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram75_left

private def box14881_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram75_left 0 0 3 11 (-75631151428081) false).map Grid.toRows)
private def box14881_14_gram76_left : Option (Grid 12) := box14881_14_gram76_leftRows.map Grid.ofRows
private theorem box14881_14_gram76_left_eq : splitChild? row14881Orientation.signs box14881_14_gram75_left 0 0 3 11 (-75631151428081) false = box14881_14_gram76_left := by decide +kernel

private def box14881_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram75_left 0 0 3 11 (-75631151428081) true).map Grid.toRows)
private def box14881_14_gram76_right : Option (Grid 12) := box14881_14_gram76_rightRows.map Grid.ofRows
private theorem box14881_14_gram76_right_eq : splitChild? row14881Orientation.signs box14881_14_gram75_left 0 0 3 11 (-75631151428081) true = box14881_14_gram76_right := by decide +kernel

private def box14881_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram76_left.bind (run row14881Orientation.signs 32 0x637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b042b032b096b7b295b675658292b06397b29595b375b39783507392b053b886b7b295928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_14_gram77_run0 : Option (Grid 12) := box14881_14_gram77_run0Rows.map Grid.ofRows
private theorem box14881_14_gram77_run0_eq : (box14881_14_gram76_left.bind (run row14881Orientation.signs 32 0x637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b042b032b096b7b295b675658292b06397b29595b375b39783507392b053b886b7b295928587b395b392b3b093b983b073)) = box14881_14_gram77_run0 := by decide +kernel

private def box14881_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram77_run0.bind (run row14881Orientation.signs 24 0x637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253))).map Grid.toRows)
private def box14881_14_gram77_run32 : Option (Grid 12) := box14881_14_gram77_run32Rows.map Grid.ofRows
private theorem box14881_14_gram77_run32_eq : (box14881_14_gram77_run0.bind (run row14881Orientation.signs 24 0x637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253)) = box14881_14_gram77_run32 := by decide +kernel

private theorem box14881_14_gram77_run : box14881_14_gram76_left.bind (run row14881Orientation.signs 56 0x637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b042b032b096b7b295b675658292b06397b29595b375b39783507392b053b886b7b295928587b395b392b3b093b983b073) = box14881_14_gram77_run32 :=
  run_from_eq row14881Orientation.signs 32 24 0x637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b042b032b096b7b295b675658292b06397b29595b375b39783507392b053b886b7b295928587b395b392b3b093b983b073 box14881_14_gram77_run0_eq (box14881_14_gram77_run32_eq)

private def box14881_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram77_run32 0 0 1 11 (116791215284146) false).map Grid.toRows)
private def box14881_14_gram77_left : Option (Grid 12) := box14881_14_gram77_leftRows.map Grid.ofRows
private theorem box14881_14_gram77_left_eq : splitChild? row14881Orientation.signs box14881_14_gram77_run32 0 0 1 11 (116791215284146) false = box14881_14_gram77_left := by decide +kernel

private def box14881_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram77_run32 0 0 1 11 (116791215284146) true).map Grid.toRows)
private def box14881_14_gram77_right : Option (Grid 12) := box14881_14_gram77_rightRows.map Grid.ofRows
private theorem box14881_14_gram77_right_eq : splitChild? row14881Orientation.signs box14881_14_gram77_run32 0 0 1 11 (116791215284146) true = box14881_14_gram77_right := by decide +kernel

private def box14881_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram77_left.bind (run row14881Orientation.signs 13 0x63756532637565326375653263756532637554b3653243b192b0))).map Grid.toRows)
private def box14881_14_gram78_run0 : Option (Grid 12) := box14881_14_gram78_run0Rows.map Grid.ofRows
private theorem box14881_14_gram78_run0_eq : (box14881_14_gram77_left.bind (run row14881Orientation.signs 13 0x63756532637565326375653263756532637554b3653243b192b0)) = box14881_14_gram78_run0 := by decide +kernel

private theorem box14881_14_gram78_run : box14881_14_gram77_left.bind (run row14881Orientation.signs 13 0x63756532637565326375653263756532637554b3653243b192b0) = box14881_14_gram78_run0 :=
  box14881_14_gram78_run0_eq

private def box14881_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram78_run0 0 0 3 11 (-77062041271936) false).map Grid.toRows)
private def box14881_14_gram78_left : Option (Grid 12) := box14881_14_gram78_leftRows.map Grid.ofRows
private theorem box14881_14_gram78_left_eq : splitChild? row14881Orientation.signs box14881_14_gram78_run0 0 0 3 11 (-77062041271936) false = box14881_14_gram78_left := by decide +kernel

private def box14881_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram78_run0 0 0 3 11 (-77062041271936) true).map Grid.toRows)
private def box14881_14_gram78_right : Option (Grid 12) := box14881_14_gram78_rightRows.map Grid.ofRows
private theorem box14881_14_gram78_right_eq : splitChild? row14881Orientation.signs box14881_14_gram78_run0 0 0 3 11 (-77062041271936) true = box14881_14_gram78_right := by decide +kernel

private def box14881_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram78_left.bind (run row14881Orientation.signs 32 0x74b994b794a696a46453653274b132b064a996b794a6b675637575b354b39783b65374536453b253653232b064a953b896b794b7b295b675637597b387b395b375b394b354b392b3b093b983b073b653745343b1))).map Grid.toRows)
private def box14881_14_gram79_run0 : Option (Grid 12) := box14881_14_gram79_run0Rows.map Grid.ofRows
private theorem box14881_14_gram79_run0_eq : (box14881_14_gram78_left.bind (run row14881Orientation.signs 32 0x74b994b794a696a46453653274b132b064a996b794a6b675637575b354b39783b65374536453b253653232b064a953b896b794b7b295b675637597b387b395b375b394b354b392b3b093b983b073b653745343b1)) = box14881_14_gram79_run0 := by decide +kernel

private def box14881_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram79_run0.bind (run row14881Orientation.signs 10 0x74b994b794a696a46453653274b132b064a996b7))).map Grid.toRows)
private def box14881_14_gram79_run32 : Option (Grid 12) := box14881_14_gram79_run32Rows.map Grid.ofRows
private theorem box14881_14_gram79_run32_eq : (box14881_14_gram79_run0.bind (run row14881Orientation.signs 10 0x74b994b794a696a46453653274b132b064a996b7)) = box14881_14_gram79_run32 := by decide +kernel

private theorem box14881_14_gram79_run : box14881_14_gram78_left.bind (run row14881Orientation.signs 42 0x74b994b794a696a46453653274b132b064a996b794a6b675637575b354b39783b65374536453b253653232b064a953b896b794b7b295b675637597b387b395b375b394b354b392b3b093b983b073b653745343b1) = box14881_14_gram79_run32 :=
  run_from_eq row14881Orientation.signs 32 10 0x74b994b794a696a46453653274b132b064a996b794a6b675637575b354b39783b65374536453b253653232b064a953b896b794b7b295b675637597b387b395b375b394b354b392b3b093b983b073b653745343b1 box14881_14_gram79_run0_eq (box14881_14_gram79_run32_eq)

def box14881_14_gram79 : Tree 12 := .close 42 0x74b994b794a696a46453653274b132b064a996b794a6b675637575b354b39783b65374536453b253653232b064a953b896b794b7b295b675637597b387b395b375b394b354b392b3b093b983b073b653745343b1
private theorem box14881_14_gram79_checked : box14881_14_gram79.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram79_run (by decide +kernel)

private def box14881_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram78_right.bind (run row14881Orientation.signs 32 0xb164b6536453654343626342653242b161802130321064a996b786b794a6427621767295b675637561b46084b653745364536052653232b06180213064a996b794a6b675637561b4608495b3b6536453b253653232b064a975b853b896b786b7b675637597b387b375b394b354b392b3b093b983b073b653b253653243b132b0))).map Grid.toRows)
private def box14881_14_gram80_run0 : Option (Grid 12) := box14881_14_gram80_run0Rows.map Grid.ofRows
private theorem box14881_14_gram80_run0_eq : (box14881_14_gram78_right.bind (run row14881Orientation.signs 32 0xb164b6536453654343626342653242b161802130321064a996b786b794a6427621767295b675637561b46084b653745364536052653232b06180213064a996b794a6b675637561b4608495b3b6536453b253653232b064a975b853b896b786b7b675637597b387b375b394b354b392b3b093b983b073b653b253653243b132b0)) = box14881_14_gram80_run0 := by decide +kernel

private def box14881_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram80_run0.bind (run row14881Orientation.signs 32 0xb164b6536453654343626342653242b161802130321064a996b786b794a6427621767295b675637561b46084b653745364536052653232b06180213064a996b7))).map Grid.toRows)
private def box14881_14_gram80_run32 : Option (Grid 12) := box14881_14_gram80_run32Rows.map Grid.ofRows
private theorem box14881_14_gram80_run32_eq : (box14881_14_gram80_run0.bind (run row14881Orientation.signs 32 0xb164b6536453654343626342653242b161802130321064a996b786b794a6427621767295b675637561b46084b653745364536052653232b06180213064a996b7)) = box14881_14_gram80_run32 := by decide +kernel

private theorem box14881_14_gram80_run : box14881_14_gram78_right.bind (run row14881Orientation.signs 64 0xb164b6536453654343626342653242b161802130321064a996b786b794a6427621767295b675637561b46084b653745364536052653232b06180213064a996b794a6b675637561b4608495b3b6536453b253653232b064a975b853b896b786b7b675637597b387b375b394b354b392b3b093b983b073b653b253653243b132b0) = box14881_14_gram80_run32 :=
  run_from_eq row14881Orientation.signs 32 32 0xb164b6536453654343626342653242b161802130321064a996b786b794a6427621767295b675637561b46084b653745364536052653232b06180213064a996b794a6b675637561b4608495b3b6536453b253653232b064a975b853b896b786b7b675637597b387b375b394b354b392b3b093b983b073b653b253653243b132b0 box14881_14_gram80_run0_eq (box14881_14_gram80_run32_eq)

def box14881_14_gram80 : Tree 12 := .close 64 0xb164b6536453654343626342653242b161802130321064a996b786b794a6427621767295b675637561b46084b653745364536052653232b06180213064a996b794a6b675637561b4608495b3b6536453b253653232b064a975b853b896b786b7b675637597b387b375b394b354b392b3b093b983b073b653b253653243b132b0
private theorem box14881_14_gram80_checked : box14881_14_gram80.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram80_run (by decide +kernel)

def box14881_14_gram78 : Tree 12 := .split 13 0x63756532637565326375653263756532637554b3653243b192b0 3 11 (-77062041271936) box14881_14_gram79 box14881_14_gram80
private theorem box14881_14_gram78_checked : box14881_14_gram78.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram78_run box14881_14_gram78_left_eq box14881_14_gram78_right_eq box14881_14_gram79_checked box14881_14_gram80_checked

private def box14881_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram77_right.bind (run row14881Orientation.signs 32 0x5042403143b942b994a64276729596a46453b253653242b192b032b064a996b794a6b6756375b6536453b253653232b064a996b794a6b6756375b65374536453b253653232b064a996b7b675637594b354b3b653653274b143b1b03132b0))).map Grid.toRows)
private def box14881_14_gram81_run0 : Option (Grid 12) := box14881_14_gram81_run0Rows.map Grid.ofRows
private theorem box14881_14_gram81_run0_eq : (box14881_14_gram77_right.bind (run row14881Orientation.signs 32 0x5042403143b942b994a64276729596a46453b253653242b192b032b064a996b794a6b6756375b6536453b253653232b064a996b794a6b6756375b65374536453b253653232b064a996b7b675637594b354b3b653653274b143b1b03132b0)) = box14881_14_gram81_run0 := by decide +kernel

private def box14881_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram81_run0.bind (run row14881Orientation.signs 15 0x5042403143b942b994a64276729596a46453b253653242b192b032b064a9))).map Grid.toRows)
private def box14881_14_gram81_run32 : Option (Grid 12) := box14881_14_gram81_run32Rows.map Grid.ofRows
private theorem box14881_14_gram81_run32_eq : (box14881_14_gram81_run0.bind (run row14881Orientation.signs 15 0x5042403143b942b994a64276729596a46453b253653242b192b032b064a9)) = box14881_14_gram81_run32 := by decide +kernel

private theorem box14881_14_gram81_run : box14881_14_gram77_right.bind (run row14881Orientation.signs 47 0x5042403143b942b994a64276729596a46453b253653242b192b032b064a996b794a6b6756375b6536453b253653232b064a996b794a6b6756375b65374536453b253653232b064a996b7b675637594b354b3b653653274b143b1b03132b0) = box14881_14_gram81_run32 :=
  run_from_eq row14881Orientation.signs 32 15 0x5042403143b942b994a64276729596a46453b253653242b192b032b064a996b794a6b6756375b6536453b253653232b064a996b794a6b6756375b65374536453b253653232b064a996b7b675637594b354b3b653653274b143b1b03132b0 box14881_14_gram81_run0_eq (box14881_14_gram81_run32_eq)

def box14881_14_gram81 : Tree 12 := .close 47 0x5042403143b942b994a64276729596a46453b253653242b192b032b064a996b794a6b6756375b6536453b253653232b064a996b794a6b6756375b65374536453b253653232b064a996b7b675637594b354b3b653653274b143b1b03132b0
private theorem box14881_14_gram81_checked : box14881_14_gram81.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram81_run (by decide +kernel)

def box14881_14_gram77 : Tree 12 := .split 56 0x637565326375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b675b253659292b042b032b096b7b295b675658292b06397b29595b375b39783507392b053b886b7b295928587b395b392b3b093b983b073 1 11 (116791215284146) box14881_14_gram78 box14881_14_gram81
private theorem box14881_14_gram77_checked : box14881_14_gram77.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram77_run box14881_14_gram77_left_eq box14881_14_gram77_right_eq box14881_14_gram78_checked box14881_14_gram81_checked

private def box14881_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram76_right.bind (run row14881Orientation.signs 32 0x63b76120b6756375b253659292b032b0213096b7b675b253659292b042b032b0b295605292b06397b097b29595b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973))).map Grid.toRows)
private def box14881_14_gram82_run0 : Option (Grid 12) := box14881_14_gram82_run0Rows.map Grid.ofRows
private theorem box14881_14_gram82_run0_eq : (box14881_14_gram76_right.bind (run row14881Orientation.signs 32 0x63b76120b6756375b253659292b032b0213096b7b675b253659292b042b032b0b295605292b06397b097b29595b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973)) = box14881_14_gram82_run0 := by decide +kernel

private def box14881_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram82_run0.bind (run row14881Orientation.signs 7 0x63b76120b6756375b253659292b0))).map Grid.toRows)
private def box14881_14_gram82_run32 : Option (Grid 12) := box14881_14_gram82_run32Rows.map Grid.ofRows
private theorem box14881_14_gram82_run32_eq : (box14881_14_gram82_run0.bind (run row14881Orientation.signs 7 0x63b76120b6756375b253659292b0)) = box14881_14_gram82_run32 := by decide +kernel

private theorem box14881_14_gram82_run : box14881_14_gram76_right.bind (run row14881Orientation.signs 39 0x63b76120b6756375b253659292b032b0213096b7b675b253659292b042b032b0b295605292b06397b097b29595b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973) = box14881_14_gram82_run32 :=
  run_from_eq row14881Orientation.signs 32 7 0x63b76120b6756375b253659292b032b0213096b7b675b253659292b042b032b0b295605292b06397b097b29595b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973 box14881_14_gram82_run0_eq (box14881_14_gram82_run32_eq)

private def box14881_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram82_run32 0 0 1 11 (116791215284146) false).map Grid.toRows)
private def box14881_14_gram82_left : Option (Grid 12) := box14881_14_gram82_leftRows.map Grid.ofRows
private theorem box14881_14_gram82_left_eq : splitChild? row14881Orientation.signs box14881_14_gram82_run32 0 0 1 11 (116791215284146) false = box14881_14_gram82_left := by decide +kernel

private def box14881_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram82_run32 0 0 1 11 (116791215284146) true).map Grid.toRows)
private def box14881_14_gram82_right : Option (Grid 12) := box14881_14_gram82_rightRows.map Grid.ofRows
private theorem box14881_14_gram82_right_eq : splitChild? row14881Orientation.signs box14881_14_gram82_run32 0 0 1 11 (116791215284146) true = box14881_14_gram82_right := by decide +kernel

private def box14881_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram82_left.bind (run row14881Orientation.signs 32 0x6375653264a996b76375b653653263b7b6756375653263b7b6756375653263b7b6756375653263b7b675637560846453653286b763b7b6756375b653653263b7b675637554b3b253653294b143b132b0))).map Grid.toRows)
private def box14881_14_gram83_run0 : Option (Grid 12) := box14881_14_gram83_run0Rows.map Grid.ofRows
private theorem box14881_14_gram83_run0_eq : (box14881_14_gram82_left.bind (run row14881Orientation.signs 32 0x6375653264a996b76375b653653263b7b6756375653263b7b6756375653263b7b6756375653263b7b675637560846453653286b763b7b6756375b653653263b7b675637554b3b253653294b143b132b0)) = box14881_14_gram83_run0 := by decide +kernel

private def box14881_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram83_run0.bind (run row14881Orientation.signs 8 0x6375653264a996b76375b653653263b7))).map Grid.toRows)
private def box14881_14_gram83_run32 : Option (Grid 12) := box14881_14_gram83_run32Rows.map Grid.ofRows
private theorem box14881_14_gram83_run32_eq : (box14881_14_gram83_run0.bind (run row14881Orientation.signs 8 0x6375653264a996b76375b653653263b7)) = box14881_14_gram83_run32 := by decide +kernel

private theorem box14881_14_gram83_run : box14881_14_gram82_left.bind (run row14881Orientation.signs 40 0x6375653264a996b76375b653653263b7b6756375653263b7b6756375653263b7b6756375653263b7b675637560846453653286b763b7b6756375b653653263b7b675637554b3b253653294b143b132b0) = box14881_14_gram83_run32 :=
  run_from_eq row14881Orientation.signs 32 8 0x6375653264a996b76375b653653263b7b6756375653263b7b6756375653263b7b6756375653263b7b675637560846453653286b763b7b6756375b653653263b7b675637554b3b253653294b143b132b0 box14881_14_gram83_run0_eq (box14881_14_gram83_run32_eq)

private def box14881_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram83_run32 0 0 3 11 (-74200261584226) false).map Grid.toRows)
private def box14881_14_gram83_left : Option (Grid 12) := box14881_14_gram83_leftRows.map Grid.ofRows
private theorem box14881_14_gram83_left_eq : splitChild? row14881Orientation.signs box14881_14_gram83_run32 0 0 3 11 (-74200261584226) false = box14881_14_gram83_left := by decide +kernel

private def box14881_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram83_run32 0 0 3 11 (-74200261584226) true).map Grid.toRows)
private def box14881_14_gram83_right : Option (Grid 12) := box14881_14_gram83_rightRows.map Grid.ofRows
private theorem box14881_14_gram83_right_eq : splitChild? row14881Orientation.signs box14881_14_gram83_run32 0 0 3 11 (-74200261584226) true = box14881_14_gram83_right := by decide +kernel

private def box14881_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram83_left.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b46453653242b132b0618064a996b763b794a6b675637560846453b253653232b064a975b853b896b763b787b394b354b3b983b073b653b25343b1))).map Grid.toRows)
private def box14881_14_gram84_run0 : Option (Grid 12) := box14881_14_gram84_run0Rows.map Grid.ofRows
private theorem box14881_14_gram84_run0_eq : (box14881_14_gram83_left.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b46453653242b132b0618064a996b763b794a6b675637560846453b253653232b064a975b853b896b763b787b394b354b3b983b073b653b25343b1)) = box14881_14_gram84_run0 := by decide +kernel

private def box14881_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram84_run0.bind (run row14881Orientation.signs 3 0x421040b994a6))).map Grid.toRows)
private def box14881_14_gram84_run32 : Option (Grid 12) := box14881_14_gram84_run32Rows.map Grid.ofRows
private theorem box14881_14_gram84_run32_eq : (box14881_14_gram84_run0.bind (run row14881Orientation.signs 3 0x421040b994a6)) = box14881_14_gram84_run32 := by decide +kernel

private theorem box14881_14_gram84_run : box14881_14_gram83_left.bind (run row14881Orientation.signs 35 0x421040b994a62176729561b46453653242b132b0618064a996b763b794a6b675637560846453b253653232b064a975b853b896b763b787b394b354b3b983b073b653b25343b1) = box14881_14_gram84_run32 :=
  run_from_eq row14881Orientation.signs 32 3 0x421040b994a62176729561b46453653242b132b0618064a996b763b794a6b675637560846453b253653232b064a975b853b896b763b787b394b354b3b983b073b653b25343b1 box14881_14_gram84_run0_eq (box14881_14_gram84_run32_eq)

def box14881_14_gram84 : Tree 12 := .close 35 0x421040b994a62176729561b46453653242b132b0618064a996b763b794a6b675637560846453b253653232b064a975b853b896b763b787b394b354b3b983b073b653b25343b1
private theorem box14881_14_gram84_checked : box14881_14_gram84.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram84_run (by decide +kernel)

private def box14881_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram83_right.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b495b394b392b3b9836453653243b142b132b0618064a953b896b786b763b753b7b097b38794a6b675637597b387b375b394b354b3b983b083b9736453b253653243b132b0))).map Grid.toRows)
private def box14881_14_gram85_run0 : Option (Grid 12) := box14881_14_gram85_run0Rows.map Grid.ofRows
private theorem box14881_14_gram85_run0_eq : (box14881_14_gram83_right.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b495b394b392b3b9836453653243b142b132b0618064a953b896b786b763b753b7b097b38794a6b675637597b387b375b394b354b3b983b083b9736453b253653243b132b0)) = box14881_14_gram85_run0 := by decide +kernel

private def box14881_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram85_run0.bind (run row14881Orientation.signs 8 0x421040b994a62176729561b495b394b3))).map Grid.toRows)
private def box14881_14_gram85_run32 : Option (Grid 12) := box14881_14_gram85_run32Rows.map Grid.ofRows
private theorem box14881_14_gram85_run32_eq : (box14881_14_gram85_run0.bind (run row14881Orientation.signs 8 0x421040b994a62176729561b495b394b3)) = box14881_14_gram85_run32 := by decide +kernel

private theorem box14881_14_gram85_run : box14881_14_gram83_right.bind (run row14881Orientation.signs 40 0x421040b994a62176729561b495b394b392b3b9836453653243b142b132b0618064a953b896b786b763b753b7b097b38794a6b675637597b387b375b394b354b3b983b083b9736453b253653243b132b0) = box14881_14_gram85_run32 :=
  run_from_eq row14881Orientation.signs 32 8 0x421040b994a62176729561b495b394b392b3b9836453653243b142b132b0618064a953b896b786b763b753b7b097b38794a6b675637597b387b375b394b354b3b983b083b9736453b253653243b132b0 box14881_14_gram85_run0_eq (box14881_14_gram85_run32_eq)

def box14881_14_gram85 : Tree 12 := .close 40 0x421040b994a62176729561b495b394b392b3b9836453653243b142b132b0618064a953b896b786b763b753b7b097b38794a6b675637597b387b375b394b354b3b983b083b9736453b253653243b132b0
private theorem box14881_14_gram85_checked : box14881_14_gram85.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram85_run (by decide +kernel)

def box14881_14_gram83 : Tree 12 := .split 40 0x6375653264a996b76375b653653263b7b6756375653263b7b6756375653263b7b6756375653263b7b675637560846453653286b763b7b6756375b653653263b7b675637554b3b253653294b143b132b0 3 11 (-74200261584226) box14881_14_gram84 box14881_14_gram85
private theorem box14881_14_gram83_checked : box14881_14_gram83.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram83_run box14881_14_gram83_left_eq box14881_14_gram83_right_eq box14881_14_gram84_checked box14881_14_gram85_checked

private def box14881_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram82_right.bind (run row14881Orientation.signs 32 0x64a994a664a996b786b794a6637561b4b6536453653264a996b794a66375b653653264a996b763b794a6b6756375b6536453653264a996b763b7b6756375b653653263b7b6756375653263756532637565326375653263756532637594b354b3b253653274b143b132b0))).map Grid.toRows)
private def box14881_14_gram86_run0 : Option (Grid 12) := box14881_14_gram86_run0Rows.map Grid.ofRows
private theorem box14881_14_gram86_run0_eq : (box14881_14_gram82_right.bind (run row14881Orientation.signs 32 0x64a994a664a996b786b794a6637561b4b6536453653264a996b794a66375b653653264a996b763b794a6b6756375b6536453653264a996b763b7b6756375b653653263b7b6756375653263756532637565326375653263756532637594b354b3b253653274b143b132b0)) = box14881_14_gram86_run0 := by decide +kernel

private def box14881_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram86_run0.bind (run row14881Orientation.signs 21 0x64a994a664a996b786b794a6637561b4b6536453653264a996b794a66375b653653264a996b763b794a6))).map Grid.toRows)
private def box14881_14_gram86_run32 : Option (Grid 12) := box14881_14_gram86_run32Rows.map Grid.ofRows
private theorem box14881_14_gram86_run32_eq : (box14881_14_gram86_run0.bind (run row14881Orientation.signs 21 0x64a994a664a996b786b794a6637561b4b6536453653264a996b794a66375b653653264a996b763b794a6)) = box14881_14_gram86_run32 := by decide +kernel

private theorem box14881_14_gram86_run : box14881_14_gram82_right.bind (run row14881Orientation.signs 53 0x64a994a664a996b786b794a6637561b4b6536453653264a996b794a66375b653653264a996b763b794a6b6756375b6536453653264a996b763b7b6756375b653653263b7b6756375653263756532637565326375653263756532637594b354b3b253653274b143b132b0) = box14881_14_gram86_run32 :=
  run_from_eq row14881Orientation.signs 32 21 0x64a994a664a996b786b794a6637561b4b6536453653264a996b794a66375b653653264a996b763b794a6b6756375b6536453653264a996b763b7b6756375b653653263b7b6756375653263756532637565326375653263756532637594b354b3b253653274b143b132b0 box14881_14_gram86_run0_eq (box14881_14_gram86_run32_eq)

private def box14881_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram86_run32 0 0 3 11 (-74200261584226) false).map Grid.toRows)
private def box14881_14_gram86_left : Option (Grid 12) := box14881_14_gram86_leftRows.map Grid.ofRows
private theorem box14881_14_gram86_left_eq : splitChild? row14881Orientation.signs box14881_14_gram86_run32 0 0 3 11 (-74200261584226) false = box14881_14_gram86_left := by decide +kernel

private def box14881_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram86_run32 0 0 3 11 (-74200261584226) true).map Grid.toRows)
private def box14881_14_gram86_right : Option (Grid 12) := box14881_14_gram86_rightRows.map Grid.ofRows
private theorem box14881_14_gram86_right_eq : splitChild? row14881Orientation.signs box14881_14_gram86_run32 0 0 3 11 (-74200261584226) true = box14881_14_gram86_right := by decide +kernel

private def box14881_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram86_left.bind (run row14881Orientation.signs 32 0x7462643242b172612130321064a996b794a6427621767295b675637561b495b36453b253653232b0618064a975b853b896b794a687b394b354b392b3b983b073b6537453645343b16081))).map Grid.toRows)
private def box14881_14_gram87_run0 : Option (Grid 12) := box14881_14_gram87_run0Rows.map Grid.ofRows
private theorem box14881_14_gram87_run0_eq : (box14881_14_gram86_left.bind (run row14881Orientation.signs 32 0x7462643242b172612130321064a996b794a6427621767295b675637561b495b36453b253653232b0618064a975b853b896b794a687b394b354b392b3b983b073b6537453645343b16081)) = box14881_14_gram87_run0 := by decide +kernel

private def box14881_14_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram87_run0.bind (run row14881Orientation.signs 5 0x7462643242b172612130))).map Grid.toRows)
private def box14881_14_gram87_run32 : Option (Grid 12) := box14881_14_gram87_run32Rows.map Grid.ofRows
private theorem box14881_14_gram87_run32_eq : (box14881_14_gram87_run0.bind (run row14881Orientation.signs 5 0x7462643242b172612130)) = box14881_14_gram87_run32 := by decide +kernel

private theorem box14881_14_gram87_run : box14881_14_gram86_left.bind (run row14881Orientation.signs 37 0x7462643242b172612130321064a996b794a6427621767295b675637561b495b36453b253653232b0618064a975b853b896b794a687b394b354b392b3b983b073b6537453645343b16081) = box14881_14_gram87_run32 :=
  run_from_eq row14881Orientation.signs 32 5 0x7462643242b172612130321064a996b794a6427621767295b675637561b495b36453b253653232b0618064a975b853b896b794a687b394b354b392b3b983b073b6537453645343b16081 box14881_14_gram87_run0_eq (box14881_14_gram87_run32_eq)

def box14881_14_gram87 : Tree 12 := .close 37 0x7462643242b172612130321064a996b794a6427621767295b675637561b495b36453b253653232b0618064a975b853b896b794a687b394b354b392b3b983b073b6537453645343b16081
private theorem box14881_14_gram87_checked : box14881_14_gram87.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram87_run (by decide +kernel)

private def box14881_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram86_right.bind (run row14881Orientation.signs 32 0x40b994b7b09794a696a497b394b3b98374536453653243b140b132b064a975b853b896b763b753b7b097b38794a6b295b675637597b387b395b375b394b354b392b3b983b083b9736453b253653243b132b0))).map Grid.toRows)
private def box14881_14_gram88_run0 : Option (Grid 12) := box14881_14_gram88_run0Rows.map Grid.ofRows
private theorem box14881_14_gram88_run0_eq : (box14881_14_gram86_right.bind (run row14881Orientation.signs 32 0x40b994b7b09794a696a497b394b3b98374536453653243b140b132b064a975b853b896b763b753b7b097b38794a6b295b675637597b387b395b375b394b354b392b3b983b083b9736453b253653243b132b0)) = box14881_14_gram88_run0 := by decide +kernel

private def box14881_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram88_run0.bind (run row14881Orientation.signs 9 0x40b994b7b09794a696a497b394b3b9837453))).map Grid.toRows)
private def box14881_14_gram88_run32 : Option (Grid 12) := box14881_14_gram88_run32Rows.map Grid.ofRows
private theorem box14881_14_gram88_run32_eq : (box14881_14_gram88_run0.bind (run row14881Orientation.signs 9 0x40b994b7b09794a696a497b394b3b9837453)) = box14881_14_gram88_run32 := by decide +kernel

private theorem box14881_14_gram88_run : box14881_14_gram86_right.bind (run row14881Orientation.signs 41 0x40b994b7b09794a696a497b394b3b98374536453653243b140b132b064a975b853b896b763b753b7b097b38794a6b295b675637597b387b395b375b394b354b392b3b983b083b9736453b253653243b132b0) = box14881_14_gram88_run32 :=
  run_from_eq row14881Orientation.signs 32 9 0x40b994b7b09794a696a497b394b3b98374536453653243b140b132b064a975b853b896b763b753b7b097b38794a6b295b675637597b387b395b375b394b354b392b3b983b083b9736453b253653243b132b0 box14881_14_gram88_run0_eq (box14881_14_gram88_run32_eq)

def box14881_14_gram88 : Tree 12 := .close 41 0x40b994b7b09794a696a497b394b3b98374536453653243b140b132b064a975b853b896b763b753b7b097b38794a6b295b675637597b387b395b375b394b354b392b3b983b083b9736453b253653243b132b0
private theorem box14881_14_gram88_checked : box14881_14_gram88.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram88_run (by decide +kernel)

def box14881_14_gram86 : Tree 12 := .split 53 0x64a994a664a996b786b794a6637561b4b6536453653264a996b794a66375b653653264a996b763b794a6b6756375b6536453653264a996b763b7b6756375b653653263b7b6756375653263756532637565326375653263756532637594b354b3b253653274b143b132b0 3 11 (-74200261584226) box14881_14_gram87 box14881_14_gram88
private theorem box14881_14_gram86_checked : box14881_14_gram86.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram82_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram86_run box14881_14_gram86_left_eq box14881_14_gram86_right_eq box14881_14_gram87_checked box14881_14_gram88_checked

def box14881_14_gram82 : Tree 12 := .split 39 0x63b76120b6756375b253659292b032b0213096b7b675b253659292b042b032b0b295605292b06397b097b29595b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973 1 11 (116791215284146) box14881_14_gram83 box14881_14_gram86
private theorem box14881_14_gram82_checked : box14881_14_gram82.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram82_run box14881_14_gram82_left_eq box14881_14_gram82_right_eq box14881_14_gram83_checked box14881_14_gram86_checked

def box14881_14_gram76 : Tree 12 := .split 0 0x0 3 11 (-75631151428081) box14881_14_gram77 box14881_14_gram82
private theorem box14881_14_gram76_checked : box14881_14_gram76.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram76_run box14881_14_gram76_left_eq box14881_14_gram76_right_eq box14881_14_gram77_checked box14881_14_gram82_checked

private def box14881_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram75_right.bind (run row14881Orientation.signs 2 0x74b1b041))).map Grid.toRows)
private def box14881_14_gram89_run0 : Option (Grid 12) := box14881_14_gram89_run0Rows.map Grid.ofRows
private theorem box14881_14_gram89_run0_eq : (box14881_14_gram75_right.bind (run row14881Orientation.signs 2 0x74b1b041)) = box14881_14_gram89_run0 := by decide +kernel

private theorem box14881_14_gram89_run : box14881_14_gram75_right.bind (run row14881Orientation.signs 2 0x74b1b041) = box14881_14_gram89_run0 :=
  box14881_14_gram89_run0_eq

private def box14881_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram89_run0 0 0 3 11 (-75631151428081) false).map Grid.toRows)
private def box14881_14_gram89_left : Option (Grid 12) := box14881_14_gram89_leftRows.map Grid.ofRows
private theorem box14881_14_gram89_left_eq : splitChild? row14881Orientation.signs box14881_14_gram89_run0 0 0 3 11 (-75631151428081) false = box14881_14_gram89_left := by decide +kernel

private def box14881_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram89_run0 0 0 3 11 (-75631151428081) true).map Grid.toRows)
private def box14881_14_gram89_right : Option (Grid 12) := box14881_14_gram89_rightRows.map Grid.ofRows
private theorem box14881_14_gram89_right_eq : splitChild? row14881Orientation.signs box14881_14_gram89_run0 0 0 3 11 (-75631151428081) true = box14881_14_gram89_right := by decide +kernel

private def box14881_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram89_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b76375b65365326375653232b06375b253659292b032b096b7b675b25332b094b76397b29574b397837453658292b053b886b7b295928587b395b375b354b392b3b98343b1b031))).map Grid.toRows)
private def box14881_14_gram90_run0 : Option (Grid 12) := box14881_14_gram90_run0Rows.map Grid.ofRows
private theorem box14881_14_gram90_run0_eq : (box14881_14_gram89_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b76375b65365326375653232b06375b253659292b032b096b7b675b25332b094b76397b29574b397837453658292b053b886b7b295928587b395b375b354b392b3b98343b1b031)) = box14881_14_gram90_run0 := by decide +kernel

private def box14881_14_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram90_run0.bind (run row14881Orientation.signs 13 0x64a996b794a6b67596a4b6536453653264a996b76375b6536532))).map Grid.toRows)
private def box14881_14_gram90_run32 : Option (Grid 12) := box14881_14_gram90_run32Rows.map Grid.ofRows
private theorem box14881_14_gram90_run32_eq : (box14881_14_gram90_run0.bind (run row14881Orientation.signs 13 0x64a996b794a6b67596a4b6536453653264a996b76375b6536532)) = box14881_14_gram90_run32 := by decide +kernel

private theorem box14881_14_gram90_run : box14881_14_gram89_left.bind (run row14881Orientation.signs 45 0x64a996b794a6b67596a4b6536453653264a996b76375b65365326375653232b06375b253659292b032b096b7b675b25332b094b76397b29574b397837453658292b053b886b7b295928587b395b375b354b392b3b98343b1b031) = box14881_14_gram90_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0x64a996b794a6b67596a4b6536453653264a996b76375b65365326375653232b06375b253659292b032b096b7b675b25332b094b76397b29574b397837453658292b053b886b7b295928587b395b375b354b392b3b98343b1b031 box14881_14_gram90_run0_eq (box14881_14_gram90_run32_eq)

def box14881_14_gram90 : Tree 12 := .close 45 0x64a996b794a6b67596a4b6536453653264a996b76375b65365326375653232b06375b253659292b032b096b7b675b25332b094b76397b29574b397837453658292b053b886b7b295928587b395b375b354b392b3b98343b1b031
private theorem box14881_14_gram90_checked : box14881_14_gram90.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram90_run (by decide +kernel)

private def box14881_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram89_right.bind (run row14881Orientation.signs 32 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b25332b096b7b295b6757453659292b06397b097b29595b354b351b3978392b075b853b896b753b7b2959285b67597b387b395b375b394b392b3b983b973b07343b1))).map Grid.toRows)
private def box14881_14_gram91_run0 : Option (Grid 12) := box14881_14_gram91_run0Rows.map Grid.ofRows
private theorem box14881_14_gram91_run0_eq : (box14881_14_gram89_right.bind (run row14881Orientation.signs 32 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b25332b096b7b295b6757453659292b06397b097b29595b354b351b3978392b075b853b896b753b7b2959285b67597b387b395b375b394b392b3b983b973b07343b1)) = box14881_14_gram91_run0 := by decide +kernel

private def box14881_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram91_run0.bind (run row14881Orientation.signs 32 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b253))).map Grid.toRows)
private def box14881_14_gram91_run32 : Option (Grid 12) := box14881_14_gram91_run32Rows.map Grid.ofRows
private theorem box14881_14_gram91_run32_eq : (box14881_14_gram91_run0.bind (run row14881Orientation.signs 32 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b253)) = box14881_14_gram91_run32 := by decide +kernel

private def box14881_14_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram91_run32.bind (run row14881Orientation.signs 32 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b653))).map Grid.toRows)
private def box14881_14_gram91_run64 : Option (Grid 12) := box14881_14_gram91_run64Rows.map Grid.ofRows
private theorem box14881_14_gram91_run64_eq : (box14881_14_gram91_run32.bind (run row14881Orientation.signs 32 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b653)) = box14881_14_gram91_run64 := by decide +kernel

private def box14881_14_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram91_run64.bind (run row14881Orientation.signs 5 0x42b994a6427621767295))).map Grid.toRows)
private def box14881_14_gram91_run96 : Option (Grid 12) := box14881_14_gram91_run96Rows.map Grid.ofRows
private theorem box14881_14_gram91_run96_eq : (box14881_14_gram91_run64.bind (run row14881Orientation.signs 5 0x42b994a6427621767295)) = box14881_14_gram91_run96 := by decide +kernel

private theorem box14881_14_gram91_run : box14881_14_gram89_right.bind (run row14881Orientation.signs 101 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b25332b096b7b295b6757453659292b06397b097b29595b354b351b3978392b075b853b896b753b7b2959285b67597b387b395b375b394b392b3b983b973b07343b1) = box14881_14_gram91_run96 :=
  run_from_eq row14881Orientation.signs 32 69 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b25332b096b7b295b6757453659292b06397b097b29595b354b351b3978392b075b853b896b753b7b2959285b67597b387b395b375b394b392b3b983b973b07343b1 box14881_14_gram91_run0_eq (run_from_eq row14881Orientation.signs 32 37 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b253 box14881_14_gram91_run32_eq (run_from_eq row14881Orientation.signs 32 5 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b653 box14881_14_gram91_run64_eq (box14881_14_gram91_run96_eq)))

private def box14881_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram91_run96 0 0 1 11 (120345571316461) false).map Grid.toRows)
private def box14881_14_gram91_left : Option (Grid 12) := box14881_14_gram91_leftRows.map Grid.ofRows
private theorem box14881_14_gram91_left_eq : splitChild? row14881Orientation.signs box14881_14_gram91_run96 0 0 1 11 (120345571316461) false = box14881_14_gram91_left := by decide +kernel

private def box14881_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram91_run96 0 0 1 11 (120345571316461) true).map Grid.toRows)
private def box14881_14_gram91_right : Option (Grid 12) := box14881_14_gram91_rightRows.map Grid.ofRows
private theorem box14881_14_gram91_right_eq : splitChild? row14881Orientation.signs box14881_14_gram91_run96 0 0 1 11 (120345571316461) true = box14881_14_gram91_right := by decide +kernel

private def box14881_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram91_left.bind (run row14881Orientation.signs 3 0xb24121303210))).map Grid.toRows)
private def box14881_14_gram92_run0 : Option (Grid 12) := box14881_14_gram92_run0Rows.map Grid.ofRows
private theorem box14881_14_gram92_run0_eq : (box14881_14_gram91_left.bind (run row14881Orientation.signs 3 0xb24121303210)) = box14881_14_gram92_run0 := by decide +kernel

private theorem box14881_14_gram92_run : box14881_14_gram91_left.bind (run row14881Orientation.signs 3 0xb24121303210) = box14881_14_gram92_run0 :=
  box14881_14_gram92_run0_eq

def box14881_14_gram92 : Tree 12 := .close 3 0xb24121303210
private theorem box14881_14_gram92_checked : box14881_14_gram92.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram92_run (by decide +kernel)

private def box14881_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram91_right.bind (run row14881Orientation.signs 3 0xb24121303210))).map Grid.toRows)
private def box14881_14_gram93_run0 : Option (Grid 12) := box14881_14_gram93_run0Rows.map Grid.ofRows
private theorem box14881_14_gram93_run0_eq : (box14881_14_gram91_right.bind (run row14881Orientation.signs 3 0xb24121303210)) = box14881_14_gram93_run0 := by decide +kernel

private theorem box14881_14_gram93_run : box14881_14_gram91_right.bind (run row14881Orientation.signs 3 0xb24121303210) = box14881_14_gram93_run0 :=
  box14881_14_gram93_run0_eq

def box14881_14_gram93 : Tree 12 := .close 3 0xb24121303210
private theorem box14881_14_gram93_checked : box14881_14_gram93.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram93_run (by decide +kernel)

def box14881_14_gram91 : Tree 12 := .split 101 0x42b994a642762176729561b46453653264a996b763b794a6b6756375b65364536532213064a996b763b794a6b6756375b6536453653232b0618064a996b786b763b7b67563756084b6536453b253653232b086b763b7b6756375b653b253653232b063b7b6756375653263b7b6756375b2536152653232b063b7b6756375b253659292b032b02130b25332b096b7b295b6757453659292b06397b097b29595b354b351b3978392b075b853b896b753b7b2959285b67597b387b395b375b394b392b3b983b973b07343b1 1 11 (120345571316461) box14881_14_gram92 box14881_14_gram93
private theorem box14881_14_gram91_checked : box14881_14_gram91.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram91_run box14881_14_gram91_left_eq box14881_14_gram91_right_eq box14881_14_gram92_checked box14881_14_gram93_checked

def box14881_14_gram89 : Tree 12 := .split 2 0x74b1b041 3 11 (-75631151428081) box14881_14_gram90 box14881_14_gram91
private theorem box14881_14_gram89_checked : box14881_14_gram89.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram89_run box14881_14_gram89_left_eq box14881_14_gram89_right_eq box14881_14_gram90_checked box14881_14_gram91_checked

def box14881_14_gram75 : Tree 12 := .split 1 0x53b8 1 11 (118568393300304) box14881_14_gram76 box14881_14_gram89
private theorem box14881_14_gram75_checked : box14881_14_gram75.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram75_run box14881_14_gram75_left_eq box14881_14_gram75_right_eq box14881_14_gram76_checked box14881_14_gram89_checked

private def box14881_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram74_right.bind (run row14881Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14881_14_gram94_run0 : Option (Grid 12) := box14881_14_gram94_run0Rows.map Grid.ofRows
private theorem box14881_14_gram94_run0_eq : (box14881_14_gram74_right.bind (run row14881Orientation.signs 1 0x87b3)) = box14881_14_gram94_run0 := by decide +kernel

private theorem box14881_14_gram94_run : box14881_14_gram74_right.bind (run row14881Orientation.signs 1 0x87b3) = box14881_14_gram94_run0 :=
  box14881_14_gram94_run0_eq

def box14881_14_gram94 : Tree 12 := .close 1 0x87b3
private theorem box14881_14_gram94_checked : box14881_14_gram94.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram94_run (by decide +kernel)

def box14881_14_gram74 : Tree 12 := .split 2 0x54b151b8 3 11 (-72769371740371) box14881_14_gram75 box14881_14_gram94
theorem box14881_14_gram74_checked : box14881_14_gram74.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram74_run box14881_14_gram74_left_eq box14881_14_gram74_right_eq box14881_14_gram75_checked box14881_14_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
