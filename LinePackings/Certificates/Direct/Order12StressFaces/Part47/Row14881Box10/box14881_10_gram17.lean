module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10.Bounds

/-! # Gram checks for row 14881 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_10_gram17_run : box14881_10_gram16_left.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram16_left :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram16_left

private def box14881_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram16_left 0 0 3 11 (-81949790072517) false).map Grid.toRows)
private def box14881_10_gram17_left : Option (Grid 12) := box14881_10_gram17_leftRows.map Grid.ofRows
private theorem box14881_10_gram17_left_eq : splitChild? row14881Orientation.signs box14881_10_gram16_left 0 0 3 11 (-81949790072517) false = box14881_10_gram17_left := by decide +kernel

private def box14881_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram16_left 0 0 3 11 (-81949790072517) true).map Grid.toRows)
private def box14881_10_gram17_right : Option (Grid 12) := box14881_10_gram17_rightRows.map Grid.ofRows
private theorem box14881_10_gram17_right_eq : splitChild? row14881Orientation.signs box14881_10_gram16_left 0 0 3 11 (-81949790072517) true = box14881_10_gram17_right := by decide +kernel

private theorem box14881_10_gram18_run : box14881_10_gram17_left.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram17_left :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram17_left

private def box14881_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram17_left 0 0 1 11 (119388231754039) false).map Grid.toRows)
private def box14881_10_gram18_left : Option (Grid 12) := box14881_10_gram18_leftRows.map Grid.ofRows
private theorem box14881_10_gram18_left_eq : splitChild? row14881Orientation.signs box14881_10_gram17_left 0 0 1 11 (119388231754039) false = box14881_10_gram18_left := by decide +kernel

private def box14881_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram17_left 0 0 1 11 (119388231754039) true).map Grid.toRows)
private def box14881_10_gram18_right : Option (Grid 12) := box14881_10_gram18_rightRows.map Grid.ofRows
private theorem box14881_10_gram18_right_eq : splitChild? row14881Orientation.signs box14881_10_gram17_left 0 0 1 11 (119388231754039) true = box14881_10_gram18_right := by decide +kernel

private theorem box14881_10_gram19_run : box14881_10_gram18_left.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram18_left :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram18_left

private def box14881_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram18_left 0 0 3 11 (-95600049185910) false).map Grid.toRows)
private def box14881_10_gram19_left : Option (Grid 12) := box14881_10_gram19_leftRows.map Grid.ofRows
private theorem box14881_10_gram19_left_eq : splitChild? row14881Orientation.signs box14881_10_gram18_left 0 0 3 11 (-95600049185910) false = box14881_10_gram19_left := by decide +kernel

private def box14881_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram18_left 0 0 3 11 (-95600049185910) true).map Grid.toRows)
private def box14881_10_gram19_right : Option (Grid 12) := box14881_10_gram19_rightRows.map Grid.ofRows
private theorem box14881_10_gram19_right_eq : splitChild? row14881Orientation.signs box14881_10_gram18_left 0 0 3 11 (-95600049185910) true = box14881_10_gram19_right := by decide +kernel

private def box14881_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram19_left.bind (run row14881Orientation.signs 15 0xb052215051939173507395b397837083807375b853b887b351b3b093b983))).map Grid.toRows)
private def box14881_10_gram20_run0 : Option (Grid 12) := box14881_10_gram20_run0Rows.map Grid.ofRows
private theorem box14881_10_gram20_run0_eq : (box14881_10_gram19_left.bind (run row14881Orientation.signs 15 0xb052215051939173507395b397837083807375b853b887b351b3b093b983)) = box14881_10_gram20_run0 := by decide +kernel

private theorem box14881_10_gram20_run : box14881_10_gram19_left.bind (run row14881Orientation.signs 15 0xb052215051939173507395b397837083807375b853b887b351b3b093b983) = box14881_10_gram20_run0 :=
  box14881_10_gram20_run0_eq

private def box14881_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram20_run0 0 0 1 11 (110746028174072) false).map Grid.toRows)
private def box14881_10_gram20_left : Option (Grid 12) := box14881_10_gram20_leftRows.map Grid.ofRows
private theorem box14881_10_gram20_left_eq : splitChild? row14881Orientation.signs box14881_10_gram20_run0 0 0 1 11 (110746028174072) false = box14881_10_gram20_left := by decide +kernel

private def box14881_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram20_run0 0 0 1 11 (110746028174072) true).map Grid.toRows)
private def box14881_10_gram20_right : Option (Grid 12) := box14881_10_gram20_rightRows.map Grid.ofRows
private theorem box14881_10_gram20_right_eq : splitChild? row14881Orientation.signs box14881_10_gram20_run0 0 0 1 11 (110746028174072) true = box14881_10_gram20_right := by decide +kernel

private def box14881_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram20_left.bind (run row14881Orientation.signs 6 0x74b13210745354b143b121b0))).map Grid.toRows)
private def box14881_10_gram21_run0 : Option (Grid 12) := box14881_10_gram21_run0Rows.map Grid.ofRows
private theorem box14881_10_gram21_run0_eq : (box14881_10_gram20_left.bind (run row14881Orientation.signs 6 0x74b13210745354b143b121b0)) = box14881_10_gram21_run0 := by decide +kernel

private theorem box14881_10_gram21_run : box14881_10_gram20_left.bind (run row14881Orientation.signs 6 0x74b13210745354b143b121b0) = box14881_10_gram21_run0 :=
  box14881_10_gram21_run0_eq

private def box14881_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram21_run0 0 0 3 11 (-102425178742607) false).map Grid.toRows)
private def box14881_10_gram21_left : Option (Grid 12) := box14881_10_gram21_leftRows.map Grid.ofRows
private theorem box14881_10_gram21_left_eq : splitChild? row14881Orientation.signs box14881_10_gram21_run0 0 0 3 11 (-102425178742607) false = box14881_10_gram21_left := by decide +kernel

private def box14881_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram21_run0 0 0 3 11 (-102425178742607) true).map Grid.toRows)
private def box14881_10_gram21_right : Option (Grid 12) := box14881_10_gram21_rightRows.map Grid.ofRows
private theorem box14881_10_gram21_right_eq : splitChild? row14881Orientation.signs box14881_10_gram21_run0 0 0 3 11 (-102425178742607) true = box14881_10_gram21_right := by decide +kernel

private def box14881_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram21_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_10_gram22_run0 : Option (Grid 12) := box14881_10_gram22_run0Rows.map Grid.ofRows
private theorem box14881_10_gram22_run0_eq : (box14881_10_gram21_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_10_gram22_run0 := by decide +kernel

private theorem box14881_10_gram22_run : box14881_10_gram21_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_10_gram22_run0 :=
  box14881_10_gram22_run0_eq

def box14881_10_gram22 : Tree 12 := .close 1 0xb031
private theorem box14881_10_gram22_checked : box14881_10_gram22.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram22_run (by decide +kernel)

private def box14881_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram21_right.bind (run row14881Orientation.signs 30 0x643242b142b032b021b0213064a932b896b782b5b67596756375b253659292b032b096b794b7b29595b375b392b39783b25353b8928587b3b983b083))).map Grid.toRows)
private def box14881_10_gram23_run0 : Option (Grid 12) := box14881_10_gram23_run0Rows.map Grid.ofRows
private theorem box14881_10_gram23_run0_eq : (box14881_10_gram21_right.bind (run row14881Orientation.signs 30 0x643242b142b032b021b0213064a932b896b782b5b67596756375b253659292b032b096b794b7b29595b375b392b39783b25353b8928587b3b983b083)) = box14881_10_gram23_run0 := by decide +kernel

private theorem box14881_10_gram23_run : box14881_10_gram21_right.bind (run row14881Orientation.signs 30 0x643242b142b032b021b0213064a932b896b782b5b67596756375b253659292b032b096b794b7b29595b375b392b39783b25353b8928587b3b983b083) = box14881_10_gram23_run0 :=
  box14881_10_gram23_run0_eq

def box14881_10_gram23 : Tree 12 := .close 30 0x643242b142b032b021b0213064a932b896b782b5b67596756375b253659292b032b096b794b7b29595b375b392b39783b25353b8928587b3b983b083
private theorem box14881_10_gram23_checked : box14881_10_gram23.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram23_run (by decide +kernel)

def box14881_10_gram21 : Tree 12 := .split 6 0x74b13210745354b143b121b0 3 11 (-102425178742607) box14881_10_gram22 box14881_10_gram23
private theorem box14881_10_gram21_checked : box14881_10_gram21.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram21_run box14881_10_gram21_left_eq box14881_10_gram21_right_eq box14881_10_gram22_checked box14881_10_gram23_checked

private def box14881_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram20_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_10_gram24_run0 : Option (Grid 12) := box14881_10_gram24_run0Rows.map Grid.ofRows
private theorem box14881_10_gram24_run0_eq : (box14881_10_gram20_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_10_gram24_run0 := by decide +kernel

private theorem box14881_10_gram24_run : box14881_10_gram20_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_10_gram24_run0 :=
  box14881_10_gram24_run0_eq

def box14881_10_gram24 : Tree 12 := .close 1 0xb031
private theorem box14881_10_gram24_checked : box14881_10_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram24_run (by decide +kernel)

def box14881_10_gram20 : Tree 12 := .split 15 0xb052215051939173507395b397837083807375b853b887b351b3b093b983 1 11 (110746028174072) box14881_10_gram21 box14881_10_gram24
private theorem box14881_10_gram20_checked : box14881_10_gram20.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram20_run box14881_10_gram20_left_eq box14881_10_gram20_right_eq box14881_10_gram21_checked box14881_10_gram24_checked

private def box14881_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram19_right.bind (run row14881Orientation.signs 2 0xb093b983))).map Grid.toRows)
private def box14881_10_gram25_run0 : Option (Grid 12) := box14881_10_gram25_run0Rows.map Grid.ofRows
private theorem box14881_10_gram25_run0_eq : (box14881_10_gram19_right.bind (run row14881Orientation.signs 2 0xb093b983)) = box14881_10_gram25_run0 := by decide +kernel

private theorem box14881_10_gram25_run : box14881_10_gram19_right.bind (run row14881Orientation.signs 2 0xb093b983) = box14881_10_gram25_run0 :=
  box14881_10_gram25_run0_eq

private def box14881_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram25_run0 0 0 1 11 (110746028174072) false).map Grid.toRows)
private def box14881_10_gram25_left : Option (Grid 12) := box14881_10_gram25_leftRows.map Grid.ofRows
private theorem box14881_10_gram25_left_eq : splitChild? row14881Orientation.signs box14881_10_gram25_run0 0 0 1 11 (110746028174072) false = box14881_10_gram25_left := by decide +kernel

private def box14881_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram25_run0 0 0 1 11 (110746028174072) true).map Grid.toRows)
private def box14881_10_gram25_right : Option (Grid 12) := box14881_10_gram25_rightRows.map Grid.ofRows
private theorem box14881_10_gram25_right_eq : splitChild? row14881Orientation.signs box14881_10_gram25_run0 0 0 1 11 (110746028174072) true = box14881_10_gram25_right := by decide +kernel

private def box14881_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram25_left.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_10_gram26_run0 : Option (Grid 12) := box14881_10_gram26_run0Rows.map Grid.ofRows
private theorem box14881_10_gram26_run0_eq : (box14881_10_gram25_left.bind (run row14881Orientation.signs 1 0xb081)) = box14881_10_gram26_run0 := by decide +kernel

private theorem box14881_10_gram26_run : box14881_10_gram25_left.bind (run row14881Orientation.signs 1 0xb081) = box14881_10_gram26_run0 :=
  box14881_10_gram26_run0_eq

private def box14881_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram26_run0 0 0 3 11 (-88774919629214) false).map Grid.toRows)
private def box14881_10_gram26_left : Option (Grid 12) := box14881_10_gram26_leftRows.map Grid.ofRows
private theorem box14881_10_gram26_left_eq : splitChild? row14881Orientation.signs box14881_10_gram26_run0 0 0 3 11 (-88774919629214) false = box14881_10_gram26_left := by decide +kernel

private def box14881_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram26_run0 0 0 3 11 (-88774919629214) true).map Grid.toRows)
private def box14881_10_gram26_right : Option (Grid 12) := box14881_10_gram26_rightRows.map Grid.ofRows
private theorem box14881_10_gram26_right_eq : splitChild? row14881Orientation.signs box14881_10_gram26_run0 0 0 3 11 (-88774919629214) true = box14881_10_gram26_right := by decide +kernel

private def box14881_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram26_left.bind (run row14881Orientation.signs 32 0x9576967596a4645354b2653242b194b042b032b09480218064a932b896b782b5b67596756375b2536592408194b092b032b09480b29590b381939173b05284b1b081408192b096b7b29595b375b381939783b08391738073507375b853b8928597b387b395b392b3b983b07343b1))).map Grid.toRows)
private def box14881_10_gram27_run0 : Option (Grid 12) := box14881_10_gram27_run0Rows.map Grid.ofRows
private theorem box14881_10_gram27_run0_eq : (box14881_10_gram26_left.bind (run row14881Orientation.signs 32 0x9576967596a4645354b2653242b194b042b032b09480218064a932b896b782b5b67596756375b2536592408194b092b032b09480b29590b381939173b05284b1b081408192b096b7b29595b375b381939783b08391738073507375b853b8928597b387b395b392b3b983b07343b1)) = box14881_10_gram27_run0 := by decide +kernel

private def box14881_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram27_run0.bind (run row14881Orientation.signs 23 0x9576967596a4645354b2653242b194b042b032b09480218064a932b896b782b5b67596756375b2536592408194b0))).map Grid.toRows)
private def box14881_10_gram27_run32 : Option (Grid 12) := box14881_10_gram27_run32Rows.map Grid.ofRows
private theorem box14881_10_gram27_run32_eq : (box14881_10_gram27_run0.bind (run row14881Orientation.signs 23 0x9576967596a4645354b2653242b194b042b032b09480218064a932b896b782b5b67596756375b2536592408194b0)) = box14881_10_gram27_run32 := by decide +kernel

private theorem box14881_10_gram27_run : box14881_10_gram26_left.bind (run row14881Orientation.signs 55 0x9576967596a4645354b2653242b194b042b032b09480218064a932b896b782b5b67596756375b2536592408194b092b032b09480b29590b381939173b05284b1b081408192b096b7b29595b375b381939783b08391738073507375b853b8928597b387b395b392b3b983b07343b1) = box14881_10_gram27_run32 :=
  run_from_eq row14881Orientation.signs 32 23 0x9576967596a4645354b2653242b194b042b032b09480218064a932b896b782b5b67596756375b2536592408194b092b032b09480b29590b381939173b05284b1b081408192b096b7b29595b375b381939783b08391738073507375b853b8928597b387b395b392b3b983b07343b1 box14881_10_gram27_run0_eq (box14881_10_gram27_run32_eq)

def box14881_10_gram27 : Tree 12 := .close 55 0x9576967596a4645354b2653242b194b042b032b09480218064a932b896b782b5b67596756375b2536592408194b092b032b09480b29590b381939173b05284b1b081408192b096b7b29595b375b381939783b08391738073507375b853b8928597b387b395b392b3b983b07343b1
private theorem box14881_10_gram27_checked : box14881_10_gram27.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram27_run (by decide +kernel)

private def box14881_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram26_right.bind (run row14881Orientation.signs 32 0x846242b164802180864086a964a996b786b782b582b3b65365326032408194b042b032b094806375b2536592605284b192b032b0b295408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_10_gram28_run0 : Option (Grid 12) := box14881_10_gram28_run0Rows.map Grid.ofRows
private theorem box14881_10_gram28_run0_eq : (box14881_10_gram26_right.bind (run row14881Orientation.signs 32 0x846242b164802180864086a964a996b786b782b582b3b65365326032408194b042b032b094806375b2536592605284b192b032b0b295408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073)) = box14881_10_gram28_run0 := by decide +kernel

private def box14881_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram28_run0.bind (run row14881Orientation.signs 13 0x846242b164802180864086a964a996b786b782b582b3b6536532))).map Grid.toRows)
private def box14881_10_gram28_run32 : Option (Grid 12) := box14881_10_gram28_run32Rows.map Grid.ofRows
private theorem box14881_10_gram28_run32_eq : (box14881_10_gram28_run0.bind (run row14881Orientation.signs 13 0x846242b164802180864086a964a996b786b782b582b3b6536532)) = box14881_10_gram28_run32 := by decide +kernel

private theorem box14881_10_gram28_run : box14881_10_gram26_right.bind (run row14881Orientation.signs 45 0x846242b164802180864086a964a996b786b782b582b3b65365326032408194b042b032b094806375b2536592605284b192b032b0b295408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073) = box14881_10_gram28_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0x846242b164802180864086a964a996b786b782b582b3b65365326032408194b042b032b094806375b2536592605284b192b032b0b295408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073 box14881_10_gram28_run0_eq (box14881_10_gram28_run32_eq)

def box14881_10_gram28 : Tree 12 := .close 45 0x846242b164802180864086a964a996b786b782b582b3b65365326032408194b042b032b094806375b2536592605284b192b032b0b295408192b096b76397b29595b375b397838073507375b853b8928587b395b392b3b983b073
private theorem box14881_10_gram28_checked : box14881_10_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram28_run (by decide +kernel)

def box14881_10_gram26 : Tree 12 := .split 1 0xb081 3 11 (-88774919629214) box14881_10_gram27 box14881_10_gram28
private theorem box14881_10_gram26_checked : box14881_10_gram26.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram26_run box14881_10_gram26_left_eq box14881_10_gram26_right_eq box14881_10_gram27_checked box14881_10_gram28_checked

private def box14881_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram25_right.bind (run row14881Orientation.signs 2 0x54b151b3))).map Grid.toRows)
private def box14881_10_gram29_run0 : Option (Grid 12) := box14881_10_gram29_run0Rows.map Grid.ofRows
private theorem box14881_10_gram29_run0_eq : (box14881_10_gram25_right.bind (run row14881Orientation.signs 2 0x54b151b3)) = box14881_10_gram29_run0 := by decide +kernel

private theorem box14881_10_gram29_run : box14881_10_gram25_right.bind (run row14881Orientation.signs 2 0x54b151b3) = box14881_10_gram29_run0 :=
  box14881_10_gram29_run0_eq

private def box14881_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram29_run0 0 0 3 11 (-88774919629214) false).map Grid.toRows)
private def box14881_10_gram29_left : Option (Grid 12) := box14881_10_gram29_leftRows.map Grid.ofRows
private theorem box14881_10_gram29_left_eq : splitChild? row14881Orientation.signs box14881_10_gram29_run0 0 0 3 11 (-88774919629214) false = box14881_10_gram29_left := by decide +kernel

private def box14881_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram29_run0 0 0 3 11 (-88774919629214) true).map Grid.toRows)
private def box14881_10_gram29_right : Option (Grid 12) := box14881_10_gram29_rightRows.map Grid.ofRows
private theorem box14881_10_gram29_right_eq : splitChild? row14881Orientation.signs box14881_10_gram29_run0 0 0 3 11 (-88774919629214) true = box14881_10_gram29_right := by decide +kernel

private def box14881_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram29_left.bind (run row14881Orientation.signs 32 0x9276967596a492b364537253653294b032b0948072b964a932b896b782b5b6759675637590b3b2536592b05240b192b032b094b7b2955073b05274b192b0b29595b375b39783b08380735073745375b853b896b7928597b387b395b354b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_10_gram30_run0 : Option (Grid 12) := box14881_10_gram30_run0Rows.map Grid.ofRows
private theorem box14881_10_gram30_run0_eq : (box14881_10_gram29_left.bind (run row14881Orientation.signs 32 0x9276967596a492b364537253653294b032b0948072b964a932b896b782b5b6759675637590b3b2536592b05240b192b032b094b7b2955073b05274b192b0b29595b375b39783b08380735073745375b853b896b7928597b387b395b354b392b3b093b983b07343b1)) = box14881_10_gram30_run0 := by decide +kernel

private def box14881_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram30_run0.bind (run row14881Orientation.signs 20 0x9276967596a492b364537253653294b032b0948072b964a932b896b782b5b6759675637590b3b253))).map Grid.toRows)
private def box14881_10_gram30_run32 : Option (Grid 12) := box14881_10_gram30_run32Rows.map Grid.ofRows
private theorem box14881_10_gram30_run32_eq : (box14881_10_gram30_run0.bind (run row14881Orientation.signs 20 0x9276967596a492b364537253653294b032b0948072b964a932b896b782b5b6759675637590b3b253)) = box14881_10_gram30_run32 := by decide +kernel

private theorem box14881_10_gram30_run : box14881_10_gram29_left.bind (run row14881Orientation.signs 52 0x9276967596a492b364537253653294b032b0948072b964a932b896b782b5b6759675637590b3b2536592b05240b192b032b094b7b2955073b05274b192b0b29595b375b39783b08380735073745375b853b896b7928597b387b395b354b392b3b093b983b07343b1) = box14881_10_gram30_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x9276967596a492b364537253653294b032b0948072b964a932b896b782b5b6759675637590b3b2536592b05240b192b032b094b7b2955073b05274b192b0b29595b375b39783b08380735073745375b853b896b7928597b387b395b354b392b3b093b983b07343b1 box14881_10_gram30_run0_eq (box14881_10_gram30_run32_eq)

def box14881_10_gram30 : Tree 12 := .close 52 0x9276967596a492b364537253653294b032b0948072b964a932b896b782b5b6759675637590b3b2536592b05240b192b032b094b7b2955073b05274b192b0b29595b375b39783b08380735073745375b853b896b7928597b387b395b354b392b3b093b983b07343b1
private theorem box14881_10_gram30_checked : box14881_10_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram30_run (by decide +kernel)

private def box14881_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram29_right.bind (run row14881Orientation.signs 32 0x64b1b64164806180864064a996b786b794a6967561b46084b653653232b0648064a986b796756375b653b253653294b032b06375b25365926052408192b032b0b29592b0948096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_10_gram31_run0 : Option (Grid 12) := box14881_10_gram31_run0Rows.map Grid.ofRows
private theorem box14881_10_gram31_run0_eq : (box14881_10_gram29_right.bind (run row14881Orientation.signs 32 0x64b1b64164806180864064a996b786b794a6967561b46084b653653232b0648064a986b796756375b653b253653294b032b06375b25365926052408192b032b0b29592b0948096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073)) = box14881_10_gram31_run0 := by decide +kernel

private def box14881_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram31_run0.bind (run row14881Orientation.signs 20 0x64b1b64164806180864064a996b786b794a6967561b46084b653653232b0648064a986b796756375))).map Grid.toRows)
private def box14881_10_gram31_run32 : Option (Grid 12) := box14881_10_gram31_run32Rows.map Grid.ofRows
private theorem box14881_10_gram31_run32_eq : (box14881_10_gram31_run0.bind (run row14881Orientation.signs 20 0x64b1b64164806180864064a996b786b794a6967561b46084b653653232b0648064a986b796756375)) = box14881_10_gram31_run32 := by decide +kernel

private theorem box14881_10_gram31_run : box14881_10_gram29_right.bind (run row14881Orientation.signs 52 0x64b1b64164806180864064a996b786b794a6967561b46084b653653232b0648064a986b796756375b653b253653294b032b06375b25365926052408192b032b0b29592b0948096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073) = box14881_10_gram31_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x64b1b64164806180864064a996b786b794a6967561b46084b653653232b0648064a986b796756375b653b253653294b032b06375b25365926052408192b032b0b29592b0948096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073 box14881_10_gram31_run0_eq (box14881_10_gram31_run32_eq)

def box14881_10_gram31 : Tree 12 := .close 52 0x64b1b64164806180864064a996b786b794a6967561b46084b653653232b0648064a986b796756375b653b253653294b032b06375b25365926052408192b032b0b29592b0948096b76397b29595b375b397838073507375b853b8928587b395b392b3b093b983b073
private theorem box14881_10_gram31_checked : box14881_10_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram31_run (by decide +kernel)

def box14881_10_gram29 : Tree 12 := .split 2 0x54b151b3 3 11 (-88774919629214) box14881_10_gram30 box14881_10_gram31
private theorem box14881_10_gram29_checked : box14881_10_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram29_run box14881_10_gram29_left_eq box14881_10_gram29_right_eq box14881_10_gram30_checked box14881_10_gram31_checked

def box14881_10_gram25 : Tree 12 := .split 2 0xb093b983 1 11 (110746028174072) box14881_10_gram26 box14881_10_gram29
private theorem box14881_10_gram25_checked : box14881_10_gram25.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram25_run box14881_10_gram25_left_eq box14881_10_gram25_right_eq box14881_10_gram26_checked box14881_10_gram29_checked

def box14881_10_gram19 : Tree 12 := .split 0 0x0 3 11 (-95600049185910) box14881_10_gram20 box14881_10_gram25
private theorem box14881_10_gram19_checked : box14881_10_gram19.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram19_run box14881_10_gram19_left_eq box14881_10_gram19_right_eq box14881_10_gram20_checked box14881_10_gram25_checked

private theorem box14881_10_gram32_run : box14881_10_gram18_right.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram18_right :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram18_right

private def box14881_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram18_right 0 0 3 11 (-95600049185910) false).map Grid.toRows)
private def box14881_10_gram32_left : Option (Grid 12) := box14881_10_gram32_leftRows.map Grid.ofRows
private theorem box14881_10_gram32_left_eq : splitChild? row14881Orientation.signs box14881_10_gram18_right 0 0 3 11 (-95600049185910) false = box14881_10_gram32_left := by decide +kernel

private def box14881_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram18_right 0 0 3 11 (-95600049185910) true).map Grid.toRows)
private def box14881_10_gram32_right : Option (Grid 12) := box14881_10_gram32_rightRows.map Grid.ofRows
private theorem box14881_10_gram32_right_eq : splitChild? row14881Orientation.signs box14881_10_gram18_right 0 0 3 11 (-95600049185910) true = box14881_10_gram32_right := by decide +kernel

private def box14881_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram32_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_10_gram33_run0 : Option (Grid 12) := box14881_10_gram33_run0Rows.map Grid.ofRows
private theorem box14881_10_gram33_run0_eq : (box14881_10_gram32_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_10_gram33_run0 := by decide +kernel

private theorem box14881_10_gram33_run : box14881_10_gram32_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_10_gram33_run0 :=
  box14881_10_gram33_run0_eq

def box14881_10_gram33 : Tree 12 := .close 1 0xb031
private theorem box14881_10_gram33_checked : box14881_10_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram33_run (by decide +kernel)

private def box14881_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram32_right.bind (run row14881Orientation.signs 12 0x96b7639795b375b39783807353b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_10_gram34_run0 : Option (Grid 12) := box14881_10_gram34_run0Rows.map Grid.ofRows
private theorem box14881_10_gram34_run0_eq : (box14881_10_gram32_right.bind (run row14881Orientation.signs 12 0x96b7639795b375b39783807353b8928587b395b392b3b983)) = box14881_10_gram34_run0 := by decide +kernel

private theorem box14881_10_gram34_run : box14881_10_gram32_right.bind (run row14881Orientation.signs 12 0x96b7639795b375b39783807353b8928587b395b392b3b983) = box14881_10_gram34_run0 :=
  box14881_10_gram34_run0_eq

private def box14881_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram34_run0 0 0 1 11 (128030435334006) false).map Grid.toRows)
private def box14881_10_gram34_left : Option (Grid 12) := box14881_10_gram34_leftRows.map Grid.ofRows
private theorem box14881_10_gram34_left_eq : splitChild? row14881Orientation.signs box14881_10_gram34_run0 0 0 1 11 (128030435334006) false = box14881_10_gram34_left := by decide +kernel

private def box14881_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram34_run0 0 0 1 11 (128030435334006) true).map Grid.toRows)
private def box14881_10_gram34_right : Option (Grid 12) := box14881_10_gram34_rightRows.map Grid.ofRows
private theorem box14881_10_gram34_right_eq : splitChild? row14881Orientation.signs box14881_10_gram34_run0 0 0 1 11 (128030435334006) true = box14881_10_gram34_right := by decide +kernel

private def box14881_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram34_left.bind (run row14881Orientation.signs 28 0x4263436242b1218064a996b782b5637596a4b6536453b25365326375659292b042b032b0b25332b0b29594b092b0948054b343b140b1b031))).map Grid.toRows)
private def box14881_10_gram35_run0 : Option (Grid 12) := box14881_10_gram35_run0Rows.map Grid.ofRows
private theorem box14881_10_gram35_run0_eq : (box14881_10_gram34_left.bind (run row14881Orientation.signs 28 0x4263436242b1218064a996b782b5637596a4b6536453b25365326375659292b042b032b0b25332b0b29594b092b0948054b343b140b1b031)) = box14881_10_gram35_run0 := by decide +kernel

private theorem box14881_10_gram35_run : box14881_10_gram34_left.bind (run row14881Orientation.signs 28 0x4263436242b1218064a996b782b5637596a4b6536453b25365326375659292b042b032b0b25332b0b29594b092b0948054b343b140b1b031) = box14881_10_gram35_run0 :=
  box14881_10_gram35_run0_eq

def box14881_10_gram35 : Tree 12 := .close 28 0x4263436242b1218064a996b782b5637596a4b6536453b25365326375659292b042b032b0b25332b0b29594b092b0948054b343b140b1b031
private theorem box14881_10_gram35_checked : box14881_10_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram35_run (by decide +kernel)

private def box14881_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram34_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_10_gram36_run0 : Option (Grid 12) := box14881_10_gram36_run0Rows.map Grid.ofRows
private theorem box14881_10_gram36_run0_eq : (box14881_10_gram34_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_10_gram36_run0 := by decide +kernel

private theorem box14881_10_gram36_run : box14881_10_gram34_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_10_gram36_run0 :=
  box14881_10_gram36_run0_eq

def box14881_10_gram36 : Tree 12 := .close 1 0xb031
private theorem box14881_10_gram36_checked : box14881_10_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram36_run (by decide +kernel)

def box14881_10_gram34 : Tree 12 := .split 12 0x96b7639795b375b39783807353b8928587b395b392b3b983 1 11 (128030435334006) box14881_10_gram35 box14881_10_gram36
private theorem box14881_10_gram34_checked : box14881_10_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram34_run box14881_10_gram34_left_eq box14881_10_gram34_right_eq box14881_10_gram35_checked box14881_10_gram36_checked

def box14881_10_gram32 : Tree 12 := .split 0 0x0 3 11 (-95600049185910) box14881_10_gram33 box14881_10_gram34
private theorem box14881_10_gram32_checked : box14881_10_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram32_run box14881_10_gram32_left_eq box14881_10_gram32_right_eq box14881_10_gram33_checked box14881_10_gram34_checked

def box14881_10_gram18 : Tree 12 := .split 0 0x0 1 11 (119388231754039) box14881_10_gram19 box14881_10_gram32
private theorem box14881_10_gram18_checked : box14881_10_gram18.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram18_run box14881_10_gram18_left_eq box14881_10_gram18_right_eq box14881_10_gram19_checked box14881_10_gram32_checked

private theorem box14881_10_gram37_run : box14881_10_gram17_right.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram17_right :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram17_right

private def box14881_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram17_right 0 0 1 11 (119388231754039) false).map Grid.toRows)
private def box14881_10_gram37_left : Option (Grid 12) := box14881_10_gram37_leftRows.map Grid.ofRows
private theorem box14881_10_gram37_left_eq : splitChild? row14881Orientation.signs box14881_10_gram17_right 0 0 1 11 (119388231754039) false = box14881_10_gram37_left := by decide +kernel

private def box14881_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram17_right 0 0 1 11 (119388231754039) true).map Grid.toRows)
private def box14881_10_gram37_right : Option (Grid 12) := box14881_10_gram37_rightRows.map Grid.ofRows
private theorem box14881_10_gram37_right_eq : splitChild? row14881Orientation.signs box14881_10_gram17_right 0 0 1 11 (119388231754039) true = box14881_10_gram37_right := by decide +kernel

private theorem box14881_10_gram38_run : box14881_10_gram37_left.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram37_left :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram37_left

private def box14881_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram37_left 0 0 3 11 (-71035712966640) false).map Grid.toRows)
private def box14881_10_gram38_left : Option (Grid 12) := box14881_10_gram38_leftRows.map Grid.ofRows
private theorem box14881_10_gram38_left_eq : splitChild? row14881Orientation.signs box14881_10_gram37_left 0 0 3 11 (-71035712966640) false = box14881_10_gram38_left := by decide +kernel

private def box14881_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram37_left 0 0 3 11 (-71035712966640) true).map Grid.toRows)
private def box14881_10_gram38_right : Option (Grid 12) := box14881_10_gram38_rightRows.map Grid.ofRows
private theorem box14881_10_gram38_right_eq : splitChild? row14881Orientation.signs box14881_10_gram37_left 0 0 3 11 (-71035712966640) true = box14881_10_gram38_right := by decide +kernel

private def box14881_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram38_left.bind (run row14881Orientation.signs 3 0xb097978387b3))).map Grid.toRows)
private def box14881_10_gram39_run0 : Option (Grid 12) := box14881_10_gram39_run0Rows.map Grid.ofRows
private theorem box14881_10_gram39_run0_eq : (box14881_10_gram38_left.bind (run row14881Orientation.signs 3 0xb097978387b3)) = box14881_10_gram39_run0 := by decide +kernel

private theorem box14881_10_gram39_run : box14881_10_gram38_left.bind (run row14881Orientation.signs 3 0xb097978387b3) = box14881_10_gram39_run0 :=
  box14881_10_gram39_run0_eq

private def box14881_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram39_run0 0 0 1 11 (110746028174072) false).map Grid.toRows)
private def box14881_10_gram39_left : Option (Grid 12) := box14881_10_gram39_leftRows.map Grid.ofRows
private theorem box14881_10_gram39_left_eq : splitChild? row14881Orientation.signs box14881_10_gram39_run0 0 0 1 11 (110746028174072) false = box14881_10_gram39_left := by decide +kernel

private def box14881_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram39_run0 0 0 1 11 (110746028174072) true).map Grid.toRows)
private def box14881_10_gram39_right : Option (Grid 12) := box14881_10_gram39_rightRows.map Grid.ofRows
private theorem box14881_10_gram39_right_eq : splitChild? row14881Orientation.signs box14881_10_gram39_run0 0 0 1 11 (110746028174072) true = box14881_10_gram39_right := by decide +kernel

private def box14881_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram39_left.bind (run row14881Orientation.signs 3 0x30b1b031b081))).map Grid.toRows)
private def box14881_10_gram40_run0 : Option (Grid 12) := box14881_10_gram40_run0Rows.map Grid.ofRows
private theorem box14881_10_gram40_run0_eq : (box14881_10_gram39_left.bind (run row14881Orientation.signs 3 0x30b1b031b081)) = box14881_10_gram40_run0 := by decide +kernel

private theorem box14881_10_gram40_run : box14881_10_gram39_left.bind (run row14881Orientation.signs 3 0x30b1b031b081) = box14881_10_gram40_run0 :=
  box14881_10_gram40_run0_eq

def box14881_10_gram40 : Tree 12 := .close 3 0x30b1b031b081
private theorem box14881_10_gram40_checked : box14881_10_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram40_run (by decide +kernel)

private theorem box14881_10_gram41_run : box14881_10_gram39_right.bind (run row14881Orientation.signs 0 0x0) = box14881_10_gram39_right :=
  run_from_zero row14881Orientation.signs 0 box14881_10_gram39_right

private def box14881_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram39_right 0 0 3 11 (-76492751519579) false).map Grid.toRows)
private def box14881_10_gram41_left : Option (Grid 12) := box14881_10_gram41_leftRows.map Grid.ofRows
private theorem box14881_10_gram41_left_eq : splitChild? row14881Orientation.signs box14881_10_gram39_right 0 0 3 11 (-76492751519579) false = box14881_10_gram41_left := by decide +kernel

private def box14881_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram39_right 0 0 3 11 (-76492751519579) true).map Grid.toRows)
private def box14881_10_gram41_right : Option (Grid 12) := box14881_10_gram41_rightRows.map Grid.ofRows
private theorem box14881_10_gram41_right_eq : splitChild? row14881Orientation.signs box14881_10_gram39_right 0 0 3 11 (-76492751519579) true = box14881_10_gram41_right := by decide +kernel

private def box14881_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram41_left.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b692659292b042b032b096b7b675b253659294b092b032b09480b2956052b081408192b06397b29595b375b397838073507353b896b7928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_10_gram42_run0 : Option (Grid 12) := box14881_10_gram42_run0Rows.map Grid.ofRows
private theorem box14881_10_gram42_run0_eq : (box14881_10_gram41_left.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b692659292b042b032b096b7b675b253659294b092b032b09480b2956052b081408192b06397b29595b375b397838073507353b896b7928587b395b392b3b093b983b073)) = box14881_10_gram42_run0 := by decide +kernel

private def box14881_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram42_run0.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b6926592))).map Grid.toRows)
private def box14881_10_gram42_run32 : Option (Grid 12) := box14881_10_gram42_run32Rows.map Grid.ofRows
private theorem box14881_10_gram42_run32_eq : (box14881_10_gram42_run0.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b6926592)) = box14881_10_gram42_run32 := by decide +kernel

private def box14881_10_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram42_run32.bind (run row14881Orientation.signs 7 0x846264b142b1b641864164806180))).map Grid.toRows)
private def box14881_10_gram42_run64 : Option (Grid 12) := box14881_10_gram42_run64Rows.map Grid.ofRows
private theorem box14881_10_gram42_run64_eq : (box14881_10_gram42_run32.bind (run row14881Orientation.signs 7 0x846264b142b1b641864164806180)) = box14881_10_gram42_run64 := by decide +kernel

private theorem box14881_10_gram42_run : box14881_10_gram41_left.bind (run row14881Orientation.signs 71 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b692659292b042b032b096b7b675b253659294b092b032b09480b2956052b081408192b06397b29595b375b397838073507353b896b7928587b395b392b3b093b983b073) = box14881_10_gram42_run64 :=
  run_from_eq row14881Orientation.signs 32 39 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b692659292b042b032b096b7b675b253659294b092b032b09480b2956052b081408192b06397b29595b375b397838073507353b896b7928587b395b392b3b093b983b073 box14881_10_gram42_run0_eq (run_from_eq row14881Orientation.signs 32 7 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b6926592 box14881_10_gram42_run32_eq (box14881_10_gram42_run64_eq))

def box14881_10_gram42 : Tree 12 := .close 71 0x846264b142b1b6418641648061802180864064a996b786b794a682b5967561b4608482b3b653b253653232b0648064a996b786b7b67563756084b653b253653232b086b7b6756375b253b692659292b042b032b096b7b675b253659294b092b032b09480b2956052b081408192b06397b29595b375b397838073507353b896b7928587b395b392b3b093b983b073
private theorem box14881_10_gram42_checked : box14881_10_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram42_run (by decide +kernel)

private def box14881_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram41_right.bind (run row14881Orientation.signs 14 0x60526397b29595b375b3507353b8928597b387b395b392b3b983b073))).map Grid.toRows)
private def box14881_10_gram43_run0 : Option (Grid 12) := box14881_10_gram43_run0Rows.map Grid.ofRows
private theorem box14881_10_gram43_run0_eq : (box14881_10_gram41_right.bind (run row14881Orientation.signs 14 0x60526397b29595b375b3507353b8928597b387b395b392b3b983b073)) = box14881_10_gram43_run0 := by decide +kernel

private theorem box14881_10_gram43_run : box14881_10_gram41_right.bind (run row14881Orientation.signs 14 0x60526397b29595b375b3507353b8928597b387b395b392b3b983b073) = box14881_10_gram43_run0 :=
  box14881_10_gram43_run0_eq

private def box14881_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram43_run0 0 0 1 11 (115067129964055) false).map Grid.toRows)
private def box14881_10_gram43_left : Option (Grid 12) := box14881_10_gram43_leftRows.map Grid.ofRows
private theorem box14881_10_gram43_left_eq : splitChild? row14881Orientation.signs box14881_10_gram43_run0 0 0 1 11 (115067129964055) false = box14881_10_gram43_left := by decide +kernel

private def box14881_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram43_run0 0 0 1 11 (115067129964055) true).map Grid.toRows)
private def box14881_10_gram43_right : Option (Grid 12) := box14881_10_gram43_rightRows.map Grid.ofRows
private theorem box14881_10_gram43_right_eq : splitChild? row14881Orientation.signs box14881_10_gram43_run0 0 0 1 11 (115067129964055) true = box14881_10_gram43_right := by decide +kernel

private def box14881_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram43_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_10_gram44_run0 : Option (Grid 12) := box14881_10_gram44_run0Rows.map Grid.ofRows
private theorem box14881_10_gram44_run0_eq : (box14881_10_gram43_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_10_gram44_run0 := by decide +kernel

private theorem box14881_10_gram44_run : box14881_10_gram43_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_10_gram44_run0 :=
  box14881_10_gram44_run0_eq

def box14881_10_gram44 : Tree 12 := .close 2 0xb081b031
private theorem box14881_10_gram44_checked : box14881_10_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram44_run (by decide +kernel)

private def box14881_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram43_right.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a682b5b675967561b46084b653b253653232b0648064a996b786b7b67596756375b653b2536532603232b06375b253659292b032b0b25332b096b7b29592b042b0b29594b092b0b081))).map Grid.toRows)
private def box14881_10_gram45_run0 : Option (Grid 12) := box14881_10_gram45_run0Rows.map Grid.ofRows
private theorem box14881_10_gram45_run0_eq : (box14881_10_gram43_right.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a682b5b675967561b46084b653b253653232b0648064a996b786b7b67596756375b653b2536532603232b06375b253659292b032b0b25332b096b7b29592b042b0b29594b092b0b081)) = box14881_10_gram45_run0 := by decide +kernel

private def box14881_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram45_run0.bind (run row14881Orientation.signs 17 0x846264b142b1b6418641648061802180864064a996b786b794a682b5b675967561b4))).map Grid.toRows)
private def box14881_10_gram45_run32 : Option (Grid 12) := box14881_10_gram45_run32Rows.map Grid.ofRows
private theorem box14881_10_gram45_run32_eq : (box14881_10_gram45_run0.bind (run row14881Orientation.signs 17 0x846264b142b1b6418641648061802180864064a996b786b794a682b5b675967561b4)) = box14881_10_gram45_run32 := by decide +kernel

private theorem box14881_10_gram45_run : box14881_10_gram43_right.bind (run row14881Orientation.signs 49 0x846264b142b1b6418641648061802180864064a996b786b794a682b5b675967561b46084b653b253653232b0648064a996b786b7b67596756375b653b2536532603232b06375b253659292b032b0b25332b096b7b29592b042b0b29594b092b0b081) = box14881_10_gram45_run32 :=
  run_from_eq row14881Orientation.signs 32 17 0x846264b142b1b6418641648061802180864064a996b786b794a682b5b675967561b46084b653b253653232b0648064a996b786b7b67596756375b653b2536532603232b06375b253659292b032b0b25332b096b7b29592b042b0b29594b092b0b081 box14881_10_gram45_run0_eq (box14881_10_gram45_run32_eq)

def box14881_10_gram45 : Tree 12 := .close 49 0x846264b142b1b6418641648061802180864064a996b786b794a682b5b675967561b46084b653b253653232b0648064a996b786b7b67596756375b653b2536532603232b06375b253659292b032b0b25332b096b7b29592b042b0b29594b092b0b081
private theorem box14881_10_gram45_checked : box14881_10_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram45_run (by decide +kernel)

def box14881_10_gram43 : Tree 12 := .split 14 0x60526397b29595b375b3507353b8928597b387b395b392b3b983b073 1 11 (115067129964055) box14881_10_gram44 box14881_10_gram45
private theorem box14881_10_gram43_checked : box14881_10_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram43_run box14881_10_gram43_left_eq box14881_10_gram43_right_eq box14881_10_gram44_checked box14881_10_gram45_checked

def box14881_10_gram41 : Tree 12 := .split 0 0x0 3 11 (-76492751519579) box14881_10_gram42 box14881_10_gram43
private theorem box14881_10_gram41_checked : box14881_10_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram41_run box14881_10_gram41_left_eq box14881_10_gram41_right_eq box14881_10_gram42_checked box14881_10_gram43_checked

def box14881_10_gram39 : Tree 12 := .split 3 0xb097978387b3 1 11 (110746028174072) box14881_10_gram40 box14881_10_gram41
private theorem box14881_10_gram39_checked : box14881_10_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram39_run box14881_10_gram39_left_eq box14881_10_gram39_right_eq box14881_10_gram40_checked box14881_10_gram41_checked

private def box14881_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram38_right.bind (run row14881Orientation.signs 3 0x93b191b3b973))).map Grid.toRows)
private def box14881_10_gram46_run0 : Option (Grid 12) := box14881_10_gram46_run0Rows.map Grid.ofRows
private theorem box14881_10_gram46_run0_eq : (box14881_10_gram38_right.bind (run row14881Orientation.signs 3 0x93b191b3b973)) = box14881_10_gram46_run0 := by decide +kernel

private theorem box14881_10_gram46_run : box14881_10_gram38_right.bind (run row14881Orientation.signs 3 0x93b191b3b973) = box14881_10_gram46_run0 :=
  box14881_10_gram46_run0_eq

def box14881_10_gram46 : Tree 12 := .close 3 0x93b191b3b973
private theorem box14881_10_gram46_checked : box14881_10_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram46_run (by decide +kernel)

def box14881_10_gram38 : Tree 12 := .split 0 0x0 3 11 (-71035712966640) box14881_10_gram39 box14881_10_gram46
private theorem box14881_10_gram38_checked : box14881_10_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram38_run box14881_10_gram38_left_eq box14881_10_gram38_right_eq box14881_10_gram39_checked box14881_10_gram46_checked

private def box14881_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram37_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_10_gram47_run0 : Option (Grid 12) := box14881_10_gram47_run0Rows.map Grid.ofRows
private theorem box14881_10_gram47_run0_eq : (box14881_10_gram37_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_10_gram47_run0 := by decide +kernel

private theorem box14881_10_gram47_run : box14881_10_gram37_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_10_gram47_run0 :=
  box14881_10_gram47_run0_eq

private def box14881_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram47_run0 0 0 3 11 (-71035712966640) false).map Grid.toRows)
private def box14881_10_gram47_left : Option (Grid 12) := box14881_10_gram47_leftRows.map Grid.ofRows
private theorem box14881_10_gram47_left_eq : splitChild? row14881Orientation.signs box14881_10_gram47_run0 0 0 3 11 (-71035712966640) false = box14881_10_gram47_left := by decide +kernel

private def box14881_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram47_run0 0 0 3 11 (-71035712966640) true).map Grid.toRows)
private def box14881_10_gram47_right : Option (Grid 12) := box14881_10_gram47_rightRows.map Grid.ofRows
private theorem box14881_10_gram47_right_eq : splitChild? row14881Orientation.signs box14881_10_gram47_run0 0 0 3 11 (-71035712966640) true = box14881_10_gram47_right := by decide +kernel

private def box14881_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram47_left.bind (run row14881Orientation.signs 9 0x95b351b3978353b8928587b395b392b3b983))).map Grid.toRows)
private def box14881_10_gram48_run0 : Option (Grid 12) := box14881_10_gram48_run0Rows.map Grid.ofRows
private theorem box14881_10_gram48_run0_eq : (box14881_10_gram47_left.bind (run row14881Orientation.signs 9 0x95b351b3978353b8928587b395b392b3b983)) = box14881_10_gram48_run0 := by decide +kernel

private theorem box14881_10_gram48_run : box14881_10_gram47_left.bind (run row14881Orientation.signs 9 0x95b351b3978353b8928587b395b392b3b983) = box14881_10_gram48_run0 :=
  box14881_10_gram48_run0_eq

private def box14881_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram48_run0 0 0 1 11 (128030435334006) false).map Grid.toRows)
private def box14881_10_gram48_left : Option (Grid 12) := box14881_10_gram48_leftRows.map Grid.ofRows
private theorem box14881_10_gram48_left_eq : splitChild? row14881Orientation.signs box14881_10_gram48_run0 0 0 1 11 (128030435334006) false = box14881_10_gram48_left := by decide +kernel

private def box14881_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram48_run0 0 0 1 11 (128030435334006) true).map Grid.toRows)
private def box14881_10_gram48_right : Option (Grid 12) := box14881_10_gram48_rightRows.map Grid.ofRows
private theorem box14881_10_gram48_right_eq : splitChild? row14881Orientation.signs box14881_10_gram48_run0 0 0 1 11 (128030435334006) true = box14881_10_gram48_right := by decide +kernel

private def box14881_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram48_left.bind (run row14881Orientation.signs 2 0x74b154b1))).map Grid.toRows)
private def box14881_10_gram49_run0 : Option (Grid 12) := box14881_10_gram49_run0Rows.map Grid.ofRows
private theorem box14881_10_gram49_run0_eq : (box14881_10_gram48_left.bind (run row14881Orientation.signs 2 0x74b154b1)) = box14881_10_gram49_run0 := by decide +kernel

private theorem box14881_10_gram49_run : box14881_10_gram48_left.bind (run row14881Orientation.signs 2 0x74b154b1) = box14881_10_gram49_run0 :=
  box14881_10_gram49_run0_eq

private def box14881_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram49_run0 0 0 3 11 (-76492751519579) false).map Grid.toRows)
private def box14881_10_gram49_left : Option (Grid 12) := box14881_10_gram49_leftRows.map Grid.ofRows
private theorem box14881_10_gram49_left_eq : splitChild? row14881Orientation.signs box14881_10_gram49_run0 0 0 3 11 (-76492751519579) false = box14881_10_gram49_left := by decide +kernel

private def box14881_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram49_run0 0 0 3 11 (-76492751519579) true).map Grid.toRows)
private def box14881_10_gram49_right : Option (Grid 12) := box14881_10_gram49_rightRows.map Grid.ofRows
private theorem box14881_10_gram49_right_eq : splitChild? row14881Orientation.signs box14881_10_gram49_run0 0 0 3 11 (-76492751519579) true = box14881_10_gram49_right := by decide +kernel

private def box14881_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram49_left.bind (run row14881Orientation.signs 32 0x8462864286416180864064a996b786b794a6427682b596756184608482b3b6536453b253653242b132b0218064a996b786b782b56375b653b253725365326375659292b032b0b25394b032b0b29560524081425192b06397b29595b375b354b397838073507353b896b787b392b351b3b093b983745343b1))).map Grid.toRows)
private def box14881_10_gram50_run0 : Option (Grid 12) := box14881_10_gram50_run0Rows.map Grid.ofRows
private theorem box14881_10_gram50_run0_eq : (box14881_10_gram49_left.bind (run row14881Orientation.signs 32 0x8462864286416180864064a996b786b794a6427682b596756184608482b3b6536453b253653242b132b0218064a996b786b782b56375b653b253725365326375659292b032b0b25394b032b0b29560524081425192b06397b29595b375b354b397838073507353b896b787b392b351b3b093b983745343b1)) = box14881_10_gram50_run0 := by decide +kernel

private def box14881_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram50_run0.bind (run row14881Orientation.signs 28 0x8462864286416180864064a996b786b794a6427682b596756184608482b3b6536453b253653242b132b0218064a996b786b782b56375b653))).map Grid.toRows)
private def box14881_10_gram50_run32 : Option (Grid 12) := box14881_10_gram50_run32Rows.map Grid.ofRows
private theorem box14881_10_gram50_run32_eq : (box14881_10_gram50_run0.bind (run row14881Orientation.signs 28 0x8462864286416180864064a996b786b794a6427682b596756184608482b3b6536453b253653242b132b0218064a996b786b782b56375b653)) = box14881_10_gram50_run32 := by decide +kernel

private theorem box14881_10_gram50_run : box14881_10_gram49_left.bind (run row14881Orientation.signs 60 0x8462864286416180864064a996b786b794a6427682b596756184608482b3b6536453b253653242b132b0218064a996b786b782b56375b653b253725365326375659292b032b0b25394b032b0b29560524081425192b06397b29595b375b354b397838073507353b896b787b392b351b3b093b983745343b1) = box14881_10_gram50_run32 :=
  run_from_eq row14881Orientation.signs 32 28 0x8462864286416180864064a996b786b794a6427682b596756184608482b3b6536453b253653242b132b0218064a996b786b782b56375b653b253725365326375659292b032b0b25394b032b0b29560524081425192b06397b29595b375b354b397838073507353b896b787b392b351b3b093b983745343b1 box14881_10_gram50_run0_eq (box14881_10_gram50_run32_eq)

def box14881_10_gram50 : Tree 12 := .close 60 0x8462864286416180864064a996b786b794a6427682b596756184608482b3b6536453b253653242b132b0218064a996b786b782b56375b653b253725365326375659292b032b0b25394b032b0b29560524081425192b06397b29595b375b354b397838073507353b896b787b392b351b3b093b983745343b1
private theorem box14881_10_gram50_checked : box14881_10_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram50_run (by decide +kernel)

private def box14881_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram49_right.bind (run row14881Orientation.signs 32 0x64a996b786b794a6427682b56084b6536532648064a996b786b763756084b653653286b76375b6326532637565326375659292b032b096b7b675b253659292b032b0b25342b032b0b25332b0b295729592b0b295605292b096b76397b29595b375b397835073748194b053b8928587b395b392b3b093b983))).map Grid.toRows)
private def box14881_10_gram51_run0 : Option (Grid 12) := box14881_10_gram51_run0Rows.map Grid.ofRows
private theorem box14881_10_gram51_run0_eq : (box14881_10_gram49_right.bind (run row14881Orientation.signs 32 0x64a996b786b794a6427682b56084b6536532648064a996b786b763756084b653653286b76375b6326532637565326375659292b032b096b7b675b253659292b032b0b25342b032b0b25332b0b295729592b0b295605292b096b76397b29595b375b397835073748194b053b8928587b395b392b3b093b983)) = box14881_10_gram51_run0 := by decide +kernel

private def box14881_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram51_run0.bind (run row14881Orientation.signs 28 0x64a996b786b794a6427682b56084b6536532648064a996b786b763756084b653653286b76375b6326532637565326375659292b032b096b7))).map Grid.toRows)
private def box14881_10_gram51_run32 : Option (Grid 12) := box14881_10_gram51_run32Rows.map Grid.ofRows
private theorem box14881_10_gram51_run32_eq : (box14881_10_gram51_run0.bind (run row14881Orientation.signs 28 0x64a996b786b794a6427682b56084b6536532648064a996b786b763756084b653653286b76375b6326532637565326375659292b032b096b7)) = box14881_10_gram51_run32 := by decide +kernel

private theorem box14881_10_gram51_run : box14881_10_gram49_right.bind (run row14881Orientation.signs 60 0x64a996b786b794a6427682b56084b6536532648064a996b786b763756084b653653286b76375b6326532637565326375659292b032b096b7b675b253659292b032b0b25342b032b0b25332b0b295729592b0b295605292b096b76397b29595b375b397835073748194b053b8928587b395b392b3b093b983) = box14881_10_gram51_run32 :=
  run_from_eq row14881Orientation.signs 32 28 0x64a996b786b794a6427682b56084b6536532648064a996b786b763756084b653653286b76375b6326532637565326375659292b032b096b7b675b253659292b032b0b25342b032b0b25332b0b295729592b0b295605292b096b76397b29595b375b397835073748194b053b8928587b395b392b3b093b983 box14881_10_gram51_run0_eq (box14881_10_gram51_run32_eq)

private def box14881_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram51_run32 0 0 1 11 (123709333544022) false).map Grid.toRows)
private def box14881_10_gram51_left : Option (Grid 12) := box14881_10_gram51_leftRows.map Grid.ofRows
private theorem box14881_10_gram51_left_eq : splitChild? row14881Orientation.signs box14881_10_gram51_run32 0 0 1 11 (123709333544022) false = box14881_10_gram51_left := by decide +kernel

private def box14881_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_10_gram51_run32 0 0 1 11 (123709333544022) true).map Grid.toRows)
private def box14881_10_gram51_right : Option (Grid 12) := box14881_10_gram51_rightRows.map Grid.ofRows
private theorem box14881_10_gram51_right_eq : splitChild? row14881Orientation.signs box14881_10_gram51_run32 0 0 1 11 (123709333544022) true = box14881_10_gram51_right := by decide +kernel

private def box14881_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram51_left.bind (run row14881Orientation.signs 10 0x421040b994a621b496a4426343b142b164802180))).map Grid.toRows)
private def box14881_10_gram52_run0 : Option (Grid 12) := box14881_10_gram52_run0Rows.map Grid.ofRows
private theorem box14881_10_gram52_run0_eq : (box14881_10_gram51_left.bind (run row14881Orientation.signs 10 0x421040b994a621b496a4426343b142b164802180)) = box14881_10_gram52_run0 := by decide +kernel

private theorem box14881_10_gram52_run : box14881_10_gram51_left.bind (run row14881Orientation.signs 10 0x421040b994a621b496a4426343b142b164802180) = box14881_10_gram52_run0 :=
  box14881_10_gram52_run0_eq

def box14881_10_gram52 : Tree 12 := .close 10 0x421040b994a621b496a4426343b142b164802180
private theorem box14881_10_gram52_checked : box14881_10_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box14881_10_gram52_run (by decide +kernel)

private def box14881_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram51_right.bind (run row14881Orientation.signs 7 0x40b994a696a494b343b1b0416480))).map Grid.toRows)
private def box14881_10_gram53_run0 : Option (Grid 12) := box14881_10_gram53_run0Rows.map Grid.ofRows
private theorem box14881_10_gram53_run0_eq : (box14881_10_gram51_right.bind (run row14881Orientation.signs 7 0x40b994a696a494b343b1b0416480)) = box14881_10_gram53_run0 := by decide +kernel

private theorem box14881_10_gram53_run : box14881_10_gram51_right.bind (run row14881Orientation.signs 7 0x40b994a696a494b343b1b0416480) = box14881_10_gram53_run0 :=
  box14881_10_gram53_run0_eq

def box14881_10_gram53 : Tree 12 := .close 7 0x40b994a696a494b343b1b0416480
private theorem box14881_10_gram53_checked : box14881_10_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram53_run (by decide +kernel)

def box14881_10_gram51 : Tree 12 := .split 60 0x64a996b786b794a6427682b56084b6536532648064a996b786b763756084b653653286b76375b6326532637565326375659292b032b096b7b675b253659292b032b0b25342b032b0b25332b0b295729592b0b295605292b096b76397b29595b375b397835073748194b053b8928587b395b392b3b093b983 1 11 (123709333544022) box14881_10_gram52 box14881_10_gram53
private theorem box14881_10_gram51_checked : box14881_10_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram51_run box14881_10_gram51_left_eq box14881_10_gram51_right_eq box14881_10_gram52_checked box14881_10_gram53_checked

def box14881_10_gram49 : Tree 12 := .split 2 0x74b154b1 3 11 (-76492751519579) box14881_10_gram50 box14881_10_gram51
private theorem box14881_10_gram49_checked : box14881_10_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram49_run box14881_10_gram49_left_eq box14881_10_gram49_right_eq box14881_10_gram50_checked box14881_10_gram51_checked

private def box14881_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram48_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653264a996b76375b653653232b06375653263b7b692659292b096b7b25332b0b25394b032b09480b29592b054b343b140b1b031))).map Grid.toRows)
private def box14881_10_gram54_run0 : Option (Grid 12) := box14881_10_gram54_run0Rows.map Grid.ofRows
private theorem box14881_10_gram54_run0_eq : (box14881_10_gram48_right.bind (run row14881Orientation.signs 32 0x64a996b794a6967596a4b6536453653264a996b76375b653653232b06375653263b7b692659292b096b7b25332b0b25394b032b09480b29592b054b343b140b1b031)) = box14881_10_gram54_run0 := by decide +kernel

private def box14881_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram54_run0.bind (run row14881Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box14881_10_gram54_run32 : Option (Grid 12) := box14881_10_gram54_run32Rows.map Grid.ofRows
private theorem box14881_10_gram54_run32_eq : (box14881_10_gram54_run0.bind (run row14881Orientation.signs 1 0x64a9)) = box14881_10_gram54_run32 := by decide +kernel

private theorem box14881_10_gram54_run : box14881_10_gram48_right.bind (run row14881Orientation.signs 33 0x64a996b794a6967596a4b6536453653264a996b76375b653653232b06375653263b7b692659292b096b7b25332b0b25394b032b09480b29592b054b343b140b1b031) = box14881_10_gram54_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x64a996b794a6967596a4b6536453653264a996b76375b653653232b06375653263b7b692659292b096b7b25332b0b25394b032b09480b29592b054b343b140b1b031 box14881_10_gram54_run0_eq (box14881_10_gram54_run32_eq)

def box14881_10_gram54 : Tree 12 := .close 33 0x64a996b794a6967596a4b6536453653264a996b76375b653653232b06375653263b7b692659292b096b7b25332b0b25394b032b09480b29592b054b343b140b1b031
private theorem box14881_10_gram54_checked : box14881_10_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram54_run (by decide +kernel)

def box14881_10_gram48 : Tree 12 := .split 9 0x95b351b3978353b8928587b395b392b3b983 1 11 (128030435334006) box14881_10_gram49 box14881_10_gram54
private theorem box14881_10_gram48_checked : box14881_10_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram48_run box14881_10_gram48_left_eq box14881_10_gram48_right_eq box14881_10_gram49_checked box14881_10_gram54_checked

private def box14881_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram47_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b25332b075b853b896b7b097b387b295b67587b395b392b39783658292b075b886b7b6976397b097b387b295928587b395b3978395b853b7b39797b387b3b083b973))).map Grid.toRows)
private def box14881_10_gram55_run0 : Option (Grid 12) := box14881_10_gram55_run0Rows.map Grid.ofRows
private theorem box14881_10_gram55_run0_eq : (box14881_10_gram47_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b25332b075b853b896b7b097b387b295b67587b395b392b39783658292b075b886b7b6976397b097b387b295928587b395b3978395b853b7b39797b387b3b083b973)) = box14881_10_gram55_run0 := by decide +kernel

private def box14881_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram55_run0.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b253))).map Grid.toRows)
private def box14881_10_gram55_run32 : Option (Grid 12) := box14881_10_gram55_run32Rows.map Grid.ofRows
private theorem box14881_10_gram55_run32_eq : (box14881_10_gram55_run0.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b253)) = box14881_10_gram55_run32 := by decide +kernel

private def box14881_10_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_10_gram55_run32.bind (run row14881Orientation.signs 17 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b675))).map Grid.toRows)
private def box14881_10_gram55_run64 : Option (Grid 12) := box14881_10_gram55_run64Rows.map Grid.ofRows
private theorem box14881_10_gram55_run64_eq : (box14881_10_gram55_run32.bind (run row14881Orientation.signs 17 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b675)) = box14881_10_gram55_run64 := by decide +kernel

private theorem box14881_10_gram55_run : box14881_10_gram47_right.bind (run row14881Orientation.signs 81 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b25332b075b853b896b7b097b387b295b67587b395b392b39783658292b075b886b7b6976397b097b387b295928587b395b3978395b853b7b39797b387b3b083b973) = box14881_10_gram55_run64 :=
  run_from_eq row14881Orientation.signs 32 49 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b25332b075b853b896b7b097b387b295b67587b395b392b39783658292b075b886b7b6976397b097b387b295928587b395b3978395b853b7b39797b387b3b083b973 box14881_10_gram55_run0_eq (run_from_eq row14881Orientation.signs 32 17 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b253 box14881_10_gram55_run32_eq (box14881_10_gram55_run64_eq))

def box14881_10_gram55 : Tree 12 := .close 81 0x864064a996b786b794a6b67596756052b632653232b0648064a975b896b786b7b67596756375608487b395b395735073b653b253653294b032b0648075b853b886b7b097b387b67563759783b253b6926592605292b032b087b392b395735073b25332b075b853b896b7b097b387b295b67587b395b392b39783658292b075b886b7b6976397b097b387b295928587b395b3978395b853b7b39797b387b3b083b973
private theorem box14881_10_gram55_checked : box14881_10_gram55.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box14881_10_gram55_run (by decide +kernel)

def box14881_10_gram47 : Tree 12 := .split 1 0xb041 3 11 (-71035712966640) box14881_10_gram48 box14881_10_gram55
private theorem box14881_10_gram47_checked : box14881_10_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram47_run box14881_10_gram47_left_eq box14881_10_gram47_right_eq box14881_10_gram48_checked box14881_10_gram55_checked

def box14881_10_gram37 : Tree 12 := .split 0 0x0 1 11 (119388231754039) box14881_10_gram38 box14881_10_gram47
private theorem box14881_10_gram37_checked : box14881_10_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box14881_10_gram37_run box14881_10_gram37_left_eq box14881_10_gram37_right_eq box14881_10_gram38_checked box14881_10_gram47_checked

def box14881_10_gram17 : Tree 12 := .split 0 0x0 3 11 (-81949790072517) box14881_10_gram18 box14881_10_gram37
theorem box14881_10_gram17_checked : box14881_10_gram17.checkToFrom row14881Orientation.signs (fun _ => false) box14881_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box14881_10_gram17_run box14881_10_gram17_left_eq box14881_10_gram17_right_eq box14881_10_gram18_checked box14881_10_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
