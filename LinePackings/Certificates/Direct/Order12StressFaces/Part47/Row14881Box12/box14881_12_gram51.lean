module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram29_right.bind (run row14881Orientation.signs 8 0xb0979783b39787b39783b39787b3b973))).map Grid.toRows)
private def box14881_12_gram51_run0 : Option (Grid 12) := box14881_12_gram51_run0Rows.map Grid.ofRows
private theorem box14881_12_gram51_run0_eq : (box14881_12_gram29_right.bind (run row14881Orientation.signs 8 0xb0979783b39787b39783b39787b3b973)) = box14881_12_gram51_run0 := by decide +kernel

private theorem box14881_12_gram51_run : box14881_12_gram29_right.bind (run row14881Orientation.signs 8 0xb0979783b39787b39783b39787b3b973) = box14881_12_gram51_run0 :=
  box14881_12_gram51_run0_eq

private def box14881_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram51_run0 0 0 1 11 (116017651456868) false).map Grid.toRows)
private def box14881_12_gram51_left : Option (Grid 12) := box14881_12_gram51_leftRows.map Grid.ofRows
private theorem box14881_12_gram51_left_eq : splitChild? row14881Orientation.signs box14881_12_gram51_run0 0 0 1 11 (116017651456868) false = box14881_12_gram51_left := by decide +kernel

private def box14881_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram51_run0 0 0 1 11 (116017651456868) true).map Grid.toRows)
private def box14881_12_gram51_right : Option (Grid 12) := box14881_12_gram51_rightRows.map Grid.ofRows
private theorem box14881_12_gram51_right_eq : splitChild? row14881Orientation.signs box14881_12_gram51_run0 0 0 1 11 (116017651456868) true = box14881_12_gram51_right := by decide +kernel

private theorem box14881_12_gram52_run : box14881_12_gram51_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram51_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram51_left

private def box14881_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram51_left 0 0 1 11 (108576734848137) false).map Grid.toRows)
private def box14881_12_gram52_left : Option (Grid 12) := box14881_12_gram52_leftRows.map Grid.ofRows
private theorem box14881_12_gram52_left_eq : splitChild? row14881Orientation.signs box14881_12_gram51_left 0 0 1 11 (108576734848137) false = box14881_12_gram52_left := by decide +kernel

private def box14881_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram51_left 0 0 1 11 (108576734848137) true).map Grid.toRows)
private def box14881_12_gram52_right : Option (Grid 12) := box14881_12_gram52_rightRows.map Grid.ofRows
private theorem box14881_12_gram52_right_eq : splitChild? row14881Orientation.signs box14881_12_gram51_left 0 0 1 11 (108576734848137) true = box14881_12_gram52_right := by decide +kernel

private def box14881_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram52_left.bind (run row14881Orientation.signs 1 0xb931))).map Grid.toRows)
private def box14881_12_gram53_run0 : Option (Grid 12) := box14881_12_gram53_run0Rows.map Grid.ofRows
private theorem box14881_12_gram53_run0_eq : (box14881_12_gram52_left.bind (run row14881Orientation.signs 1 0xb931)) = box14881_12_gram53_run0 := by decide +kernel

private theorem box14881_12_gram53_run : box14881_12_gram52_left.bind (run row14881Orientation.signs 1 0xb931) = box14881_12_gram53_run0 :=
  box14881_12_gram53_run0_eq

def box14881_12_gram53 : Tree 12 := .close 1 0xb931
private theorem box14881_12_gram53_checked : box14881_12_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram53_run (by decide +kernel)

private theorem box14881_12_gram54_run : box14881_12_gram52_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram52_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram52_right

private def box14881_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram52_right 0 0 3 11 (-70841687494396) false).map Grid.toRows)
private def box14881_12_gram54_left : Option (Grid 12) := box14881_12_gram54_leftRows.map Grid.ofRows
private theorem box14881_12_gram54_left_eq : splitChild? row14881Orientation.signs box14881_12_gram52_right 0 0 3 11 (-70841687494396) false = box14881_12_gram54_left := by decide +kernel

private def box14881_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram52_right 0 0 3 11 (-70841687494396) true).map Grid.toRows)
private def box14881_12_gram54_right : Option (Grid 12) := box14881_12_gram54_rightRows.map Grid.ofRows
private theorem box14881_12_gram54_right_eq : splitChild? row14881Orientation.signs box14881_12_gram52_right 0 0 3 11 (-70841687494396) true = box14881_12_gram54_right := by decide +kernel

private def box14881_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram54_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box14881_12_gram55_run0 : Option (Grid 12) := box14881_12_gram55_run0Rows.map Grid.ofRows
private theorem box14881_12_gram55_run0_eq : (box14881_12_gram54_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_12_gram55_run0 := by decide +kernel

private theorem box14881_12_gram55_run : box14881_12_gram54_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_12_gram55_run0 :=
  box14881_12_gram55_run0_eq

private def box14881_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram55_run0 0 0 1 11 (112297193152502) false).map Grid.toRows)
private def box14881_12_gram55_left : Option (Grid 12) := box14881_12_gram55_leftRows.map Grid.ofRows
private theorem box14881_12_gram55_left_eq : splitChild? row14881Orientation.signs box14881_12_gram55_run0 0 0 1 11 (112297193152502) false = box14881_12_gram55_left := by decide +kernel

private def box14881_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram55_run0 0 0 1 11 (112297193152502) true).map Grid.toRows)
private def box14881_12_gram55_right : Option (Grid 12) := box14881_12_gram55_rightRows.map Grid.ofRows
private theorem box14881_12_gram55_right_eq : splitChild? row14881Orientation.signs box14881_12_gram55_run0 0 0 1 11 (112297193152502) true = box14881_12_gram55_right := by decide +kernel

private def box14881_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram55_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_12_gram56_run0 : Option (Grid 12) := box14881_12_gram56_run0Rows.map Grid.ofRows
private theorem box14881_12_gram56_run0_eq : (box14881_12_gram55_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_12_gram56_run0 := by decide +kernel

private theorem box14881_12_gram56_run : box14881_12_gram55_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_12_gram56_run0 :=
  box14881_12_gram56_run0_eq

def box14881_12_gram56 : Tree 12 := .close 2 0xb081b031
private theorem box14881_12_gram56_checked : box14881_12_gram56.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram56_run (by decide +kernel)

private def box14881_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram55_right.bind (run row14881Orientation.signs 6 0x54b1408151b884b174b1b081))).map Grid.toRows)
private def box14881_12_gram57_run0 : Option (Grid 12) := box14881_12_gram57_run0Rows.map Grid.ofRows
private theorem box14881_12_gram57_run0_eq : (box14881_12_gram55_right.bind (run row14881Orientation.signs 6 0x54b1408151b884b174b1b081)) = box14881_12_gram57_run0 := by decide +kernel

private theorem box14881_12_gram57_run : box14881_12_gram55_right.bind (run row14881Orientation.signs 6 0x54b1408151b884b174b1b081) = box14881_12_gram57_run0 :=
  box14881_12_gram57_run0_eq

private def box14881_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram57_run0 0 0 3 11 (-73786266072710) false).map Grid.toRows)
private def box14881_12_gram57_left : Option (Grid 12) := box14881_12_gram57_leftRows.map Grid.ofRows
private theorem box14881_12_gram57_left_eq : splitChild? row14881Orientation.signs box14881_12_gram57_run0 0 0 3 11 (-73786266072710) false = box14881_12_gram57_left := by decide +kernel

private def box14881_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram57_run0 0 0 3 11 (-73786266072710) true).map Grid.toRows)
private def box14881_12_gram57_right : Option (Grid 12) := box14881_12_gram57_rightRows.map Grid.ofRows
private theorem box14881_12_gram57_right_eq : splitChild? row14881Orientation.signs box14881_12_gram57_run0 0 0 3 11 (-73786266072710) true = box14881_12_gram57_right := by decide +kernel

private def box14881_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram57_left.bind (run row14881Orientation.signs 32 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b042b032b096b77295b675b2536592605292b032b096b76397b29595b375b354b397835073748194b092b053b8b295928587b395b392b3b983b07343b1))).map Grid.toRows)
private def box14881_12_gram58_run0 : Option (Grid 12) := box14881_12_gram58_run0Rows.map Grid.ofRows
private theorem box14881_12_gram58_run0_eq : (box14881_12_gram57_left.bind (run row14881Orientation.signs 32 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b042b032b096b77295b675b2536592605292b032b096b76397b29595b375b354b397835073748194b092b053b8b295928587b395b392b3b983b07343b1)) = box14881_12_gram58_run0 := by decide +kernel

private def box14881_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram58_run0.bind (run row14881Orientation.signs 32 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253))).map Grid.toRows)
private def box14881_12_gram58_run32 : Option (Grid 12) := box14881_12_gram58_run32Rows.map Grid.ofRows
private theorem box14881_12_gram58_run32_eq : (box14881_12_gram58_run0.bind (run row14881Orientation.signs 32 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253)) = box14881_12_gram58_run32 := by decide +kernel

private def box14881_12_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram58_run32.bind (run row14881Orientation.signs 5 0x84b38462436242b18461))).map Grid.toRows)
private def box14881_12_gram58_run64 : Option (Grid 12) := box14881_12_gram58_run64Rows.map Grid.ofRows
private theorem box14881_12_gram58_run64_eq : (box14881_12_gram58_run32.bind (run row14881Orientation.signs 5 0x84b38462436242b18461)) = box14881_12_gram58_run64 := by decide +kernel

private theorem box14881_12_gram58_run : box14881_12_gram57_left.bind (run row14881Orientation.signs 69 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b042b032b096b77295b675b2536592605292b032b096b76397b29595b375b354b397835073748194b092b053b8b295928587b395b392b3b983b07343b1) = box14881_12_gram58_run64 :=
  run_from_eq row14881Orientation.signs 32 37 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b042b032b096b77295b675b2536592605292b032b096b76397b29595b375b354b397835073748194b092b053b8b295928587b395b392b3b983b07343b1 box14881_12_gram58_run0_eq (run_from_eq row14881Orientation.signs 32 5 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253 box14881_12_gram58_run32_eq (box14881_12_gram58_run64_eq))

def box14881_12_gram58 : Tree 12 := .close 69 0x84b38462436242b1846186416180218086a964a996b786b794a6427682b5b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b042b032b096b77295b675b2536592605292b032b096b76397b29595b375b354b397835073748194b092b053b8b295928587b395b392b3b983b07343b1
private theorem box14881_12_gram58_checked : box14881_12_gram58.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram58_run (by decide +kernel)

private def box14881_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram57_right.bind (run row14881Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box14881_12_gram59_run0 : Option (Grid 12) := box14881_12_gram59_run0Rows.map Grid.ofRows
private theorem box14881_12_gram59_run0_eq : (box14881_12_gram57_right.bind (run row14881Orientation.signs 2 0x30b1b031)) = box14881_12_gram59_run0 := by decide +kernel

private theorem box14881_12_gram59_run : box14881_12_gram57_right.bind (run row14881Orientation.signs 2 0x30b1b031) = box14881_12_gram59_run0 :=
  box14881_12_gram59_run0_eq

def box14881_12_gram59 : Tree 12 := .close 2 0x30b1b031
private theorem box14881_12_gram59_checked : box14881_12_gram59.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram59_run (by decide +kernel)

def box14881_12_gram57 : Tree 12 := .split 6 0x54b1408151b884b174b1b081 3 11 (-73786266072710) box14881_12_gram58 box14881_12_gram59
private theorem box14881_12_gram57_checked : box14881_12_gram57.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram57_run box14881_12_gram57_left_eq box14881_12_gram57_right_eq box14881_12_gram58_checked box14881_12_gram59_checked

def box14881_12_gram55 : Tree 12 := .split 1 0x53b8 1 11 (112297193152502) box14881_12_gram56 box14881_12_gram57
private theorem box14881_12_gram55_checked : box14881_12_gram55.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram55_run box14881_12_gram55_left_eq box14881_12_gram55_right_eq box14881_12_gram56_checked box14881_12_gram57_checked

private def box14881_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram54_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031))).map Grid.toRows)
private def box14881_12_gram60_run0 : Option (Grid 12) := box14881_12_gram60_run0Rows.map Grid.ofRows
private theorem box14881_12_gram60_run0_eq : (box14881_12_gram54_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031)) = box14881_12_gram60_run0 := by decide +kernel

private theorem box14881_12_gram60_run : box14881_12_gram54_right.bind (run row14881Orientation.signs 4 0x807380b170b1b031) = box14881_12_gram60_run0 :=
  box14881_12_gram60_run0_eq

def box14881_12_gram60 : Tree 12 := .close 4 0x807380b170b1b031
private theorem box14881_12_gram60_checked : box14881_12_gram60.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram60_run (by decide +kernel)

def box14881_12_gram54 : Tree 12 := .split 0 0x0 3 11 (-70841687494396) box14881_12_gram55 box14881_12_gram60
private theorem box14881_12_gram54_checked : box14881_12_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram54_run box14881_12_gram54_left_eq box14881_12_gram54_right_eq box14881_12_gram55_checked box14881_12_gram60_checked

def box14881_12_gram52 : Tree 12 := .split 0 0x0 1 11 (108576734848137) box14881_12_gram53 box14881_12_gram54
private theorem box14881_12_gram52_checked : box14881_12_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram52_run box14881_12_gram52_left_eq box14881_12_gram52_right_eq box14881_12_gram53_checked box14881_12_gram54_checked

private theorem box14881_12_gram61_run : box14881_12_gram51_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram51_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram51_right

private def box14881_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram51_right 0 0 1 11 (123458568065599) false).map Grid.toRows)
private def box14881_12_gram61_left : Option (Grid 12) := box14881_12_gram61_leftRows.map Grid.ofRows
private theorem box14881_12_gram61_left_eq : splitChild? row14881Orientation.signs box14881_12_gram51_right 0 0 1 11 (123458568065599) false = box14881_12_gram61_left := by decide +kernel

private def box14881_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram51_right 0 0 1 11 (123458568065599) true).map Grid.toRows)
private def box14881_12_gram61_right : Option (Grid 12) := box14881_12_gram61_rightRows.map Grid.ofRows
private theorem box14881_12_gram61_right_eq : splitChild? row14881Orientation.signs box14881_12_gram51_right 0 0 1 11 (123458568065599) true = box14881_12_gram61_right := by decide +kernel

private def box14881_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram61_left.bind (run row14881Orientation.signs 2 0x54b151b8))).map Grid.toRows)
private def box14881_12_gram62_run0 : Option (Grid 12) := box14881_12_gram62_run0Rows.map Grid.ofRows
private theorem box14881_12_gram62_run0_eq : (box14881_12_gram61_left.bind (run row14881Orientation.signs 2 0x54b151b8)) = box14881_12_gram62_run0 := by decide +kernel

private theorem box14881_12_gram62_run : box14881_12_gram61_left.bind (run row14881Orientation.signs 2 0x54b151b8) = box14881_12_gram62_run0 :=
  box14881_12_gram62_run0_eq

private def box14881_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram62_run0 0 0 3 11 (-70841687494396) false).map Grid.toRows)
private def box14881_12_gram62_left : Option (Grid 12) := box14881_12_gram62_leftRows.map Grid.ofRows
private theorem box14881_12_gram62_left_eq : splitChild? row14881Orientation.signs box14881_12_gram62_run0 0 0 3 11 (-70841687494396) false = box14881_12_gram62_left := by decide +kernel

private def box14881_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram62_run0 0 0 3 11 (-70841687494396) true).map Grid.toRows)
private def box14881_12_gram62_right : Option (Grid 12) := box14881_12_gram62_rightRows.map Grid.ofRows
private theorem box14881_12_gram62_right_eq : splitChild? row14881Orientation.signs box14881_12_gram62_run0 0 0 3 11 (-70841687494396) true = box14881_12_gram62_right := by decide +kernel

private def box14881_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram62_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box14881_12_gram63_run0 : Option (Grid 12) := box14881_12_gram63_run0Rows.map Grid.ofRows
private theorem box14881_12_gram63_run0_eq : (box14881_12_gram62_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_12_gram63_run0 := by decide +kernel

private theorem box14881_12_gram63_run : box14881_12_gram62_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_12_gram63_run0 :=
  box14881_12_gram63_run0_eq

private def box14881_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram63_run0 0 0 1 11 (119738109761233) false).map Grid.toRows)
private def box14881_12_gram63_left : Option (Grid 12) := box14881_12_gram63_leftRows.map Grid.ofRows
private theorem box14881_12_gram63_left_eq : splitChild? row14881Orientation.signs box14881_12_gram63_run0 0 0 1 11 (119738109761233) false = box14881_12_gram63_left := by decide +kernel

private def box14881_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram63_run0 0 0 1 11 (119738109761233) true).map Grid.toRows)
private def box14881_12_gram63_right : Option (Grid 12) := box14881_12_gram63_rightRows.map Grid.ofRows
private theorem box14881_12_gram63_right_eq : splitChild? row14881Orientation.signs box14881_12_gram63_run0 0 0 1 11 (119738109761233) true = box14881_12_gram63_right := by decide +kernel

private theorem box14881_12_gram64_run : box14881_12_gram63_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram63_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram63_left

private def box14881_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram63_left 0 0 3 11 (-73786266072710) false).map Grid.toRows)
private def box14881_12_gram64_left : Option (Grid 12) := box14881_12_gram64_leftRows.map Grid.ofRows
private theorem box14881_12_gram64_left_eq : splitChild? row14881Orientation.signs box14881_12_gram63_left 0 0 3 11 (-73786266072710) false = box14881_12_gram64_left := by decide +kernel

private def box14881_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram63_left 0 0 3 11 (-73786266072710) true).map Grid.toRows)
private def box14881_12_gram64_right : Option (Grid 12) := box14881_12_gram64_rightRows.map Grid.ofRows
private theorem box14881_12_gram64_right_eq : splitChild? row14881Orientation.signs box14881_12_gram63_left 0 0 3 11 (-73786266072710) true = box14881_12_gram64_right := by decide +kernel

private def box14881_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram64_left.bind (run row14881Orientation.signs 32 0x40b994a696a4645364a996b794a6b6756375b6536453653264a996b76375b653653232b06375b25365326375653232b06375b253659292b032b096b7b29592b06397b29595b375b354b3978394b092b053b8b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_12_gram65_run0 : Option (Grid 12) := box14881_12_gram65_run0Rows.map Grid.ofRows
private theorem box14881_12_gram65_run0_eq : (box14881_12_gram64_left.bind (run row14881Orientation.signs 32 0x40b994a696a4645364a996b794a6b6756375b6536453653264a996b76375b653653232b06375b25365326375653232b06375b253659292b032b096b7b29592b06397b29595b375b354b3978394b092b053b8b295928587b395b392b3b093b983b07343b1)) = box14881_12_gram65_run0 := by decide +kernel

private def box14881_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram65_run0.bind (run row14881Orientation.signs 18 0x40b994a696a4645364a996b794a6b6756375b6536453653264a996b76375b653653232b0))).map Grid.toRows)
private def box14881_12_gram65_run32 : Option (Grid 12) := box14881_12_gram65_run32Rows.map Grid.ofRows
private theorem box14881_12_gram65_run32_eq : (box14881_12_gram65_run0.bind (run row14881Orientation.signs 18 0x40b994a696a4645364a996b794a6b6756375b6536453653264a996b76375b653653232b0)) = box14881_12_gram65_run32 := by decide +kernel

private theorem box14881_12_gram65_run : box14881_12_gram64_left.bind (run row14881Orientation.signs 50 0x40b994a696a4645364a996b794a6b6756375b6536453653264a996b76375b653653232b06375b25365326375653232b06375b253659292b032b096b7b29592b06397b29595b375b354b3978394b092b053b8b295928587b395b392b3b093b983b07343b1) = box14881_12_gram65_run32 :=
  run_from_eq row14881Orientation.signs 32 18 0x40b994a696a4645364a996b794a6b6756375b6536453653264a996b76375b653653232b06375b25365326375653232b06375b253659292b032b096b7b29592b06397b29595b375b354b3978394b092b053b8b295928587b395b392b3b093b983b07343b1 box14881_12_gram65_run0_eq (box14881_12_gram65_run32_eq)

def box14881_12_gram65 : Tree 12 := .close 50 0x40b994a696a4645364a996b794a6b6756375b6536453653264a996b76375b653653232b06375b25365326375653232b06375b253659292b032b096b7b29592b06397b29595b375b354b3978394b092b053b8b295928587b395b392b3b093b983b07343b1
private theorem box14881_12_gram65_checked : box14881_12_gram65.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram65_run (by decide +kernel)

private def box14881_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram64_right.bind (run row14881Orientation.signs 32 0x63416431618043b964a996b786b794a6b675637561b460846453653264a996b786b7b6756375b653653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b295b6756592605294b092b06397b097b29595b354b39783507392b075b853b896b753b7b295928587b395b392b3b983b083b973b07343b1))).map Grid.toRows)
private def box14881_12_gram66_run0 : Option (Grid 12) := box14881_12_gram66_run0Rows.map Grid.ofRows
private theorem box14881_12_gram66_run0_eq : (box14881_12_gram64_right.bind (run row14881Orientation.signs 32 0x63416431618043b964a996b786b794a6b675637561b460846453653264a996b786b7b6756375b653653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b295b6756592605294b092b06397b097b29595b354b39783507392b075b853b896b753b7b295928587b395b392b3b983b083b973b07343b1)) = box14881_12_gram66_run0 := by decide +kernel

private def box14881_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram66_run0.bind (run row14881Orientation.signs 32 0x63416431618043b964a996b786b794a6b675637561b460846453653264a996b786b7b6756375b653653232b06375b253653232b06375b253653232b06375b253))).map Grid.toRows)
private def box14881_12_gram66_run32 : Option (Grid 12) := box14881_12_gram66_run32Rows.map Grid.ofRows
private theorem box14881_12_gram66_run32_eq : (box14881_12_gram66_run0.bind (run row14881Orientation.signs 32 0x63416431618043b964a996b786b794a6b675637561b460846453653264a996b786b7b6756375b653653232b06375b253653232b06375b253653232b06375b253)) = box14881_12_gram66_run32 := by decide +kernel

private theorem box14881_12_gram66_run : box14881_12_gram64_right.bind (run row14881Orientation.signs 64 0x63416431618043b964a996b786b794a6b675637561b460846453653264a996b786b7b6756375b653653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b295b6756592605294b092b06397b097b29595b354b39783507392b075b853b896b753b7b295928587b395b392b3b983b083b973b07343b1) = box14881_12_gram66_run32 :=
  run_from_eq row14881Orientation.signs 32 32 0x63416431618043b964a996b786b794a6b675637561b460846453653264a996b786b7b6756375b653653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b295b6756592605294b092b06397b097b29595b354b39783507392b075b853b896b753b7b295928587b395b392b3b983b083b973b07343b1 box14881_12_gram66_run0_eq (box14881_12_gram66_run32_eq)

def box14881_12_gram66 : Tree 12 := .close 64 0x63416431618043b964a996b786b794a6b675637561b460846453653264a996b786b7b6756375b653653232b06375b253653232b06375b253653232b06375b253659292b032b096b7b295b6756592605294b092b06397b097b29595b354b39783507392b075b853b896b753b7b295928587b395b392b3b983b083b973b07343b1
private theorem box14881_12_gram66_checked : box14881_12_gram66.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram64_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram66_run (by decide +kernel)

def box14881_12_gram64 : Tree 12 := .split 0 0x0 3 11 (-73786266072710) box14881_12_gram65 box14881_12_gram66
private theorem box14881_12_gram64_checked : box14881_12_gram64.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram63_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram64_run box14881_12_gram64_left_eq box14881_12_gram64_right_eq box14881_12_gram65_checked box14881_12_gram66_checked

private def box14881_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram63_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_12_gram67_run0 : Option (Grid 12) := box14881_12_gram67_run0Rows.map Grid.ofRows
private theorem box14881_12_gram67_run0_eq : (box14881_12_gram63_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_12_gram67_run0 := by decide +kernel

private theorem box14881_12_gram67_run : box14881_12_gram63_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_12_gram67_run0 :=
  box14881_12_gram67_run0_eq

private def box14881_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram67_run0 0 0 3 11 (-73786266072710) false).map Grid.toRows)
private def box14881_12_gram67_left : Option (Grid 12) := box14881_12_gram67_leftRows.map Grid.ofRows
private theorem box14881_12_gram67_left_eq : splitChild? row14881Orientation.signs box14881_12_gram67_run0 0 0 3 11 (-73786266072710) false = box14881_12_gram67_left := by decide +kernel

private def box14881_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram67_run0 0 0 3 11 (-73786266072710) true).map Grid.toRows)
private def box14881_12_gram67_right : Option (Grid 12) := box14881_12_gram67_rightRows.map Grid.ofRows
private theorem box14881_12_gram67_right_eq : splitChild? row14881Orientation.signs box14881_12_gram67_run0 0 0 3 11 (-73786266072710) true = box14881_12_gram67_right := by decide +kernel

private def box14881_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram67_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653232b06375b253653232b06375b253659292b032b096b7b25332b06397b295b67595b375b354b39783658292b053b886b7b295928587b395b394b392b3b98343b1b031))).map Grid.toRows)
private def box14881_12_gram68_run0 : Option (Grid 12) := box14881_12_gram68_run0Rows.map Grid.ofRows
private theorem box14881_12_gram68_run0_eq : (box14881_12_gram67_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653232b06375b253653232b06375b253659292b032b096b7b25332b06397b295b67595b375b354b39783658292b053b886b7b295928587b395b394b392b3b98343b1b031)) = box14881_12_gram68_run0 := by decide +kernel

private def box14881_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram68_run0.bind (run row14881Orientation.signs 17 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653232b0))).map Grid.toRows)
private def box14881_12_gram68_run32 : Option (Grid 12) := box14881_12_gram68_run32Rows.map Grid.ofRows
private theorem box14881_12_gram68_run32_eq : (box14881_12_gram68_run0.bind (run row14881Orientation.signs 17 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653232b0)) = box14881_12_gram68_run32 := by decide +kernel

private theorem box14881_12_gram68_run : box14881_12_gram67_left.bind (run row14881Orientation.signs 49 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653232b06375b253653232b06375b253659292b032b096b7b25332b06397b295b67595b375b354b39783658292b053b886b7b295928587b395b394b392b3b98343b1b031) = box14881_12_gram68_run32 :=
  run_from_eq row14881Orientation.signs 32 17 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653232b06375b253653232b06375b253659292b032b096b7b25332b06397b295b67595b375b354b39783658292b053b886b7b295928587b395b394b392b3b98343b1b031 box14881_12_gram68_run0_eq (box14881_12_gram68_run32_eq)

def box14881_12_gram68 : Tree 12 := .close 49 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653232b06375b253653232b06375b253659292b032b096b7b25332b06397b295b67595b375b354b39783658292b053b886b7b295928587b395b394b392b3b98343b1b031
private theorem box14881_12_gram68_checked : box14881_12_gram68.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram68_run (by decide +kernel)

private def box14881_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram67_right.bind (run row14881Orientation.signs 32 0xb1646453618064a996b786b794a6b675637561b46084b6536453653264a996b786b76375b653653232b0b6756375b253653232b06375b253659292b032b096b7b253605232b0b295b67595b354b397835073658292b075b853b886b753b76397b295928587b395b394b392b3b983b973b07343b1))).map Grid.toRows)
private def box14881_12_gram69_run0 : Option (Grid 12) := box14881_12_gram69_run0Rows.map Grid.ofRows
private theorem box14881_12_gram69_run0_eq : (box14881_12_gram67_right.bind (run row14881Orientation.signs 32 0xb1646453618064a996b786b794a6b675637561b46084b6536453653264a996b786b76375b653653232b0b6756375b253653232b06375b253659292b032b096b7b253605232b0b295b67595b354b397835073658292b075b853b886b753b76397b295928587b395b394b392b3b983b973b07343b1)) = box14881_12_gram69_run0 := by decide +kernel

private def box14881_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram69_run0.bind (run row14881Orientation.signs 26 0xb1646453618064a996b786b794a6b675637561b46084b6536453653264a996b786b76375b653653232b0b6756375b253653232b0))).map Grid.toRows)
private def box14881_12_gram69_run32 : Option (Grid 12) := box14881_12_gram69_run32Rows.map Grid.ofRows
private theorem box14881_12_gram69_run32_eq : (box14881_12_gram69_run0.bind (run row14881Orientation.signs 26 0xb1646453618064a996b786b794a6b675637561b46084b6536453653264a996b786b76375b653653232b0b6756375b253653232b0)) = box14881_12_gram69_run32 := by decide +kernel

private theorem box14881_12_gram69_run : box14881_12_gram67_right.bind (run row14881Orientation.signs 58 0xb1646453618064a996b786b794a6b675637561b46084b6536453653264a996b786b76375b653653232b0b6756375b253653232b06375b253659292b032b096b7b253605232b0b295b67595b354b397835073658292b075b853b886b753b76397b295928587b395b394b392b3b983b973b07343b1) = box14881_12_gram69_run32 :=
  run_from_eq row14881Orientation.signs 32 26 0xb1646453618064a996b786b794a6b675637561b46084b6536453653264a996b786b76375b653653232b0b6756375b253653232b06375b253659292b032b096b7b253605232b0b295b67595b354b397835073658292b075b853b886b753b76397b295928587b395b394b392b3b983b973b07343b1 box14881_12_gram69_run0_eq (box14881_12_gram69_run32_eq)

def box14881_12_gram69 : Tree 12 := .close 58 0xb1646453618064a996b786b794a6b675637561b46084b6536453653264a996b786b76375b653653232b0b6756375b253653232b06375b253659292b032b096b7b253605232b0b295b67595b354b397835073658292b075b853b886b753b76397b295928587b395b394b392b3b983b973b07343b1
private theorem box14881_12_gram69_checked : box14881_12_gram69.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram69_run (by decide +kernel)

def box14881_12_gram67 : Tree 12 := .split 1 0xb041 3 11 (-73786266072710) box14881_12_gram68 box14881_12_gram69
private theorem box14881_12_gram67_checked : box14881_12_gram67.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram67_run box14881_12_gram67_left_eq box14881_12_gram67_right_eq box14881_12_gram68_checked box14881_12_gram69_checked

def box14881_12_gram63 : Tree 12 := .split 1 0x53b8 1 11 (119738109761233) box14881_12_gram64 box14881_12_gram67
private theorem box14881_12_gram63_checked : box14881_12_gram63.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram63_run box14881_12_gram63_left_eq box14881_12_gram63_right_eq box14881_12_gram64_checked box14881_12_gram67_checked

private def box14881_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram62_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_12_gram70_run0 : Option (Grid 12) := box14881_12_gram70_run0Rows.map Grid.ofRows
private theorem box14881_12_gram70_run0_eq : (box14881_12_gram62_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_12_gram70_run0 := by decide +kernel

private theorem box14881_12_gram70_run : box14881_12_gram62_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_12_gram70_run0 :=
  box14881_12_gram70_run0_eq

def box14881_12_gram70 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_12_gram70_checked : box14881_12_gram70.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram70_run (by decide +kernel)

def box14881_12_gram62 : Tree 12 := .split 2 0x54b151b8 3 11 (-70841687494396) box14881_12_gram63 box14881_12_gram70
private theorem box14881_12_gram62_checked : box14881_12_gram62.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram62_run box14881_12_gram62_left_eq box14881_12_gram62_right_eq box14881_12_gram63_checked box14881_12_gram70_checked

private def box14881_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram61_right.bind (run row14881Orientation.signs 3 0x54b151b8b041))).map Grid.toRows)
private def box14881_12_gram71_run0 : Option (Grid 12) := box14881_12_gram71_run0Rows.map Grid.ofRows
private theorem box14881_12_gram71_run0_eq : (box14881_12_gram61_right.bind (run row14881Orientation.signs 3 0x54b151b8b041)) = box14881_12_gram71_run0 := by decide +kernel

private theorem box14881_12_gram71_run : box14881_12_gram61_right.bind (run row14881Orientation.signs 3 0x54b151b8b041) = box14881_12_gram71_run0 :=
  box14881_12_gram71_run0_eq

private def box14881_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram71_run0 0 0 3 11 (-70841687494396) false).map Grid.toRows)
private def box14881_12_gram71_left : Option (Grid 12) := box14881_12_gram71_leftRows.map Grid.ofRows
private theorem box14881_12_gram71_left_eq : splitChild? row14881Orientation.signs box14881_12_gram71_run0 0 0 3 11 (-70841687494396) false = box14881_12_gram71_left := by decide +kernel

private def box14881_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram71_run0 0 0 3 11 (-70841687494396) true).map Grid.toRows)
private def box14881_12_gram71_right : Option (Grid 12) := box14881_12_gram71_rightRows.map Grid.ofRows
private theorem box14881_12_gram71_right_eq : splitChild? row14881Orientation.signs box14881_12_gram71_run0 0 0 3 11 (-70841687494396) true = box14881_12_gram71_right := by decide +kernel

private def box14881_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram71_left.bind (run row14881Orientation.signs 14 0x6397b29595b354b3978375b853b896b7928587b395b392b3b98343b1))).map Grid.toRows)
private def box14881_12_gram72_run0 : Option (Grid 12) := box14881_12_gram72_run0Rows.map Grid.ofRows
private theorem box14881_12_gram72_run0_eq : (box14881_12_gram71_left.bind (run row14881Orientation.signs 14 0x6397b29595b354b3978375b853b896b7928587b395b392b3b98343b1)) = box14881_12_gram72_run0 := by decide +kernel

private theorem box14881_12_gram72_run : box14881_12_gram71_left.bind (run row14881Orientation.signs 14 0x6397b29595b354b3978375b853b896b7928587b395b392b3b98343b1) = box14881_12_gram72_run0 :=
  box14881_12_gram72_run0_eq

private def box14881_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram72_run0 0 0 1 11 (127179026369965) false).map Grid.toRows)
private def box14881_12_gram72_left : Option (Grid 12) := box14881_12_gram72_leftRows.map Grid.ofRows
private theorem box14881_12_gram72_left_eq : splitChild? row14881Orientation.signs box14881_12_gram72_run0 0 0 1 11 (127179026369965) false = box14881_12_gram72_left := by decide +kernel

private def box14881_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram72_run0 0 0 1 11 (127179026369965) true).map Grid.toRows)
private def box14881_12_gram72_right : Option (Grid 12) := box14881_12_gram72_rightRows.map Grid.ofRows
private theorem box14881_12_gram72_right_eq : splitChild? row14881Orientation.signs box14881_12_gram72_run0 0 0 1 11 (127179026369965) true = box14881_12_gram72_right := by decide +kernel

private def box14881_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram72_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b0637565326375b253659292b032b096b7b675b25332b0b253659292b032b0b29592b094b7b295745392b054b374b143b1b031))).map Grid.toRows)
private def box14881_12_gram73_run0 : Option (Grid 12) := box14881_12_gram73_run0Rows.map Grid.ofRows
private theorem box14881_12_gram73_run0_eq : (box14881_12_gram72_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b0637565326375b253659292b032b096b7b675b25332b0b253659292b032b0b29592b094b7b295745392b054b374b143b1b031)) = box14881_12_gram73_run0 := by decide +kernel

private def box14881_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram73_run0.bind (run row14881Orientation.signs 16 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b65364536532))).map Grid.toRows)
private def box14881_12_gram73_run32 : Option (Grid 12) := box14881_12_gram73_run32Rows.map Grid.ofRows
private theorem box14881_12_gram73_run32_eq : (box14881_12_gram73_run0.bind (run row14881Orientation.signs 16 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b65364536532)) = box14881_12_gram73_run32 := by decide +kernel

private theorem box14881_12_gram73_run : box14881_12_gram72_left.bind (run row14881Orientation.signs 48 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b0637565326375b253659292b032b096b7b675b25332b0b253659292b032b0b29592b094b7b295745392b054b374b143b1b031) = box14881_12_gram73_run32 :=
  run_from_eq row14881Orientation.signs 32 16 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b0637565326375b253659292b032b096b7b675b25332b0b253659292b032b0b29592b094b7b295745392b054b374b143b1b031 box14881_12_gram73_run0_eq (box14881_12_gram73_run32_eq)

def box14881_12_gram73 : Tree 12 := .close 48 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b7b6756375b653653232b0637565326375b253659292b032b096b7b675b25332b0b253659292b032b0b29592b094b7b295745392b054b374b143b1b031
private theorem box14881_12_gram73_checked : box14881_12_gram73.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram73_run (by decide +kernel)

private def box14881_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram72_right.bind (run row14881Orientation.signs 32 0x654343626342653242b121b064a996b794a6b6759675647563756453b632653232b06375b2534253659292b032b096b7b675b253659292b032b094b7b29574b192b042b074b354b371b3745343b1b031))).map Grid.toRows)
private def box14881_12_gram74_run0 : Option (Grid 12) := box14881_12_gram74_run0Rows.map Grid.ofRows
private theorem box14881_12_gram74_run0_eq : (box14881_12_gram72_right.bind (run row14881Orientation.signs 32 0x654343626342653242b121b064a996b794a6b6759675647563756453b632653232b06375b2534253659292b032b096b7b675b253659292b032b094b7b29574b192b042b074b354b371b3745343b1b031)) = box14881_12_gram74_run0 := by decide +kernel

private def box14881_12_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram74_run0.bind (run row14881Orientation.signs 8 0x654343626342653242b121b064a996b7))).map Grid.toRows)
private def box14881_12_gram74_run32 : Option (Grid 12) := box14881_12_gram74_run32Rows.map Grid.ofRows
private theorem box14881_12_gram74_run32_eq : (box14881_12_gram74_run0.bind (run row14881Orientation.signs 8 0x654343626342653242b121b064a996b7)) = box14881_12_gram74_run32 := by decide +kernel

private theorem box14881_12_gram74_run : box14881_12_gram72_right.bind (run row14881Orientation.signs 40 0x654343626342653242b121b064a996b794a6b6759675647563756453b632653232b06375b2534253659292b032b096b7b675b253659292b032b094b7b29574b192b042b074b354b371b3745343b1b031) = box14881_12_gram74_run32 :=
  run_from_eq row14881Orientation.signs 32 8 0x654343626342653242b121b064a996b794a6b6759675647563756453b632653232b06375b2534253659292b032b096b7b675b253659292b032b094b7b29574b192b042b074b354b371b3745343b1b031 box14881_12_gram74_run0_eq (box14881_12_gram74_run32_eq)

def box14881_12_gram74 : Tree 12 := .close 40 0x654343626342653242b121b064a996b794a6b6759675647563756453b632653232b06375b2534253659292b032b096b7b675b253659292b032b094b7b29574b192b042b074b354b371b3745343b1b031
private theorem box14881_12_gram74_checked : box14881_12_gram74.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram74_run (by decide +kernel)

def box14881_12_gram72 : Tree 12 := .split 14 0x6397b29595b354b3978375b853b896b7928587b395b392b3b98343b1 1 11 (127179026369965) box14881_12_gram73 box14881_12_gram74
private theorem box14881_12_gram72_checked : box14881_12_gram72.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram72_run box14881_12_gram72_left_eq box14881_12_gram72_right_eq box14881_12_gram73_checked box14881_12_gram74_checked

private def box14881_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram71_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_12_gram75_run0 : Option (Grid 12) := box14881_12_gram75_run0Rows.map Grid.ofRows
private theorem box14881_12_gram75_run0_eq : (box14881_12_gram71_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_12_gram75_run0 := by decide +kernel

private theorem box14881_12_gram75_run : box14881_12_gram71_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_12_gram75_run0 :=
  box14881_12_gram75_run0_eq

def box14881_12_gram75 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_12_gram75_checked : box14881_12_gram75.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram75_run (by decide +kernel)

def box14881_12_gram71 : Tree 12 := .split 3 0x54b151b8b041 3 11 (-70841687494396) box14881_12_gram72 box14881_12_gram75
private theorem box14881_12_gram71_checked : box14881_12_gram71.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram71_run box14881_12_gram71_left_eq box14881_12_gram71_right_eq box14881_12_gram72_checked box14881_12_gram75_checked

def box14881_12_gram61 : Tree 12 := .split 0 0x0 1 11 (123458568065599) box14881_12_gram62 box14881_12_gram71
private theorem box14881_12_gram61_checked : box14881_12_gram61.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram61_run box14881_12_gram61_left_eq box14881_12_gram61_right_eq box14881_12_gram62_checked box14881_12_gram71_checked

def box14881_12_gram51 : Tree 12 := .split 8 0xb0979783b39787b39783b39787b3b973 1 11 (116017651456868) box14881_12_gram52 box14881_12_gram61
theorem box14881_12_gram51_checked : box14881_12_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram51_run box14881_12_gram51_left_eq box14881_12_gram51_right_eq box14881_12_gram52_checked box14881_12_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
