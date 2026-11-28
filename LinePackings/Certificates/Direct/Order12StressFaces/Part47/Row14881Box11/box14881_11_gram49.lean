module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

/-! # Gram checks for row 14881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram27_right.bind (run row14881Orientation.signs 4 0xb397978387b3b973))).map Grid.toRows)
private def box14881_11_gram49_run0 : Option (Grid 12) := box14881_11_gram49_run0Rows.map Grid.ofRows
private theorem box14881_11_gram49_run0_eq : (box14881_11_gram27_right.bind (run row14881Orientation.signs 4 0xb397978387b3b973)) = box14881_11_gram49_run0 := by decide +kernel

private theorem box14881_11_gram49_run : box14881_11_gram27_right.bind (run row14881Orientation.signs 4 0xb397978387b3b973) = box14881_11_gram49_run0 :=
  box14881_11_gram49_run0_eq

private def box14881_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram49_run0 0 0 1 11 (116513794686802) false).map Grid.toRows)
private def box14881_11_gram49_left : Option (Grid 12) := box14881_11_gram49_leftRows.map Grid.ofRows
private theorem box14881_11_gram49_left_eq : splitChild? row14881Orientation.signs box14881_11_gram49_run0 0 0 1 11 (116513794686802) false = box14881_11_gram49_left := by decide +kernel

private def box14881_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram49_run0 0 0 1 11 (116513794686802) true).map Grid.toRows)
private def box14881_11_gram49_right : Option (Grid 12) := box14881_11_gram49_rightRows.map Grid.ofRows
private theorem box14881_11_gram49_right_eq : splitChild? row14881Orientation.signs box14881_11_gram49_run0 0 0 1 11 (116513794686802) true = box14881_11_gram49_right := by decide +kernel

private theorem box14881_11_gram50_run : box14881_11_gram49_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram49_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram49_left

private def box14881_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram49_left 0 0 1 11 (108907682802453) false).map Grid.toRows)
private def box14881_11_gram50_left : Option (Grid 12) := box14881_11_gram50_leftRows.map Grid.ofRows
private theorem box14881_11_gram50_left_eq : splitChild? row14881Orientation.signs box14881_11_gram49_left 0 0 1 11 (108907682802453) false = box14881_11_gram50_left := by decide +kernel

private def box14881_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram49_left 0 0 1 11 (108907682802453) true).map Grid.toRows)
private def box14881_11_gram50_right : Option (Grid 12) := box14881_11_gram50_rightRows.map Grid.ofRows
private theorem box14881_11_gram50_right_eq : splitChild? row14881Orientation.signs box14881_11_gram49_left 0 0 1 11 (108907682802453) true = box14881_11_gram50_right := by decide +kernel

private def box14881_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram50_left.bind (run row14881Orientation.signs 1 0xb931))).map Grid.toRows)
private def box14881_11_gram51_run0 : Option (Grid 12) := box14881_11_gram51_run0Rows.map Grid.ofRows
private theorem box14881_11_gram51_run0_eq : (box14881_11_gram50_left.bind (run row14881Orientation.signs 1 0xb931)) = box14881_11_gram51_run0 := by decide +kernel

private theorem box14881_11_gram51_run : box14881_11_gram50_left.bind (run row14881Orientation.signs 1 0xb931) = box14881_11_gram51_run0 :=
  box14881_11_gram51_run0_eq

def box14881_11_gram51 : Tree 12 := .close 1 0xb931
private theorem box14881_11_gram51_checked : box14881_11_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram51_run (by decide +kernel)

private theorem box14881_11_gram52_run : box14881_11_gram50_right.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram50_right :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram50_right

private def box14881_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram50_right 0 0 3 11 (-69879716064244) false).map Grid.toRows)
private def box14881_11_gram52_left : Option (Grid 12) := box14881_11_gram52_leftRows.map Grid.ofRows
private theorem box14881_11_gram52_left_eq : splitChild? row14881Orientation.signs box14881_11_gram50_right 0 0 3 11 (-69879716064244) false = box14881_11_gram52_left := by decide +kernel

private def box14881_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram50_right 0 0 3 11 (-69879716064244) true).map Grid.toRows)
private def box14881_11_gram52_right : Option (Grid 12) := box14881_11_gram52_rightRows.map Grid.ofRows
private theorem box14881_11_gram52_right_eq : splitChild? row14881Orientation.signs box14881_11_gram50_right 0 0 3 11 (-69879716064244) true = box14881_11_gram52_right := by decide +kernel

private def box14881_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram52_left.bind (run row14881Orientation.signs 4 0x9783b09787b3b983))).map Grid.toRows)
private def box14881_11_gram53_run0 : Option (Grid 12) := box14881_11_gram53_run0Rows.map Grid.ofRows
private theorem box14881_11_gram53_run0_eq : (box14881_11_gram52_left.bind (run row14881Orientation.signs 4 0x9783b09787b3b983)) = box14881_11_gram53_run0 := by decide +kernel

private theorem box14881_11_gram53_run : box14881_11_gram52_left.bind (run row14881Orientation.signs 4 0x9783b09787b3b983) = box14881_11_gram53_run0 :=
  box14881_11_gram53_run0_eq

private def box14881_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram53_run0 0 0 1 11 (112710738744627) false).map Grid.toRows)
private def box14881_11_gram53_left : Option (Grid 12) := box14881_11_gram53_leftRows.map Grid.ofRows
private theorem box14881_11_gram53_left_eq : splitChild? row14881Orientation.signs box14881_11_gram53_run0 0 0 1 11 (112710738744627) false = box14881_11_gram53_left := by decide +kernel

private def box14881_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram53_run0 0 0 1 11 (112710738744627) true).map Grid.toRows)
private def box14881_11_gram53_right : Option (Grid 12) := box14881_11_gram53_rightRows.map Grid.ofRows
private theorem box14881_11_gram53_right_eq : splitChild? row14881Orientation.signs box14881_11_gram53_run0 0 0 1 11 (112710738744627) true = box14881_11_gram53_right := by decide +kernel

private def box14881_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram53_left.bind (run row14881Orientation.signs 2 0xb081b031))).map Grid.toRows)
private def box14881_11_gram54_run0 : Option (Grid 12) := box14881_11_gram54_run0Rows.map Grid.ofRows
private theorem box14881_11_gram54_run0_eq : (box14881_11_gram53_left.bind (run row14881Orientation.signs 2 0xb081b031)) = box14881_11_gram54_run0 := by decide +kernel

private theorem box14881_11_gram54_run : box14881_11_gram53_left.bind (run row14881Orientation.signs 2 0xb081b031) = box14881_11_gram54_run0 :=
  box14881_11_gram54_run0_eq

def box14881_11_gram54 : Tree 12 := .close 2 0xb081b031
private theorem box14881_11_gram54_checked : box14881_11_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram54_run (by decide +kernel)

private def box14881_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram53_right.bind (run row14881Orientation.signs 11 0xb071b03171b0b1307130b31070b9b09790b3b031b081))).map Grid.toRows)
private def box14881_11_gram55_run0 : Option (Grid 12) := box14881_11_gram55_run0Rows.map Grid.ofRows
private theorem box14881_11_gram55_run0_eq : (box14881_11_gram53_right.bind (run row14881Orientation.signs 11 0xb071b03171b0b1307130b31070b9b09790b3b031b081)) = box14881_11_gram55_run0 := by decide +kernel

private theorem box14881_11_gram55_run : box14881_11_gram53_right.bind (run row14881Orientation.signs 11 0xb071b03171b0b1307130b31070b9b09790b3b031b081) = box14881_11_gram55_run0 :=
  box14881_11_gram55_run0_eq

def box14881_11_gram55 : Tree 12 := .close 11 0xb071b03171b0b1307130b31070b9b09790b3b031b081
private theorem box14881_11_gram55_checked : box14881_11_gram55.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram55_run (by decide +kernel)

def box14881_11_gram53 : Tree 12 := .split 4 0x9783b09787b3b983 1 11 (112710738744627) box14881_11_gram54 box14881_11_gram55
private theorem box14881_11_gram53_checked : box14881_11_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram53_run box14881_11_gram53_left_eq box14881_11_gram53_right_eq box14881_11_gram54_checked box14881_11_gram55_checked

private def box14881_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram52_right.bind (run row14881Orientation.signs 1 0xb931))).map Grid.toRows)
private def box14881_11_gram56_run0 : Option (Grid 12) := box14881_11_gram56_run0Rows.map Grid.ofRows
private theorem box14881_11_gram56_run0_eq : (box14881_11_gram52_right.bind (run row14881Orientation.signs 1 0xb931)) = box14881_11_gram56_run0 := by decide +kernel

private theorem box14881_11_gram56_run : box14881_11_gram52_right.bind (run row14881Orientation.signs 1 0xb931) = box14881_11_gram56_run0 :=
  box14881_11_gram56_run0_eq

def box14881_11_gram56 : Tree 12 := .close 1 0xb931
private theorem box14881_11_gram56_checked : box14881_11_gram56.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram56_run (by decide +kernel)

def box14881_11_gram52 : Tree 12 := .split 0 0x0 3 11 (-69879716064244) box14881_11_gram53 box14881_11_gram56
private theorem box14881_11_gram52_checked : box14881_11_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram52_run box14881_11_gram52_left_eq box14881_11_gram52_right_eq box14881_11_gram53_checked box14881_11_gram56_checked

def box14881_11_gram50 : Tree 12 := .split 0 0x0 1 11 (108907682802453) box14881_11_gram51 box14881_11_gram52
private theorem box14881_11_gram50_checked : box14881_11_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram50_run box14881_11_gram50_left_eq box14881_11_gram50_right_eq box14881_11_gram51_checked box14881_11_gram52_checked

private theorem box14881_11_gram57_run : box14881_11_gram49_right.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram49_right :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram49_right

private def box14881_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram49_right 0 0 1 11 (124119906571150) false).map Grid.toRows)
private def box14881_11_gram57_left : Option (Grid 12) := box14881_11_gram57_leftRows.map Grid.ofRows
private theorem box14881_11_gram57_left_eq : splitChild? row14881Orientation.signs box14881_11_gram49_right 0 0 1 11 (124119906571150) false = box14881_11_gram57_left := by decide +kernel

private def box14881_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram49_right 0 0 1 11 (124119906571150) true).map Grid.toRows)
private def box14881_11_gram57_right : Option (Grid 12) := box14881_11_gram57_rightRows.map Grid.ofRows
private theorem box14881_11_gram57_right_eq : splitChild? row14881Orientation.signs box14881_11_gram49_right 0 0 1 11 (124119906571150) true = box14881_11_gram57_right := by decide +kernel

private def box14881_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram57_left.bind (run row14881Orientation.signs 2 0x54b151b8))).map Grid.toRows)
private def box14881_11_gram58_run0 : Option (Grid 12) := box14881_11_gram58_run0Rows.map Grid.ofRows
private theorem box14881_11_gram58_run0_eq : (box14881_11_gram57_left.bind (run row14881Orientation.signs 2 0x54b151b8)) = box14881_11_gram58_run0 := by decide +kernel

private theorem box14881_11_gram58_run : box14881_11_gram57_left.bind (run row14881Orientation.signs 2 0x54b151b8) = box14881_11_gram58_run0 :=
  box14881_11_gram58_run0_eq

private def box14881_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram58_run0 0 0 3 11 (-69879716064244) false).map Grid.toRows)
private def box14881_11_gram58_left : Option (Grid 12) := box14881_11_gram58_leftRows.map Grid.ofRows
private theorem box14881_11_gram58_left_eq : splitChild? row14881Orientation.signs box14881_11_gram58_run0 0 0 3 11 (-69879716064244) false = box14881_11_gram58_left := by decide +kernel

private def box14881_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram58_run0 0 0 3 11 (-69879716064244) true).map Grid.toRows)
private def box14881_11_gram58_right : Option (Grid 12) := box14881_11_gram58_rightRows.map Grid.ofRows
private theorem box14881_11_gram58_right_eq : splitChild? row14881Orientation.signs box14881_11_gram58_run0 0 0 3 11 (-69879716064244) true = box14881_11_gram58_right := by decide +kernel

private def box14881_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram58_left.bind (run row14881Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box14881_11_gram59_run0 : Option (Grid 12) := box14881_11_gram59_run0Rows.map Grid.ofRows
private theorem box14881_11_gram59_run0_eq : (box14881_11_gram58_left.bind (run row14881Orientation.signs 1 0x53b8)) = box14881_11_gram59_run0 := by decide +kernel

private theorem box14881_11_gram59_run : box14881_11_gram58_left.bind (run row14881Orientation.signs 1 0x53b8) = box14881_11_gram59_run0 :=
  box14881_11_gram59_run0_eq

private def box14881_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram59_run0 0 0 1 11 (120316850628976) false).map Grid.toRows)
private def box14881_11_gram59_left : Option (Grid 12) := box14881_11_gram59_leftRows.map Grid.ofRows
private theorem box14881_11_gram59_left_eq : splitChild? row14881Orientation.signs box14881_11_gram59_run0 0 0 1 11 (120316850628976) false = box14881_11_gram59_left := by decide +kernel

private def box14881_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram59_run0 0 0 1 11 (120316850628976) true).map Grid.toRows)
private def box14881_11_gram59_right : Option (Grid 12) := box14881_11_gram59_rightRows.map Grid.ofRows
private theorem box14881_11_gram59_right_eq : splitChild? row14881Orientation.signs box14881_11_gram59_run0 0 0 1 11 (120316850628976) true = box14881_11_gram59_right := by decide +kernel

private theorem box14881_11_gram60_run : box14881_11_gram59_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram59_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram59_left

private def box14881_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram59_left 0 0 3 11 (-72865744303314) false).map Grid.toRows)
private def box14881_11_gram60_left : Option (Grid 12) := box14881_11_gram60_leftRows.map Grid.ofRows
private theorem box14881_11_gram60_left_eq : splitChild? row14881Orientation.signs box14881_11_gram59_left 0 0 3 11 (-72865744303314) false = box14881_11_gram60_left := by decide +kernel

private def box14881_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram59_left 0 0 3 11 (-72865744303314) true).map Grid.toRows)
private def box14881_11_gram60_right : Option (Grid 12) := box14881_11_gram60_rightRows.map Grid.ofRows
private theorem box14881_11_gram60_right_eq : splitChild? row14881Orientation.signs box14881_11_gram59_left 0 0 3 11 (-72865744303314) true = box14881_11_gram60_right := by decide +kernel

private def box14881_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram60_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a46453653232b064a996b794a6b67596756375b6536453b253653232b096b76375b653b253653232b06375b253659292b032b0b25332b096b76397b295b67595b375b354b397836573b08194b092b075b853b8b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_11_gram61_run0 : Option (Grid 12) := box14881_11_gram61_run0Rows.map Grid.ofRows
private theorem box14881_11_gram61_run0_eq : (box14881_11_gram60_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a46453653232b064a996b794a6b67596756375b6536453b253653232b096b76375b653b253653232b06375b253659292b032b0b25332b096b76397b295b67595b375b354b397836573b08194b092b075b853b8b295928587b395b392b3b093b983b07343b1)) = box14881_11_gram61_run0 := by decide +kernel

private def box14881_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram61_run0.bind (run row14881Orientation.signs 23 0x64a996b794a6b67596a46453653232b064a996b794a6b67596756375b6536453b253653232b096b76375b653b253))).map Grid.toRows)
private def box14881_11_gram61_run32 : Option (Grid 12) := box14881_11_gram61_run32Rows.map Grid.ofRows
private theorem box14881_11_gram61_run32_eq : (box14881_11_gram61_run0.bind (run row14881Orientation.signs 23 0x64a996b794a6b67596a46453653232b064a996b794a6b67596756375b6536453b253653232b096b76375b653b253)) = box14881_11_gram61_run32 := by decide +kernel

private theorem box14881_11_gram61_run : box14881_11_gram60_left.bind (run row14881Orientation.signs 55 0x64a996b794a6b67596a46453653232b064a996b794a6b67596756375b6536453b253653232b096b76375b653b253653232b06375b253659292b032b0b25332b096b76397b295b67595b375b354b397836573b08194b092b075b853b8b295928587b395b392b3b093b983b07343b1) = box14881_11_gram61_run32 :=
  run_from_eq row14881Orientation.signs 32 23 0x64a996b794a6b67596a46453653232b064a996b794a6b67596756375b6536453b253653232b096b76375b653b253653232b06375b253659292b032b0b25332b096b76397b295b67595b375b354b397836573b08194b092b075b853b8b295928587b395b392b3b093b983b07343b1 box14881_11_gram61_run0_eq (box14881_11_gram61_run32_eq)

def box14881_11_gram61 : Tree 12 := .close 55 0x64a996b794a6b67596a46453653232b064a996b794a6b67596756375b6536453b253653232b096b76375b653b253653232b06375b253659292b032b0b25332b096b76397b295b67595b375b354b397836573b08194b092b075b853b8b295928587b395b392b3b093b983b07343b1
private theorem box14881_11_gram61_checked : box14881_11_gram61.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram61_run (by decide +kernel)

private def box14881_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram60_right.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b032b096b7b675b25365926052b08192b032b06397b097b29595b354b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973b07343b1))).map Grid.toRows)
private def box14881_11_gram62_run0 : Option (Grid 12) := box14881_11_gram62_run0Rows.map Grid.ofRows
private theorem box14881_11_gram62_run0_eq : (box14881_11_gram60_right.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b032b096b7b675b25365926052b08192b032b06397b097b29595b354b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973b07343b1)) = box14881_11_gram62_run0 := by decide +kernel

private def box14881_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram62_run0.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b0))).map Grid.toRows)
private def box14881_11_gram62_run32 : Option (Grid 12) := box14881_11_gram62_run32Rows.map Grid.ofRows
private theorem box14881_11_gram62_run32_eq : (box14881_11_gram62_run0.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b0)) = box14881_11_gram62_run32 := by decide +kernel

private def box14881_11_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram62_run32.bind (run row14881Orientation.signs 6 0x846264b142b1b64186416480))).map Grid.toRows)
private def box14881_11_gram62_run64 : Option (Grid 12) := box14881_11_gram62_run64Rows.map Grid.ofRows
private theorem box14881_11_gram62_run64_eq : (box14881_11_gram62_run32.bind (run row14881Orientation.signs 6 0x846264b142b1b64186416480)) = box14881_11_gram62_run64 := by decide +kernel

private theorem box14881_11_gram62_run : box14881_11_gram60_right.bind (run row14881Orientation.signs 70 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b032b096b7b675b25365926052b08192b032b06397b097b29595b354b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973b07343b1) = box14881_11_gram62_run64 :=
  run_from_eq row14881Orientation.signs 32 38 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b032b096b7b675b25365926052b08192b032b06397b097b29595b354b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973b07343b1 box14881_11_gram62_run0_eq (run_from_eq row14881Orientation.signs 32 6 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b0 box14881_11_gram62_run32_eq (box14881_11_gram62_run64_eq))

def box14881_11_gram62 : Tree 12 := .close 70 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b46084b6536453653232b064a996b786b782b5b67596756375b653b253653232b06375b253659294b092b042b032b096b7b675b25365926052b08192b032b06397b097b29595b354b39783507392b075b853b896b753b7b295928597b387b395b392b3b983b083b973b07343b1
private theorem box14881_11_gram62_checked : box14881_11_gram62.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram62_run (by decide +kernel)

def box14881_11_gram60 : Tree 12 := .split 0 0x0 3 11 (-72865744303314) box14881_11_gram61 box14881_11_gram62
private theorem box14881_11_gram60_checked : box14881_11_gram60.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram60_run box14881_11_gram60_left_eq box14881_11_gram60_right_eq box14881_11_gram61_checked box14881_11_gram62_checked

private def box14881_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram59_right.bind (run row14881Orientation.signs 2 0x74b1b041))).map Grid.toRows)
private def box14881_11_gram63_run0 : Option (Grid 12) := box14881_11_gram63_run0Rows.map Grid.ofRows
private theorem box14881_11_gram63_run0_eq : (box14881_11_gram59_right.bind (run row14881Orientation.signs 2 0x74b1b041)) = box14881_11_gram63_run0 := by decide +kernel

private theorem box14881_11_gram63_run : box14881_11_gram59_right.bind (run row14881Orientation.signs 2 0x74b1b041) = box14881_11_gram63_run0 :=
  box14881_11_gram63_run0_eq

private def box14881_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram63_run0 0 0 3 11 (-72865744303314) false).map Grid.toRows)
private def box14881_11_gram63_left : Option (Grid 12) := box14881_11_gram63_leftRows.map Grid.ofRows
private theorem box14881_11_gram63_left_eq : splitChild? row14881Orientation.signs box14881_11_gram63_run0 0 0 3 11 (-72865744303314) false = box14881_11_gram63_left := by decide +kernel

private def box14881_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram63_run0 0 0 3 11 (-72865744303314) true).map Grid.toRows)
private def box14881_11_gram63_right : Option (Grid 12) := box14881_11_gram63_rightRows.map Grid.ofRows
private theorem box14881_11_gram63_right_eq : splitChild? row14881Orientation.signs box14881_11_gram63_run0 0 0 3 11 (-72865744303314) true = box14881_11_gram63_right := by decide +kernel

private def box14881_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram63_left.bind (run row14881Orientation.signs 32 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b032b096b794b7b6757453b2536592605292b032b096b76397b295b67595b375b354b397836573507392b075b853b8b295928587b395b392b3b093b98343b1))).map Grid.toRows)
private def box14881_11_gram64_run0 : Option (Grid 12) := box14881_11_gram64_run0Rows.map Grid.ofRows
private theorem box14881_11_gram64_run0_eq : (box14881_11_gram63_left.bind (run row14881Orientation.signs 32 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b032b096b794b7b6757453b2536592605292b032b096b76397b295b67595b375b354b397836573507392b075b853b8b295928587b395b392b3b093b98343b1)) = box14881_11_gram64_run0 := by decide +kernel

private def box14881_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram64_run0.bind (run row14881Orientation.signs 32 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b2536592))).map Grid.toRows)
private def box14881_11_gram64_run32 : Option (Grid 12) := box14881_11_gram64_run32Rows.map Grid.ofRows
private theorem box14881_11_gram64_run32_eq : (box14881_11_gram64_run0.bind (run row14881Orientation.signs 32 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b2536592)) = box14881_11_gram64_run32 := by decide +kernel

private def box14881_11_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram64_run32.bind (run row14881Orientation.signs 2 0xb164b653))).map Grid.toRows)
private def box14881_11_gram64_run64 : Option (Grid 12) := box14881_11_gram64_run64Rows.map Grid.ofRows
private theorem box14881_11_gram64_run64_eq : (box14881_11_gram64_run32.bind (run row14881Orientation.signs 2 0xb164b653)) = box14881_11_gram64_run64 := by decide +kernel

private theorem box14881_11_gram64_run : box14881_11_gram63_left.bind (run row14881Orientation.signs 66 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b032b096b794b7b6757453b2536592605292b032b096b76397b295b67595b375b354b397836573507392b075b853b8b295928587b395b392b3b093b98343b1) = box14881_11_gram64_run64 :=
  run_from_eq row14881Orientation.signs 32 34 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b032b096b794b7b6757453b2536592605292b032b096b76397b295b67595b375b354b397836573507392b075b853b8b295928587b395b392b3b093b98343b1 box14881_11_gram64_run0_eq (run_from_eq row14881Orientation.signs 32 2 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b2536592 box14881_11_gram64_run32_eq (box14881_11_gram64_run64_eq))

def box14881_11_gram64 : Tree 12 := .close 66 0xb164b65364536543653232b0618064a996b786b794a6b6759675637561b46084b6536453b253653232b064a996b786b7b67596756375b653b253653232b06375b253659292b032b096b794b7b6757453b2536592605292b032b096b76397b295b67595b375b354b397836573507392b075b853b8b295928587b395b392b3b093b98343b1
private theorem box14881_11_gram64_checked : box14881_11_gram64.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram64_run (by decide +kernel)

private def box14881_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram63_right.bind (run row14881Orientation.signs 32 0x4276729574655463745364536543653242b1218064a996b794a682b5b67596756375b6536453653232b064a996756375b253653232b06375b253659292b032b096b7b675b253659294b092b042b032b0b097b29595b354b3978392b075b853b896b753b76397b295928587b395b392b3b983b973b07343b1))).map Grid.toRows)
private def box14881_11_gram65_run0 : Option (Grid 12) := box14881_11_gram65_run0Rows.map Grid.ofRows
private theorem box14881_11_gram65_run0_eq : (box14881_11_gram63_right.bind (run row14881Orientation.signs 32 0x4276729574655463745364536543653242b1218064a996b794a682b5b67596756375b6536453653232b064a996756375b253653232b06375b253659292b032b096b7b675b253659294b092b042b032b0b097b29595b354b3978392b075b853b896b753b76397b295928587b395b392b3b983b973b07343b1)) = box14881_11_gram65_run0 := by decide +kernel

private def box14881_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram65_run0.bind (run row14881Orientation.signs 28 0x4276729574655463745364536543653242b1218064a996b794a682b5b67596756375b6536453653232b064a996756375b253653232b06375))).map Grid.toRows)
private def box14881_11_gram65_run32 : Option (Grid 12) := box14881_11_gram65_run32Rows.map Grid.ofRows
private theorem box14881_11_gram65_run32_eq : (box14881_11_gram65_run0.bind (run row14881Orientation.signs 28 0x4276729574655463745364536543653242b1218064a996b794a682b5b67596756375b6536453653232b064a996756375b253653232b06375)) = box14881_11_gram65_run32 := by decide +kernel

private theorem box14881_11_gram65_run : box14881_11_gram63_right.bind (run row14881Orientation.signs 60 0x4276729574655463745364536543653242b1218064a996b794a682b5b67596756375b6536453653232b064a996756375b253653232b06375b253659292b032b096b7b675b253659294b092b042b032b0b097b29595b354b3978392b075b853b896b753b76397b295928587b395b392b3b983b973b07343b1) = box14881_11_gram65_run32 :=
  run_from_eq row14881Orientation.signs 32 28 0x4276729574655463745364536543653242b1218064a996b794a682b5b67596756375b6536453653232b064a996756375b253653232b06375b253659292b032b096b7b675b253659294b092b042b032b0b097b29595b354b3978392b075b853b896b753b76397b295928587b395b392b3b983b973b07343b1 box14881_11_gram65_run0_eq (box14881_11_gram65_run32_eq)

def box14881_11_gram65 : Tree 12 := .close 60 0x4276729574655463745364536543653242b1218064a996b794a682b5b67596756375b6536453653232b064a996756375b253653232b06375b253659292b032b096b7b675b253659294b092b042b032b0b097b29595b354b3978392b075b853b896b753b76397b295928587b395b392b3b983b973b07343b1
private theorem box14881_11_gram65_checked : box14881_11_gram65.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram65_run (by decide +kernel)

def box14881_11_gram63 : Tree 12 := .split 2 0x74b1b041 3 11 (-72865744303314) box14881_11_gram64 box14881_11_gram65
private theorem box14881_11_gram63_checked : box14881_11_gram63.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram63_run box14881_11_gram63_left_eq box14881_11_gram63_right_eq box14881_11_gram64_checked box14881_11_gram65_checked

def box14881_11_gram59 : Tree 12 := .split 1 0x53b8 1 11 (120316850628976) box14881_11_gram60 box14881_11_gram63
private theorem box14881_11_gram59_checked : box14881_11_gram59.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram59_run box14881_11_gram59_left_eq box14881_11_gram59_right_eq box14881_11_gram60_checked box14881_11_gram63_checked

private def box14881_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram58_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_11_gram66_run0 : Option (Grid 12) := box14881_11_gram66_run0Rows.map Grid.ofRows
private theorem box14881_11_gram66_run0_eq : (box14881_11_gram58_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_11_gram66_run0 := by decide +kernel

private theorem box14881_11_gram66_run : box14881_11_gram58_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_11_gram66_run0 :=
  box14881_11_gram66_run0_eq

def box14881_11_gram66 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_11_gram66_checked : box14881_11_gram66.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram66_run (by decide +kernel)

def box14881_11_gram58 : Tree 12 := .split 2 0x54b151b8 3 11 (-69879716064244) box14881_11_gram59 box14881_11_gram66
private theorem box14881_11_gram58_checked : box14881_11_gram58.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram58_run box14881_11_gram58_left_eq box14881_11_gram58_right_eq box14881_11_gram59_checked box14881_11_gram66_checked

private def box14881_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram57_right.bind (run row14881Orientation.signs 3 0x54b151b8b041))).map Grid.toRows)
private def box14881_11_gram67_run0 : Option (Grid 12) := box14881_11_gram67_run0Rows.map Grid.ofRows
private theorem box14881_11_gram67_run0_eq : (box14881_11_gram57_right.bind (run row14881Orientation.signs 3 0x54b151b8b041)) = box14881_11_gram67_run0 := by decide +kernel

private theorem box14881_11_gram67_run : box14881_11_gram57_right.bind (run row14881Orientation.signs 3 0x54b151b8b041) = box14881_11_gram67_run0 :=
  box14881_11_gram67_run0_eq

private def box14881_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram67_run0 0 0 3 11 (-69879716064244) false).map Grid.toRows)
private def box14881_11_gram67_left : Option (Grid 12) := box14881_11_gram67_leftRows.map Grid.ofRows
private theorem box14881_11_gram67_left_eq : splitChild? row14881Orientation.signs box14881_11_gram67_run0 0 0 3 11 (-69879716064244) false = box14881_11_gram67_left := by decide +kernel

private def box14881_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram67_run0 0 0 3 11 (-69879716064244) true).map Grid.toRows)
private def box14881_11_gram67_right : Option (Grid 12) := box14881_11_gram67_rightRows.map Grid.ofRows
private theorem box14881_11_gram67_right_eq : splitChild? row14881Orientation.signs box14881_11_gram67_run0 0 0 3 11 (-69879716064244) true = box14881_11_gram67_right := by decide +kernel

private def box14881_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram67_left.bind (run row14881Orientation.signs 28 0x96b782b5b675b253659292b032b0b25332b0b29592b06397b29595b354b351b3978392b075b853b896b7928587b395b392b3b98343b1b031))).map Grid.toRows)
private def box14881_11_gram68_run0 : Option (Grid 12) := box14881_11_gram68_run0Rows.map Grid.ofRows
private theorem box14881_11_gram68_run0_eq : (box14881_11_gram67_left.bind (run row14881Orientation.signs 28 0x96b782b5b675b253659292b032b0b25332b0b29592b06397b29595b354b351b3978392b075b853b896b7928587b395b392b3b98343b1b031)) = box14881_11_gram68_run0 := by decide +kernel

private theorem box14881_11_gram68_run : box14881_11_gram67_left.bind (run row14881Orientation.signs 28 0x96b782b5b675b253659292b032b0b25332b0b29592b06397b29595b354b351b3978392b075b853b896b7928587b395b392b3b98343b1b031) = box14881_11_gram68_run0 :=
  box14881_11_gram68_run0_eq

private def box14881_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram68_run0 0 0 1 11 (127922962513324) false).map Grid.toRows)
private def box14881_11_gram68_left : Option (Grid 12) := box14881_11_gram68_leftRows.map Grid.ofRows
private theorem box14881_11_gram68_left_eq : splitChild? row14881Orientation.signs box14881_11_gram68_run0 0 0 1 11 (127922962513324) false = box14881_11_gram68_left := by decide +kernel

private def box14881_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram68_run0 0 0 1 11 (127922962513324) true).map Grid.toRows)
private def box14881_11_gram68_right : Option (Grid 12) := box14881_11_gram68_rightRows.map Grid.ofRows
private theorem box14881_11_gram68_right_eq : splitChild? row14881Orientation.signs box14881_11_gram68_run0 0 0 1 11 (127922962513324) true = box14881_11_gram68_right := by decide +kernel

private def box14881_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram68_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b76375b653653232b06375b25365326375659292b032b094b354b343b1b031))).map Grid.toRows)
private def box14881_11_gram69_run0 : Option (Grid 12) := box14881_11_gram69_run0Rows.map Grid.ofRows
private theorem box14881_11_gram69_run0_eq : (box14881_11_gram68_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b76375b653653232b06375b25365326375659292b032b094b354b343b1b031)) = box14881_11_gram69_run0 := by decide +kernel

private def box14881_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram69_run0.bind (run row14881Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box14881_11_gram69_run32 : Option (Grid 12) := box14881_11_gram69_run32Rows.map Grid.ofRows
private theorem box14881_11_gram69_run32_eq : (box14881_11_gram69_run0.bind (run row14881Orientation.signs 1 0x64a9)) = box14881_11_gram69_run32 := by decide +kernel

private theorem box14881_11_gram69_run : box14881_11_gram68_left.bind (run row14881Orientation.signs 33 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b76375b653653232b06375b25365326375659292b032b094b354b343b1b031) = box14881_11_gram69_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b76375b653653232b06375b25365326375659292b032b094b354b343b1b031 box14881_11_gram69_run0_eq (box14881_11_gram69_run32_eq)

def box14881_11_gram69 : Tree 12 := .close 33 0x64a996b794a6b67596a4b6536453653264a996b794a696756375b6536453653264a996b76375b653653232b06375b25365326375659292b032b094b354b343b1b031
private theorem box14881_11_gram69_checked : box14881_11_gram69.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram69_run (by decide +kernel)

private def box14881_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram68_right.bind (run row14881Orientation.signs 32 0xb16461545463b6536453615365436532618064a996b786b794a6b67596756475637564536052b632653232b063755073b253659292b032b094b774b354b381b37453615274b143b1b0312180))).map Grid.toRows)
private def box14881_11_gram70_run0 : Option (Grid 12) := box14881_11_gram70_run0Rows.map Grid.ofRows
private theorem box14881_11_gram70_run0_eq : (box14881_11_gram68_right.bind (run row14881Orientation.signs 32 0xb16461545463b6536453615365436532618064a996b786b794a6b67596756475637564536052b632653232b063755073b253659292b032b094b774b354b381b37453615274b143b1b0312180)) = box14881_11_gram70_run0 := by decide +kernel

private def box14881_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram70_run0.bind (run row14881Orientation.signs 6 0xb16461545463b65364536153))).map Grid.toRows)
private def box14881_11_gram70_run32 : Option (Grid 12) := box14881_11_gram70_run32Rows.map Grid.ofRows
private theorem box14881_11_gram70_run32_eq : (box14881_11_gram70_run0.bind (run row14881Orientation.signs 6 0xb16461545463b65364536153)) = box14881_11_gram70_run32 := by decide +kernel

private theorem box14881_11_gram70_run : box14881_11_gram68_right.bind (run row14881Orientation.signs 38 0xb16461545463b6536453615365436532618064a996b786b794a6b67596756475637564536052b632653232b063755073b253659292b032b094b774b354b381b37453615274b143b1b0312180) = box14881_11_gram70_run32 :=
  run_from_eq row14881Orientation.signs 32 6 0xb16461545463b6536453615365436532618064a996b786b794a6b67596756475637564536052b632653232b063755073b253659292b032b094b774b354b381b37453615274b143b1b0312180 box14881_11_gram70_run0_eq (box14881_11_gram70_run32_eq)

def box14881_11_gram70 : Tree 12 := .close 38 0xb16461545463b6536453615365436532618064a996b786b794a6b67596756475637564536052b632653232b063755073b253659292b032b094b774b354b381b37453615274b143b1b0312180
private theorem box14881_11_gram70_checked : box14881_11_gram70.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram70_run (by decide +kernel)

def box14881_11_gram68 : Tree 12 := .split 28 0x96b782b5b675b253659292b032b0b25332b0b29592b06397b29595b354b351b3978392b075b853b896b7928587b395b392b3b98343b1b031 1 11 (127922962513324) box14881_11_gram69 box14881_11_gram70
private theorem box14881_11_gram68_checked : box14881_11_gram68.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram68_run box14881_11_gram68_left_eq box14881_11_gram68_right_eq box14881_11_gram69_checked box14881_11_gram70_checked

private def box14881_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram67_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_11_gram71_run0 : Option (Grid 12) := box14881_11_gram71_run0Rows.map Grid.ofRows
private theorem box14881_11_gram71_run0_eq : (box14881_11_gram67_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_11_gram71_run0 := by decide +kernel

private theorem box14881_11_gram71_run : box14881_11_gram67_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_11_gram71_run0 :=
  box14881_11_gram71_run0_eq

def box14881_11_gram71 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_11_gram71_checked : box14881_11_gram71.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram71_run (by decide +kernel)

def box14881_11_gram67 : Tree 12 := .split 3 0x54b151b8b041 3 11 (-69879716064244) box14881_11_gram68 box14881_11_gram71
private theorem box14881_11_gram67_checked : box14881_11_gram67.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram67_run box14881_11_gram67_left_eq box14881_11_gram67_right_eq box14881_11_gram68_checked box14881_11_gram71_checked

def box14881_11_gram57 : Tree 12 := .split 0 0x0 1 11 (124119906571150) box14881_11_gram58 box14881_11_gram67
private theorem box14881_11_gram57_checked : box14881_11_gram57.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram57_run box14881_11_gram57_left_eq box14881_11_gram57_right_eq box14881_11_gram58_checked box14881_11_gram67_checked

def box14881_11_gram49 : Tree 12 := .split 4 0xb397978387b3b973 1 11 (116513794686802) box14881_11_gram50 box14881_11_gram57
theorem box14881_11_gram49_checked : box14881_11_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram49_run box14881_11_gram49_left_eq box14881_11_gram49_right_eq box14881_11_gram50_checked box14881_11_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
