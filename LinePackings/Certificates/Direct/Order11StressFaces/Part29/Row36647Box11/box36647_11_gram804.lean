module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram804_run : box36647_11_gram778_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram778_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram778_right

private def box36647_11_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram778_right 0 0 5 6 (149470853236539) false).map Grid.toRows)
private def box36647_11_gram804_left : Option (Grid 11) := box36647_11_gram804_leftRows.map Grid.ofRows
private theorem box36647_11_gram804_left_eq : splitChild? row36647Orientation.signs box36647_11_gram778_right 0 0 5 6 (149470853236539) false = box36647_11_gram804_left := by decide +kernel

private def box36647_11_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram778_right 0 0 5 6 (149470853236539) true).map Grid.toRows)
private def box36647_11_gram804_right : Option (Grid 11) := box36647_11_gram804_rightRows.map Grid.ofRows
private theorem box36647_11_gram804_right_eq : splitChild? row36647Orientation.signs box36647_11_gram778_right 0 0 5 6 (149470853236539) true = box36647_11_gram804_right := by decide +kernel

private def box36647_11_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram804_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_11_gram805_run0 : Option (Grid 11) := box36647_11_gram805_run0Rows.map Grid.ofRows
private theorem box36647_11_gram805_run0_eq : (box36647_11_gram804_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram805_run0 := by decide +kernel

private theorem box36647_11_gram805_run : box36647_11_gram804_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram805_run0 :=
  box36647_11_gram805_run0_eq

private def box36647_11_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram805_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram805_left : Option (Grid 11) := box36647_11_gram805_leftRows.map Grid.ofRows
private theorem box36647_11_gram805_left_eq : splitChild? row36647Orientation.signs box36647_11_gram805_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram805_left := by decide +kernel

private def box36647_11_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram805_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram805_right : Option (Grid 11) := box36647_11_gram805_rightRows.map Grid.ofRows
private theorem box36647_11_gram805_right_eq : splitChild? row36647Orientation.signs box36647_11_gram805_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram805_right := by decide +kernel

private theorem box36647_11_gram806_run : box36647_11_gram805_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram805_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram805_left

private def box36647_11_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram805_left 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram806_left : Option (Grid 11) := box36647_11_gram806_leftRows.map Grid.ofRows
private theorem box36647_11_gram806_left_eq : splitChild? row36647Orientation.signs box36647_11_gram805_left 0 0 4 5 (124518222493661) false = box36647_11_gram806_left := by decide +kernel

private def box36647_11_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram805_left 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram806_right : Option (Grid 11) := box36647_11_gram806_rightRows.map Grid.ofRows
private theorem box36647_11_gram806_right_eq : splitChild? row36647Orientation.signs box36647_11_gram805_left 0 0 4 5 (124518222493661) true = box36647_11_gram806_right := by decide +kernel

private def box36647_11_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram806_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_11_gram807_run0 : Option (Grid 11) := box36647_11_gram807_run0Rows.map Grid.ofRows
private theorem box36647_11_gram807_run0_eq : (box36647_11_gram806_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_11_gram807_run0 := by decide +kernel

private theorem box36647_11_gram807_run : box36647_11_gram806_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_11_gram807_run0 :=
  box36647_11_gram807_run0_eq

private def box36647_11_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram807_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram807_left : Option (Grid 11) := box36647_11_gram807_leftRows.map Grid.ofRows
private theorem box36647_11_gram807_left_eq : splitChild? row36647Orientation.signs box36647_11_gram807_run0 0 0 5 6 (124518222493661) false = box36647_11_gram807_left := by decide +kernel

private def box36647_11_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram807_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram807_right : Option (Grid 11) := box36647_11_gram807_rightRows.map Grid.ofRows
private theorem box36647_11_gram807_right_eq : splitChild? row36647Orientation.signs box36647_11_gram807_run0 0 0 5 6 (124518222493661) true = box36647_11_gram807_right := by decide +kernel

private def box36647_11_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram807_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a465a2656152))).map Grid.toRows)
private def box36647_11_gram808_run0 : Option (Grid 11) := box36647_11_gram808_run0Rows.map Grid.ofRows
private theorem box36647_11_gram808_run0_eq : (box36647_11_gram807_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a465a2656152)) = box36647_11_gram808_run0 := by decide +kernel

private def box36647_11_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram808_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_11_gram808_run8 : Option (Grid 11) := box36647_11_gram808_run8Rows.map Grid.ofRows
private theorem box36647_11_gram808_run8_eq : (box36647_11_gram808_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_11_gram808_run8 := by decide +kernel

private theorem box36647_11_gram808_run : box36647_11_gram807_left.bind (run row36647Orientation.signs 9 0x526464526542425142a621a6a465a2656152) = box36647_11_gram808_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x526464526542425142a621a6a465a2656152 box36647_11_gram808_run0_eq (box36647_11_gram808_run8_eq)

def box36647_11_gram808 : Tree 11 := .close 9 0x526464526542425142a621a6a465a2656152
private theorem box36647_11_gram808_checked : box36647_11_gram808.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram807_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram808_run (by decide +kernel)

private def box36647_11_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram807_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a9a9649154a452425142a621a5a2659564))).map Grid.toRows)
private def box36647_11_gram809_run0 : Option (Grid 11) := box36647_11_gram809_run0Rows.map Grid.ofRows
private theorem box36647_11_gram809_run0_eq : (box36647_11_gram807_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a9a9649154a452425142a621a5a2659564)) = box36647_11_gram809_run0 := by decide +kernel

private def box36647_11_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram809_run0.bind (run row36647Orientation.signs 6 0x429692a4a964a462425121a9))).map Grid.toRows)
private def box36647_11_gram809_run8 : Option (Grid 11) := box36647_11_gram809_run8Rows.map Grid.ofRows
private theorem box36647_11_gram809_run8_eq : (box36647_11_gram809_run0.bind (run row36647Orientation.signs 6 0x429692a4a964a462425121a9)) = box36647_11_gram809_run8 := by decide +kernel

private theorem box36647_11_gram809_run : box36647_11_gram807_right.bind (run row36647Orientation.signs 14 0x429692a4a964a462425121a9a9649154a452425142a621a5a2659564) = box36647_11_gram809_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x429692a4a964a462425121a9a9649154a452425142a621a5a2659564 box36647_11_gram809_run0_eq (box36647_11_gram809_run8_eq)

def box36647_11_gram809 : Tree 11 := .close 14 0x429692a4a964a462425121a9a9649154a452425142a621a5a2659564
private theorem box36647_11_gram809_checked : box36647_11_gram809.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram807_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram809_run (by decide +kernel)

def box36647_11_gram807 : Tree 11 := .split 3 0x619491549564 5 6 (124518222493661) box36647_11_gram808 box36647_11_gram809
private theorem box36647_11_gram807_checked : box36647_11_gram807.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram806_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram807_run box36647_11_gram807_left_eq box36647_11_gram807_right_eq box36647_11_gram808_checked box36647_11_gram809_checked

private def box36647_11_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram806_right.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a961949154615221a9a96495649154a451))).map Grid.toRows)
private def box36647_11_gram810_run0 : Option (Grid 11) := box36647_11_gram810_run0Rows.map Grid.ofRows
private theorem box36647_11_gram810_run0_eq : (box36647_11_gram806_right.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a961949154615221a9a96495649154a451)) = box36647_11_gram810_run0 := by decide +kernel

private def box36647_11_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram810_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a9))).map Grid.toRows)
private def box36647_11_gram810_run8 : Option (Grid 11) := box36647_11_gram810_run8Rows.map Grid.ofRows
private theorem box36647_11_gram810_run8_eq : (box36647_11_gram810_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a9)) = box36647_11_gram810_run8 := by decide +kernel

private def box36647_11_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram810_run8.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a452425121a9429692a19164))).map Grid.toRows)
private def box36647_11_gram810_run16 : Option (Grid 11) := box36647_11_gram810_run16Rows.map Grid.ofRows
private theorem box36647_11_gram810_run16_eq : (box36647_11_gram810_run8.bind (run row36647Orientation.signs 8 0x42969264429692a4a264a452425121a9429692a19164)) = box36647_11_gram810_run16 := by decide +kernel

private def box36647_11_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram810_run16.bind (run row36647Orientation.signs 3 0x429692644296))).map Grid.toRows)
private def box36647_11_gram810_run24 : Option (Grid 11) := box36647_11_gram810_run24Rows.map Grid.ofRows
private theorem box36647_11_gram810_run24_eq : (box36647_11_gram810_run16.bind (run row36647Orientation.signs 3 0x429692644296)) = box36647_11_gram810_run24 := by decide +kernel

private theorem box36647_11_gram810_run : box36647_11_gram806_right.bind (run row36647Orientation.signs 27 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a961949154615221a9a96495649154a451) = box36647_11_gram810_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a961949154615221a9a96495649154a451 box36647_11_gram810_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a9 box36647_11_gram810_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x42969264429692a4a264a452425121a9429692a19164 box36647_11_gram810_run16_eq (box36647_11_gram810_run24_eq)))

def box36647_11_gram810 : Tree 11 := .close 27 0x42969264429692a4a264a452425121a9429692a191646152a96121a9619491646152a96121a961949154615221a9a96495649154a451
private theorem box36647_11_gram810_checked : box36647_11_gram810.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram806_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram810_run (by decide +kernel)

def box36647_11_gram806 : Tree 11 := .split 0 0x0 4 5 (124518222493661) box36647_11_gram807 box36647_11_gram810
private theorem box36647_11_gram806_checked : box36647_11_gram806.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram805_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram806_run box36647_11_gram806_left_eq box36647_11_gram806_right_eq box36647_11_gram807_checked box36647_11_gram810_checked

private def box36647_11_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram805_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_11_gram811_run0 : Option (Grid 11) := box36647_11_gram811_run0Rows.map Grid.ofRows
private theorem box36647_11_gram811_run0_eq : (box36647_11_gram805_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_11_gram811_run0 := by decide +kernel

private theorem box36647_11_gram811_run : box36647_11_gram805_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_11_gram811_run0 :=
  box36647_11_gram811_run0_eq

private def box36647_11_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram811_run0 0 0 4 5 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram811_left : Option (Grid 11) := box36647_11_gram811_leftRows.map Grid.ofRows
private theorem box36647_11_gram811_left_eq : splitChild? row36647Orientation.signs box36647_11_gram811_run0 0 0 4 5 (124518222493661) false = box36647_11_gram811_left := by decide +kernel

private def box36647_11_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram811_run0 0 0 4 5 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram811_right : Option (Grid 11) := box36647_11_gram811_rightRows.map Grid.ofRows
private theorem box36647_11_gram811_right_eq : splitChild? row36647Orientation.signs box36647_11_gram811_run0 0 0 4 5 (124518222493661) true = box36647_11_gram811_right := by decide +kernel

private def box36647_11_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram811_left.bind (run row36647Orientation.signs 8 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154615221a942a6a465a96495649154a451))).map Grid.toRows)
private def box36647_11_gram812_run0 : Option (Grid 11) := box36647_11_gram812_run0Rows.map Grid.ofRows
private theorem box36647_11_gram812_run0_eq : (box36647_11_gram811_left.bind (run row36647Orientation.signs 8 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154615221a942a6a465a96495649154a451)) = box36647_11_gram812_run0 := by decide +kernel

private def box36647_11_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram812_run0.bind (run row36647Orientation.signs 8 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154))).map Grid.toRows)
private def box36647_11_gram812_run8 : Option (Grid 11) := box36647_11_gram812_run8Rows.map Grid.ofRows
private theorem box36647_11_gram812_run8_eq : (box36647_11_gram812_run0.bind (run row36647Orientation.signs 8 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154)) = box36647_11_gram812_run8 := by decide +kernel

private def box36647_11_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram812_run8.bind (run row36647Orientation.signs 8 0x425121a9a26542656542a961425121a9))).map Grid.toRows)
private def box36647_11_gram812_run16 : Option (Grid 11) := box36647_11_gram812_run16Rows.map Grid.ofRows
private theorem box36647_11_gram812_run16_eq : (box36647_11_gram812_run8.bind (run row36647Orientation.signs 8 0x425121a9a26542656542a961425121a9)) = box36647_11_gram812_run16 := by decide +kernel

private theorem box36647_11_gram812_run : box36647_11_gram811_left.bind (run row36647Orientation.signs 24 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154615221a942a6a465a96495649154a451) = box36647_11_gram812_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154615221a942a6a465a96495649154a451 box36647_11_gram812_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154 box36647_11_gram812_run8_eq (box36647_11_gram812_run16_eq))

def box36647_11_gram812 : Tree 11 := .close 24 0x425121a9a26542656542a961425121a942a6a26561526542425121a661949154615221a942a6a465a96495649154a451
private theorem box36647_11_gram812_checked : box36647_11_gram812.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram811_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram812_run (by decide +kernel)

private def box36647_11_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram811_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a99164615221a942a66194a9649154a451))).map Grid.toRows)
private def box36647_11_gram813_run0 : Option (Grid 11) := box36647_11_gram813_run0Rows.map Grid.ofRows
private theorem box36647_11_gram813_run0_eq : (box36647_11_gram811_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a99164615221a942a66194a9649154a451)) = box36647_11_gram813_run0 := by decide +kernel

private def box36647_11_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram813_run0.bind (run row36647Orientation.signs 6 0x429692a4a264a462425121a9))).map Grid.toRows)
private def box36647_11_gram813_run8 : Option (Grid 11) := box36647_11_gram813_run8Rows.map Grid.ofRows
private theorem box36647_11_gram813_run8_eq : (box36647_11_gram813_run0.bind (run row36647Orientation.signs 6 0x429692a4a264a462425121a9)) = box36647_11_gram813_run8 := by decide +kernel

private theorem box36647_11_gram813_run : box36647_11_gram811_right.bind (run row36647Orientation.signs 14 0x429692a4a264a462425121a99164615221a942a66194a9649154a451) = box36647_11_gram813_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x429692a4a264a462425121a99164615221a942a66194a9649154a451 box36647_11_gram813_run0_eq (box36647_11_gram813_run8_eq)

def box36647_11_gram813 : Tree 11 := .close 14 0x429692a4a264a462425121a99164615221a942a66194a9649154a451
private theorem box36647_11_gram813_checked : box36647_11_gram813.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram811_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram813_run (by decide +kernel)

def box36647_11_gram811 : Tree 11 := .split 1 0x9564 4 5 (124518222493661) box36647_11_gram812 box36647_11_gram813
private theorem box36647_11_gram811_checked : box36647_11_gram811.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram805_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram811_run box36647_11_gram811_left_eq box36647_11_gram811_right_eq box36647_11_gram812_checked box36647_11_gram813_checked

def box36647_11_gram805 : Tree 11 := .split 1 0xa265 4 6 (-124518222493662) box36647_11_gram806 box36647_11_gram811
private theorem box36647_11_gram805_checked : box36647_11_gram805.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram804_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram805_run box36647_11_gram805_left_eq box36647_11_gram805_right_eq box36647_11_gram806_checked box36647_11_gram811_checked

private def box36647_11_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram804_right.bind (run row36647Orientation.signs 1 0x7652))).map Grid.toRows)
private def box36647_11_gram814_run0 : Option (Grid 11) := box36647_11_gram814_run0Rows.map Grid.ofRows
private theorem box36647_11_gram814_run0_eq : (box36647_11_gram804_right.bind (run row36647Orientation.signs 1 0x7652)) = box36647_11_gram814_run0 := by decide +kernel

private theorem box36647_11_gram814_run : box36647_11_gram804_right.bind (run row36647Orientation.signs 1 0x7652) = box36647_11_gram814_run0 :=
  box36647_11_gram814_run0_eq

private def box36647_11_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram814_run0 0 0 4 6 (-124518222493662) false).map Grid.toRows)
private def box36647_11_gram814_left : Option (Grid 11) := box36647_11_gram814_leftRows.map Grid.ofRows
private theorem box36647_11_gram814_left_eq : splitChild? row36647Orientation.signs box36647_11_gram814_run0 0 0 4 6 (-124518222493662) false = box36647_11_gram814_left := by decide +kernel

private def box36647_11_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram814_run0 0 0 4 6 (-124518222493662) true).map Grid.toRows)
private def box36647_11_gram814_right : Option (Grid 11) := box36647_11_gram814_rightRows.map Grid.ofRows
private theorem box36647_11_gram814_right_eq : splitChild? row36647Orientation.signs box36647_11_gram814_run0 0 0 4 6 (-124518222493662) true = box36647_11_gram814_right := by decide +kernel

private def box36647_11_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram814_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_11_gram815_run0 : Option (Grid 11) := box36647_11_gram815_run0Rows.map Grid.ofRows
private theorem box36647_11_gram815_run0_eq : (box36647_11_gram814_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_11_gram815_run0 := by decide +kernel

private theorem box36647_11_gram815_run : box36647_11_gram814_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_11_gram815_run0 :=
  box36647_11_gram815_run0_eq

private def box36647_11_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram815_run0 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram815_left : Option (Grid 11) := box36647_11_gram815_leftRows.map Grid.ofRows
private theorem box36647_11_gram815_left_eq : splitChild? row36647Orientation.signs box36647_11_gram815_run0 0 0 5 6 (174423483979417) false = box36647_11_gram815_left := by decide +kernel

private def box36647_11_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram815_run0 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram815_right : Option (Grid 11) := box36647_11_gram815_rightRows.map Grid.ofRows
private theorem box36647_11_gram815_right_eq : splitChild? row36647Orientation.signs box36647_11_gram815_run0 0 0 5 6 (174423483979417) true = box36647_11_gram815_right := by decide +kernel

private def box36647_11_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram815_left.bind (run row36647Orientation.signs 8 0x4296926492a1425121a942969154956292a1a961619491549562615292a121a5a265))).map Grid.toRows)
private def box36647_11_gram816_run0 : Option (Grid 11) := box36647_11_gram816_run0Rows.map Grid.ofRows
private theorem box36647_11_gram816_run0_eq : (box36647_11_gram815_left.bind (run row36647Orientation.signs 8 0x4296926492a1425121a942969154956292a1a961619491549562615292a121a5a265)) = box36647_11_gram816_run0 := by decide +kernel

private def box36647_11_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram816_run0.bind (run row36647Orientation.signs 8 0x4296926492a1425121a942969154956292a1))).map Grid.toRows)
private def box36647_11_gram816_run8 : Option (Grid 11) := box36647_11_gram816_run8Rows.map Grid.ofRows
private theorem box36647_11_gram816_run8_eq : (box36647_11_gram816_run0.bind (run row36647Orientation.signs 8 0x4296926492a1425121a942969154956292a1)) = box36647_11_gram816_run8 := by decide +kernel

private def box36647_11_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram816_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_11_gram816_run16 : Option (Grid 11) := box36647_11_gram816_run16Rows.map Grid.ofRows
private theorem box36647_11_gram816_run16_eq : (box36647_11_gram816_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_11_gram816_run16 := by decide +kernel

private theorem box36647_11_gram816_run : box36647_11_gram815_left.bind (run row36647Orientation.signs 17 0x4296926492a1425121a942969154956292a1a961619491549562615292a121a5a265) = box36647_11_gram816_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x4296926492a1425121a942969154956292a1a961619491549562615292a121a5a265 box36647_11_gram816_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x4296926492a1425121a942969154956292a1 box36647_11_gram816_run8_eq (box36647_11_gram816_run16_eq))

def box36647_11_gram816 : Tree 11 := .close 17 0x4296926492a1425121a942969154956292a1a961619491549562615292a121a5a265
private theorem box36647_11_gram816_checked : box36647_11_gram816.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram815_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram816_run (by decide +kernel)

private def box36647_11_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram815_right.bind (run row36647Orientation.signs 8 0x4296926492a1425121a94296a9649154a45292a14251427642a521a5a2659564915495627652))).map Grid.toRows)
private def box36647_11_gram817_run0 : Option (Grid 11) := box36647_11_gram817_run0Rows.map Grid.ofRows
private theorem box36647_11_gram817_run0_eq : (box36647_11_gram815_right.bind (run row36647Orientation.signs 8 0x4296926492a1425121a94296a9649154a45292a14251427642a521a5a2659564915495627652)) = box36647_11_gram817_run0 := by decide +kernel

private def box36647_11_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram817_run0.bind (run row36647Orientation.signs 8 0x4296926492a1425121a94296a9649154a45292a14251))).map Grid.toRows)
private def box36647_11_gram817_run8 : Option (Grid 11) := box36647_11_gram817_run8Rows.map Grid.ofRows
private theorem box36647_11_gram817_run8_eq : (box36647_11_gram817_run0.bind (run row36647Orientation.signs 8 0x4296926492a1425121a94296a9649154a45292a14251)) = box36647_11_gram817_run8 := by decide +kernel

private def box36647_11_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram817_run8.bind (run row36647Orientation.signs 3 0x4296926492a1))).map Grid.toRows)
private def box36647_11_gram817_run16 : Option (Grid 11) := box36647_11_gram817_run16Rows.map Grid.ofRows
private theorem box36647_11_gram817_run16_eq : (box36647_11_gram817_run8.bind (run row36647Orientation.signs 3 0x4296926492a1)) = box36647_11_gram817_run16 := by decide +kernel

private theorem box36647_11_gram817_run : box36647_11_gram815_right.bind (run row36647Orientation.signs 19 0x4296926492a1425121a94296a9649154a45292a14251427642a521a5a2659564915495627652) = box36647_11_gram817_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x4296926492a1425121a94296a9649154a45292a14251427642a521a5a2659564915495627652 box36647_11_gram817_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x4296926492a1425121a94296a9649154a45292a14251 box36647_11_gram817_run8_eq (box36647_11_gram817_run16_eq))

def box36647_11_gram817 : Tree 11 := .close 19 0x4296926492a1425121a94296a9649154a45292a14251427642a521a5a2659564915495627652
private theorem box36647_11_gram817_checked : box36647_11_gram817.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram815_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram817_run (by decide +kernel)

def box36647_11_gram815 : Tree 11 := .split 3 0x9154a9649564 5 6 (174423483979417) box36647_11_gram816 box36647_11_gram817
private theorem box36647_11_gram815_checked : box36647_11_gram815.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram814_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram815_run box36647_11_gram815_left_eq box36647_11_gram815_right_eq box36647_11_gram816_checked box36647_11_gram817_checked

private def box36647_11_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram814_right.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_11_gram818_run0 : Option (Grid 11) := box36647_11_gram818_run0Rows.map Grid.ofRows
private theorem box36647_11_gram818_run0_eq : (box36647_11_gram814_right.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_11_gram818_run0 := by decide +kernel

private theorem box36647_11_gram818_run : box36647_11_gram814_right.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_11_gram818_run0 :=
  box36647_11_gram818_run0_eq

private def box36647_11_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram818_run0 0 0 5 6 (174423483979417) false).map Grid.toRows)
private def box36647_11_gram818_left : Option (Grid 11) := box36647_11_gram818_leftRows.map Grid.ofRows
private theorem box36647_11_gram818_left_eq : splitChild? row36647Orientation.signs box36647_11_gram818_run0 0 0 5 6 (174423483979417) false = box36647_11_gram818_left := by decide +kernel

private def box36647_11_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram818_run0 0 0 5 6 (174423483979417) true).map Grid.toRows)
private def box36647_11_gram818_right : Option (Grid 11) := box36647_11_gram818_rightRows.map Grid.ofRows
private theorem box36647_11_gram818_right_eq : splitChild? row36647Orientation.signs box36647_11_gram818_run0 0 0 5 6 (174423483979417) true = box36647_11_gram818_right := by decide +kernel

private def box36647_11_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram818_left.bind (run row36647Orientation.signs 8 0x629492646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265))).map Grid.toRows)
private def box36647_11_gram819_run0 : Option (Grid 11) := box36647_11_gram819_run0Rows.map Grid.ofRows
private theorem box36647_11_gram819_run0_eq : (box36647_11_gram818_left.bind (run row36647Orientation.signs 8 0x629492646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265)) = box36647_11_gram819_run0 := by decide +kernel

private def box36647_11_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram819_run0.bind (run row36647Orientation.signs 8 0x629492646472764292a1425121a942767694a96491549562))).map Grid.toRows)
private def box36647_11_gram819_run8 : Option (Grid 11) := box36647_11_gram819_run8Rows.map Grid.ofRows
private theorem box36647_11_gram819_run8_eq : (box36647_11_gram819_run0.bind (run row36647Orientation.signs 8 0x629492646472764292a1425121a942767694a96491549562)) = box36647_11_gram819_run8 := by decide +kernel

private def box36647_11_gram819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram819_run8.bind (run row36647Orientation.signs 4 0x6294926464727642))).map Grid.toRows)
private def box36647_11_gram819_run16 : Option (Grid 11) := box36647_11_gram819_run16Rows.map Grid.ofRows
private theorem box36647_11_gram819_run16_eq : (box36647_11_gram819_run8.bind (run row36647Orientation.signs 4 0x6294926464727642)) = box36647_11_gram819_run16 := by decide +kernel

private theorem box36647_11_gram819_run : box36647_11_gram818_left.bind (run row36647Orientation.signs 20 0x629492646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265) = box36647_11_gram819_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x629492646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265 box36647_11_gram819_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x629492646472764292a1425121a942767694a96491549562 box36647_11_gram819_run8_eq (box36647_11_gram819_run16_eq))

def box36647_11_gram819 : Tree 11 := .close 20 0x629492646472764292a1425121a942767694a964915495627462a45292a1425142a621a57465a265
private theorem box36647_11_gram819_checked : box36647_11_gram819.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram818_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram819_run (by decide +kernel)

private def box36647_11_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram818_right.bind (run row36647Orientation.signs 8 0x425142969274217471a2746276424251427642a521a57465a2657652))).map Grid.toRows)
private def box36647_11_gram820_run0 : Option (Grid 11) := box36647_11_gram820_run0Rows.map Grid.ofRows
private theorem box36647_11_gram820_run0_eq : (box36647_11_gram818_right.bind (run row36647Orientation.signs 8 0x425142969274217471a2746276424251427642a521a57465a2657652)) = box36647_11_gram820_run0 := by decide +kernel

private def box36647_11_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram820_run0.bind (run row36647Orientation.signs 6 0x425142969274217471a27462))).map Grid.toRows)
private def box36647_11_gram820_run8 : Option (Grid 11) := box36647_11_gram820_run8Rows.map Grid.ofRows
private theorem box36647_11_gram820_run8_eq : (box36647_11_gram820_run0.bind (run row36647Orientation.signs 6 0x425142969274217471a27462)) = box36647_11_gram820_run8 := by decide +kernel

private theorem box36647_11_gram820_run : box36647_11_gram818_right.bind (run row36647Orientation.signs 14 0x425142969274217471a2746276424251427642a521a57465a2657652) = box36647_11_gram820_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x425142969274217471a2746276424251427642a521a57465a2657652 box36647_11_gram820_run0_eq (box36647_11_gram820_run8_eq)

def box36647_11_gram820 : Tree 11 := .close 14 0x425142969274217471a2746276424251427642a521a57465a2657652
private theorem box36647_11_gram820_checked : box36647_11_gram820.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram818_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram820_run (by decide +kernel)

def box36647_11_gram818 : Tree 11 := .split 3 0x9154a9649564 5 6 (174423483979417) box36647_11_gram819 box36647_11_gram820
private theorem box36647_11_gram818_checked : box36647_11_gram818.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram814_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram818_run box36647_11_gram818_left_eq box36647_11_gram818_right_eq box36647_11_gram819_checked box36647_11_gram820_checked

def box36647_11_gram814 : Tree 11 := .split 1 0x7652 4 6 (-124518222493662) box36647_11_gram815 box36647_11_gram818
private theorem box36647_11_gram814_checked : box36647_11_gram814.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram804_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram814_run box36647_11_gram814_left_eq box36647_11_gram814_right_eq box36647_11_gram815_checked box36647_11_gram818_checked

def box36647_11_gram804 : Tree 11 := .split 0 0x0 5 6 (149470853236539) box36647_11_gram805 box36647_11_gram814
theorem box36647_11_gram804_checked : box36647_11_gram804.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram778_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram804_run box36647_11_gram804_left_eq box36647_11_gram804_right_eq box36647_11_gram805_checked box36647_11_gram814_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
