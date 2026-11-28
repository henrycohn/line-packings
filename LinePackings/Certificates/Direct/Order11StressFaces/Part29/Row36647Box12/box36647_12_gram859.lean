module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_12_gram859_run : box36647_12_gram837_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram837_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram837_right

private def box36647_12_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram837_right 0 0 4 5 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram859_left : Option (Grid 11) := box36647_12_gram859_leftRows.map Grid.ofRows
private theorem box36647_12_gram859_left_eq : splitChild? row36647Orientation.signs box36647_12_gram837_right 0 0 4 5 (125243122861795) false = box36647_12_gram859_left := by decide +kernel

private def box36647_12_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram837_right 0 0 4 5 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram859_right : Option (Grid 11) := box36647_12_gram859_rightRows.map Grid.ofRows
private theorem box36647_12_gram859_right_eq : splitChild? row36647Orientation.signs box36647_12_gram837_right 0 0 4 5 (125243122861795) true = box36647_12_gram859_right := by decide +kernel

private def box36647_12_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram859_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_12_gram860_run0 : Option (Grid 11) := box36647_12_gram860_run0Rows.map Grid.ofRows
private theorem box36647_12_gram860_run0_eq : (box36647_12_gram859_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_12_gram860_run0 := by decide +kernel

private theorem box36647_12_gram860_run : box36647_12_gram859_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_12_gram860_run0 :=
  box36647_12_gram860_run0_eq

private def box36647_12_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram860_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram860_left : Option (Grid 11) := box36647_12_gram860_leftRows.map Grid.ofRows
private theorem box36647_12_gram860_left_eq : splitChild? row36647Orientation.signs box36647_12_gram860_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram860_left := by decide +kernel

private def box36647_12_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram860_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram860_right : Option (Grid 11) := box36647_12_gram860_rightRows.map Grid.ofRows
private theorem box36647_12_gram860_right_eq : splitChild? row36647Orientation.signs box36647_12_gram860_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram860_right := by decide +kernel

private def box36647_12_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram860_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_12_gram861_run0 : Option (Grid 11) := box36647_12_gram861_run0Rows.map Grid.ofRows
private theorem box36647_12_gram861_run0_eq : (box36647_12_gram860_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_12_gram861_run0 := by decide +kernel

private theorem box36647_12_gram861_run : box36647_12_gram860_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_12_gram861_run0 :=
  box36647_12_gram861_run0_eq

private def box36647_12_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram861_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram861_left : Option (Grid 11) := box36647_12_gram861_leftRows.map Grid.ofRows
private theorem box36647_12_gram861_left_eq : splitChild? row36647Orientation.signs box36647_12_gram861_run0 0 0 5 6 (125243122861795) false = box36647_12_gram861_left := by decide +kernel

private def box36647_12_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram861_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram861_right : Option (Grid 11) := box36647_12_gram861_rightRows.map Grid.ofRows
private theorem box36647_12_gram861_right_eq : splitChild? row36647Orientation.signs box36647_12_gram861_run0 0 0 5 6 (125243122861795) true = box36647_12_gram861_right := by decide +kernel

private def box36647_12_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram861_left.bind (run row36647Orientation.signs 8 0x425142a6a46521a4a462a4526542425121a942a6a465a265))).map Grid.toRows)
private def box36647_12_gram862_run0 : Option (Grid 11) := box36647_12_gram862_run0Rows.map Grid.ofRows
private theorem box36647_12_gram862_run0_eq : (box36647_12_gram861_left.bind (run row36647Orientation.signs 8 0x425142a6a46521a4a462a4526542425121a942a6a465a265)) = box36647_12_gram862_run0 := by decide +kernel

private def box36647_12_gram862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram862_run0.bind (run row36647Orientation.signs 4 0x425142a6a46521a4))).map Grid.toRows)
private def box36647_12_gram862_run8 : Option (Grid 11) := box36647_12_gram862_run8Rows.map Grid.ofRows
private theorem box36647_12_gram862_run8_eq : (box36647_12_gram862_run0.bind (run row36647Orientation.signs 4 0x425142a6a46521a4)) = box36647_12_gram862_run8 := by decide +kernel

private theorem box36647_12_gram862_run : box36647_12_gram861_left.bind (run row36647Orientation.signs 12 0x425142a6a46521a4a462a4526542425121a942a6a465a265) = box36647_12_gram862_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x425142a6a46521a4a462a4526542425121a942a6a465a265 box36647_12_gram862_run0_eq (box36647_12_gram862_run8_eq)

def box36647_12_gram862 : Tree 11 := .close 12 0x425142a6a46521a4a462a4526542425121a942a6a465a265
private theorem box36647_12_gram862_checked : box36647_12_gram862.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram861_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram862_run (by decide +kernel)

private def box36647_12_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram861_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a9a9649154a452425121a942a6a2659564))).map Grid.toRows)
private def box36647_12_gram863_run0 : Option (Grid 11) := box36647_12_gram863_run0Rows.map Grid.ofRows
private theorem box36647_12_gram863_run0_eq : (box36647_12_gram861_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462425121a9a9649154a452425121a942a6a2659564)) = box36647_12_gram863_run0 := by decide +kernel

private def box36647_12_gram863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram863_run0.bind (run row36647Orientation.signs 6 0x429692a4a964a462425121a9))).map Grid.toRows)
private def box36647_12_gram863_run8 : Option (Grid 11) := box36647_12_gram863_run8Rows.map Grid.ofRows
private theorem box36647_12_gram863_run8_eq : (box36647_12_gram863_run0.bind (run row36647Orientation.signs 6 0x429692a4a964a462425121a9)) = box36647_12_gram863_run8 := by decide +kernel

private theorem box36647_12_gram863_run : box36647_12_gram861_right.bind (run row36647Orientation.signs 14 0x429692a4a964a462425121a9a9649154a452425121a942a6a2659564) = box36647_12_gram863_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x429692a4a964a462425121a9a9649154a452425121a942a6a2659564 box36647_12_gram863_run0_eq (box36647_12_gram863_run8_eq)

def box36647_12_gram863 : Tree 11 := .close 14 0x429692a4a964a462425121a9a9649154a452425121a942a6a2659564
private theorem box36647_12_gram863_checked : box36647_12_gram863.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram861_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram863_run (by decide +kernel)

def box36647_12_gram861 : Tree 11 := .split 3 0x9154a9649564 5 6 (125243122861795) box36647_12_gram862 box36647_12_gram863
private theorem box36647_12_gram861_checked : box36647_12_gram861.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram860_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram861_run box36647_12_gram861_left_eq box36647_12_gram861_right_eq box36647_12_gram862_checked box36647_12_gram863_checked

private def box36647_12_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram860_right.bind (run row36647Orientation.signs 8 0x6542425121a942a6a2656542425121a9a961615221a96194915442a6a9649564))).map Grid.toRows)
private def box36647_12_gram864_run0 : Option (Grid 11) := box36647_12_gram864_run0Rows.map Grid.ofRows
private theorem box36647_12_gram864_run0_eq : (box36647_12_gram860_right.bind (run row36647Orientation.signs 8 0x6542425121a942a6a2656542425121a9a961615221a96194915442a6a9649564)) = box36647_12_gram864_run0 := by decide +kernel

private def box36647_12_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram864_run0.bind (run row36647Orientation.signs 8 0x6542425121a942a6a2656542425121a9))).map Grid.toRows)
private def box36647_12_gram864_run8 : Option (Grid 11) := box36647_12_gram864_run8Rows.map Grid.ofRows
private theorem box36647_12_gram864_run8_eq : (box36647_12_gram864_run0.bind (run row36647Orientation.signs 8 0x6542425121a942a6a2656542425121a9)) = box36647_12_gram864_run8 := by decide +kernel

private theorem box36647_12_gram864_run : box36647_12_gram860_right.bind (run row36647Orientation.signs 16 0x6542425121a942a6a2656542425121a9a961615221a96194915442a6a9649564) = box36647_12_gram864_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6542425121a942a6a2656542425121a9a961615221a96194915442a6a9649564 box36647_12_gram864_run0_eq (box36647_12_gram864_run8_eq)

def box36647_12_gram864 : Tree 11 := .close 16 0x6542425121a942a6a2656542425121a9a961615221a96194915442a6a9649564
private theorem box36647_12_gram864_checked : box36647_12_gram864.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram860_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram864_run (by decide +kernel)

def box36647_12_gram860 : Tree 11 := .split 1 0xa451 4 6 (-125243122861796) box36647_12_gram861 box36647_12_gram864
private theorem box36647_12_gram860_checked : box36647_12_gram860.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram859_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram860_run box36647_12_gram860_left_eq box36647_12_gram860_right_eq box36647_12_gram861_checked box36647_12_gram864_checked

private def box36647_12_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram859_right.bind (run row36647Orientation.signs 3 0x91549564a451))).map Grid.toRows)
private def box36647_12_gram865_run0 : Option (Grid 11) := box36647_12_gram865_run0Rows.map Grid.ofRows
private theorem box36647_12_gram865_run0_eq : (box36647_12_gram859_right.bind (run row36647Orientation.signs 3 0x91549564a451)) = box36647_12_gram865_run0 := by decide +kernel

private theorem box36647_12_gram865_run : box36647_12_gram859_right.bind (run row36647Orientation.signs 3 0x91549564a451) = box36647_12_gram865_run0 :=
  box36647_12_gram865_run0_eq

private def box36647_12_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram865_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram865_left : Option (Grid 11) := box36647_12_gram865_leftRows.map Grid.ofRows
private theorem box36647_12_gram865_left_eq : splitChild? row36647Orientation.signs box36647_12_gram865_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram865_left := by decide +kernel

private def box36647_12_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram865_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram865_right : Option (Grid 11) := box36647_12_gram865_rightRows.map Grid.ofRows
private theorem box36647_12_gram865_right_eq : splitChild? row36647Orientation.signs box36647_12_gram865_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram865_right := by decide +kernel

private def box36647_12_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram865_left.bind (run row36647Orientation.signs 8 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164615221a961949154a964986495648654))).map Grid.toRows)
private def box36647_12_gram866_run0 : Option (Grid 11) := box36647_12_gram866_run0Rows.map Grid.ofRows
private theorem box36647_12_gram866_run0_eq : (box36647_12_gram865_left.bind (run row36647Orientation.signs 8 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164615221a961949154a964986495648654)) = box36647_12_gram866_run0 := by decide +kernel

private def box36647_12_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram866_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164))).map Grid.toRows)
private def box36647_12_gram866_run8 : Option (Grid 11) := box36647_12_gram866_run8Rows.map Grid.ofRows
private theorem box36647_12_gram866_run8_eq : (box36647_12_gram866_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164)) = box36647_12_gram866_run8 := by decide +kernel

private def box36647_12_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram866_run8.bind (run row36647Orientation.signs 8 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a9))).map Grid.toRows)
private def box36647_12_gram866_run16 : Option (Grid 11) := box36647_12_gram866_run16Rows.map Grid.ofRows
private theorem box36647_12_gram866_run16_eq : (box36647_12_gram866_run8.bind (run row36647Orientation.signs 8 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a9)) = box36647_12_gram866_run16 := by decide +kernel

private def box36647_12_gram866_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram866_run16.bind (run row36647Orientation.signs 7 0x4296926492a1a961a2649164a452))).map Grid.toRows)
private def box36647_12_gram866_run24 : Option (Grid 11) := box36647_12_gram866_run24Rows.map Grid.ofRows
private theorem box36647_12_gram866_run24_eq : (box36647_12_gram866_run16.bind (run row36647Orientation.signs 7 0x4296926492a1a961a2649164a452)) = box36647_12_gram866_run24 := by decide +kernel

private theorem box36647_12_gram866_run : box36647_12_gram865_left.bind (run row36647Orientation.signs 31 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164615221a961949154a964986495648654) = box36647_12_gram866_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164615221a961949154a964986495648654 box36647_12_gram866_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164 box36647_12_gram866_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a9 box36647_12_gram866_run16_eq (box36647_12_gram866_run24_eq)))

def box36647_12_gram866 : Tree 11 := .close 31 0x4296926492a1a961a2649164a452425121a942966184916492a1a96181a961849164615281a921a9a96161949164615221a961949154a964986495648654
private theorem box36647_12_gram866_checked : box36647_12_gram866.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram865_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram866_run (by decide +kernel)

private def box36647_12_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram865_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a991649154615221a942a66194a9649564))).map Grid.toRows)
private def box36647_12_gram867_run0 : Option (Grid 11) := box36647_12_gram867_run0Rows.map Grid.ofRows
private theorem box36647_12_gram867_run0_eq : (box36647_12_gram865_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a991649154615221a942a66194a9649564)) = box36647_12_gram867_run0 := by decide +kernel

private def box36647_12_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram867_run0.bind (run row36647Orientation.signs 7 0x429692a4a264a462a961425121a9))).map Grid.toRows)
private def box36647_12_gram867_run8 : Option (Grid 11) := box36647_12_gram867_run8Rows.map Grid.ofRows
private theorem box36647_12_gram867_run8_eq : (box36647_12_gram867_run0.bind (run row36647Orientation.signs 7 0x429692a4a264a462a961425121a9)) = box36647_12_gram867_run8 := by decide +kernel

private theorem box36647_12_gram867_run : box36647_12_gram865_right.bind (run row36647Orientation.signs 15 0x429692a4a264a462a961425121a991649154615221a942a66194a9649564) = box36647_12_gram867_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x429692a4a264a462a961425121a991649154615221a942a66194a9649564 box36647_12_gram867_run0_eq (box36647_12_gram867_run8_eq)

def box36647_12_gram867 : Tree 11 := .close 15 0x429692a4a264a462a961425121a991649154615221a942a66194a9649564
private theorem box36647_12_gram867_checked : box36647_12_gram867.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram865_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram867_run (by decide +kernel)

def box36647_12_gram865 : Tree 11 := .split 3 0x91549564a451 4 6 (-125243122861796) box36647_12_gram866 box36647_12_gram867
private theorem box36647_12_gram865_checked : box36647_12_gram865.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram859_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram865_run box36647_12_gram865_left_eq box36647_12_gram865_right_eq box36647_12_gram866_checked box36647_12_gram867_checked

def box36647_12_gram859 : Tree 11 := .split 0 0x0 4 5 (125243122861795) box36647_12_gram860 box36647_12_gram865
theorem box36647_12_gram859_checked : box36647_12_gram859.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram837_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram859_run box36647_12_gram859_left_eq box36647_12_gram859_right_eq box36647_12_gram860_checked box36647_12_gram865_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
