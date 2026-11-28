module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram104_right.bind (run row36647Orientation.signs 6 0x927676a5a752615221a5a265))).map Grid.toRows)
private def box36647_0_gram124_run0 : Option (Grid 11) := box36647_0_gram124_run0Rows.map Grid.ofRows
private theorem box36647_0_gram124_run0_eq : (box36647_0_gram104_right.bind (run row36647Orientation.signs 6 0x927676a5a752615221a5a265)) = box36647_0_gram124_run0 := by decide +kernel

private theorem box36647_0_gram124_run : box36647_0_gram104_right.bind (run row36647Orientation.signs 6 0x927676a5a752615221a5a265) = box36647_0_gram124_run0 :=
  box36647_0_gram124_run0_eq

private def box36647_0_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram124_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram124_left : Option (Grid 11) := box36647_0_gram124_leftRows.map Grid.ofRows
private theorem box36647_0_gram124_left_eq : splitChild? row36647Orientation.signs box36647_0_gram124_run0 0 0 4 5 (12558258973617) false = box36647_0_gram124_left := by decide +kernel

private def box36647_0_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram124_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram124_right : Option (Grid 11) := box36647_0_gram124_rightRows.map Grid.ofRows
private theorem box36647_0_gram124_right_eq : splitChild? row36647Orientation.signs box36647_0_gram124_run0 0 0 4 5 (12558258973617) true = box36647_0_gram124_right := by decide +kernel

private def box36647_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram124_left.bind (run row36647Orientation.signs 6 0x90419154a451425140515041))).map Grid.toRows)
private def box36647_0_gram125_run0 : Option (Grid 11) := box36647_0_gram125_run0Rows.map Grid.ofRows
private theorem box36647_0_gram125_run0_eq : (box36647_0_gram124_left.bind (run row36647Orientation.signs 6 0x90419154a451425140515041)) = box36647_0_gram125_run0 := by decide +kernel

private theorem box36647_0_gram125_run : box36647_0_gram124_left.bind (run row36647Orientation.signs 6 0x90419154a451425140515041) = box36647_0_gram125_run0 :=
  box36647_0_gram125_run0_eq

private def box36647_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram125_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram125_left : Option (Grid 11) := box36647_0_gram125_leftRows.map Grid.ofRows
private theorem box36647_0_gram125_left_eq : splitChild? row36647Orientation.signs box36647_0_gram125_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram125_left := by decide +kernel

private def box36647_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram125_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram125_right : Option (Grid 11) := box36647_0_gram125_rightRows.map Grid.ofRows
private theorem box36647_0_gram125_right_eq : splitChild? row36647Orientation.signs box36647_0_gram125_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram125_right := by decide +kernel

private def box36647_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram125_left.bind (run row36647Orientation.signs 5 0x429692a682a68694a964))).map Grid.toRows)
private def box36647_0_gram126_run0 : Option (Grid 11) := box36647_0_gram126_run0Rows.map Grid.ofRows
private theorem box36647_0_gram126_run0_eq : (box36647_0_gram125_left.bind (run row36647Orientation.signs 5 0x429692a682a68694a964)) = box36647_0_gram126_run0 := by decide +kernel

private theorem box36647_0_gram126_run : box36647_0_gram125_left.bind (run row36647Orientation.signs 5 0x429692a682a68694a964) = box36647_0_gram126_run0 :=
  box36647_0_gram126_run0_eq

private def box36647_0_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram126_run0 0 0 5 6 (181641217566152) false).map Grid.toRows)
private def box36647_0_gram126_left : Option (Grid 11) := box36647_0_gram126_leftRows.map Grid.ofRows
private theorem box36647_0_gram126_left_eq : splitChild? row36647Orientation.signs box36647_0_gram126_run0 0 0 5 6 (181641217566152) false = box36647_0_gram126_left := by decide +kernel

private def box36647_0_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram126_run0 0 0 5 6 (181641217566152) true).map Grid.toRows)
private def box36647_0_gram126_right : Option (Grid 11) := box36647_0_gram126_rightRows.map Grid.ofRows
private theorem box36647_0_gram126_right_eq : splitChild? row36647Orientation.signs box36647_0_gram126_run0 0 0 5 6 (181641217566152) true = box36647_0_gram126_right := by decide +kernel

private def box36647_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram126_left.bind (run row36647Orientation.signs 4 0x85a6a26550626052))).map Grid.toRows)
private def box36647_0_gram127_run0 : Option (Grid 11) := box36647_0_gram127_run0Rows.map Grid.ofRows
private theorem box36647_0_gram127_run0_eq : (box36647_0_gram126_left.bind (run row36647Orientation.signs 4 0x85a6a26550626052)) = box36647_0_gram127_run0 := by decide +kernel

private theorem box36647_0_gram127_run : box36647_0_gram126_left.bind (run row36647Orientation.signs 4 0x85a6a26550626052) = box36647_0_gram127_run0 :=
  box36647_0_gram127_run0_eq

private def box36647_0_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram127_run0 0 0 4 5 (-448122456578) false).map Grid.toRows)
private def box36647_0_gram127_left : Option (Grid 11) := box36647_0_gram127_leftRows.map Grid.ofRows
private theorem box36647_0_gram127_left_eq : splitChild? row36647Orientation.signs box36647_0_gram127_run0 0 0 4 5 (-448122456578) false = box36647_0_gram127_left := by decide +kernel

private def box36647_0_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram127_run0 0 0 4 5 (-448122456578) true).map Grid.toRows)
private def box36647_0_gram127_right : Option (Grid 11) := box36647_0_gram127_rightRows.map Grid.ofRows
private theorem box36647_0_gram127_right_eq : splitChild? row36647Orientation.signs box36647_0_gram127_run0 0 0 4 5 (-448122456578) true = box36647_0_gram127_right := by decide +kernel

private def box36647_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram127_left.bind (run row36647Orientation.signs 8 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a4654265819461949564915461545062605240515041))).map Grid.toRows)
private def box36647_0_gram128_run0 : Option (Grid 11) := box36647_0_gram128_run0Rows.map Grid.ofRows
private theorem box36647_0_gram128_run0_eq : (box36647_0_gram127_left.bind (run row36647Orientation.signs 8 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a4654265819461949564915461545062605240515041)) = box36647_0_gram128_run0 := by decide +kernel

private def box36647_0_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram128_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a46542658194))).map Grid.toRows)
private def box36647_0_gram128_run8 : Option (Grid 11) := box36647_0_gram128_run8Rows.map Grid.ofRows
private theorem box36647_0_gram128_run8_eq : (box36647_0_gram128_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a46542658194)) = box36647_0_gram128_run8 := by decide +kernel

private def box36647_0_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram128_run8.bind (run row36647Orientation.signs 8 0xa4828210421082a940a881a686a4a084a96498548054a0626052))).map Grid.toRows)
private def box36647_0_gram128_run16 : Option (Grid 11) := box36647_0_gram128_run16Rows.map Grid.ofRows
private theorem box36647_0_gram128_run16_eq : (box36647_0_gram128_run8.bind (run row36647Orientation.signs 8 0xa4828210421082a940a881a686a4a084a96498548054a0626052)) = box36647_0_gram128_run16 := by decide +kernel

private def box36647_0_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram128_run16.bind (run row36647Orientation.signs 5 0xa4828210421082a940a8))).map Grid.toRows)
private def box36647_0_gram128_run24 : Option (Grid 11) := box36647_0_gram128_run24Rows.map Grid.ofRows
private theorem box36647_0_gram128_run24_eq : (box36647_0_gram128_run16.bind (run row36647Orientation.signs 5 0xa4828210421082a940a8)) = box36647_0_gram128_run24 := by decide +kernel

private theorem box36647_0_gram128_run : box36647_0_gram127_left.bind (run row36647Orientation.signs 29 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a4654265819461949564915461545062605240515041) = box36647_0_gram128_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a4654265819461949564915461545062605240515041 box36647_0_gram128_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a46542658194 box36647_0_gram128_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa4828210421082a940a881a686a4a084a96498548054a0626052 box36647_0_gram128_run16_eq (box36647_0_gram128_run24_eq)))

def box36647_0_gram128 : Tree 11 := .close 29 0xa4828210421082a940a881a686a4a084a96498548054a06260524051804185a681a686a5a4654265819461949564915461545062605240515041
private theorem box36647_0_gram128_checked : box36647_0_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram127_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram128_run (by decide +kernel)

private def box36647_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram127_right.bind (run row36647Orientation.signs 8 0x985491544051a465426595645062605242515041))).map Grid.toRows)
private def box36647_0_gram129_run0 : Option (Grid 11) := box36647_0_gram129_run0Rows.map Grid.ofRows
private theorem box36647_0_gram129_run0_eq : (box36647_0_gram127_right.bind (run row36647Orientation.signs 8 0x985491544051a465426595645062605242515041)) = box36647_0_gram129_run0 := by decide +kernel

private def box36647_0_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram129_run0.bind (run row36647Orientation.signs 2 0x98549154))).map Grid.toRows)
private def box36647_0_gram129_run8 : Option (Grid 11) := box36647_0_gram129_run8Rows.map Grid.ofRows
private theorem box36647_0_gram129_run8_eq : (box36647_0_gram129_run0.bind (run row36647Orientation.signs 2 0x98549154)) = box36647_0_gram129_run8 := by decide +kernel

private theorem box36647_0_gram129_run : box36647_0_gram127_right.bind (run row36647Orientation.signs 10 0x985491544051a465426595645062605242515041) = box36647_0_gram129_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x985491544051a465426595645062605242515041 box36647_0_gram129_run0_eq (box36647_0_gram129_run8_eq)

private def box36647_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram129_run8 0 0 4 6 (-181641217566153) false).map Grid.toRows)
private def box36647_0_gram129_left : Option (Grid 11) := box36647_0_gram129_leftRows.map Grid.ofRows
private theorem box36647_0_gram129_left_eq : splitChild? row36647Orientation.signs box36647_0_gram129_run8 0 0 4 6 (-181641217566153) false = box36647_0_gram129_left := by decide +kernel

private def box36647_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram129_run8 0 0 4 6 (-181641217566153) true).map Grid.toRows)
private def box36647_0_gram129_right : Option (Grid 11) := box36647_0_gram129_rightRows.map Grid.ofRows
private theorem box36647_0_gram129_right_eq : splitChild? row36647Orientation.signs box36647_0_gram129_run8 0 0 4 6 (-181641217566153) true = box36647_0_gram129_right := by decide +kernel

private def box36647_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram129_left.bind (run row36647Orientation.signs 8 0x504240818120821082a921a9429650849854925491548054804185a981a66194a96495646154))).map Grid.toRows)
private def box36647_0_gram130_run0 : Option (Grid 11) := box36647_0_gram130_run0Rows.map Grid.ofRows
private theorem box36647_0_gram130_run0_eq : (box36647_0_gram129_left.bind (run row36647Orientation.signs 8 0x504240818120821082a921a9429650849854925491548054804185a981a66194a96495646154)) = box36647_0_gram130_run0 := by decide +kernel

private def box36647_0_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram130_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a921a942965084985492549154))).map Grid.toRows)
private def box36647_0_gram130_run8 : Option (Grid 11) := box36647_0_gram130_run8Rows.map Grid.ofRows
private theorem box36647_0_gram130_run8_eq : (box36647_0_gram130_run0.bind (run row36647Orientation.signs 8 0x504240818120821082a921a942965084985492549154)) = box36647_0_gram130_run8 := by decide +kernel

private def box36647_0_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram130_run8.bind (run row36647Orientation.signs 3 0x504240818120))).map Grid.toRows)
private def box36647_0_gram130_run16 : Option (Grid 11) := box36647_0_gram130_run16Rows.map Grid.ofRows
private theorem box36647_0_gram130_run16_eq : (box36647_0_gram130_run8.bind (run row36647Orientation.signs 3 0x504240818120)) = box36647_0_gram130_run16 := by decide +kernel

private theorem box36647_0_gram130_run : box36647_0_gram129_left.bind (run row36647Orientation.signs 19 0x504240818120821082a921a9429650849854925491548054804185a981a66194a96495646154) = box36647_0_gram130_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x504240818120821082a921a9429650849854925491548054804185a981a66194a96495646154 box36647_0_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x504240818120821082a921a942965084985492549154 box36647_0_gram130_run8_eq (box36647_0_gram130_run16_eq))

def box36647_0_gram130 : Tree 11 := .close 19 0x504240818120821082a921a9429650849854925491548054804185a981a66194a96495646154
private theorem box36647_0_gram130_checked : box36647_0_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram129_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram130_run (by decide +kernel)

private def box36647_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram129_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082548054804185a981a921a642656194a9649564))).map Grid.toRows)
private def box36647_0_gram131_run0 : Option (Grid 11) := box36647_0_gram131_run0Rows.map Grid.ofRows
private theorem box36647_0_gram131_run0_eq : (box36647_0_gram129_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082548054804185a981a921a642656194a9649564)) = box36647_0_gram131_run0 := by decide +kernel

private def box36647_0_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram131_run0.bind (run row36647Orientation.signs 7 0x1052504240818120821082548054))).map Grid.toRows)
private def box36647_0_gram131_run8 : Option (Grid 11) := box36647_0_gram131_run8Rows.map Grid.ofRows
private theorem box36647_0_gram131_run8_eq : (box36647_0_gram131_run0.bind (run row36647Orientation.signs 7 0x1052504240818120821082548054)) = box36647_0_gram131_run8 := by decide +kernel

private theorem box36647_0_gram131_run : box36647_0_gram129_right.bind (run row36647Orientation.signs 15 0x1052504240818120821082548054804185a981a921a642656194a9649564) = box36647_0_gram131_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x1052504240818120821082548054804185a981a921a642656194a9649564 box36647_0_gram131_run0_eq (box36647_0_gram131_run8_eq)

def box36647_0_gram131 : Tree 11 := .close 15 0x1052504240818120821082548054804185a981a921a642656194a9649564
private theorem box36647_0_gram131_checked : box36647_0_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram129_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram131_run (by decide +kernel)

def box36647_0_gram129 : Tree 11 := .split 10 0x985491544051a465426595645062605242515041 4 6 (-181641217566153) box36647_0_gram130 box36647_0_gram131
private theorem box36647_0_gram129_checked : box36647_0_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram127_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram129_run box36647_0_gram129_left_eq box36647_0_gram129_right_eq box36647_0_gram130_checked box36647_0_gram131_checked

def box36647_0_gram127 : Tree 11 := .split 4 0x85a6a26550626052 4 5 (-448122456578) box36647_0_gram128 box36647_0_gram129
private theorem box36647_0_gram127_checked : box36647_0_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram127_run box36647_0_gram127_left_eq box36647_0_gram127_right_eq box36647_0_gram128_checked box36647_0_gram129_checked

private def box36647_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram126_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062605295a685a67496927676a521a5a265))).map Grid.toRows)
private def box36647_0_gram132_run0 : Option (Grid 11) := box36647_0_gram132_run0Rows.map Grid.ofRows
private theorem box36647_0_gram132_run0_eq : (box36647_0_gram126_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062605295a685a67496927676a521a5a265)) = box36647_0_gram132_run0 := by decide +kernel

private def box36647_0_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram132_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062))).map Grid.toRows)
private def box36647_0_gram132_run8 : Option (Grid 11) := box36647_0_gram132_run8Rows.map Grid.ofRows
private theorem box36647_0_gram132_run8_eq : (box36647_0_gram132_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062)) = box36647_0_gram132_run8 := by decide +kernel

private def box36647_0_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram132_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a5))).map Grid.toRows)
private def box36647_0_gram132_run16 : Option (Grid 11) := box36647_0_gram132_run16Rows.map Grid.ofRows
private theorem box36647_0_gram132_run16_eq : (box36647_0_gram132_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a5)) = box36647_0_gram132_run16 := by decide +kernel

private theorem box36647_0_gram132_run : box36647_0_gram126_right.bind (run row36647Orientation.signs 24 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062605295a685a67496927676a521a5a265) = box36647_0_gram132_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062605295a685a67496927676a521a5a265 box36647_0_gram132_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062 box36647_0_gram132_run8_eq (box36647_0_gram132_run16_eq))

private def box36647_0_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram132_run16 0 0 4 5 (-448122456578) false).map Grid.toRows)
private def box36647_0_gram132_left : Option (Grid 11) := box36647_0_gram132_leftRows.map Grid.ofRows
private theorem box36647_0_gram132_left_eq : splitChild? row36647Orientation.signs box36647_0_gram132_run16 0 0 4 5 (-448122456578) false = box36647_0_gram132_left := by decide +kernel

private def box36647_0_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram132_run16 0 0 4 5 (-448122456578) true).map Grid.toRows)
private def box36647_0_gram132_right : Option (Grid 11) := box36647_0_gram132_rightRows.map Grid.ofRows
private theorem box36647_0_gram132_right_eq : splitChild? row36647Orientation.signs box36647_0_gram132_run16 0 0 4 5 (-448122456578) true = box36647_0_gram132_right := by decide +kernel

private def box36647_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram132_left.bind (run row36647Orientation.signs 8 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a46595649854715461549054506260525041))).map Grid.toRows)
private def box36647_0_gram133_run0 : Option (Grid 11) := box36647_0_gram133_run0Rows.map Grid.ofRows
private theorem box36647_0_gram133_run0_eq : (box36647_0_gram132_left.bind (run row36647Orientation.signs 8 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a46595649854715461549054506260525041)) = box36647_0_gram133_run0 := by decide +kernel

private def box36647_0_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram133_run0.bind (run row36647Orientation.signs 8 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a465))).map Grid.toRows)
private def box36647_0_gram133_run8 : Option (Grid 11) := box36647_0_gram133_run8Rows.map Grid.ofRows
private theorem box36647_0_gram133_run8_eq : (box36647_0_gram133_run0.bind (run row36647Orientation.signs 8 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a465)) = box36647_0_gram133_run8 := by decide +kernel

private def box36647_0_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram133_run8.bind (run row36647Orientation.signs 8 0x32a132813280318032708140821082a940a881a6a9649854))).map Grid.toRows)
private def box36647_0_gram133_run16 : Option (Grid 11) := box36647_0_gram133_run16Rows.map Grid.ofRows
private theorem box36647_0_gram133_run16_eq : (box36647_0_gram133_run8.bind (run row36647Orientation.signs 8 0x32a132813280318032708140821082a940a881a6a9649854)) = box36647_0_gram133_run16 := by decide +kernel

private def box36647_0_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram133_run16.bind (run row36647Orientation.signs 4 0x32a1328132803180))).map Grid.toRows)
private def box36647_0_gram133_run24 : Option (Grid 11) := box36647_0_gram133_run24Rows.map Grid.ofRows
private theorem box36647_0_gram133_run24_eq : (box36647_0_gram133_run16.bind (run row36647Orientation.signs 4 0x32a1328132803180)) = box36647_0_gram133_run24 := by decide +kernel

private theorem box36647_0_gram133_run : box36647_0_gram132_left.bind (run row36647Orientation.signs 28 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a46595649854715461549054506260525041) = box36647_0_gram133_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a46595649854715461549054506260525041 box36647_0_gram133_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a465 box36647_0_gram133_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x32a132813280318032708140821082a940a881a6a9649854 box36647_0_gram133_run16_eq (box36647_0_gram133_run24_eq)))

def box36647_0_gram133 : Tree 11 := .close 28 0x32a132813280318032708140821082a940a881a6a96498548054a06250626052706140518095a46595649854715461549054506260525041
private theorem box36647_0_gram133_checked : box36647_0_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram132_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram133_run (by decide +kernel)

private def box36647_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram132_right.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a58095619495649854925490545062605242515041))).map Grid.toRows)
private def box36647_0_gram134_run0 : Option (Grid 11) := box36647_0_gram134_run0Rows.map Grid.ofRows
private theorem box36647_0_gram134_run0_eq : (box36647_0_gram132_right.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a58095619495649854925490545062605242515041)) = box36647_0_gram134_run0 := by decide +kernel

private def box36647_0_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram134_run0.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a580956194))).map Grid.toRows)
private def box36647_0_gram134_run8 : Option (Grid 11) := box36647_0_gram134_run8Rows.map Grid.ofRows
private theorem box36647_0_gram134_run8_eq : (box36647_0_gram134_run0.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a580956194)) = box36647_0_gram134_run8 := by decide +kernel

private def box36647_0_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram134_run8.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a5985491548154805495625062605285424051821042965084925480545062))).map Grid.toRows)
private def box36647_0_gram134_run16 : Option (Grid 11) := box36647_0_gram134_run16Rows.map Grid.ofRows
private theorem box36647_0_gram134_run16_eq : (box36647_0_gram134_run8.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a5985491548154805495625062605285424051821042965084925480545062)) = box36647_0_gram134_run16 := by decide +kernel

private def box36647_0_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram134_run16.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052))).map Grid.toRows)
private def box36647_0_gram134_run24 : Option (Grid 11) := box36647_0_gram134_run24Rows.map Grid.ofRows
private theorem box36647_0_gram134_run24_eq : (box36647_0_gram134_run16.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052)) = box36647_0_gram134_run24 := by decide +kernel

private def box36647_0_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram134_run24.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a9869286))).map Grid.toRows)
private def box36647_0_gram134_run32 : Option (Grid 11) := box36647_0_gram134_run32Rows.map Grid.ofRows
private theorem box36647_0_gram134_run32_eq : (box36647_0_gram134_run24.bind (run row36647Orientation.signs 8 0x802121808120821082a981a921a9a9869286)) = box36647_0_gram134_run32 := by decide +kernel

private def box36647_0_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram134_run32.bind (run row36647Orientation.signs 1 0x8021))).map Grid.toRows)
private def box36647_0_gram134_run40 : Option (Grid 11) := box36647_0_gram134_run40Rows.map Grid.ofRows
private theorem box36647_0_gram134_run40_eq : (box36647_0_gram134_run32.bind (run row36647Orientation.signs 1 0x8021)) = box36647_0_gram134_run40 := by decide +kernel

private theorem box36647_0_gram134_run : box36647_0_gram132_right.bind (run row36647Orientation.signs 41 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a58095619495649854925490545062605242515041) = box36647_0_gram134_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a58095619495649854925490545062605242515041 box36647_0_gram134_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a580956194 box36647_0_gram134_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x802121808120821082a981a921a9a986928686a5985491548154805495625062605285424051821042965084925480545062 box36647_0_gram134_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052 box36647_0_gram134_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x802121808120821082a981a921a9a9869286 box36647_0_gram134_run32_eq (box36647_0_gram134_run40_eq)))))

def box36647_0_gram134 : Tree 11 := .close 41 0x802121808120821082a981a921a9a986928686a59854915481548054956250626052854240518210429650849254805450626052405185a681a6429686a58095619495649854925490545062605242515041
private theorem box36647_0_gram134_checked : box36647_0_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram132_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram134_run (by decide +kernel)

def box36647_0_gram132 : Tree 11 := .split 24 0x85a686a585a686a585a686a585a686a585a686a55062605285a6427686a55062605295a685a67496927676a521a5a265 4 5 (-448122456578) box36647_0_gram133 box36647_0_gram134
private theorem box36647_0_gram132_checked : box36647_0_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram126_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram132_run box36647_0_gram132_left_eq box36647_0_gram132_right_eq box36647_0_gram133_checked box36647_0_gram134_checked

def box36647_0_gram126 : Tree 11 := .split 5 0x429692a682a68694a964 5 6 (181641217566152) box36647_0_gram127 box36647_0_gram132
private theorem box36647_0_gram126_checked : box36647_0_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram125_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram126_run box36647_0_gram126_left_eq box36647_0_gram126_right_eq box36647_0_gram127_checked box36647_0_gram132_checked

private def box36647_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram125_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_0_gram135_run0 : Option (Grid 11) := box36647_0_gram135_run0Rows.map Grid.ofRows
private theorem box36647_0_gram135_run0_eq : (box36647_0_gram125_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_0_gram135_run0 := by decide +kernel

private theorem box36647_0_gram135_run : box36647_0_gram125_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_0_gram135_run0 :=
  box36647_0_gram135_run0_eq

private def box36647_0_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram135_run0 0 0 4 6 (-155628454705763) false).map Grid.toRows)
private def box36647_0_gram135_left : Option (Grid 11) := box36647_0_gram135_leftRows.map Grid.ofRows
private theorem box36647_0_gram135_left_eq : splitChild? row36647Orientation.signs box36647_0_gram135_run0 0 0 4 6 (-155628454705763) false = box36647_0_gram135_left := by decide +kernel

private def box36647_0_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram135_run0 0 0 4 6 (-155628454705763) true).map Grid.toRows)
private def box36647_0_gram135_right : Option (Grid 11) := box36647_0_gram135_rightRows.map Grid.ofRows
private theorem box36647_0_gram135_right_eq : splitChild? row36647Orientation.signs box36647_0_gram135_run0 0 0 4 6 (-155628454705763) true = box36647_0_gram135_right := by decide +kernel

private def box36647_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram135_left.bind (run row36647Orientation.signs 8 0x85a986a4a964985485a682a6a465869498649564))).map Grid.toRows)
private def box36647_0_gram136_run0 : Option (Grid 11) := box36647_0_gram136_run0Rows.map Grid.ofRows
private theorem box36647_0_gram136_run0_eq : (box36647_0_gram135_left.bind (run row36647Orientation.signs 8 0x85a986a4a964985485a682a6a465869498649564)) = box36647_0_gram136_run0 := by decide +kernel

private def box36647_0_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram136_run0.bind (run row36647Orientation.signs 2 0x85a986a4))).map Grid.toRows)
private def box36647_0_gram136_run8 : Option (Grid 11) := box36647_0_gram136_run8Rows.map Grid.ofRows
private theorem box36647_0_gram136_run8_eq : (box36647_0_gram136_run0.bind (run row36647Orientation.signs 2 0x85a986a4)) = box36647_0_gram136_run8 := by decide +kernel

private theorem box36647_0_gram136_run : box36647_0_gram135_left.bind (run row36647Orientation.signs 10 0x85a986a4a964985485a682a6a465869498649564) = box36647_0_gram136_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a986a4a964985485a682a6a465869498649564 box36647_0_gram136_run0_eq (box36647_0_gram136_run8_eq)

private def box36647_0_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram136_run8 0 0 5 6 (181641217566152) false).map Grid.toRows)
private def box36647_0_gram136_left : Option (Grid 11) := box36647_0_gram136_leftRows.map Grid.ofRows
private theorem box36647_0_gram136_left_eq : splitChild? row36647Orientation.signs box36647_0_gram136_run8 0 0 5 6 (181641217566152) false = box36647_0_gram136_left := by decide +kernel

private def box36647_0_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram136_run8 0 0 5 6 (181641217566152) true).map Grid.toRows)
private def box36647_0_gram136_right : Option (Grid 11) := box36647_0_gram136_rightRows.map Grid.ofRows
private theorem box36647_0_gram136_right_eq : splitChild? row36647Orientation.signs box36647_0_gram136_run8 0 0 5 6 (181641217566152) true = box36647_0_gram136_right := by decide +kernel

private def box36647_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram136_left.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964865485a692a621a5a465a26542658654))).map Grid.toRows)
private def box36647_0_gram137_run0 : Option (Grid 11) := box36647_0_gram137_run0Rows.map Grid.ofRows
private theorem box36647_0_gram137_run0_eq : (box36647_0_gram136_left.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964865485a692a621a5a465a26542658654)) = box36647_0_gram137_run0 := by decide +kernel

private def box36647_0_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram137_run0.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964))).map Grid.toRows)
private def box36647_0_gram137_run8 : Option (Grid 11) := box36647_0_gram137_run8Rows.map Grid.ofRows
private theorem box36647_0_gram137_run8_eq : (box36647_0_gram137_run0.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964)) = box36647_0_gram137_run8 := by decide +kernel

private def box36647_0_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram137_run8.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a68065865450626052))).map Grid.toRows)
private def box36647_0_gram137_run16 : Option (Grid 11) := box36647_0_gram137_run16Rows.map Grid.ofRows
private theorem box36647_0_gram137_run16_eq : (box36647_0_gram137_run8.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a68065865450626052)) = box36647_0_gram137_run16 := by decide +kernel

private def box36647_0_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram137_run16.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a6958650849854))).map Grid.toRows)
private def box36647_0_gram137_run24 : Option (Grid 11) := box36647_0_gram137_run24Rows.map Grid.ofRows
private theorem box36647_0_gram137_run24_eq : (box36647_0_gram137_run16.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a6958650849854)) = box36647_0_gram137_run24 := by decide +kernel

private def box36647_0_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram137_run24.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a4825062865260524052))).map Grid.toRows)
private def box36647_0_gram137_run32 : Option (Grid 11) := box36647_0_gram137_run32Rows.map Grid.ofRows
private theorem box36647_0_gram137_run32_eq : (box36647_0_gram137_run24.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084985490548054a4825062865260524052)) = box36647_0_gram137_run32 := by decide +kernel

private def box36647_0_gram137_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram137_run32.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084))).map Grid.toRows)
private def box36647_0_gram137_run40 : Option (Grid 11) := box36647_0_gram137_run40Rows.map Grid.ofRows
private theorem box36647_0_gram137_run40_eq : (box36647_0_gram137_run32.bind (run row36647Orientation.signs 8 0x40a84098a096a98690869085806586a4a984a0845084)) = box36647_0_gram137_run40 := by decide +kernel

private def box36647_0_gram137_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram137_run40.bind (run row36647Orientation.signs 3 0x40a84098a096))).map Grid.toRows)
private def box36647_0_gram137_run48 : Option (Grid 11) := box36647_0_gram137_run48Rows.map Grid.ofRows
private theorem box36647_0_gram137_run48_eq : (box36647_0_gram137_run40.bind (run row36647Orientation.signs 3 0x40a84098a096)) = box36647_0_gram137_run48 := by decide +kernel

private theorem box36647_0_gram137_run : box36647_0_gram136_left.bind (run row36647Orientation.signs 51 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964865485a692a621a5a465a26542658654) = box36647_0_gram137_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964865485a692a621a5a465a26542658654 box36647_0_gram137_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964 box36647_0_gram137_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a68065865450626052 box36647_0_gram137_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a6958650849854 box36647_0_gram137_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x40a84098a096a98690869085806586a4a984a0845084985490548054a4825062865260524052 box36647_0_gram137_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x40a84098a096a98690869085806586a4a984a0845084 box36647_0_gram137_run40_eq (box36647_0_gram137_run48_eq))))))

def box36647_0_gram137 : Tree 11 := .close 51 0x40a84098a096a98690869085806586a4a984a0845084985490548054a48250628652605240528542821082a985a681a695865084985486548054405185a6806586545062605285a686545062605285a66194a984a964865485a692a621a5a465a26542658654
private theorem box36647_0_gram137_checked : box36647_0_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram136_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram137_run (by decide +kernel)

private def box36647_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram136_right.bind (run row36647Orientation.signs 8 0x654242a8429692a8821082a998548054405185a981a992a68095a96498549154905450626052405185a9a465a265956450626052))).map Grid.toRows)
private def box36647_0_gram138_run0 : Option (Grid 11) := box36647_0_gram138_run0Rows.map Grid.ofRows
private theorem box36647_0_gram138_run0_eq : (box36647_0_gram136_right.bind (run row36647Orientation.signs 8 0x654242a8429692a8821082a998548054405185a981a992a68095a96498549154905450626052405185a9a465a265956450626052)) = box36647_0_gram138_run0 := by decide +kernel

private def box36647_0_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram138_run0.bind (run row36647Orientation.signs 8 0x654242a8429692a8821082a998548054405185a981a992a68095a9649854915490545062))).map Grid.toRows)
private def box36647_0_gram138_run8 : Option (Grid 11) := box36647_0_gram138_run8Rows.map Grid.ofRows
private theorem box36647_0_gram138_run8_eq : (box36647_0_gram138_run0.bind (run row36647Orientation.signs 8 0x654242a8429692a8821082a998548054405185a981a992a68095a9649854915490545062)) = box36647_0_gram138_run8 := by decide +kernel

private def box36647_0_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram138_run8.bind (run row36647Orientation.signs 8 0x654242a8429692a8821082a998548054405185a9))).map Grid.toRows)
private def box36647_0_gram138_run16 : Option (Grid 11) := box36647_0_gram138_run16Rows.map Grid.ofRows
private theorem box36647_0_gram138_run16_eq : (box36647_0_gram138_run8.bind (run row36647Orientation.signs 8 0x654242a8429692a8821082a998548054405185a9)) = box36647_0_gram138_run16 := by decide +kernel

private def box36647_0_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram138_run16.bind (run row36647Orientation.signs 2 0x654242a8))).map Grid.toRows)
private def box36647_0_gram138_run24 : Option (Grid 11) := box36647_0_gram138_run24Rows.map Grid.ofRows
private theorem box36647_0_gram138_run24_eq : (box36647_0_gram138_run16.bind (run row36647Orientation.signs 2 0x654242a8)) = box36647_0_gram138_run24 := by decide +kernel

private theorem box36647_0_gram138_run : box36647_0_gram136_right.bind (run row36647Orientation.signs 26 0x654242a8429692a8821082a998548054405185a981a992a68095a96498549154905450626052405185a9a465a265956450626052) = box36647_0_gram138_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x654242a8429692a8821082a998548054405185a981a992a68095a96498549154905450626052405185a9a465a265956450626052 box36647_0_gram138_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x654242a8429692a8821082a998548054405185a981a992a68095a9649854915490545062 box36647_0_gram138_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x654242a8429692a8821082a998548054405185a9 box36647_0_gram138_run16_eq (box36647_0_gram138_run24_eq)))

def box36647_0_gram138 : Tree 11 := .close 26 0x654242a8429692a8821082a998548054405185a981a992a68095a96498549154905450626052405185a9a465a265956450626052
private theorem box36647_0_gram138_checked : box36647_0_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram136_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram138_run (by decide +kernel)

def box36647_0_gram136 : Tree 11 := .split 10 0x85a986a4a964985485a682a6a465869498649564 5 6 (181641217566152) box36647_0_gram137 box36647_0_gram138
private theorem box36647_0_gram136_checked : box36647_0_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram135_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram136_run box36647_0_gram136_left_eq box36647_0_gram136_right_eq box36647_0_gram137_checked box36647_0_gram138_checked

private def box36647_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram135_right.bind (run row36647Orientation.signs 8 0x985485a686a4a96482a6a46598649564))).map Grid.toRows)
private def box36647_0_gram139_run0 : Option (Grid 11) := box36647_0_gram139_run0Rows.map Grid.ofRows
private theorem box36647_0_gram139_run0_eq : (box36647_0_gram135_right.bind (run row36647Orientation.signs 8 0x985485a686a4a96482a6a46598649564)) = box36647_0_gram139_run0 := by decide +kernel

private theorem box36647_0_gram139_run : box36647_0_gram135_right.bind (run row36647Orientation.signs 8 0x985485a686a4a96482a6a46598649564) = box36647_0_gram139_run0 :=
  box36647_0_gram139_run0_eq

private def box36647_0_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram139_run0 0 0 5 6 (181641217566152) false).map Grid.toRows)
private def box36647_0_gram139_left : Option (Grid 11) := box36647_0_gram139_leftRows.map Grid.ofRows
private theorem box36647_0_gram139_left_eq : splitChild? row36647Orientation.signs box36647_0_gram139_run0 0 0 5 6 (181641217566152) false = box36647_0_gram139_left := by decide +kernel

private def box36647_0_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram139_run0 0 0 5 6 (181641217566152) true).map Grid.toRows)
private def box36647_0_gram139_right : Option (Grid 11) := box36647_0_gram139_rightRows.map Grid.ofRows
private theorem box36647_0_gram139_right_eq : splitChild? row36647Orientation.signs box36647_0_gram139_run0 0 0 5 6 (181641217566152) true = box36647_0_gram139_right := by decide +kernel

private def box36647_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram139_left.bind (run row36647Orientation.signs 8 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4a05250424051a4654265956450626052))).map Grid.toRows)
private def box36647_0_gram140_run0 : Option (Grid 11) := box36647_0_gram140_run0Rows.map Grid.ofRows
private theorem box36647_0_gram140_run0_eq : (box36647_0_gram139_left.bind (run row36647Orientation.signs 8 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4a05250424051a4654265956450626052)) = box36647_0_gram140_run0 := by decide +kernel

private def box36647_0_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram140_run0.bind (run row36647Orientation.signs 8 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4))).map Grid.toRows)
private def box36647_0_gram140_run8 : Option (Grid 11) := box36647_0_gram140_run8Rows.map Grid.ofRows
private theorem box36647_0_gram140_run8_eq : (box36647_0_gram140_run0.bind (run row36647Orientation.signs 8 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4)) = box36647_0_gram140_run8 := by decide +kernel

private def box36647_0_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram140_run8.bind (run row36647Orientation.signs 8 0x914090a840a89085a065a08450849854))).map Grid.toRows)
private def box36647_0_gram140_run16 : Option (Grid 11) := box36647_0_gram140_run16Rows.map Grid.ofRows
private theorem box36647_0_gram140_run16_eq : (box36647_0_gram140_run8.bind (run row36647Orientation.signs 8 0x914090a840a89085a065a08450849854)) = box36647_0_gram140_run16 := by decide +kernel

private theorem box36647_0_gram140_run : box36647_0_gram139_left.bind (run row36647Orientation.signs 24 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4a05250424051a4654265956450626052) = box36647_0_gram140_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4a05250424051a4654265956450626052 box36647_0_gram140_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4 box36647_0_gram140_run8_eq (box36647_0_gram140_run16_eq))

def box36647_0_gram140 : Tree 11 := .close 24 0x914090a840a89085a065a084508498549054805460525042405185a6806586a4a05250424051a4654265956450626052
private theorem box36647_0_gram140_checked : box36647_0_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram139_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram140_run (by decide +kernel)

private def box36647_0_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram139_right.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052405185a9a465a2654265956450626052))).map Grid.toRows)
private def box36647_0_gram141_run0 : Option (Grid 11) := box36647_0_gram141_run0Rows.map Grid.ofRows
private theorem box36647_0_gram141_run0_eq : (box36647_0_gram139_right.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052405185a9a465a2654265956450626052)) = box36647_0_gram141_run0 := by decide +kernel

private def box36647_0_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram141_run0.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052))).map Grid.toRows)
private def box36647_0_gram141_run8 : Option (Grid 11) := box36647_0_gram141_run8Rows.map Grid.ofRows
private theorem box36647_0_gram141_run8_eq : (box36647_0_gram141_run0.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052)) = box36647_0_gram141_run8 := by decide +kernel

private def box36647_0_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram141_run8.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a5))).map Grid.toRows)
private def box36647_0_gram141_run16 : Option (Grid 11) := box36647_0_gram141_run16Rows.map Grid.ofRows
private theorem box36647_0_gram141_run16_eq : (box36647_0_gram141_run8.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a5)) = box36647_0_gram141_run16 := by decide +kernel

private def box36647_0_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram141_run16.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482))).map Grid.toRows)
private def box36647_0_gram141_run24 : Option (Grid 11) := box36647_0_gram141_run24Rows.map Grid.ofRows
private theorem box36647_0_gram141_run24_eq : (box36647_0_gram141_run16.bind (run row36647Orientation.signs 8 0x408540655084805460528542504242a8a482)) = box36647_0_gram141_run24 := by decide +kernel

private def box36647_0_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram141_run24.bind (run row36647Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36647_0_gram141_run32 : Option (Grid 11) := box36647_0_gram141_run32Rows.map Grid.ofRows
private theorem box36647_0_gram141_run32_eq : (box36647_0_gram141_run24.bind (run row36647Orientation.signs 1 0x4085)) = box36647_0_gram141_run32 := by decide +kernel

private theorem box36647_0_gram141_run : box36647_0_gram139_right.bind (run row36647Orientation.signs 33 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052405185a9a465a2654265956450626052) = box36647_0_gram141_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052405185a9a465a2654265956450626052 box36647_0_gram141_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052 box36647_0_gram141_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a5 box36647_0_gram141_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x408540655084805460528542504242a8a482 box36647_0_gram141_run24_eq (box36647_0_gram141_run32_eq))))

def box36647_0_gram141 : Tree 11 := .close 33 0x408540655084805460528542504242a8a482821082a98054405185a981a9217676a580956194a964985490545062a7526052405185a9a465a2654265956450626052
private theorem box36647_0_gram141_checked : box36647_0_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram139_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram141_run (by decide +kernel)

def box36647_0_gram139 : Tree 11 := .split 8 0x985485a686a4a96482a6a46598649564 5 6 (181641217566152) box36647_0_gram140 box36647_0_gram141
private theorem box36647_0_gram139_checked : box36647_0_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram135_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram139_run box36647_0_gram139_left_eq box36647_0_gram139_right_eq box36647_0_gram140_checked box36647_0_gram141_checked

def box36647_0_gram135 : Tree 11 := .split 1 0x42a6 4 6 (-155628454705763) box36647_0_gram136 box36647_0_gram139
private theorem box36647_0_gram135_checked : box36647_0_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram125_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram135_run box36647_0_gram135_left_eq box36647_0_gram135_right_eq box36647_0_gram136_checked box36647_0_gram139_checked

def box36647_0_gram125 : Tree 11 := .split 6 0x90419154a451425140515041 4 6 (-168634836135958) box36647_0_gram126 box36647_0_gram135
private theorem box36647_0_gram125_checked : box36647_0_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram124_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram125_run box36647_0_gram125_left_eq box36647_0_gram125_right_eq box36647_0_gram126_checked box36647_0_gram135_checked

private def box36647_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram124_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_0_gram142_run0 : Option (Grid 11) := box36647_0_gram142_run0Rows.map Grid.ofRows
private theorem box36647_0_gram142_run0_eq : (box36647_0_gram124_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram142_run0 := by decide +kernel

private theorem box36647_0_gram142_run : box36647_0_gram124_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_0_gram142_run0 :=
  box36647_0_gram142_run0_eq

private def box36647_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram142_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram142_left : Option (Grid 11) := box36647_0_gram142_leftRows.map Grid.ofRows
private theorem box36647_0_gram142_left_eq : splitChild? row36647Orientation.signs box36647_0_gram142_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram142_left := by decide +kernel

private def box36647_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram142_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram142_right : Option (Grid 11) := box36647_0_gram142_rightRows.map Grid.ofRows
private theorem box36647_0_gram142_right_eq : splitChild? row36647Orientation.signs box36647_0_gram142_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram142_right := by decide +kernel

private def box36647_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram142_left.bind (run row36647Orientation.signs 8 0x42969254956242969254956292549562429692549562429692549562429692549562429692544296925442969254429692a182a5a964915485a6a49686949564))).map Grid.toRows)
private def box36647_0_gram143_run0 : Option (Grid 11) := box36647_0_gram143_run0Rows.map Grid.ofRows
private theorem box36647_0_gram143_run0_eq : (box36647_0_gram142_left.bind (run row36647Orientation.signs 8 0x42969254956242969254956292549562429692549562429692549562429692549562429692544296925442969254429692a182a5a964915485a6a49686949564)) = box36647_0_gram143_run0 := by decide +kernel

private def box36647_0_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram143_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495624296925495624296925495624296925495624296925442969254429692544296))).map Grid.toRows)
private def box36647_0_gram143_run8 : Option (Grid 11) := box36647_0_gram143_run8Rows.map Grid.ofRows
private theorem box36647_0_gram143_run8_eq : (box36647_0_gram143_run0.bind (run row36647Orientation.signs 8 0x429692549562429692549562925495624296925495624296925495624296925495624296925442969254429692544296)) = box36647_0_gram143_run8 := by decide +kernel

private def box36647_0_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram143_run8.bind (run row36647Orientation.signs 8 0x4296925495624296925495629254956242969254956242969254956242969254))).map Grid.toRows)
private def box36647_0_gram143_run16 : Option (Grid 11) := box36647_0_gram143_run16Rows.map Grid.ofRows
private theorem box36647_0_gram143_run16_eq : (box36647_0_gram143_run8.bind (run row36647Orientation.signs 8 0x4296925495624296925495629254956242969254956242969254956242969254)) = box36647_0_gram143_run16 := by decide +kernel

private def box36647_0_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram143_run16.bind (run row36647Orientation.signs 8 0x42969254956242969254956292549562))).map Grid.toRows)
private def box36647_0_gram143_run24 : Option (Grid 11) := box36647_0_gram143_run24Rows.map Grid.ofRows
private theorem box36647_0_gram143_run24_eq : (box36647_0_gram143_run16.bind (run row36647Orientation.signs 8 0x42969254956242969254956292549562)) = box36647_0_gram143_run24 := by decide +kernel

private theorem box36647_0_gram143_run : box36647_0_gram142_left.bind (run row36647Orientation.signs 32 0x42969254956242969254956292549562429692549562429692549562429692549562429692544296925442969254429692a182a5a964915485a6a49686949564) = box36647_0_gram143_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x42969254956242969254956292549562429692549562429692549562429692549562429692544296925442969254429692a182a5a964915485a6a49686949564 box36647_0_gram143_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x429692549562429692549562925495624296925495624296925495624296925495624296925442969254429692544296 box36647_0_gram143_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x4296925495624296925495629254956242969254956242969254956242969254 box36647_0_gram143_run16_eq (box36647_0_gram143_run24_eq)))

private def box36647_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram143_run24 0 0 4 5 (25564640403812) false).map Grid.toRows)
private def box36647_0_gram143_left : Option (Grid 11) := box36647_0_gram143_leftRows.map Grid.ofRows
private theorem box36647_0_gram143_left_eq : splitChild? row36647Orientation.signs box36647_0_gram143_run24 0 0 4 5 (25564640403812) false = box36647_0_gram143_left := by decide +kernel

private def box36647_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram143_run24 0 0 4 5 (25564640403812) true).map Grid.toRows)
private def box36647_0_gram143_right : Option (Grid 11) := box36647_0_gram143_rightRows.map Grid.ofRows
private theorem box36647_0_gram143_right_eq : splitChild? row36647Orientation.signs box36647_0_gram143_run24 0 0 4 5 (25564640403812) true = box36647_0_gram143_right := by decide +kernel

private def box36647_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram143_left.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194925491549562615242962194925495624251429621949254915495624251429621949254915495629254956242514051))).map Grid.toRows)
private def box36647_0_gram144_run0 : Option (Grid 11) := box36647_0_gram144_run0Rows.map Grid.ofRows
private theorem box36647_0_gram144_run0_eq : (box36647_0_gram143_left.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194925491549562615242962194925495624251429621949254915495624251429621949254915495629254956242514051)) = box36647_0_gram144_run0 := by decide +kernel

private def box36647_0_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram144_run0.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a9614296619421949254915495626152429621949254956242514296219492549154956242514296))).map Grid.toRows)
private def box36647_0_gram144_run8 : Option (Grid 11) := box36647_0_gram144_run8Rows.map Grid.ofRows
private theorem box36647_0_gram144_run8_eq : (box36647_0_gram144_run0.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a9614296619421949254915495626152429621949254956242514296219492549154956242514296)) = box36647_0_gram144_run8 := by decide +kernel

private def box36647_0_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram144_run8.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a96142966194219492549154956261524296219492549562))).map Grid.toRows)
private def box36647_0_gram144_run16 : Option (Grid 11) := box36647_0_gram144_run16Rows.map Grid.ofRows
private theorem box36647_0_gram144_run16_eq : (box36647_0_gram144_run8.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a96142966194219492549154956261524296219492549562)) = box36647_0_gram144_run16 := by decide +kernel

private def box36647_0_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram144_run16.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194))).map Grid.toRows)
private def box36647_0_gram144_run24 : Option (Grid 11) := box36647_0_gram144_run24Rows.map Grid.ofRows
private theorem box36647_0_gram144_run24_eq : (box36647_0_gram144_run16.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194)) = box36647_0_gram144_run24 := by decide +kernel

private def box36647_0_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram144_run24.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a9429621949854))).map Grid.toRows)
private def box36647_0_gram144_run32 : Option (Grid 11) := box36647_0_gram144_run32Rows.map Grid.ofRows
private theorem box36647_0_gram144_run32_eq : (box36647_0_gram144_run24.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9985421549562a96185a9429621949854)) = box36647_0_gram144_run32 := by decide +kernel

private def box36647_0_gram144_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram144_run32.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9))).map Grid.toRows)
private def box36647_0_gram144_run40 : Option (Grid 11) := box36647_0_gram144_run40Rows.map Grid.ofRows
private theorem box36647_0_gram144_run40_eq : (box36647_0_gram144_run32.bind (run row36647Orientation.signs 8 0x804181208210805440518041502185a982a981a9)) = box36647_0_gram144_run40 := by decide +kernel

private def box36647_0_gram144_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram144_run40.bind (run row36647Orientation.signs 2 0x80418120))).map Grid.toRows)
private def box36647_0_gram144_run48 : Option (Grid 11) := box36647_0_gram144_run48Rows.map Grid.ofRows
private theorem box36647_0_gram144_run48_eq : (box36647_0_gram144_run40.bind (run row36647Orientation.signs 2 0x80418120)) = box36647_0_gram144_run48 := by decide +kernel

private theorem box36647_0_gram144_run : box36647_0_gram143_left.bind (run row36647Orientation.signs 50 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194925491549562615242962194925495624251429621949254915495624251429621949254915495629254956242514051) = box36647_0_gram144_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194925491549562615242962194925495624251429621949254915495624251429621949254915495629254956242514051 box36647_0_gram144_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a9614296619421949254915495626152429621949254956242514296219492549154956242514296 box36647_0_gram144_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a96142966194219492549154956261524296219492549562 box36647_0_gram144_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194 box36647_0_gram144_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x804181208210805440518041502185a982a981a9985421549562a96185a9429621949854 box36647_0_gram144_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x804181208210805440518041502185a982a981a9 box36647_0_gram144_run40_eq (box36647_0_gram144_run48_eq))))))

def box36647_0_gram144 : Tree 11 := .close 50 0x804181208210805440518041502185a982a981a9985421549562a96185a94296219498549254915495626152a961429661942194925491549562615242962194925495624251429621949254915495624251429621949254915495629254956242514051
private theorem box36647_0_gram144_checked : box36647_0_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram143_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram144_run (by decide +kernel)

private def box36647_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram143_right.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a9614251429661942194925491546154956295424251))).map Grid.toRows)
private def box36647_0_gram145_run0 : Option (Grid 11) := box36647_0_gram145_run0Rows.map Grid.ofRows
private theorem box36647_0_gram145_run0_eq : (box36647_0_gram143_right.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a9614251429661942194925491546154956295424251)) = box36647_0_gram145_run0 := by decide +kernel

private def box36647_0_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram145_run0.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a96142514296))).map Grid.toRows)
private def box36647_0_gram145_run8 : Option (Grid 11) := box36647_0_gram145_run8Rows.map Grid.ofRows
private theorem box36647_0_gram145_run8_eq : (box36647_0_gram145_run0.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a96142514296)) = box36647_0_gram145_run8 := by decide +kernel

private def box36647_0_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram145_run8.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a94296))).map Grid.toRows)
private def box36647_0_gram145_run16 : Option (Grid 11) := box36647_0_gram145_run16Rows.map Grid.ofRows
private theorem box36647_0_gram145_run16_eq : (box36647_0_gram145_run8.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a94296)) = box36647_0_gram145_run16 := by decide +kernel

private def box36647_0_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram145_run16.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a98095985421549054))).map Grid.toRows)
private def box36647_0_gram145_run24 : Option (Grid 11) := box36647_0_gram145_run24Rows.map Grid.ofRows
private theorem box36647_0_gram145_run24_eq : (box36647_0_gram145_run16.bind (run row36647Orientation.signs 8 0x508480544081405150218120821085a982a981a98095985421549054)) = box36647_0_gram145_run24 := by decide +kernel

private def box36647_0_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram145_run24.bind (run row36647Orientation.signs 6 0x508480544081405150218120))).map Grid.toRows)
private def box36647_0_gram145_run32 : Option (Grid 11) := box36647_0_gram145_run32Rows.map Grid.ofRows
private theorem box36647_0_gram145_run32_eq : (box36647_0_gram145_run24.bind (run row36647Orientation.signs 6 0x508480544081405150218120)) = box36647_0_gram145_run32 := by decide +kernel

private theorem box36647_0_gram145_run : box36647_0_gram143_right.bind (run row36647Orientation.signs 38 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a9614251429661942194925491546154956295424251) = box36647_0_gram145_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a9614251429661942194925491546154956295424251 box36647_0_gram145_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a96142514296 box36647_0_gram145_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a94296 box36647_0_gram145_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x508480544081405150218120821085a982a981a98095985421549054 box36647_0_gram145_run24_eq (box36647_0_gram145_run32_eq))))

def box36647_0_gram145 : Tree 11 := .close 38 0x508480544081405150218120821085a982a981a980959854215490549562a942954242514051502185a942969854925421549562a452a9614251429661942194925491546154956295424251
private theorem box36647_0_gram145_checked : box36647_0_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram143_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram145_run (by decide +kernel)

def box36647_0_gram143 : Tree 11 := .split 32 0x42969254956242969254956292549562429692549562429692549562429692549562429692544296925442969254429692a182a5a964915485a6a49686949564 4 5 (25564640403812) box36647_0_gram144 box36647_0_gram145
private theorem box36647_0_gram143_checked : box36647_0_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram142_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram143_run box36647_0_gram143_left_eq box36647_0_gram143_right_eq box36647_0_gram144_checked box36647_0_gram145_checked

private def box36647_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram142_right.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a45264526542504242968694926464524296925495629254956242969254429692544276429692a191547496a9649564))).map Grid.toRows)
private def box36647_0_gram146_run0 : Option (Grid 11) := box36647_0_gram146_run0Rows.map Grid.ofRows
private theorem box36647_0_gram146_run0_eq : (box36647_0_gram142_right.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a45264526542504242968694926464524296925495629254956242969254429692544276429692a191547496a9649564)) = box36647_0_gram146_run0 := by decide +kernel

private def box36647_0_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram146_run0.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a452645265425042429686949264645242969254956292549562429692544296))).map Grid.toRows)
private def box36647_0_gram146_run8 : Option (Grid 11) := box36647_0_gram146_run8Rows.map Grid.ofRows
private theorem box36647_0_gram146_run8_eq : (box36647_0_gram146_run0.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a452645265425042429686949264645242969254956292549562429692544296)) = box36647_0_gram146_run8 := by decide +kernel

private def box36647_0_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram146_run8.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a4526452654250424296869492646452))).map Grid.toRows)
private def box36647_0_gram146_run16 : Option (Grid 11) := box36647_0_gram146_run16Rows.map Grid.ofRows
private theorem box36647_0_gram146_run16_eq : (box36647_0_gram146_run8.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a4526452654250424296869492646452)) = box36647_0_gram146_run16 := by decide +kernel

private def box36647_0_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram146_run16.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562))).map Grid.toRows)
private def box36647_0_gram146_run24 : Option (Grid 11) := box36647_0_gram146_run24Rows.map Grid.ofRows
private theorem box36647_0_gram146_run24_eq : (box36647_0_gram146_run16.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562)) = box36647_0_gram146_run24 := by decide +kernel

private def box36647_0_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram146_run24.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a6))).map Grid.toRows)
private def box36647_0_gram146_run32 : Option (Grid 11) := box36647_0_gram146_run32Rows.map Grid.ofRows
private theorem box36647_0_gram146_run32_eq : (box36647_0_gram146_run24.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a6)) = box36647_0_gram146_run32 := by decide +kernel

private def box36647_0_gram146_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram146_run32.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a265985491542154905495627652))).map Grid.toRows)
private def box36647_0_gram146_run40 : Option (Grid 11) := box36647_0_gram146_run40Rows.map Grid.ofRows
private theorem box36647_0_gram146_run40_eq : (box36647_0_gram146_run32.bind (run row36647Orientation.signs 8 0x804140218120821082a981a9429692768095a265985491542154905495627652)) = box36647_0_gram146_run40 := by decide +kernel

private def box36647_0_gram146_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram146_run40.bind (run row36647Orientation.signs 8 0x804140218120821082a981a942969276))).map Grid.toRows)
private def box36647_0_gram146_run48 : Option (Grid 11) := box36647_0_gram146_run48Rows.map Grid.ofRows
private theorem box36647_0_gram146_run48_eq : (box36647_0_gram146_run40.bind (run row36647Orientation.signs 8 0x804140218120821082a981a942969276)) = box36647_0_gram146_run48 := by decide +kernel

private theorem box36647_0_gram146_run : box36647_0_gram142_right.bind (run row36647Orientation.signs 56 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a45264526542504242968694926464524296925495629254956242969254429692544276429692a191547496a9649564) = box36647_0_gram146_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a45264526542504242968694926464524296925495629254956242969254429692544276429692a191547496a9649564 box36647_0_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a452645265425042429686949264645242969254956292549562429692544296 box36647_0_gram146_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a4526452654250424296869492646452 box36647_0_gram146_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562 box36647_0_gram146_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a6 box36647_0_gram146_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x804140218120821082a981a9429692768095a265985491542154905495627652 box36647_0_gram146_run40_eq (box36647_0_gram146_run48_eq))))))

def box36647_0_gram146 : Tree 11 := .close 56 0x804140218120821082a981a9429692768095a26598549154215490549562765265425042a96142514051215085a985a682a686946194a9649864926491549562a45264526542504242968694926464524296925495629254956242969254429692544276429692a191547496a9649564
private theorem box36647_0_gram146_checked : box36647_0_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram142_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram146_run (by decide +kernel)

def box36647_0_gram142 : Tree 11 := .split 1 0x4251 4 6 (-168634836135958) box36647_0_gram143 box36647_0_gram146
private theorem box36647_0_gram142_checked : box36647_0_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram124_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram142_run box36647_0_gram142_left_eq box36647_0_gram142_right_eq box36647_0_gram143_checked box36647_0_gram146_checked

def box36647_0_gram124 : Tree 11 := .split 6 0x927676a5a752615221a5a265 4 5 (12558258973617) box36647_0_gram125 box36647_0_gram142
theorem box36647_0_gram124_checked : box36647_0_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram104_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram124_run box36647_0_gram124_left_eq box36647_0_gram124_right_eq box36647_0_gram125_checked box36647_0_gram142_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
