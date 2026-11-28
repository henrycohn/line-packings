module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram486_run : box36647_14_gram468_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram468_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram468_right

private def box36647_14_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram468_right 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram486_left : Option (Grid 11) := box36647_14_gram486_leftRows.map Grid.ofRows
private theorem box36647_14_gram486_left_eq : splitChild? row36647Orientation.signs box36647_14_gram468_right 0 0 4 6 (-188337404563329) false = box36647_14_gram486_left := by decide +kernel

private def box36647_14_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram468_right 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram486_right : Option (Grid 11) := box36647_14_gram486_rightRows.map Grid.ofRows
private theorem box36647_14_gram486_right_eq : splitChild? row36647Orientation.signs box36647_14_gram468_right 0 0 4 6 (-188337404563329) true = box36647_14_gram486_right := by decide +kernel

private def box36647_14_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram486_left.bind (run row36647Orientation.signs 5 0x6194a964986491549564))).map Grid.toRows)
private def box36647_14_gram487_run0 : Option (Grid 11) := box36647_14_gram487_run0Rows.map Grid.ofRows
private theorem box36647_14_gram487_run0_eq : (box36647_14_gram486_left.bind (run row36647Orientation.signs 5 0x6194a964986491549564)) = box36647_14_gram487_run0 := by decide +kernel

private theorem box36647_14_gram487_run : box36647_14_gram486_left.bind (run row36647Orientation.signs 5 0x6194a964986491549564) = box36647_14_gram487_run0 :=
  box36647_14_gram487_run0_eq

private def box36647_14_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram487_run0 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram487_left : Option (Grid 11) := box36647_14_gram487_leftRows.map Grid.ofRows
private theorem box36647_14_gram487_left_eq : splitChild? row36647Orientation.signs box36647_14_gram487_run0 0 0 5 6 (139024183135517) false = box36647_14_gram487_left := by decide +kernel

private def box36647_14_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram487_run0 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram487_right : Option (Grid 11) := box36647_14_gram487_rightRows.map Grid.ofRows
private theorem box36647_14_gram487_right_eq : splitChild? row36647Orientation.signs box36647_14_gram487_run0 0 0 5 6 (139024183135517) true = box36647_14_gram487_right := by decide +kernel

private def box36647_14_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram487_left.bind (run row36647Orientation.signs 8 0x81a9a1656154615285a62154a052a961506121659154615242a621a6a4657465a2659564))).map Grid.toRows)
private def box36647_14_gram488_run0 : Option (Grid 11) := box36647_14_gram488_run0Rows.map Grid.ofRows
private theorem box36647_14_gram488_run0_eq : (box36647_14_gram487_left.bind (run row36647Orientation.signs 8 0x81a9a1656154615285a62154a052a961506121659154615242a621a6a4657465a2659564)) = box36647_14_gram488_run0 := by decide +kernel

private def box36647_14_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram488_run0.bind (run row36647Orientation.signs 8 0x81a9a1656154615285a62154a052a96150612165))).map Grid.toRows)
private def box36647_14_gram488_run8 : Option (Grid 11) := box36647_14_gram488_run8Rows.map Grid.ofRows
private theorem box36647_14_gram488_run8_eq : (box36647_14_gram488_run0.bind (run row36647Orientation.signs 8 0x81a9a1656154615285a62154a052a96150612165)) = box36647_14_gram488_run8 := by decide +kernel

private def box36647_14_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram488_run8.bind (run row36647Orientation.signs 2 0x81a9a165))).map Grid.toRows)
private def box36647_14_gram488_run16 : Option (Grid 11) := box36647_14_gram488_run16Rows.map Grid.ofRows
private theorem box36647_14_gram488_run16_eq : (box36647_14_gram488_run8.bind (run row36647Orientation.signs 2 0x81a9a165)) = box36647_14_gram488_run16 := by decide +kernel

private theorem box36647_14_gram488_run : box36647_14_gram487_left.bind (run row36647Orientation.signs 18 0x81a9a1656154615285a62154a052a961506121659154615242a621a6a4657465a2659564) = box36647_14_gram488_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x81a9a1656154615285a62154a052a961506121659154615242a621a6a4657465a2659564 box36647_14_gram488_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x81a9a1656154615285a62154a052a96150612165 box36647_14_gram488_run8_eq (box36647_14_gram488_run16_eq))

private def box36647_14_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram488_run16 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram488_left : Option (Grid 11) := box36647_14_gram488_leftRows.map Grid.ofRows
private theorem box36647_14_gram488_left_eq : splitChild? row36647Orientation.signs box36647_14_gram488_run16 0 0 4 5 (46561892958369) false = box36647_14_gram488_left := by decide +kernel

private def box36647_14_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram488_run16 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram488_right : Option (Grid 11) := box36647_14_gram488_rightRows.map Grid.ofRows
private theorem box36647_14_gram488_right_eq : splitChild? row36647Orientation.signs box36647_14_gram488_run16 0 0 4 5 (46561892958369) true = box36647_14_gram488_right := by decide +kernel

private def box36647_14_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram488_left.bind (run row36647Orientation.signs 8 0x8154605285a9985485a99854a9615061405185a99154a961a1659564985461544251))).map Grid.toRows)
private def box36647_14_gram489_run0 : Option (Grid 11) := box36647_14_gram489_run0Rows.map Grid.ofRows
private theorem box36647_14_gram489_run0_eq : (box36647_14_gram488_left.bind (run row36647Orientation.signs 8 0x8154605285a9985485a99854a9615061405185a99154a961a1659564985461544251)) = box36647_14_gram489_run0 := by decide +kernel

private def box36647_14_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram489_run0.bind (run row36647Orientation.signs 8 0x8154605285a9985485a99854a96150614051))).map Grid.toRows)
private def box36647_14_gram489_run8 : Option (Grid 11) := box36647_14_gram489_run8Rows.map Grid.ofRows
private theorem box36647_14_gram489_run8_eq : (box36647_14_gram489_run0.bind (run row36647Orientation.signs 8 0x8154605285a9985485a99854a96150614051)) = box36647_14_gram489_run8 := by decide +kernel

private def box36647_14_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram489_run8.bind (run row36647Orientation.signs 1 0x8154))).map Grid.toRows)
private def box36647_14_gram489_run16 : Option (Grid 11) := box36647_14_gram489_run16Rows.map Grid.ofRows
private theorem box36647_14_gram489_run16_eq : (box36647_14_gram489_run8.bind (run row36647Orientation.signs 1 0x8154)) = box36647_14_gram489_run16 := by decide +kernel

private theorem box36647_14_gram489_run : box36647_14_gram488_left.bind (run row36647Orientation.signs 17 0x8154605285a9985485a99854a9615061405185a99154a961a1659564985461544251) = box36647_14_gram489_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x8154605285a9985485a99854a9615061405185a99154a961a1659564985461544251 box36647_14_gram489_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x8154605285a9985485a99854a96150614051 box36647_14_gram489_run8_eq (box36647_14_gram489_run16_eq))

private def box36647_14_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram489_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram489_left : Option (Grid 11) := box36647_14_gram489_leftRows.map Grid.ofRows
private theorem box36647_14_gram489_left_eq : splitChild? row36647Orientation.signs box36647_14_gram489_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram489_left := by decide +kernel

private def box36647_14_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram489_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram489_right : Option (Grid 11) := box36647_14_gram489_rightRows.map Grid.ofRows
private theorem box36647_14_gram489_right_eq : splitChild? row36647Orientation.signs box36647_14_gram489_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram489_right := by decide +kernel

private def box36647_14_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram489_left.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a67495a465746595646354615450618041))).map Grid.toRows)
private def box36647_14_gram490_run0 : Option (Grid 11) := box36647_14_gram490_run0Rows.map Grid.ofRows
private theorem box36647_14_gram490_run0_eq : (box36647_14_gram489_left.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a67495a465746595646354615450618041)) = box36647_14_gram490_run0 := by decide +kernel

private def box36647_14_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram490_run0.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a6))).map Grid.toRows)
private def box36647_14_gram490_run8 : Option (Grid 11) := box36647_14_gram490_run8Rows.map Grid.ofRows
private theorem box36647_14_gram490_run8_eq : (box36647_14_gram490_run0.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a6)) = box36647_14_gram490_run8 := by decide +kernel

private def box36647_14_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram490_run8.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a892769854875476549254725491548154))).map Grid.toRows)
private def box36647_14_gram490_run16 : Option (Grid 11) := box36647_14_gram490_run16Rows.map Grid.ofRows
private theorem box36647_14_gram490_run16_eq : (box36647_14_gram490_run8.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a892769854875476549254725491548154)) = box36647_14_gram490_run16 := by decide +kernel

private def box36647_14_gram490_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram490_run16.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8))).map Grid.toRows)
private def box36647_14_gram490_run24 : Option (Grid 11) := box36647_14_gram490_run24Rows.map Grid.ofRows
private theorem box36647_14_gram490_run24_eq : (box36647_14_gram490_run16.bind (run row36647Orientation.signs 8 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8)) = box36647_14_gram490_run24 := by decide +kernel

private def box36647_14_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram490_run24.bind (run row36647Orientation.signs 7 0xa251a120a09890859854907285a9))).map Grid.toRows)
private def box36647_14_gram490_run32 : Option (Grid 11) := box36647_14_gram490_run32Rows.map Grid.ofRows
private theorem box36647_14_gram490_run32_eq : (box36647_14_gram490_run24.bind (run row36647Orientation.signs 7 0xa251a120a09890859854907285a9)) = box36647_14_gram490_run32 := by decide +kernel

private theorem box36647_14_gram490_run : box36647_14_gram489_left.bind (run row36647Orientation.signs 39 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a67495a465746595646354615450618041) = box36647_14_gram490_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a67495a465746595646354615450618041 box36647_14_gram490_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a6 box36647_14_gram490_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a892769854875476549254725491548154 box36647_14_gram490_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8 box36647_14_gram490_run24_eq (box36647_14_gram490_run32_eq))))

def box36647_14_gram490 : Tree 11 := .close 39 0xa251a120a09890859854907285a9a08370838742a342a961804182a943a8927698548754765492547254915481542154a361a06140513120821085a942a67495a465746595646354615450618041
private theorem box36647_14_gram490_checked : box36647_14_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram489_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram490_run (by decide +kernel)

private def box36647_14_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram489_right.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a974954265a16521659564615460525061))).map Grid.toRows)
private def box36647_14_gram491_run0 : Option (Grid 11) := box36647_14_gram491_run0Rows.map Grid.ofRows
private theorem box36647_14_gram491_run0_eq : (box36647_14_gram489_right.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a974954265a16521659564615460525061)) = box36647_14_gram491_run0 := by decide +kernel

private def box36647_14_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram491_run0.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a9))).map Grid.toRows)
private def box36647_14_gram491_run8 : Option (Grid 11) := box36647_14_gram491_run8Rows.map Grid.ofRows
private theorem box36647_14_gram491_run8_eq : (box36647_14_gram491_run0.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a9)) = box36647_14_gram491_run8 := by decide +kernel

private def box36647_14_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram491_run8.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a982a99276985487547654725481547154))).map Grid.toRows)
private def box36647_14_gram491_run16 : Option (Grid 11) := box36647_14_gram491_run16Rows.map Grid.ofRows
private theorem box36647_14_gram491_run16_eq : (box36647_14_gram491_run8.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a982a99276985487547654725481547154)) = box36647_14_gram491_run16 := by decide +kernel

private def box36647_14_gram491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram491_run16.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a9))).map Grid.toRows)
private def box36647_14_gram491_run24 : Option (Grid 11) := box36647_14_gram491_run24Rows.map Grid.ofRows
private theorem box36647_14_gram491_run24_eq : (box36647_14_gram491_run16.bind (run row36647Orientation.signs 8 0x4085407550847083807387424081706140518041502185a9)) = box36647_14_gram491_run24 := by decide +kernel

private def box36647_14_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram491_run24.bind (run row36647Orientation.signs 4 0x4085407550847083))).map Grid.toRows)
private def box36647_14_gram491_run32 : Option (Grid 11) := box36647_14_gram491_run32Rows.map Grid.ofRows
private theorem box36647_14_gram491_run32_eq : (box36647_14_gram491_run24.bind (run row36647Orientation.signs 4 0x4085407550847083)) = box36647_14_gram491_run32 := by decide +kernel

private theorem box36647_14_gram491_run : box36647_14_gram489_right.bind (run row36647Orientation.signs 36 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a974954265a16521659564615460525061) = box36647_14_gram491_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a974954265a16521659564615460525061 box36647_14_gram491_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a9 box36647_14_gram491_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x4085407550847083807387424081706140518041502185a982a99276985487547654725481547154 box36647_14_gram491_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x4085407550847083807387424081706140518041502185a9 box36647_14_gram491_run24_eq (box36647_14_gram491_run32_eq))))

def box36647_14_gram491 : Tree 11 := .close 36 0x4085407550847083807387424081706140518041502185a982a9927698548754765472548154715421546052a961506140515021821085a974954265a16521659564615460525061
private theorem box36647_14_gram491_checked : box36647_14_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram489_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram491_run (by decide +kernel)

def box36647_14_gram489 : Tree 11 := .split 17 0x8154605285a9985485a99854a9615061405185a99154a961a1659564985461544251 4 6 (-194501557241806) box36647_14_gram490 box36647_14_gram491
private theorem box36647_14_gram489_checked : box36647_14_gram489.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram488_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram489_run box36647_14_gram489_left_eq box36647_14_gram489_right_eq box36647_14_gram490_checked box36647_14_gram491_checked

private def box36647_14_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram488_right.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a4654265a165216595646354915461544251))).map Grid.toRows)
private def box36647_14_gram492_run0 : Option (Grid 11) := box36647_14_gram492_run0Rows.map Grid.ofRows
private theorem box36647_14_gram492_run0_eq : (box36647_14_gram488_right.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a4654265a165216595646354915461544251)) = box36647_14_gram492_run0 := by decide +kernel

private def box36647_14_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram492_run0.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a465))).map Grid.toRows)
private def box36647_14_gram492_run8 : Option (Grid 11) := box36647_14_gram492_run8Rows.map Grid.ofRows
private theorem box36647_14_gram492_run8_eq : (box36647_14_gram492_run0.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a465)) = box36647_14_gram492_run8 := by decide +kernel

private def box36647_14_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram492_run8.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a961))).map Grid.toRows)
private def box36647_14_gram492_run16 : Option (Grid 11) := box36647_14_gram492_run16Rows.map Grid.ofRows
private theorem box36647_14_gram492_run16_eq : (box36647_14_gram492_run8.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a961)) = box36647_14_gram492_run16 := by decide +kernel

private def box36647_14_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram492_run16.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a3425061))).map Grid.toRows)
private def box36647_14_gram492_run24 : Option (Grid 11) := box36647_14_gram492_run24Rows.map Grid.ofRows
private theorem box36647_14_gram492_run24_eq : (box36647_14_gram492_run16.bind (run row36647Orientation.signs 8 0x8230321082a992767685325431548041316043a86397539793a898546052a3425061)) = box36647_14_gram492_run24 := by decide +kernel

private def box36647_14_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram492_run24.bind (run row36647Orientation.signs 8 0x8230321082a9927676853254315480413160))).map Grid.toRows)
private def box36647_14_gram492_run32 : Option (Grid 11) := box36647_14_gram492_run32Rows.map Grid.ofRows
private theorem box36647_14_gram492_run32_eq : (box36647_14_gram492_run24.bind (run row36647Orientation.signs 8 0x8230321082a9927676853254315480413160)) = box36647_14_gram492_run32 := by decide +kernel

private def box36647_14_gram492_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram492_run32.bind (run row36647Orientation.signs 1 0x8230))).map Grid.toRows)
private def box36647_14_gram492_run40 : Option (Grid 11) := box36647_14_gram492_run40Rows.map Grid.ofRows
private theorem box36647_14_gram492_run40_eq : (box36647_14_gram492_run32.bind (run row36647Orientation.signs 1 0x8230)) = box36647_14_gram492_run40 := by decide +kernel

private theorem box36647_14_gram492_run : box36647_14_gram488_right.bind (run row36647Orientation.signs 41 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a4654265a165216595646354915461544251) = box36647_14_gram492_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a4654265a165216595646354915461544251 box36647_14_gram492_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a465 box36647_14_gram492_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a961 box36647_14_gram492_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x8230321082a992767685325431548041316043a86397539793a898546052a3425061 box36647_14_gram492_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x8230321082a9927676853254315480413160 box36647_14_gram492_run32_eq (box36647_14_gram492_run40_eq)))))

def box36647_14_gram492 : Tree 11 := .close 41 0x8230321082a992767685325431548041316043a86397539793a898546052a34250614051821085a943a898548154a342a96185a943a89154a961a36150213120a4654265a165216595646354915461544251
private theorem box36647_14_gram492_checked : box36647_14_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram488_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram492_run (by decide +kernel)

def box36647_14_gram488 : Tree 11 := .split 18 0x81a9a1656154615285a62154a052a961506121659154615242a621a6a4657465a2659564 4 5 (46561892958369) box36647_14_gram489 box36647_14_gram492
private theorem box36647_14_gram488_checked : box36647_14_gram488.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram487_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram488_run box36647_14_gram488_left_eq box36647_14_gram488_right_eq box36647_14_gram489_checked box36647_14_gram492_checked

private def box36647_14_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram487_right.bind (run row36647Orientation.signs 8 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a961425185a642a621a69276a265956461547652))).map Grid.toRows)
private def box36647_14_gram493_run0 : Option (Grid 11) := box36647_14_gram493_run0Rows.map Grid.ofRows
private theorem box36647_14_gram493_run0_eq : (box36647_14_gram487_right.bind (run row36647Orientation.signs 8 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a961425185a642a621a69276a265956461547652)) = box36647_14_gram493_run0 := by decide +kernel

private def box36647_14_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram493_run0.bind (run row36647Orientation.signs 8 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a9614251))).map Grid.toRows)
private def box36647_14_gram493_run8 : Option (Grid 11) := box36647_14_gram493_run8Rows.map Grid.ofRows
private theorem box36647_14_gram493_run8_eq : (box36647_14_gram493_run0.bind (run row36647Orientation.signs 8 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a9614251)) = box36647_14_gram493_run8 := by decide +kernel

private def box36647_14_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram493_run8.bind (run row36647Orientation.signs 8 0x85a94296925421544296925481a9429692546152a96142969254))).map Grid.toRows)
private def box36647_14_gram493_run16 : Option (Grid 11) := box36647_14_gram493_run16Rows.map Grid.ofRows
private theorem box36647_14_gram493_run16_eq : (box36647_14_gram493_run8.bind (run row36647Orientation.signs 8 0x85a94296925421544296925481a9429692546152a96142969254)) = box36647_14_gram493_run16 := by decide +kernel

private def box36647_14_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram493_run16.bind (run row36647Orientation.signs 5 0x85a94296925421544296))).map Grid.toRows)
private def box36647_14_gram493_run24 : Option (Grid 11) := box36647_14_gram493_run24Rows.map Grid.ofRows
private theorem box36647_14_gram493_run24_eq : (box36647_14_gram493_run16.bind (run row36647Orientation.signs 5 0x85a94296925421544296)) = box36647_14_gram493_run24 := by decide +kernel

private theorem box36647_14_gram493_run : box36647_14_gram487_right.bind (run row36647Orientation.signs 29 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a961425185a642a621a69276a265956461547652) = box36647_14_gram493_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a961425185a642a621a69276a265956461547652 box36647_14_gram493_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a9614251 box36647_14_gram493_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x85a94296925421544296925481a9429692546152a96142969254 box36647_14_gram493_run16_eq (box36647_14_gram493_run24_eq)))

private def box36647_14_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram493_run24 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram493_left : Option (Grid 11) := box36647_14_gram493_leftRows.map Grid.ofRows
private theorem box36647_14_gram493_left_eq : splitChild? row36647Orientation.signs box36647_14_gram493_run24 0 0 4 5 (46561892958369) false = box36647_14_gram493_left := by decide +kernel

private def box36647_14_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram493_run24 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram493_right : Option (Grid 11) := box36647_14_gram493_rightRows.map Grid.ofRows
private theorem box36647_14_gram493_right_eq : splitChild? row36647Orientation.signs box36647_14_gram493_run24 0 0 4 5 (46561892958369) true = box36647_14_gram493_right := by decide +kernel

private def box36647_14_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram493_left.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194956498549254915421546152a9614251))).map Grid.toRows)
private def box36647_14_gram494_run0 : Option (Grid 11) := box36647_14_gram494_run0Rows.map Grid.ofRows
private theorem box36647_14_gram494_run0_eq : (box36647_14_gram493_left.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194956498549254915421546152a9614251)) = box36647_14_gram494_run0 := by decide +kernel

private def box36647_14_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run0.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194))).map Grid.toRows)
private def box36647_14_gram494_run8 : Option (Grid 11) := box36647_14_gram494_run8Rows.map Grid.ofRows
private theorem box36647_14_gram494_run8_eq : (box36647_14_gram494_run0.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194)) = box36647_14_gram494_run8 := by decide +kernel

private def box36647_14_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run8.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a9749642969854925491542154))).map Grid.toRows)
private def box36647_14_gram494_run16 : Option (Grid 11) := box36647_14_gram494_run16Rows.map Grid.ofRows
private theorem box36647_14_gram494_run16_eq : (box36647_14_gram494_run8.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a9749642969854925491542154)) = box36647_14_gram494_run16 := by decide +kernel

private def box36647_14_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run16.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961))).map Grid.toRows)
private def box36647_14_gram494_run24 : Option (Grid 11) := box36647_14_gram494_run24Rows.map Grid.ofRows
private theorem box36647_14_gram494_run24_eq : (box36647_14_gram494_run16.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961)) = box36647_14_gram494_run24 := by decide +kernel

private def box36647_14_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run24.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a165))).map Grid.toRows)
private def box36647_14_gram494_run32 : Option (Grid 11) := box36647_14_gram494_run32Rows.map Grid.ofRows
private theorem box36647_14_gram494_run32_eq : (box36647_14_gram494_run24.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a165)) = box36647_14_gram494_run32 := by decide +kernel

private def box36647_14_gram494_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run32.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a16598547654925421549562))).map Grid.toRows)
private def box36647_14_gram494_run40 : Option (Grid 11) := box36647_14_gram494_run40Rows.map Grid.ofRows
private theorem box36647_14_gram494_run40_eq : (box36647_14_gram494_run32.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a16598547654925421549562)) = box36647_14_gram494_run40 := by decide +kernel

private def box36647_14_gram494_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run40.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a9))).map Grid.toRows)
private def box36647_14_gram494_run48 : Option (Grid 11) := box36647_14_gram494_run48Rows.map Grid.ofRows
private theorem box36647_14_gram494_run48_eq : (box36647_14_gram494_run40.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a9)) = box36647_14_gram494_run48 := by decide +kernel

private def box36647_14_gram494_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run48.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154))).map Grid.toRows)
private def box36647_14_gram494_run56 : Option (Grid 11) := box36647_14_gram494_run56Rows.map Grid.ofRows
private theorem box36647_14_gram494_run56_eq : (box36647_14_gram494_run48.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154)) = box36647_14_gram494_run56 := by decide +kernel

private def box36647_14_gram494_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run56.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a842969276))).map Grid.toRows)
private def box36647_14_gram494_run64 : Option (Grid 11) := box36647_14_gram494_run64Rows.map Grid.ofRows
private theorem box36647_14_gram494_run64_eq : (box36647_14_gram494_run56.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a842969276)) = box36647_14_gram494_run64 := by decide +kernel

private def box36647_14_gram494_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run64.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a940855042))).map Grid.toRows)
private def box36647_14_gram494_run72 : Option (Grid 11) := box36647_14_gram494_run72Rows.map Grid.ofRows
private theorem box36647_14_gram494_run72_eq : (box36647_14_gram494_run64.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a940855042)) = box36647_14_gram494_run72 := by decide +kernel

private def box36647_14_gram494_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run72.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a0526052))).map Grid.toRows)
private def box36647_14_gram494_run80 : Option (Grid 11) := box36647_14_gram494_run80Rows.map Grid.ofRows
private theorem box36647_14_gram494_run80_eq : (box36647_14_gram494_run72.bind (run row36647Orientation.signs 8 0x60a5a0836052a34250425041324040a84085a06580544382a0526052)) = box36647_14_gram494_run80 := by decide +kernel

private def box36647_14_gram494_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram494_run80.bind (run row36647Orientation.signs 6 0x60a5a0836052a34250425041))).map Grid.toRows)
private def box36647_14_gram494_run88 : Option (Grid 11) := box36647_14_gram494_run88Rows.map Grid.ofRows
private theorem box36647_14_gram494_run88_eq : (box36647_14_gram494_run80.bind (run row36647Orientation.signs 6 0x60a5a0836052a34250425041)) = box36647_14_gram494_run88 := by decide +kernel

private theorem box36647_14_gram494_run : box36647_14_gram493_left.bind (run row36647Orientation.signs 94 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194956498549254915421546152a9614251) = box36647_14_gram494_run88 :=
  run_from_eq row36647Orientation.signs 8 86 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194956498549254915421546152a9614251 box36647_14_gram494_run0_eq (run_from_eq row36647Orientation.signs 8 78 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194 box36647_14_gram494_run8_eq (run_from_eq row36647Orientation.signs 8 70 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a9749642969854925491542154 box36647_14_gram494_run16_eq (run_from_eq row36647Orientation.signs 8 62 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961 box36647_14_gram494_run24_eq (run_from_eq row36647Orientation.signs 8 54 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a165 box36647_14_gram494_run32_eq (run_from_eq row36647Orientation.signs 8 46 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a16598547654925421549562 box36647_14_gram494_run40_eq (run_from_eq row36647Orientation.signs 8 38 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a9 box36647_14_gram494_run48_eq (run_from_eq row36647Orientation.signs 8 30 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154 box36647_14_gram494_run56_eq (run_from_eq row36647Orientation.signs 8 22 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a842969276 box36647_14_gram494_run64_eq (run_from_eq row36647Orientation.signs 8 14 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a940855042 box36647_14_gram494_run72_eq (run_from_eq row36647Orientation.signs 8 6 0x60a5a0836052a34250425041324040a84085a06580544382a0526052 box36647_14_gram494_run80_eq (box36647_14_gram494_run88_eq)))))))))))

def box36647_14_gram494 : Tree 11 := .close 94 0x60a5a0836052a34250425041324040a84085a06580544382a05260525042a06140515041821085a9408550424081a961804185a982a943a8429692767685a385a16598548654925491548154956286526152a9614051502185a982a942969276a165985476549254215495626152a961821085a9749642969276a1659854765492548154615421546152a961804185a97496429698549254915421546152a9614051502185a94296a4656194956498549254915421546152a9614251
private theorem box36647_14_gram494_checked : box36647_14_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram493_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram494_run (by decide +kernel)

private def box36647_14_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram493_right.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296a4657465619495649254915421544251))).map Grid.toRows)
private def box36647_14_gram495_run0 : Option (Grid 11) := box36647_14_gram495_run0Rows.map Grid.ofRows
private theorem box36647_14_gram495_run0_eq : (box36647_14_gram493_right.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296a4657465619495649254915421544251)) = box36647_14_gram495_run0 := by decide +kernel

private def box36647_14_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram495_run0.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296))).map Grid.toRows)
private def box36647_14_gram495_run8 : Option (Grid 11) := box36647_14_gram495_run8Rows.map Grid.ofRows
private theorem box36647_14_gram495_run8_eq : (box36647_14_gram495_run0.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296)) = box36647_14_gram495_run8 := by decide +kernel

private def box36647_14_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram495_run8.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9))).map Grid.toRows)
private def box36647_14_gram495_run16 : Option (Grid 11) := box36647_14_gram495_run16Rows.map Grid.ofRows
private theorem box36647_14_gram495_run16_eq : (box36647_14_gram495_run8.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9)) = box36647_14_gram495_run16 := by decide +kernel

private def box36647_14_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram495_run16.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a99854))).map Grid.toRows)
private def box36647_14_gram495_run24 : Option (Grid 11) := box36647_14_gram495_run24Rows.map Grid.ofRows
private theorem box36647_14_gram495_run24_eq : (box36647_14_gram495_run16.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a99854)) = box36647_14_gram495_run24 := by decide +kernel

private def box36647_14_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram495_run24.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a942969854925481546154))).map Grid.toRows)
private def box36647_14_gram495_run32 : Option (Grid 11) := box36647_14_gram495_run32Rows.map Grid.ofRows
private theorem box36647_14_gram495_run32_eq : (box36647_14_gram495_run24.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a942969854925481546154)) = box36647_14_gram495_run32 := by decide +kernel

private def box36647_14_gram495_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram495_run32.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961))).map Grid.toRows)
private def box36647_14_gram495_run40 : Option (Grid 11) := box36647_14_gram495_run40Rows.map Grid.ofRows
private theorem box36647_14_gram495_run40_eq : (box36647_14_gram495_run32.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961)) = box36647_14_gram495_run40 := by decide +kernel

private def box36647_14_gram495_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram495_run40.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a94085))).map Grid.toRows)
private def box36647_14_gram495_run48 : Option (Grid 11) := box36647_14_gram495_run48Rows.map Grid.ofRows
private theorem box36647_14_gram495_run48_eq : (box36647_14_gram495_run40.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a3425042504132803240821085a982a94085)) = box36647_14_gram495_run48 := by decide +kernel

private def box36647_14_gram495_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram495_run48.bind (run row36647Orientation.signs 7 0x50a660a5a083508280526052a342))).map Grid.toRows)
private def box36647_14_gram495_run56 : Option (Grid 11) := box36647_14_gram495_run56Rows.map Grid.ofRows
private theorem box36647_14_gram495_run56_eq : (box36647_14_gram495_run48.bind (run row36647Orientation.signs 7 0x50a660a5a083508280526052a342)) = box36647_14_gram495_run56 := by decide +kernel

private theorem box36647_14_gram495_run : box36647_14_gram493_right.bind (run row36647Orientation.signs 63 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296a4657465619495649254915421544251) = box36647_14_gram495_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296a4657465619495649254915421544251 box36647_14_gram495_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296 box36647_14_gram495_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9 box36647_14_gram495_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a99854 box36647_14_gram495_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a942969854925481546154 box36647_14_gram495_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961 box36647_14_gram495_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x50a660a5a083508280526052a3425042504132803240821085a982a94085 box36647_14_gram495_run48_eq (box36647_14_gram495_run56_eq)))))))

def box36647_14_gram495 : Tree 11 := .close 63 0x50a660a5a083508280526052a3425042504132803240821085a982a940859854815480544382437250424081a961821085a982a9429698549254815461546152a961405180415021821085a998548154215495626152a9614051502185a9429698549254915421546152a9614296a4657465619495649254915421544251
private theorem box36647_14_gram495_checked : box36647_14_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram493_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram495_run (by decide +kernel)

def box36647_14_gram493 : Tree 11 := .split 29 0x85a94296925421544296925481a9429692546152a96142969254425121a94296619492549154a961425185a642a621a69276a265956461547652 4 5 (46561892958369) box36647_14_gram494 box36647_14_gram495
private theorem box36647_14_gram493_checked : box36647_14_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram487_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram493_run box36647_14_gram493_left_eq box36647_14_gram493_right_eq box36647_14_gram494_checked box36647_14_gram495_checked

def box36647_14_gram487 : Tree 11 := .split 5 0x6194a964986491549564 5 6 (139024183135517) box36647_14_gram488 box36647_14_gram493
private theorem box36647_14_gram487_checked : box36647_14_gram487.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram486_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram487_run box36647_14_gram487_left_eq box36647_14_gram487_right_eq box36647_14_gram488_checked box36647_14_gram493_checked

private def box36647_14_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram486_right.bind (run row36647Orientation.signs 8 0xa06260522165615221a66194a964915498649564))).map Grid.toRows)
private def box36647_14_gram496_run0 : Option (Grid 11) := box36647_14_gram496_run0Rows.map Grid.ofRows
private theorem box36647_14_gram496_run0_eq : (box36647_14_gram486_right.bind (run row36647Orientation.signs 8 0xa06260522165615221a66194a964915498649564)) = box36647_14_gram496_run0 := by decide +kernel

private def box36647_14_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram496_run0.bind (run row36647Orientation.signs 2 0xa0626052))).map Grid.toRows)
private def box36647_14_gram496_run8 : Option (Grid 11) := box36647_14_gram496_run8Rows.map Grid.ofRows
private theorem box36647_14_gram496_run8_eq : (box36647_14_gram496_run0.bind (run row36647Orientation.signs 2 0xa0626052)) = box36647_14_gram496_run8 := by decide +kernel

private theorem box36647_14_gram496_run : box36647_14_gram486_right.bind (run row36647Orientation.signs 10 0xa06260522165615221a66194a964915498649564) = box36647_14_gram496_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa06260522165615221a66194a964915498649564 box36647_14_gram496_run0_eq (box36647_14_gram496_run8_eq)

private def box36647_14_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram496_run8 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram496_left : Option (Grid 11) := box36647_14_gram496_leftRows.map Grid.ofRows
private theorem box36647_14_gram496_left_eq : splitChild? row36647Orientation.signs box36647_14_gram496_run8 0 0 5 6 (139024183135517) false = box36647_14_gram496_left := by decide +kernel

private def box36647_14_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram496_run8 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram496_right : Option (Grid 11) := box36647_14_gram496_rightRows.map Grid.ofRows
private theorem box36647_14_gram496_right_eq : splitChild? row36647Orientation.signs box36647_14_gram496_run8 0 0 5 6 (139024183135517) true = box36647_14_gram496_right := by decide +kernel

private def box36647_14_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram496_left.bind (run row36647Orientation.signs 8 0x6052506185a981a985a66052a96150619051a2654265a1659564615461525061))).map Grid.toRows)
private def box36647_14_gram497_run0 : Option (Grid 11) := box36647_14_gram497_run0Rows.map Grid.ofRows
private theorem box36647_14_gram497_run0_eq : (box36647_14_gram496_left.bind (run row36647Orientation.signs 8 0x6052506185a981a985a66052a96150619051a2654265a1659564615461525061)) = box36647_14_gram497_run0 := by decide +kernel

private def box36647_14_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram497_run0.bind (run row36647Orientation.signs 8 0x6052506185a981a985a66052a9615061))).map Grid.toRows)
private def box36647_14_gram497_run8 : Option (Grid 11) := box36647_14_gram497_run8Rows.map Grid.ofRows
private theorem box36647_14_gram497_run8_eq : (box36647_14_gram497_run0.bind (run row36647Orientation.signs 8 0x6052506185a981a985a66052a9615061)) = box36647_14_gram497_run8 := by decide +kernel

private theorem box36647_14_gram497_run : box36647_14_gram496_left.bind (run row36647Orientation.signs 16 0x6052506185a981a985a66052a96150619051a2654265a1659564615461525061) = box36647_14_gram497_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6052506185a981a985a66052a96150619051a2654265a1659564615461525061 box36647_14_gram497_run0_eq (box36647_14_gram497_run8_eq)

private def box36647_14_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram497_run8 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram497_left : Option (Grid 11) := box36647_14_gram497_leftRows.map Grid.ofRows
private theorem box36647_14_gram497_left_eq : splitChild? row36647Orientation.signs box36647_14_gram497_run8 0 0 4 5 (46561892958369) false = box36647_14_gram497_left := by decide +kernel

private def box36647_14_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram497_run8 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram497_right : Option (Grid 11) := box36647_14_gram497_rightRows.map Grid.ofRows
private theorem box36647_14_gram497_right_eq : splitChild? row36647Orientation.signs box36647_14_gram497_run8 0 0 4 5 (46561892958369) true = box36647_14_gram497_right := by decide +kernel

private def box36647_14_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram497_left.bind (run row36647Orientation.signs 8 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a1652165956498549154815461546052506142514051))).map Grid.toRows)
private def box36647_14_gram498_run0 : Option (Grid 11) := box36647_14_gram498_run0Rows.map Grid.ofRows
private theorem box36647_14_gram498_run0_eq : (box36647_14_gram497_left.bind (run row36647Orientation.signs 8 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a1652165956498549154815461546052506142514051)) = box36647_14_gram498_run0 := by decide +kernel

private def box36647_14_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram498_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a16521659564))).map Grid.toRows)
private def box36647_14_gram498_run8 : Option (Grid 11) := box36647_14_gram498_run8Rows.map Grid.ofRows
private theorem box36647_14_gram498_run8_eq : (box36647_14_gram498_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a16521659564)) = box36647_14_gram498_run8 := by decide +kernel

private def box36647_14_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram498_run8.bind (run row36647Orientation.signs 8 0x914090a840a89854a45290a1a961a0614051))).map Grid.toRows)
private def box36647_14_gram498_run16 : Option (Grid 11) := box36647_14_gram498_run16Rows.map Grid.ofRows
private theorem box36647_14_gram498_run16_eq : (box36647_14_gram498_run8.bind (run row36647Orientation.signs 8 0x914090a840a89854a45290a1a961a0614051)) = box36647_14_gram498_run16 := by decide +kernel

private def box36647_14_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram498_run16.bind (run row36647Orientation.signs 1 0x9140))).map Grid.toRows)
private def box36647_14_gram498_run24 : Option (Grid 11) := box36647_14_gram498_run24Rows.map Grid.ofRows
private theorem box36647_14_gram498_run24_eq : (box36647_14_gram498_run16.bind (run row36647Orientation.signs 1 0x9140)) = box36647_14_gram498_run24 := by decide +kernel

private theorem box36647_14_gram498_run : box36647_14_gram497_left.bind (run row36647Orientation.signs 25 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a1652165956498549154815461546052506142514051) = box36647_14_gram498_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a1652165956498549154815461546052506142514051 box36647_14_gram498_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a16521659564 box36647_14_gram498_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x914090a840a89854a45290a1a961a0614051 box36647_14_gram498_run16_eq (box36647_14_gram498_run24_eq)))

def box36647_14_gram498 : Tree 11 := .close 25 0x914090a840a89854a45290a1a961a06140518041502185a9a4654265a1652165956498549154815461546052506142514051
private theorem box36647_14_gram498_checked : box36647_14_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram497_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram498_run (by decide +kernel)

private def box36647_14_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram497_right.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a1659564985463549154615421547062a45242514051))).map Grid.toRows)
private def box36647_14_gram499_run0 : Option (Grid 11) := box36647_14_gram499_run0Rows.map Grid.ofRows
private theorem box36647_14_gram499_run0_eq : (box36647_14_gram497_right.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a1659564985463549154615421547062a45242514051)) = box36647_14_gram499_run0 := by decide +kernel

private def box36647_14_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram499_run0.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a16595649854))).map Grid.toRows)
private def box36647_14_gram499_run8 : Option (Grid 11) := box36647_14_gram499_run8Rows.map Grid.ofRows
private theorem box36647_14_gram499_run8_eq : (box36647_14_gram499_run0.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a16595649854)) = box36647_14_gram499_run8 := by decide +kernel

private def box36647_14_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram499_run8.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a061804132703120))).map Grid.toRows)
private def box36647_14_gram499_run16 : Option (Grid 11) := box36647_14_gram499_run16Rows.map Grid.ofRows
private theorem box36647_14_gram499_run16_eq : (box36647_14_gram499_run8.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a061804132703120)) = box36647_14_gram499_run16 := by decide +kernel

private def box36647_14_gram499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram499_run16.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154))).map Grid.toRows)
private def box36647_14_gram499_run24 : Option (Grid 11) := box36647_14_gram499_run24Rows.map Grid.ofRows
private theorem box36647_14_gram499_run24_eq : (box36647_14_gram499_run16.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154)) = box36647_14_gram499_run24 := by decide +kernel

private def box36647_14_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram499_run24.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a9))).map Grid.toRows)
private def box36647_14_gram499_run32 : Option (Grid 11) := box36647_14_gram499_run32Rows.map Grid.ofRows
private theorem box36647_14_gram499_run32_eq : (box36647_14_gram499_run24.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a9)) = box36647_14_gram499_run32 := by decide +kernel

private def box36647_14_gram499_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram499_run32.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a85397))).map Grid.toRows)
private def box36647_14_gram499_run40 : Option (Grid 11) := box36647_14_gram499_run40Rows.map Grid.ofRows
private theorem box36647_14_gram499_run40_eq : (box36647_14_gram499_run32.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a85397)) = box36647_14_gram499_run40 := by decide +kernel

private def box36647_14_gram499_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram499_run40.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a14081))).map Grid.toRows)
private def box36647_14_gram499_run48 : Option (Grid 11) := box36647_14_gram499_run48Rows.map Grid.ofRows
private theorem box36647_14_gram499_run48_eq : (box36647_14_gram499_run40.bind (run row36647Orientation.signs 8 0x907550849054705470838753745380534053504350628742534260a14081)) = box36647_14_gram499_run48 := by decide +kernel

private def box36647_14_gram499_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram499_run48.bind (run row36647Orientation.signs 7 0x9075508490547054708387537453))).map Grid.toRows)
private def box36647_14_gram499_run56 : Option (Grid 11) := box36647_14_gram499_run56Rows.map Grid.ofRows
private theorem box36647_14_gram499_run56_eq : (box36647_14_gram499_run48.bind (run row36647Orientation.signs 7 0x9075508490547054708387537453)) = box36647_14_gram499_run56 := by decide +kernel

private theorem box36647_14_gram499_run : box36647_14_gram497_right.bind (run row36647Orientation.signs 63 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a1659564985463549154615421547062a45242514051) = box36647_14_gram499_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a1659564985463549154615421547062a45242514051 box36647_14_gram499_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a16595649854 box36647_14_gram499_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a061804132703120 box36647_14_gram499_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154 box36647_14_gram499_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a9 box36647_14_gram499_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a85397 box36647_14_gram499_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x907550849054705470838753745380534053504350628742534260a14081 box36647_14_gram499_run48_eq (box36647_14_gram499_run56_eq)))))))

def box36647_14_gram499 : Tree 11 := .close 63 0x907550849054705470838753745380534053504350628742534260a140818120821085a982a980a943a890a8539792769854a083a34290a1a961821085a993a843a8985476549254725491548154a452a342a961a361a06180413270312085a943a87495a4654265a1659564985463549154615421547062a45242514051
private theorem box36647_14_gram499_checked : box36647_14_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram497_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram499_run (by decide +kernel)

def box36647_14_gram497 : Tree 11 := .split 16 0x6052506185a981a985a66052a96150619051a2654265a1659564615461525061 4 5 (46561892958369) box36647_14_gram498 box36647_14_gram499
private theorem box36647_14_gram497_checked : box36647_14_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram496_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram497_run box36647_14_gram497_left_eq box36647_14_gram497_right_eq box36647_14_gram498_checked box36647_14_gram499_checked

private def box36647_14_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram496_right.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a96152a96181a9a1652165615461526052a96150616194915485a6a2659564))).map Grid.toRows)
private def box36647_14_gram500_run0 : Option (Grid 11) := box36647_14_gram500_run0Rows.map Grid.ofRows
private theorem box36647_14_gram500_run0_eq : (box36647_14_gram496_right.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a96152a96181a9a1652165615461526052a96150616194915485a6a2659564)) = box36647_14_gram500_run0 := by decide +kernel

private def box36647_14_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram500_run0.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a96152a96181a9a165216561546152))).map Grid.toRows)
private def box36647_14_gram500_run8 : Option (Grid 11) := box36647_14_gram500_run8Rows.map Grid.ofRows
private theorem box36647_14_gram500_run8_eq : (box36647_14_gram500_run0.bind (run row36647Orientation.signs 8 0x85a998546052a961506185a96152a96181a9a165216561546152)) = box36647_14_gram500_run8 := by decide +kernel

private def box36647_14_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram500_run8.bind (run row36647Orientation.signs 5 0x85a998546052a9615061))).map Grid.toRows)
private def box36647_14_gram500_run16 : Option (Grid 11) := box36647_14_gram500_run16Rows.map Grid.ofRows
private theorem box36647_14_gram500_run16_eq : (box36647_14_gram500_run8.bind (run row36647Orientation.signs 5 0x85a998546052a9615061)) = box36647_14_gram500_run16 := by decide +kernel

private theorem box36647_14_gram500_run : box36647_14_gram496_right.bind (run row36647Orientation.signs 21 0x85a998546052a961506185a96152a96181a9a1652165615461526052a96150616194915485a6a2659564) = box36647_14_gram500_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a998546052a961506185a96152a96181a9a1652165615461526052a96150616194915485a6a2659564 box36647_14_gram500_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a998546052a961506185a96152a96181a9a165216561546152 box36647_14_gram500_run8_eq (box36647_14_gram500_run16_eq))

private def box36647_14_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram500_run16 0 0 4 5 (46561892958369) false).map Grid.toRows)
private def box36647_14_gram500_left : Option (Grid 11) := box36647_14_gram500_leftRows.map Grid.ofRows
private theorem box36647_14_gram500_left_eq : splitChild? row36647Orientation.signs box36647_14_gram500_run16 0 0 4 5 (46561892958369) false = box36647_14_gram500_left := by decide +kernel

private def box36647_14_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram500_run16 0 0 4 5 (46561892958369) true).map Grid.toRows)
private def box36647_14_gram500_right : Option (Grid 11) := box36647_14_gram500_rightRows.map Grid.ofRows
private theorem box36647_14_gram500_right_eq : splitChild? row36647Orientation.signs box36647_14_gram500_run16 0 0 4 5 (46561892958369) true = box36647_14_gram500_right := by decide +kernel

private def box36647_14_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram500_left.bind (run row36647Orientation.signs 8 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a4654265a165216595649854815461544051))).map Grid.toRows)
private def box36647_14_gram501_run0 : Option (Grid 11) := box36647_14_gram501_run0Rows.map Grid.ofRows
private theorem box36647_14_gram501_run0_eq : (box36647_14_gram500_left.bind (run row36647Orientation.signs 8 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a4654265a165216595649854815461544051)) = box36647_14_gram501_run0 := by decide +kernel

private def box36647_14_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram501_run0.bind (run row36647Orientation.signs 8 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a465))).map Grid.toRows)
private def box36647_14_gram501_run8 : Option (Grid 11) := box36647_14_gram501_run8Rows.map Grid.ofRows
private theorem box36647_14_gram501_run8_eq : (box36647_14_gram501_run0.bind (run row36647Orientation.signs 8 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a465)) = box36647_14_gram501_run8 := by decide +kernel

private def box36647_14_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram501_run8.bind (run row36647Orientation.signs 8 0x20414280824021408210421082a940a8927676854085985480544081a961))).map Grid.toRows)
private def box36647_14_gram501_run16 : Option (Grid 11) := box36647_14_gram501_run16Rows.map Grid.ofRows
private theorem box36647_14_gram501_run16_eq : (box36647_14_gram501_run8.bind (run row36647Orientation.signs 8 0x20414280824021408210421082a940a8927676854085985480544081a961)) = box36647_14_gram501_run16 := by decide +kernel

private def box36647_14_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram501_run16.bind (run row36647Orientation.signs 7 0x20414280824021408210421082a9))).map Grid.toRows)
private def box36647_14_gram501_run24 : Option (Grid 11) := box36647_14_gram501_run24Rows.map Grid.ofRows
private theorem box36647_14_gram501_run24_eq : (box36647_14_gram501_run16.bind (run row36647Orientation.signs 7 0x20414280824021408210421082a9)) = box36647_14_gram501_run24 := by decide +kernel

private theorem box36647_14_gram501_run : box36647_14_gram500_left.bind (run row36647Orientation.signs 31 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a4654265a165216595649854815461544051) = box36647_14_gram501_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a4654265a165216595649854815461544051 box36647_14_gram501_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a465 box36647_14_gram501_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x20414280824021408210421082a940a8927676854085985480544081a961 box36647_14_gram501_run16_eq (box36647_14_gram501_run24_eq)))

def box36647_14_gram501 : Tree 11 := .close 31 0x20414280824021408210421082a940a8927676854085985480544081a961a0615061405180415021821085a9a4654265a165216595649854815461544051
private theorem box36647_14_gram501_checked : box36647_14_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram500_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram501_run (by decide +kernel)

private def box36647_14_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram500_right.bind (run row36647Orientation.signs 8 0x2051504140a821548054a4524081a061506140518041502185a9a4654265a165216595648154615442514051))).map Grid.toRows)
private def box36647_14_gram502_run0 : Option (Grid 11) := box36647_14_gram502_run0Rows.map Grid.ofRows
private theorem box36647_14_gram502_run0_eq : (box36647_14_gram500_right.bind (run row36647Orientation.signs 8 0x2051504140a821548054a4524081a061506140518041502185a9a4654265a165216595648154615442514051)) = box36647_14_gram502_run0 := by decide +kernel

private def box36647_14_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram502_run0.bind (run row36647Orientation.signs 8 0x2051504140a821548054a4524081a061506140518041502185a9a465))).map Grid.toRows)
private def box36647_14_gram502_run8 : Option (Grid 11) := box36647_14_gram502_run8Rows.map Grid.ofRows
private theorem box36647_14_gram502_run8_eq : (box36647_14_gram502_run0.bind (run row36647Orientation.signs 8 0x2051504140a821548054a4524081a061506140518041502185a9a465)) = box36647_14_gram502_run8 := by decide +kernel

private def box36647_14_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram502_run8.bind (run row36647Orientation.signs 6 0x2051504140a821548054a452))).map Grid.toRows)
private def box36647_14_gram502_run16 : Option (Grid 11) := box36647_14_gram502_run16Rows.map Grid.ofRows
private theorem box36647_14_gram502_run16_eq : (box36647_14_gram502_run8.bind (run row36647Orientation.signs 6 0x2051504140a821548054a452)) = box36647_14_gram502_run16 := by decide +kernel

private theorem box36647_14_gram502_run : box36647_14_gram500_right.bind (run row36647Orientation.signs 22 0x2051504140a821548054a4524081a061506140518041502185a9a4654265a165216595648154615442514051) = box36647_14_gram502_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x2051504140a821548054a4524081a061506140518041502185a9a4654265a165216595648154615442514051 box36647_14_gram502_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x2051504140a821548054a4524081a061506140518041502185a9a465 box36647_14_gram502_run8_eq (box36647_14_gram502_run16_eq))

def box36647_14_gram502 : Tree 11 := .close 22 0x2051504140a821548054a4524081a061506140518041502185a9a4654265a165216595648154615442514051
private theorem box36647_14_gram502_checked : box36647_14_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram500_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram502_run (by decide +kernel)

def box36647_14_gram500 : Tree 11 := .split 21 0x85a998546052a961506185a96152a96181a9a1652165615461526052a96150616194915485a6a2659564 4 5 (46561892958369) box36647_14_gram501 box36647_14_gram502
private theorem box36647_14_gram500_checked : box36647_14_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram496_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram500_run box36647_14_gram500_left_eq box36647_14_gram500_right_eq box36647_14_gram501_checked box36647_14_gram502_checked

def box36647_14_gram496 : Tree 11 := .split 10 0xa06260522165615221a66194a964915498649564 5 6 (139024183135517) box36647_14_gram497 box36647_14_gram500
private theorem box36647_14_gram496_checked : box36647_14_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram486_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram496_run box36647_14_gram496_left_eq box36647_14_gram496_right_eq box36647_14_gram497_checked box36647_14_gram500_checked

def box36647_14_gram486 : Tree 11 := .split 0 0x0 4 6 (-188337404563329) box36647_14_gram487 box36647_14_gram496
theorem box36647_14_gram486_checked : box36647_14_gram486.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram468_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram486_run box36647_14_gram486_left_eq box36647_14_gram486_right_eq box36647_14_gram487_checked box36647_14_gram496_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
