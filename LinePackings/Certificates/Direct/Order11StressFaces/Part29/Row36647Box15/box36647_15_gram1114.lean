module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1113_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_15_gram1114_run0 : Option (Grid 11) := box36647_15_gram1114_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1114_run0_eq : (box36647_15_gram1113_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_15_gram1114_run0 := by decide +kernel

private theorem box36647_15_gram1114_run : box36647_15_gram1113_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_15_gram1114_run0 :=
  box36647_15_gram1114_run0_eq

private def box36647_15_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1114_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1114_left : Option (Grid 11) := box36647_15_gram1114_leftRows.map Grid.ofRows
private theorem box36647_15_gram1114_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1114_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram1114_left := by decide +kernel

private def box36647_15_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1114_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1114_right : Option (Grid 11) := box36647_15_gram1114_rightRows.map Grid.ofRows
private theorem box36647_15_gram1114_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1114_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram1114_right := by decide +kernel

private def box36647_15_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1114_left.bind (run row36647Orientation.signs 8 0x905150212154425121a642656194915442a6a4969564))).map Grid.toRows)
private def box36647_15_gram1115_run0 : Option (Grid 11) := box36647_15_gram1115_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1115_run0_eq : (box36647_15_gram1114_left.bind (run row36647Orientation.signs 8 0x905150212154425121a642656194915442a6a4969564)) = box36647_15_gram1115_run0 := by decide +kernel

private def box36647_15_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1115_run0.bind (run row36647Orientation.signs 3 0x905150212154))).map Grid.toRows)
private def box36647_15_gram1115_run8 : Option (Grid 11) := box36647_15_gram1115_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1115_run8_eq : (box36647_15_gram1115_run0.bind (run row36647Orientation.signs 3 0x905150212154)) = box36647_15_gram1115_run8 := by decide +kernel

private theorem box36647_15_gram1115_run : box36647_15_gram1114_left.bind (run row36647Orientation.signs 11 0x905150212154425121a642656194915442a6a4969564) = box36647_15_gram1115_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x905150212154425121a642656194915442a6a4969564 box36647_15_gram1115_run0_eq (box36647_15_gram1115_run8_eq)

private def box36647_15_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1115_run8 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1115_left : Option (Grid 11) := box36647_15_gram1115_leftRows.map Grid.ofRows
private theorem box36647_15_gram1115_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1115_run8 0 0 5 6 (66030530111298) false = box36647_15_gram1115_left := by decide +kernel

private def box36647_15_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1115_run8 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1115_right : Option (Grid 11) := box36647_15_gram1115_rightRows.map Grid.ofRows
private theorem box36647_15_gram1115_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1115_run8 0 0 5 6 (66030530111298) true = box36647_15_gram1115_right := by decide +kernel

private def box36647_15_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1115_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_15_gram1116_run0 : Option (Grid 11) := box36647_15_gram1116_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1116_run0_eq : (box36647_15_gram1115_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_15_gram1116_run0 := by decide +kernel

private theorem box36647_15_gram1116_run : box36647_15_gram1115_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_15_gram1116_run0 :=
  box36647_15_gram1116_run0_eq

private def box36647_15_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1116_run0 0 0 4 5 (109005771662428) false).map Grid.toRows)
private def box36647_15_gram1116_left : Option (Grid 11) := box36647_15_gram1116_leftRows.map Grid.ofRows
private theorem box36647_15_gram1116_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1116_run0 0 0 4 5 (109005771662428) false = box36647_15_gram1116_left := by decide +kernel

private def box36647_15_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1116_run0 0 0 4 5 (109005771662428) true).map Grid.toRows)
private def box36647_15_gram1116_right : Option (Grid 11) := box36647_15_gram1116_rightRows.map Grid.ofRows
private theorem box36647_15_gram1116_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1116_run0 0 0 4 5 (109005771662428) true = box36647_15_gram1116_right := by decide +kernel

private def box36647_15_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1116_left.bind (run row36647Orientation.signs 8 0x90a19154a0525042a961405150214265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram1117_run0 : Option (Grid 11) := box36647_15_gram1117_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1117_run0_eq : (box36647_15_gram1116_left.bind (run row36647Orientation.signs 8 0x90a19154a0525042a961405150214265a1652165956461544251)) = box36647_15_gram1117_run0 := by decide +kernel

private def box36647_15_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1117_run0.bind (run row36647Orientation.signs 5 0x90a19154a0525042a961))).map Grid.toRows)
private def box36647_15_gram1117_run8 : Option (Grid 11) := box36647_15_gram1117_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1117_run8_eq : (box36647_15_gram1117_run0.bind (run row36647Orientation.signs 5 0x90a19154a0525042a961)) = box36647_15_gram1117_run8 := by decide +kernel

private theorem box36647_15_gram1117_run : box36647_15_gram1116_left.bind (run row36647Orientation.signs 13 0x90a19154a0525042a961405150214265a1652165956461544251) = box36647_15_gram1117_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x90a19154a0525042a961405150214265a1652165956461544251 box36647_15_gram1117_run0_eq (box36647_15_gram1117_run8_eq)

private def box36647_15_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1117_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1117_left : Option (Grid 11) := box36647_15_gram1117_leftRows.map Grid.ofRows
private theorem box36647_15_gram1117_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1117_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram1117_left := by decide +kernel

private def box36647_15_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1117_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1117_right : Option (Grid 11) := box36647_15_gram1117_rightRows.map Grid.ofRows
private theorem box36647_15_gram1117_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1117_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram1117_right := by decide +kernel

private def box36647_15_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1117_left.bind (run row36647Orientation.signs 8 0x87323240431082a940a892a6a084a96480738742a04270424051312082a980a992a67495a465986495648654))).map Grid.toRows)
private def box36647_15_gram1118_run0 : Option (Grid 11) := box36647_15_gram1118_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1118_run0_eq : (box36647_15_gram1117_left.bind (run row36647Orientation.signs 8 0x87323240431082a940a892a6a084a96480738742a04270424051312082a980a992a67495a465986495648654)) = box36647_15_gram1118_run0 := by decide +kernel

private def box36647_15_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1118_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a892a6a084a96480738742a042704240513120))).map Grid.toRows)
private def box36647_15_gram1118_run8 : Option (Grid 11) := box36647_15_gram1118_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1118_run8_eq : (box36647_15_gram1118_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a892a6a084a96480738742a042704240513120)) = box36647_15_gram1118_run8 := by decide +kernel

private def box36647_15_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1118_run8.bind (run row36647Orientation.signs 6 0x87323240431082a940a892a6))).map Grid.toRows)
private def box36647_15_gram1118_run16 : Option (Grid 11) := box36647_15_gram1118_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1118_run16_eq : (box36647_15_gram1118_run8.bind (run row36647Orientation.signs 6 0x87323240431082a940a892a6)) = box36647_15_gram1118_run16 := by decide +kernel

private theorem box36647_15_gram1118_run : box36647_15_gram1117_left.bind (run row36647Orientation.signs 22 0x87323240431082a940a892a6a084a96480738742a04270424051312082a980a992a67495a465986495648654) = box36647_15_gram1118_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x87323240431082a940a892a6a084a96480738742a04270424051312082a980a992a67495a465986495648654 box36647_15_gram1118_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x87323240431082a940a892a6a084a96480738742a042704240513120 box36647_15_gram1118_run8_eq (box36647_15_gram1118_run16_eq))

def box36647_15_gram1118 : Tree 11 := .close 22 0x87323240431082a940a892a6a084a96480738742a04270424051312082a980a992a67495a465986495648654
private theorem box36647_15_gram1118_checked : box36647_15_gram1118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1117_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1118_run (by decide +kernel)

private def box36647_15_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1117_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97495a465426598649564))).map Grid.toRows)
private def box36647_15_gram1119_run0 : Option (Grid 11) := box36647_15_gram1119_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1119_run0_eq : (box36647_15_gram1117_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97495a465426598649564)) = box36647_15_gram1119_run0 := by decide +kernel

private def box36647_15_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1119_run0.bind (run row36647Orientation.signs 5 0x40a8a08480738742a042))).map Grid.toRows)
private def box36647_15_gram1119_run8 : Option (Grid 11) := box36647_15_gram1119_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1119_run8_eq : (box36647_15_gram1119_run0.bind (run row36647Orientation.signs 5 0x40a8a08480738742a042)) = box36647_15_gram1119_run8 := by decide +kernel

private theorem box36647_15_gram1119_run : box36647_15_gram1117_right.bind (run row36647Orientation.signs 13 0x40a8a08480738742a0427042405182a97495a465426598649564) = box36647_15_gram1119_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x40a8a08480738742a0427042405182a97495a465426598649564 box36647_15_gram1119_run0_eq (box36647_15_gram1119_run8_eq)

def box36647_15_gram1119 : Tree 11 := .close 13 0x40a8a08480738742a0427042405182a97495a465426598649564
private theorem box36647_15_gram1119_checked : box36647_15_gram1119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1117_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1119_run (by decide +kernel)

def box36647_15_gram1117 : Tree 11 := .split 13 0x90a19154a0525042a961405150214265a1652165956461544251 4 6 (-194956254764688) box36647_15_gram1118 box36647_15_gram1119
private theorem box36647_15_gram1117_checked : box36647_15_gram1117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1116_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1117_run box36647_15_gram1117_left_eq box36647_15_gram1117_right_eq box36647_15_gram1118_checked box36647_15_gram1119_checked

private def box36647_15_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1116_right.bind (run row36647Orientation.signs 8 0x92a6a04290a1a96140519154a0626052504240515021a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram1120_run0 : Option (Grid 11) := box36647_15_gram1120_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1120_run0_eq : (box36647_15_gram1116_right.bind (run row36647Orientation.signs 8 0x92a6a04290a1a96140519154a0626052504240515021a4654265a1652165956461544251)) = box36647_15_gram1120_run0 := by decide +kernel

private def box36647_15_gram1120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1120_run0.bind (run row36647Orientation.signs 8 0x92a6a04290a1a96140519154a062605250424051))).map Grid.toRows)
private def box36647_15_gram1120_run8 : Option (Grid 11) := box36647_15_gram1120_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1120_run8_eq : (box36647_15_gram1120_run0.bind (run row36647Orientation.signs 8 0x92a6a04290a1a96140519154a062605250424051)) = box36647_15_gram1120_run8 := by decide +kernel

private def box36647_15_gram1120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1120_run8.bind (run row36647Orientation.signs 2 0x92a6a042))).map Grid.toRows)
private def box36647_15_gram1120_run16 : Option (Grid 11) := box36647_15_gram1120_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1120_run16_eq : (box36647_15_gram1120_run8.bind (run row36647Orientation.signs 2 0x92a6a042)) = box36647_15_gram1120_run16 := by decide +kernel

private theorem box36647_15_gram1120_run : box36647_15_gram1116_right.bind (run row36647Orientation.signs 18 0x92a6a04290a1a96140519154a0626052504240515021a4654265a1652165956461544251) = box36647_15_gram1120_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x92a6a04290a1a96140519154a0626052504240515021a4654265a1652165956461544251 box36647_15_gram1120_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x92a6a04290a1a96140519154a062605250424051 box36647_15_gram1120_run8_eq (box36647_15_gram1120_run16_eq))

private def box36647_15_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1120_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1120_left : Option (Grid 11) := box36647_15_gram1120_leftRows.map Grid.ofRows
private theorem box36647_15_gram1120_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1120_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram1120_left := by decide +kernel

private def box36647_15_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1120_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1120_right : Option (Grid 11) := box36647_15_gram1120_rightRows.map Grid.ofRows
private theorem box36647_15_gram1120_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1120_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram1120_right := by decide +kernel

private def box36647_15_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1120_left.bind (run row36647Orientation.signs 8 0x8472745287324270824072403240431082a940a89864708380738742a04280427042312086a982a980a97495a465986495648654))).map Grid.toRows)
private def box36647_15_gram1121_run0 : Option (Grid 11) := box36647_15_gram1121_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1121_run0_eq : (box36647_15_gram1120_left.bind (run row36647Orientation.signs 8 0x8472745287324270824072403240431082a940a89864708380738742a04280427042312086a982a980a97495a465986495648654)) = box36647_15_gram1121_run0 := by decide +kernel

private def box36647_15_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1121_run0.bind (run row36647Orientation.signs 8 0x8472745287324270824072403240431082a940a89864708380738742a042804270423120))).map Grid.toRows)
private def box36647_15_gram1121_run8 : Option (Grid 11) := box36647_15_gram1121_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1121_run8_eq : (box36647_15_gram1121_run0.bind (run row36647Orientation.signs 8 0x8472745287324270824072403240431082a940a89864708380738742a042804270423120)) = box36647_15_gram1121_run8 := by decide +kernel

private def box36647_15_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1121_run8.bind (run row36647Orientation.signs 8 0x8472745287324270824072403240431082a940a8))).map Grid.toRows)
private def box36647_15_gram1121_run16 : Option (Grid 11) := box36647_15_gram1121_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1121_run16_eq : (box36647_15_gram1121_run8.bind (run row36647Orientation.signs 8 0x8472745287324270824072403240431082a940a8)) = box36647_15_gram1121_run16 := by decide +kernel

private def box36647_15_gram1121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1121_run16.bind (run row36647Orientation.signs 2 0x84727452))).map Grid.toRows)
private def box36647_15_gram1121_run24 : Option (Grid 11) := box36647_15_gram1121_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1121_run24_eq : (box36647_15_gram1121_run16.bind (run row36647Orientation.signs 2 0x84727452)) = box36647_15_gram1121_run24 := by decide +kernel

private theorem box36647_15_gram1121_run : box36647_15_gram1120_left.bind (run row36647Orientation.signs 26 0x8472745287324270824072403240431082a940a89864708380738742a04280427042312086a982a980a97495a465986495648654) = box36647_15_gram1121_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x8472745287324270824072403240431082a940a89864708380738742a04280427042312086a982a980a97495a465986495648654 box36647_15_gram1121_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x8472745287324270824072403240431082a940a89864708380738742a042804270423120 box36647_15_gram1121_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8472745287324270824072403240431082a940a8 box36647_15_gram1121_run16_eq (box36647_15_gram1121_run24_eq)))

def box36647_15_gram1121 : Tree 11 := .close 26 0x8472745287324270824072403240431082a940a89864708380738742a04280427042312086a982a980a97495a465986495648654
private theorem box36647_15_gram1121_checked : box36647_15_gram1121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1120_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1121_run (by decide +kernel)

private def box36647_15_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1120_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a97495426598649564))).map Grid.toRows)
private def box36647_15_gram1122_run0 : Option (Grid 11) := box36647_15_gram1122_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1122_run0_eq : (box36647_15_gram1120_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742704282a97495426598649564)) = box36647_15_gram1122_run0 := by decide +kernel

private def box36647_15_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1122_run0.bind (run row36647Orientation.signs 2 0x40a8a084))).map Grid.toRows)
private def box36647_15_gram1122_run8 : Option (Grid 11) := box36647_15_gram1122_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1122_run8_eq : (box36647_15_gram1122_run0.bind (run row36647Orientation.signs 2 0x40a8a084)) = box36647_15_gram1122_run8 := by decide +kernel

private theorem box36647_15_gram1122_run : box36647_15_gram1120_right.bind (run row36647Orientation.signs 10 0x40a8a08480738742704282a97495426598649564) = box36647_15_gram1122_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x40a8a08480738742704282a97495426598649564 box36647_15_gram1122_run0_eq (box36647_15_gram1122_run8_eq)

def box36647_15_gram1122 : Tree 11 := .close 10 0x40a8a08480738742704282a97495426598649564
private theorem box36647_15_gram1122_checked : box36647_15_gram1122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1120_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1122_run (by decide +kernel)

def box36647_15_gram1120 : Tree 11 := .split 18 0x92a6a04290a1a96140519154a0626052504240515021a4654265a1652165956461544251 4 6 (-194956254764688) box36647_15_gram1121 box36647_15_gram1122
private theorem box36647_15_gram1120_checked : box36647_15_gram1120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1116_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1120_run box36647_15_gram1120_left_eq box36647_15_gram1120_right_eq box36647_15_gram1121_checked box36647_15_gram1122_checked

def box36647_15_gram1116 : Tree 11 := .split 2 0xa2656152 4 5 (109005771662428) box36647_15_gram1117 box36647_15_gram1120
private theorem box36647_15_gram1116_checked : box36647_15_gram1116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1115_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1116_run box36647_15_gram1116_left_eq box36647_15_gram1116_right_eq box36647_15_gram1117_checked box36647_15_gram1120_checked

private def box36647_15_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1115_right.bind (run row36647Orientation.signs 3 0xa26595646152))).map Grid.toRows)
private def box36647_15_gram1123_run0 : Option (Grid 11) := box36647_15_gram1123_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1123_run0_eq : (box36647_15_gram1115_right.bind (run row36647Orientation.signs 3 0xa26595646152)) = box36647_15_gram1123_run0 := by decide +kernel

private theorem box36647_15_gram1123_run : box36647_15_gram1115_right.bind (run row36647Orientation.signs 3 0xa26595646152) = box36647_15_gram1123_run0 :=
  box36647_15_gram1123_run0_eq

private def box36647_15_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1123_run0 0 0 4 5 (109005771662428) false).map Grid.toRows)
private def box36647_15_gram1123_left : Option (Grid 11) := box36647_15_gram1123_leftRows.map Grid.ofRows
private theorem box36647_15_gram1123_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1123_run0 0 0 4 5 (109005771662428) false = box36647_15_gram1123_left := by decide +kernel

private def box36647_15_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1123_run0 0 0 4 5 (109005771662428) true).map Grid.toRows)
private def box36647_15_gram1123_right : Option (Grid 11) := box36647_15_gram1123_rightRows.map Grid.ofRows
private theorem box36647_15_gram1123_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1123_run0 0 0 4 5 (109005771662428) true = box36647_15_gram1123_right := by decide +kernel

private def box36647_15_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1123_left.bind (run row36647Orientation.signs 8 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a9617651405150217195a465426521659564915461544251))).map Grid.toRows)
private def box36647_15_gram1124_run0 : Option (Grid 11) := box36647_15_gram1124_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1124_run0_eq : (box36647_15_gram1123_left.bind (run row36647Orientation.signs 8 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a9617651405150217195a465426521659564915461544251)) = box36647_15_gram1124_run0 := by decide +kernel

private def box36647_15_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1124_run0.bind (run row36647Orientation.signs 8 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a961765140515021))).map Grid.toRows)
private def box36647_15_gram1124_run8 : Option (Grid 11) := box36647_15_gram1124_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1124_run8_eq : (box36647_15_gram1124_run0.bind (run row36647Orientation.signs 8 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a961765140515021)) = box36647_15_gram1124_run8 := by decide +kernel

private def box36647_15_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1124_run8.bind (run row36647Orientation.signs 8 0x90a1a0427691a961405172a5a76571659154))).map Grid.toRows)
private def box36647_15_gram1124_run16 : Option (Grid 11) := box36647_15_gram1124_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1124_run16_eq : (box36647_15_gram1124_run8.bind (run row36647Orientation.signs 8 0x90a1a0427691a961405172a5a76571659154)) = box36647_15_gram1124_run16 := by decide +kernel

private def box36647_15_gram1124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1124_run16.bind (run row36647Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box36647_15_gram1124_run24 : Option (Grid 11) := box36647_15_gram1124_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1124_run24_eq : (box36647_15_gram1124_run16.bind (run row36647Orientation.signs 1 0x90a1)) = box36647_15_gram1124_run24 := by decide +kernel

private theorem box36647_15_gram1124_run : box36647_15_gram1123_left.bind (run row36647Orientation.signs 25 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a9617651405150217195a465426521659564915461544251) = box36647_15_gram1124_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a9617651405150217195a465426521659564915461544251 box36647_15_gram1124_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a961765140515021 box36647_15_gram1124_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x90a1a0427691a961405172a5a76571659154 box36647_15_gram1124_run16_eq (box36647_15_gram1124_run24_eq)))

private def box36647_15_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1124_run24 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1124_left : Option (Grid 11) := box36647_15_gram1124_leftRows.map Grid.ofRows
private theorem box36647_15_gram1124_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1124_run24 0 0 4 6 (-194956254764688) false = box36647_15_gram1124_left := by decide +kernel

private def box36647_15_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1124_run24 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1124_right : Option (Grid 11) := box36647_15_gram1124_rightRows.map Grid.ofRows
private theorem box36647_15_gram1124_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1124_run24 0 0 4 6 (-194956254764688) true = box36647_15_gram1124_right := by decide +kernel

private def box36647_15_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1124_left.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a67495a465716521659864956486546154))).map Grid.toRows)
private def box36647_15_gram1125_run0 : Option (Grid 11) := box36647_15_gram1125_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run0_eq : (box36647_15_gram1124_left.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a67495a465716521659864956486546154)) = box36647_15_gram1125_run0 := by decide +kernel

private def box36647_15_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1125_run0.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a6))).map Grid.toRows)
private def box36647_15_gram1125_run8 : Option (Grid 11) := box36647_15_gram1125_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run8_eq : (box36647_15_gram1125_run0.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a6)) = box36647_15_gram1125_run8 := by decide +kernel

private def box36647_15_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1125_run8.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a1))).map Grid.toRows)
private def box36647_15_gram1125_run16 : Option (Grid 11) := box36647_15_gram1125_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run16_eq : (box36647_15_gram1125_run8.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a1)) = box36647_15_gram1125_run16 := by decide +kernel

private def box36647_15_gram1125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1125_run16.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a0849864))).map Grid.toRows)
private def box36647_15_gram1125_run24 : Option (Grid 11) := box36647_15_gram1125_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run24_eq : (box36647_15_gram1125_run16.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a0849864)) = box36647_15_gram1125_run24 := by decide +kernel

private def box36647_15_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1125_run24.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a9))).map Grid.toRows)
private def box36647_15_gram1125_run32 : Option (Grid 11) := box36647_15_gram1125_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run32_eq : (box36647_15_gram1125_run24.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a9)) = box36647_15_gram1125_run32 := by decide +kernel

private def box36647_15_gram1125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1125_run32.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a93176746571657083))).map Grid.toRows)
private def box36647_15_gram1125_run40 : Option (Grid 11) := box36647_15_gram1125_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run40_eq : (box36647_15_gram1125_run32.bind (run row36647Orientation.signs 8 0x208482738073807240728742704240717451702171207210321082a93176746571657083)) = box36647_15_gram1125_run40 := by decide +kernel

private def box36647_15_gram1125_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1125_run40.bind (run row36647Orientation.signs 8 0x2084827380738072407287427042407174517021))).map Grid.toRows)
private def box36647_15_gram1125_run48 : Option (Grid 11) := box36647_15_gram1125_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run48_eq : (box36647_15_gram1125_run40.bind (run row36647Orientation.signs 8 0x2084827380738072407287427042407174517021)) = box36647_15_gram1125_run48 := by decide +kernel

private def box36647_15_gram1125_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1125_run48.bind (run row36647Orientation.signs 2 0x20848273))).map Grid.toRows)
private def box36647_15_gram1125_run56 : Option (Grid 11) := box36647_15_gram1125_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1125_run56_eq : (box36647_15_gram1125_run48.bind (run row36647Orientation.signs 2 0x20848273)) = box36647_15_gram1125_run56 := by decide +kernel

private theorem box36647_15_gram1125_run : box36647_15_gram1124_left.bind (run row36647Orientation.signs 58 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a67495a465716521659864956486546154) = box36647_15_gram1125_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a67495a465716521659864956486546154 box36647_15_gram1125_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a6 box36647_15_gram1125_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a1 box36647_15_gram1125_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a0849864 box36647_15_gram1125_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a9 box36647_15_gram1125_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x208482738073807240728742704240717451702171207210321082a93176746571657083 box36647_15_gram1125_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x2084827380738072407287427042407174517021 box36647_15_gram1125_run48_eq (box36647_15_gram1125_run56_eq)))))))

def box36647_15_gram1125 : Tree 11 := .close 58 0x208482738073807240728742704240717451702171207210321082a931767465716570836372874280427691a9614051327082a980a990a892a682a6716586a4a08498649254915480738742a0427042504290a17691a96140515021312086a980a982a67495a465716521659864956486546154
private theorem box36647_15_gram1125_checked : box36647_15_gram1125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1124_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1125_run (by decide +kernel)

private def box36647_15_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1124_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a97495426598649564))).map Grid.toRows)
private def box36647_15_gram1126_run0 : Option (Grid 11) := box36647_15_gram1126_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1126_run0_eq : (box36647_15_gram1124_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704282a97495426598649564)) = box36647_15_gram1126_run0 := by decide +kernel

private def box36647_15_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1126_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073))).map Grid.toRows)
private def box36647_15_gram1126_run8 : Option (Grid 11) := box36647_15_gram1126_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1126_run8_eq : (box36647_15_gram1126_run0.bind (run row36647Orientation.signs 3 0x40a8a0848073)) = box36647_15_gram1126_run8 := by decide +kernel

private theorem box36647_15_gram1126_run : box36647_15_gram1124_right.bind (run row36647Orientation.signs 11 0x40a8a08480738742a042704282a97495426598649564) = box36647_15_gram1126_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x40a8a08480738742a042704282a97495426598649564 box36647_15_gram1126_run0_eq (box36647_15_gram1126_run8_eq)

def box36647_15_gram1126 : Tree 11 := .close 11 0x40a8a08480738742a042704282a97495426598649564
private theorem box36647_15_gram1126_checked : box36647_15_gram1126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1124_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1126_run (by decide +kernel)

def box36647_15_gram1124 : Tree 11 := .split 25 0x90a1a0427691a961405172a5a76571659154a0525042a7917691a9617651405150217195a465426521659564915461544251 4 6 (-194956254764688) box36647_15_gram1125 box36647_15_gram1126
private theorem box36647_15_gram1124_checked : box36647_15_gram1124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1123_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1124_run box36647_15_gram1124_left_eq box36647_15_gram1124_right_eq box36647_15_gram1125_checked box36647_15_gram1126_checked

private def box36647_15_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1123_right.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195a4654265216595648254915461544251))).map Grid.toRows)
private def box36647_15_gram1127_run0 : Option (Grid 11) := box36647_15_gram1127_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1127_run0_eq : (box36647_15_gram1123_right.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195a4654265216595648254915461544251)) = box36647_15_gram1127_run0 := by decide +kernel

private def box36647_15_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1127_run0.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195))).map Grid.toRows)
private def box36647_15_gram1127_run8 : Option (Grid 11) := box36647_15_gram1127_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1127_run8_eq : (box36647_15_gram1127_run0.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195)) = box36647_15_gram1127_run8 := by decide +kernel

private def box36647_15_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1127_run8.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042))).map Grid.toRows)
private def box36647_15_gram1127_run16 : Option (Grid 11) := box36647_15_gram1127_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1127_run16_eq : (box36647_15_gram1127_run8.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042)) = box36647_15_gram1127_run16 := by decide +kernel

private def box36647_15_gram1127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1127_run16.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a9614051))).map Grid.toRows)
private def box36647_15_gram1127_run24 : Option (Grid 11) := box36647_15_gram1127_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1127_run24_eq : (box36647_15_gram1127_run16.bind (run row36647Orientation.signs 8 0x716576917165a04290a17691a9614051)) = box36647_15_gram1127_run24 := by decide +kernel

private theorem box36647_15_gram1127_run : box36647_15_gram1123_right.bind (run row36647Orientation.signs 32 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195a4654265216595648254915461544251) = box36647_15_gram1127_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195a4654265216595648254915461544251 box36647_15_gram1127_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195 box36647_15_gram1127_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042 box36647_15_gram1127_run16_eq (box36647_15_gram1127_run24_eq)))

private def box36647_15_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1127_run24 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1127_left : Option (Grid 11) := box36647_15_gram1127_leftRows.map Grid.ofRows
private theorem box36647_15_gram1127_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1127_run24 0 0 4 6 (-194956254764688) false = box36647_15_gram1127_left := by decide +kernel

private def box36647_15_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1127_run24 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1127_right : Option (Grid 11) := box36647_15_gram1127_rightRows.map Grid.ofRows
private theorem box36647_15_gram1127_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1127_run24 0 0 4 6 (-194956254764688) true = box36647_15_gram1127_right := by decide +kernel

private def box36647_15_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1127_left.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a46571652165986495648654615470427691))).map Grid.toRows)
private def box36647_15_gram1128_run0 : Option (Grid 11) := box36647_15_gram1128_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run0_eq : (box36647_15_gram1127_left.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a46571652165986495648654615470427691)) = box36647_15_gram1128_run0 := by decide +kernel

private def box36647_15_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1128_run0.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a465))).map Grid.toRows)
private def box36647_15_gram1128_run8 : Option (Grid 11) := box36647_15_gram1128_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run8_eq : (box36647_15_gram1128_run0.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a465)) = box36647_15_gram1128_run8 := by decide +kernel

private def box36647_15_gram1128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1128_run8.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a961))).map Grid.toRows)
private def box36647_15_gram1128_run16 : Option (Grid 11) := box36647_15_gram1128_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run16_eq : (box36647_15_gram1128_run8.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a961)) = box36647_15_gram1128_run16 := by decide +kernel

private def box36647_15_gram1128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1128_run16.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a674967165986492549154))).map Grid.toRows)
private def box36647_15_gram1128_run24 : Option (Grid 11) := box36647_15_gram1128_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run24_eq : (box36647_15_gram1128_run16.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a674967165986492549154)) = box36647_15_gram1128_run24 := by decide +kernel

private def box36647_15_gram1128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1128_run24.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a9))).map Grid.toRows)
private def box36647_15_gram1128_run32 : Option (Grid 11) := box36647_15_gram1128_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run32_eq : (box36647_15_gram1128_run24.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a9)) = box36647_15_gram1128_run32 := by decide +kernel

private def box36647_15_gram1128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1128_run32.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a67496317671659864708363728742))).map Grid.toRows)
private def box36647_15_gram1128_run40 : Option (Grid 11) := box36647_15_gram1128_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run40_eq : (box36647_15_gram1128_run32.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a682a67496317671659864708363728742)) = box36647_15_gram1128_run40 := by decide +kernel

private def box36647_15_gram1128_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1128_run40.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a6))).map Grid.toRows)
private def box36647_15_gram1128_run48 : Option (Grid 11) := box36647_15_gram1128_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run48_eq : (box36647_15_gram1128_run40.bind (run row36647Orientation.signs 8 0x32103276317671656384438263724372769171203120321086a982a992a6)) = box36647_15_gram1128_run48 := by decide +kernel

private def box36647_15_gram1128_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1128_run48.bind (run row36647Orientation.signs 7 0x3210327631767165638443826372))).map Grid.toRows)
private def box36647_15_gram1128_run56 : Option (Grid 11) := box36647_15_gram1128_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1128_run56_eq : (box36647_15_gram1128_run48.bind (run row36647Orientation.signs 7 0x3210327631767165638443826372)) = box36647_15_gram1128_run56 := by decide +kernel

private theorem box36647_15_gram1128_run : box36647_15_gram1127_left.bind (run row36647Orientation.signs 63 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a46571652165986495648654615470427691) = box36647_15_gram1128_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a46571652165986495648654615470427691 box36647_15_gram1128_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a465 box36647_15_gram1128_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a961 box36647_15_gram1128_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a674967165986492549154 box36647_15_gram1128_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a9 box36647_15_gram1128_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x32103276317671656384438263724372769171203120321086a982a992a682a67496317671659864708363728742 box36647_15_gram1128_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x32103276317671656384438263724372769171203120321086a982a992a6 box36647_15_gram1128_run48_eq (box36647_15_gram1128_run56_eq)))))))

def box36647_15_gram1128 : Tree 11 := .close 63 0x32103276317671656384438263724372769171203120321086a982a992a682a6749631767165986470836372874280427691a96140513270312086a982a980a992a682a67496716598649254915470838742a0427042504290a17691a96140515021327086a982a980a97496a46571652165986495648654615470427691
private theorem box36647_15_gram1128_checked : box36647_15_gram1128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1127_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1128_run (by decide +kernel)

private def box36647_15_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1127_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a04270424051502182a97495a46542652165986495646154))).map Grid.toRows)
private def box36647_15_gram1129_run0 : Option (Grid 11) := box36647_15_gram1129_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1129_run0_eq : (box36647_15_gram1127_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a04270424051502182a97495a46542652165986495646154)) = box36647_15_gram1129_run0 := by decide +kernel

private def box36647_15_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1129_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240515021))).map Grid.toRows)
private def box36647_15_gram1129_run8 : Option (Grid 11) := box36647_15_gram1129_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1129_run8_eq : (box36647_15_gram1129_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240515021)) = box36647_15_gram1129_run8 := by decide +kernel

private theorem box36647_15_gram1129_run : box36647_15_gram1127_right.bind (run row36647Orientation.signs 16 0x40a8a08480738742a04270424051502182a97495a46542652165986495646154) = box36647_15_gram1129_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x40a8a08480738742a04270424051502182a97495a46542652165986495646154 box36647_15_gram1129_run0_eq (box36647_15_gram1129_run8_eq)

def box36647_15_gram1129 : Tree 11 := .close 16 0x40a8a08480738742a04270424051502182a97495a46542652165986495646154
private theorem box36647_15_gram1129_checked : box36647_15_gram1129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1127_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1129_run (by decide +kernel)

def box36647_15_gram1127 : Tree 11 := .split 32 0x716576917165a04290a17691a961405192a672a5a76571659154a06260525042a7917691a96176514051502174957195a4654265216595648254915461544251 4 6 (-194956254764688) box36647_15_gram1128 box36647_15_gram1129
private theorem box36647_15_gram1127_checked : box36647_15_gram1127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1123_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1127_run box36647_15_gram1127_left_eq box36647_15_gram1127_right_eq box36647_15_gram1128_checked box36647_15_gram1129_checked

def box36647_15_gram1123 : Tree 11 := .split 3 0xa26595646152 4 5 (109005771662428) box36647_15_gram1124 box36647_15_gram1127
private theorem box36647_15_gram1123_checked : box36647_15_gram1123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1115_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1123_run box36647_15_gram1123_left_eq box36647_15_gram1123_right_eq box36647_15_gram1124_checked box36647_15_gram1127_checked

def box36647_15_gram1115 : Tree 11 := .split 11 0x905150212154425121a642656194915442a6a4969564 5 6 (66030530111298) box36647_15_gram1116 box36647_15_gram1123
private theorem box36647_15_gram1115_checked : box36647_15_gram1115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1114_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1115_run box36647_15_gram1115_left_eq box36647_15_gram1115_right_eq box36647_15_gram1116_checked box36647_15_gram1123_checked

private def box36647_15_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1114_right.bind (run row36647Orientation.signs 8 0x8254915442519051502121a695646154))).map Grid.toRows)
private def box36647_15_gram1130_run0 : Option (Grid 11) := box36647_15_gram1130_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1130_run0_eq : (box36647_15_gram1114_right.bind (run row36647Orientation.signs 8 0x8254915442519051502121a695646154)) = box36647_15_gram1130_run0 := by decide +kernel

private theorem box36647_15_gram1130_run : box36647_15_gram1114_right.bind (run row36647Orientation.signs 8 0x8254915442519051502121a695646154) = box36647_15_gram1130_run0 :=
  box36647_15_gram1130_run0_eq

private def box36647_15_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1130_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram1130_left : Option (Grid 11) := box36647_15_gram1130_leftRows.map Grid.ofRows
private theorem box36647_15_gram1130_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1130_run0 0 0 5 6 (66030530111298) false = box36647_15_gram1130_left := by decide +kernel

private def box36647_15_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1130_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram1130_right : Option (Grid 11) := box36647_15_gram1130_rightRows.map Grid.ofRows
private theorem box36647_15_gram1130_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1130_run0 0 0 5 6 (66030530111298) true = box36647_15_gram1130_right := by decide +kernel

private def box36647_15_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1130_left.bind (run row36647Orientation.signs 8 0x92a69864a96186a45021a465a2654265216561546152))).map Grid.toRows)
private def box36647_15_gram1131_run0 : Option (Grid 11) := box36647_15_gram1131_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1131_run0_eq : (box36647_15_gram1130_left.bind (run row36647Orientation.signs 8 0x92a69864a96186a45021a465a2654265216561546152)) = box36647_15_gram1131_run0 := by decide +kernel

private def box36647_15_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1131_run0.bind (run row36647Orientation.signs 3 0x92a69864a961))).map Grid.toRows)
private def box36647_15_gram1131_run8 : Option (Grid 11) := box36647_15_gram1131_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1131_run8_eq : (box36647_15_gram1131_run0.bind (run row36647Orientation.signs 3 0x92a69864a961)) = box36647_15_gram1131_run8 := by decide +kernel

private theorem box36647_15_gram1131_run : box36647_15_gram1130_left.bind (run row36647Orientation.signs 11 0x92a69864a96186a45021a465a2654265216561546152) = box36647_15_gram1131_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x92a69864a96186a45021a465a2654265216561546152 box36647_15_gram1131_run0_eq (box36647_15_gram1131_run8_eq)

private def box36647_15_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1131_run8 0 0 4 5 (109005771662428) false).map Grid.toRows)
private def box36647_15_gram1131_left : Option (Grid 11) := box36647_15_gram1131_leftRows.map Grid.ofRows
private theorem box36647_15_gram1131_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1131_run8 0 0 4 5 (109005771662428) false = box36647_15_gram1131_left := by decide +kernel

private def box36647_15_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1131_run8 0 0 4 5 (109005771662428) true).map Grid.toRows)
private def box36647_15_gram1131_right : Option (Grid 11) := box36647_15_gram1131_rightRows.map Grid.ofRows
private theorem box36647_15_gram1131_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1131_run8 0 0 4 5 (109005771662428) true = box36647_15_gram1131_right := by decide +kernel

private def box36647_15_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1131_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a052874270424051502182a97495a4654265216595646154504242514051))).map Grid.toRows)
private def box36647_15_gram1132_run0 : Option (Grid 11) := box36647_15_gram1132_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1132_run0_eq : (box36647_15_gram1131_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a052874270424051502182a97495a4654265216595646154504242514051)) = box36647_15_gram1132_run0 := by decide +kernel

private def box36647_15_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1132_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a052874270424051502182a97495))).map Grid.toRows)
private def box36647_15_gram1132_run8 : Option (Grid 11) := box36647_15_gram1132_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1132_run8_eq : (box36647_15_gram1132_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a052874270424051502182a97495)) = box36647_15_gram1132_run8 := by decide +kernel

private def box36647_15_gram1132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1132_run8.bind (run row36647Orientation.signs 2 0x40a8a084))).map Grid.toRows)
private def box36647_15_gram1132_run16 : Option (Grid 11) := box36647_15_gram1132_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1132_run16_eq : (box36647_15_gram1132_run8.bind (run row36647Orientation.signs 2 0x40a8a084)) = box36647_15_gram1132_run16 := by decide +kernel

private theorem box36647_15_gram1132_run : box36647_15_gram1131_left.bind (run row36647Orientation.signs 18 0x40a8a0848073a052874270424051502182a97495a4654265216595646154504242514051) = box36647_15_gram1132_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40a8a0848073a052874270424051502182a97495a4654265216595646154504242514051 box36647_15_gram1132_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a0848073a052874270424051502182a97495 box36647_15_gram1132_run8_eq (box36647_15_gram1132_run16_eq))

def box36647_15_gram1132 : Tree 11 := .close 18 0x40a8a0848073a052874270424051502182a97495a4654265216595646154504242514051
private theorem box36647_15_gram1132_checked : box36647_15_gram1132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1131_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1132_run (by decide +kernel)

private def box36647_15_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1131_right.bind (run row36647Orientation.signs 8 0x2051504140a8a0848073a06260528742704250424051502182a974954265216595646154504242514051))).map Grid.toRows)
private def box36647_15_gram1133_run0 : Option (Grid 11) := box36647_15_gram1133_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1133_run0_eq : (box36647_15_gram1131_right.bind (run row36647Orientation.signs 8 0x2051504140a8a0848073a06260528742704250424051502182a974954265216595646154504242514051)) = box36647_15_gram1133_run0 := by decide +kernel

private def box36647_15_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1133_run0.bind (run row36647Orientation.signs 8 0x2051504140a8a0848073a06260528742704250424051502182a9))).map Grid.toRows)
private def box36647_15_gram1133_run8 : Option (Grid 11) := box36647_15_gram1133_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1133_run8_eq : (box36647_15_gram1133_run0.bind (run row36647Orientation.signs 8 0x2051504140a8a0848073a06260528742704250424051502182a9)) = box36647_15_gram1133_run8 := by decide +kernel

private def box36647_15_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1133_run8.bind (run row36647Orientation.signs 5 0x2051504140a8a0848073))).map Grid.toRows)
private def box36647_15_gram1133_run16 : Option (Grid 11) := box36647_15_gram1133_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1133_run16_eq : (box36647_15_gram1133_run8.bind (run row36647Orientation.signs 5 0x2051504140a8a0848073)) = box36647_15_gram1133_run16 := by decide +kernel

private theorem box36647_15_gram1133_run : box36647_15_gram1131_right.bind (run row36647Orientation.signs 21 0x2051504140a8a0848073a06260528742704250424051502182a974954265216595646154504242514051) = box36647_15_gram1133_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x2051504140a8a0848073a06260528742704250424051502182a974954265216595646154504242514051 box36647_15_gram1133_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x2051504140a8a0848073a06260528742704250424051502182a9 box36647_15_gram1133_run8_eq (box36647_15_gram1133_run16_eq))

def box36647_15_gram1133 : Tree 11 := .close 21 0x2051504140a8a0848073a06260528742704250424051502182a974954265216595646154504242514051
private theorem box36647_15_gram1133_checked : box36647_15_gram1133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1131_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1133_run (by decide +kernel)

def box36647_15_gram1131 : Tree 11 := .split 11 0x92a69864a96186a45021a465a2654265216561546152 4 5 (109005771662428) box36647_15_gram1132 box36647_15_gram1133
private theorem box36647_15_gram1131_checked : box36647_15_gram1131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1130_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1131_run box36647_15_gram1131_left_eq box36647_15_gram1131_right_eq box36647_15_gram1132_checked box36647_15_gram1133_checked

private def box36647_15_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1130_right.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a2654265a165716521659564865461546152))).map Grid.toRows)
private def box36647_15_gram1134_run0 : Option (Grid 11) := box36647_15_gram1134_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run0_eq : (box36647_15_gram1130_right.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a2654265a165716521659564865461546152)) = box36647_15_gram1134_run0 := by decide +kernel

private def box36647_15_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run0.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a265))).map Grid.toRows)
private def box36647_15_gram1134_run8 : Option (Grid 11) := box36647_15_gram1134_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run8_eq : (box36647_15_gram1134_run0.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a265)) = box36647_15_gram1134_run8 := by decide +kernel

private def box36647_15_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run8.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691))).map Grid.toRows)
private def box36647_15_gram1134_run16 : Option (Grid 11) := box36647_15_gram1134_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run16_eq : (box36647_15_gram1134_run8.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691)) = box36647_15_gram1134_run16 := by decide +kernel

private def box36647_15_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run16.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051))).map Grid.toRows)
private def box36647_15_gram1134_run24 : Option (Grid 11) := box36647_15_gram1134_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run24_eq : (box36647_15_gram1134_run16.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051)) = box36647_15_gram1134_run24 := by decide +kernel

private def box36647_15_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run24.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5))).map Grid.toRows)
private def box36647_15_gram1134_run32 : Option (Grid 11) := box36647_15_gram1134_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run32_eq : (box36647_15_gram1134_run24.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5)) = box36647_15_gram1134_run32 := by decide +kernel

private def box36647_15_gram1134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run32.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165))).map Grid.toRows)
private def box36647_15_gram1134_run40 : Option (Grid 11) := box36647_15_gram1134_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run40_eq : (box36647_15_gram1134_run32.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165)) = box36647_15_gram1134_run40 := by decide +kernel

private def box36647_15_gram1134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run40.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a97465))).map Grid.toRows)
private def box36647_15_gram1134_run48 : Option (Grid 11) := box36647_15_gram1134_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run48_eq : (box36647_15_gram1134_run40.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a97465)) = box36647_15_gram1134_run48 := by decide +kernel

private def box36647_15_gram1134_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run48.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a3613120))).map Grid.toRows)
private def box36647_15_gram1134_run56 : Option (Grid 11) := box36647_15_gram1134_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run56_eq : (box36647_15_gram1134_run48.bind (run row36647Orientation.signs 8 0x317663848273438263724372324031204382324043a8a342324043a8a3613120)) = box36647_15_gram1134_run56 := by decide +kernel

private def box36647_15_gram1134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_run56.bind (run row36647Orientation.signs 8 0x31766384827343826372437232403120))).map Grid.toRows)
private def box36647_15_gram1134_run64 : Option (Grid 11) := box36647_15_gram1134_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1134_run64_eq : (box36647_15_gram1134_run56.bind (run row36647Orientation.signs 8 0x31766384827343826372437232403120)) = box36647_15_gram1134_run64 := by decide +kernel

private theorem box36647_15_gram1134_run : box36647_15_gram1130_right.bind (run row36647Orientation.signs 72 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a2654265a165716521659564865461546152) = box36647_15_gram1134_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a2654265a165716521659564865461546152 box36647_15_gram1134_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a265 box36647_15_gram1134_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691 box36647_15_gram1134_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051 box36647_15_gram1134_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5 box36647_15_gram1134_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165 box36647_15_gram1134_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a97465 box36647_15_gram1134_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x317663848273438263724372324031204382324043a8a342324043a8a3613120 box36647_15_gram1134_run56_eq (box36647_15_gram1134_run64_eq))))))))

private def box36647_15_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1134_run64 0 0 4 5 (109005771662428) false).map Grid.toRows)
private def box36647_15_gram1134_left : Option (Grid 11) := box36647_15_gram1134_leftRows.map Grid.ofRows
private theorem box36647_15_gram1134_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1134_run64 0 0 4 5 (109005771662428) false = box36647_15_gram1134_left := by decide +kernel

private def box36647_15_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1134_run64 0 0 4 5 (109005771662428) true).map Grid.toRows)
private def box36647_15_gram1134_right : Option (Grid 11) := box36647_15_gram1134_rightRows.map Grid.ofRows
private theorem box36647_15_gram1134_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1134_run64 0 0 4 5 (109005771662428) true = box36647_15_gram1134_right := by decide +kernel

private def box36647_15_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_left.bind (run row36647Orientation.signs 5 0x65949574748287323210))).map Grid.toRows)
private def box36647_15_gram1135_run0 : Option (Grid 11) := box36647_15_gram1135_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1135_run0_eq : (box36647_15_gram1134_left.bind (run row36647Orientation.signs 5 0x65949574748287323210)) = box36647_15_gram1135_run0 := by decide +kernel

private theorem box36647_15_gram1135_run : box36647_15_gram1134_left.bind (run row36647Orientation.signs 5 0x65949574748287323210) = box36647_15_gram1135_run0 :=
  box36647_15_gram1135_run0_eq

def box36647_15_gram1135 : Tree 11 := .close 5 0x65949574748287323210
private theorem box36647_15_gram1135_checked : box36647_15_gram1135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1134_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1135_run (by decide +kernel)

private def box36647_15_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1134_right.bind (run row36647Orientation.signs 6 0x759495749564748287323210))).map Grid.toRows)
private def box36647_15_gram1136_run0 : Option (Grid 11) := box36647_15_gram1136_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1136_run0_eq : (box36647_15_gram1134_right.bind (run row36647Orientation.signs 6 0x759495749564748287323210)) = box36647_15_gram1136_run0 := by decide +kernel

private theorem box36647_15_gram1136_run : box36647_15_gram1134_right.bind (run row36647Orientation.signs 6 0x759495749564748287323210) = box36647_15_gram1136_run0 :=
  box36647_15_gram1136_run0_eq

def box36647_15_gram1136 : Tree 11 := .close 6 0x759495749564748287323210
private theorem box36647_15_gram1136_checked : box36647_15_gram1136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1134_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1136_run (by decide +kernel)

def box36647_15_gram1134 : Tree 11 := .split 72 0x317663848273438263724372324031204382324043a8a342324043a8a361312063723270708387427042769180a974657165a084807387427042769174657165769180a9716590a1769182a992a672a5a76571659864a042a7917691a9614051716586a492a49154a062605250427691a96176514051502174957195a465a2654265a165716521659564865461546152 4 5 (109005771662428) box36647_15_gram1135 box36647_15_gram1136
private theorem box36647_15_gram1134_checked : box36647_15_gram1134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1130_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1134_run box36647_15_gram1134_left_eq box36647_15_gram1134_right_eq box36647_15_gram1135_checked box36647_15_gram1136_checked

def box36647_15_gram1130 : Tree 11 := .split 8 0x8254915442519051502121a695646154 5 6 (66030530111298) box36647_15_gram1131 box36647_15_gram1134
private theorem box36647_15_gram1130_checked : box36647_15_gram1130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1114_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1130_run box36647_15_gram1130_left_eq box36647_15_gram1130_right_eq box36647_15_gram1131_checked box36647_15_gram1134_checked

def box36647_15_gram1114 : Tree 11 := .split 3 0x619491549564 4 6 (-188816934543098) box36647_15_gram1115 box36647_15_gram1130
theorem box36647_15_gram1114_checked : box36647_15_gram1114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1113_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1114_run box36647_15_gram1114_left_eq box36647_15_gram1114_right_eq box36647_15_gram1115_checked box36647_15_gram1130_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
