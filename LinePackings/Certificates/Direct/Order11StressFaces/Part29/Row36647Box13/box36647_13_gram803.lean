module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram802_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box36647_13_gram803_run0 : Option (Grid 11) := box36647_13_gram803_run0Rows.map Grid.ofRows
private theorem box36647_13_gram803_run0_eq : (box36647_13_gram802_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_13_gram803_run0 := by decide +kernel

private theorem box36647_13_gram803_run : box36647_13_gram802_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_13_gram803_run0 :=
  box36647_13_gram803_run0_eq

private def box36647_13_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram803_run0 0 0 4 5 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram803_left : Option (Grid 11) := box36647_13_gram803_leftRows.map Grid.ofRows
private theorem box36647_13_gram803_left_eq : splitChild? row36647Orientation.signs box36647_13_gram803_run0 0 0 4 5 (113591201807175) false = box36647_13_gram803_left := by decide +kernel

private def box36647_13_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram803_run0 0 0 4 5 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram803_right : Option (Grid 11) := box36647_13_gram803_rightRows.map Grid.ofRows
private theorem box36647_13_gram803_right_eq : splitChild? row36647Orientation.signs box36647_13_gram803_run0 0 0 4 5 (113591201807175) true = box36647_13_gram803_right := by decide +kernel

private def box36647_13_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram803_left.bind (run row36647Orientation.signs 8 0x6152425121a661546194a964915442a6a4659564))).map Grid.toRows)
private def box36647_13_gram804_run0 : Option (Grid 11) := box36647_13_gram804_run0Rows.map Grid.ofRows
private theorem box36647_13_gram804_run0_eq : (box36647_13_gram803_left.bind (run row36647Orientation.signs 8 0x6152425121a661546194a964915442a6a4659564)) = box36647_13_gram804_run0 := by decide +kernel

private def box36647_13_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram804_run0.bind (run row36647Orientation.signs 2 0x61524251))).map Grid.toRows)
private def box36647_13_gram804_run8 : Option (Grid 11) := box36647_13_gram804_run8Rows.map Grid.ofRows
private theorem box36647_13_gram804_run8_eq : (box36647_13_gram804_run0.bind (run row36647Orientation.signs 2 0x61524251)) = box36647_13_gram804_run8 := by decide +kernel

private theorem box36647_13_gram804_run : box36647_13_gram803_left.bind (run row36647Orientation.signs 10 0x6152425121a661546194a964915442a6a4659564) = box36647_13_gram804_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6152425121a661546194a964915442a6a4659564 box36647_13_gram804_run0_eq (box36647_13_gram804_run8_eq)

private def box36647_13_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram804_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram804_left : Option (Grid 11) := box36647_13_gram804_leftRows.map Grid.ofRows
private theorem box36647_13_gram804_left_eq : splitChild? row36647Orientation.signs box36647_13_gram804_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram804_left := by decide +kernel

private def box36647_13_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram804_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram804_right : Option (Grid 11) := box36647_13_gram804_rightRows.map Grid.ofRows
private theorem box36647_13_gram804_right_eq : splitChild? row36647Orientation.signs box36647_13_gram804_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram804_right := by decide +kernel

private def box36647_13_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram804_left.bind (run row36647Orientation.signs 6 0xa96190519154504286949564))).map Grid.toRows)
private def box36647_13_gram805_run0 : Option (Grid 11) := box36647_13_gram805_run0Rows.map Grid.ofRows
private theorem box36647_13_gram805_run0_eq : (box36647_13_gram804_left.bind (run row36647Orientation.signs 6 0xa96190519154504286949564)) = box36647_13_gram805_run0 := by decide +kernel

private theorem box36647_13_gram805_run : box36647_13_gram804_left.bind (run row36647Orientation.signs 6 0xa96190519154504286949564) = box36647_13_gram805_run0 :=
  box36647_13_gram805_run0_eq

private def box36647_13_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram805_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram805_left : Option (Grid 11) := box36647_13_gram805_leftRows.map Grid.ofRows
private theorem box36647_13_gram805_left_eq : splitChild? row36647Orientation.signs box36647_13_gram805_run0 0 0 5 6 (64079977208826) false = box36647_13_gram805_left := by decide +kernel

private def box36647_13_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram805_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram805_right : Option (Grid 11) := box36647_13_gram805_rightRows.map Grid.ofRows
private theorem box36647_13_gram805_right_eq : splitChild? row36647Orientation.signs box36647_13_gram805_run0 0 0 5 6 (64079977208826) true = box36647_13_gram805_right := by decide +kernel

private def box36647_13_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram805_left.bind (run row36647Orientation.signs 8 0x769192a6765471547492a961502192a67495a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_13_gram806_run0 : Option (Grid 11) := box36647_13_gram806_run0Rows.map Grid.ofRows
private theorem box36647_13_gram806_run0_eq : (box36647_13_gram805_left.bind (run row36647Orientation.signs 8 0x769192a6765471547492a961502192a67495a2654265a1652165956461546152)) = box36647_13_gram806_run0 := by decide +kernel

private def box36647_13_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram806_run0.bind (run row36647Orientation.signs 8 0x769192a6765471547492a961502192a6))).map Grid.toRows)
private def box36647_13_gram806_run8 : Option (Grid 11) := box36647_13_gram806_run8Rows.map Grid.ofRows
private theorem box36647_13_gram806_run8_eq : (box36647_13_gram806_run0.bind (run row36647Orientation.signs 8 0x769192a6765471547492a961502192a6)) = box36647_13_gram806_run8 := by decide +kernel

private theorem box36647_13_gram806_run : box36647_13_gram805_left.bind (run row36647Orientation.signs 16 0x769192a6765471547492a961502192a67495a2654265a1652165956461546152) = box36647_13_gram806_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x769192a6765471547492a961502192a67495a2654265a1652165956461546152 box36647_13_gram806_run0_eq (box36647_13_gram806_run8_eq)

private def box36647_13_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram806_run8 0 0 4 5 (107402298732381) false).map Grid.toRows)
private def box36647_13_gram806_left : Option (Grid 11) := box36647_13_gram806_leftRows.map Grid.ofRows
private theorem box36647_13_gram806_left_eq : splitChild? row36647Orientation.signs box36647_13_gram806_run8 0 0 4 5 (107402298732381) false = box36647_13_gram806_left := by decide +kernel

private def box36647_13_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram806_run8 0 0 4 5 (107402298732381) true).map Grid.toRows)
private def box36647_13_gram806_right : Option (Grid 11) := box36647_13_gram806_rightRows.map Grid.ofRows
private theorem box36647_13_gram806_right_eq : splitChild? row36647Orientation.signs box36647_13_gram806_run8 0 0 4 5 (107402298732381) true = box36647_13_gram806_right := by decide +kernel

private def box36647_13_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram806_left.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a4654265a165716521659564915461544251))).map Grid.toRows)
private def box36647_13_gram807_run0 : Option (Grid 11) := box36647_13_gram807_run0Rows.map Grid.ofRows
private theorem box36647_13_gram807_run0_eq : (box36647_13_gram806_left.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a4654265a165716521659564915461544251)) = box36647_13_gram807_run0 := by decide +kernel

private def box36647_13_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram807_run0.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a465))).map Grid.toRows)
private def box36647_13_gram807_run8 : Option (Grid 11) := box36647_13_gram807_run8Rows.map Grid.ofRows
private theorem box36647_13_gram807_run8_eq : (box36647_13_gram807_run0.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a465)) = box36647_13_gram807_run8 := by decide +kernel

private def box36647_13_gram807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram807_run8.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a96140517165))).map Grid.toRows)
private def box36647_13_gram807_run16 : Option (Grid 11) := box36647_13_gram807_run16Rows.map Grid.ofRows
private theorem box36647_13_gram807_run16_eq : (box36647_13_gram807_run8.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a96140517165)) = box36647_13_gram807_run16 := by decide +kernel

private def box36647_13_gram807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram807_run16.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a6))).map Grid.toRows)
private def box36647_13_gram807_run24 : Option (Grid 11) := box36647_13_gram807_run24Rows.map Grid.ofRows
private theorem box36647_13_gram807_run24_eq : (box36647_13_gram807_run16.bind (run row36647Orientation.signs 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a6)) = box36647_13_gram807_run24 := by decide +kernel

private def box36647_13_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram807_run24.bind (run row36647Orientation.signs 8 0x5421217072407120721040a871657083))).map Grid.toRows)
private def box36647_13_gram807_run32 : Option (Grid 11) := box36647_13_gram807_run32Rows.map Grid.ofRows
private theorem box36647_13_gram807_run32_eq : (box36647_13_gram807_run24.bind (run row36647Orientation.signs 8 0x5421217072407120721040a871657083)) = box36647_13_gram807_run32 := by decide +kernel

private theorem box36647_13_gram807_run : box36647_13_gram806_left.bind (run row36647Orientation.signs 40 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a4654265a165716521659564915461544251) = box36647_13_gram807_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a4654265a165716521659564915461544251 box36647_13_gram807_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a465 box36647_13_gram807_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a96140517165 box36647_13_gram807_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x5421217072407120721040a8716570838073874280427042769182a980a992a6 box36647_13_gram807_run24_eq (box36647_13_gram807_run32_eq))))

def box36647_13_gram807 : Tree 11 := .close 40 0x5421217072407120721040a8716570838073874280427042769182a980a992a674657165986490a17691a9614051716586a49154a0525042769140515021a4654265a165716521659564915461544251
private theorem box36647_13_gram807_checked : box36647_13_gram807.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram806_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram807_run (by decide +kernel)

private def box36647_13_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram806_right.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a16571652165986495648654915461547492a052504242514051))).map Grid.toRows)
private def box36647_13_gram808_run0 : Option (Grid 11) := box36647_13_gram808_run0Rows.map Grid.ofRows
private theorem box36647_13_gram808_run0_eq : (box36647_13_gram806_right.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a16571652165986495648654915461547492a052504242514051)) = box36647_13_gram808_run0 := by decide +kernel

private def box36647_13_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram808_run0.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a1657165216598649564))).map Grid.toRows)
private def box36647_13_gram808_run8 : Option (Grid 11) := box36647_13_gram808_run8Rows.map Grid.ofRows
private theorem box36647_13_gram808_run8_eq : (box36647_13_gram808_run0.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a1657165216598649564)) = box36647_13_gram808_run8 := by decide +kernel

private def box36647_13_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram808_run8.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a96140515021))).map Grid.toRows)
private def box36647_13_gram808_run16 : Option (Grid 11) := box36647_13_gram808_run16Rows.map Grid.ofRows
private theorem box36647_13_gram808_run16_eq : (box36647_13_gram808_run8.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a96140515021)) = box36647_13_gram808_run16 := by decide +kernel

private def box36647_13_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram808_run16.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742))).map Grid.toRows)
private def box36647_13_gram808_run24 : Option (Grid 11) := box36647_13_gram808_run24Rows.map Grid.ofRows
private theorem box36647_13_gram808_run24_eq : (box36647_13_gram808_run16.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742)) = box36647_13_gram808_run24 := by decide +kernel

private def box36647_13_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram808_run24.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a9614051))).map Grid.toRows)
private def box36647_13_gram808_run32 : Option (Grid 11) := box36647_13_gram808_run32Rows.map Grid.ofRows
private theorem box36647_13_gram808_run32_eq : (box36647_13_gram808_run24.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a9614051)) = box36647_13_gram808_run32 := by decide +kernel

private def box36647_13_gram808_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram808_run32.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a67465))).map Grid.toRows)
private def box36647_13_gram808_run40 : Option (Grid 11) := box36647_13_gram808_run40Rows.map Grid.ofRows
private theorem box36647_13_gram808_run40_eq : (box36647_13_gram808_run32.bind (run row36647Orientation.signs 8 0xa0848073a062605287428042704250425041824082a940a892a67465)) = box36647_13_gram808_run40 := by decide +kernel

private def box36647_13_gram808_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram808_run40.bind (run row36647Orientation.signs 6 0xa0848073a062605287428042))).map Grid.toRows)
private def box36647_13_gram808_run48 : Option (Grid 11) := box36647_13_gram808_run48Rows.map Grid.ofRows
private theorem box36647_13_gram808_run48_eq : (box36647_13_gram808_run40.bind (run row36647Orientation.signs 6 0xa0848073a062605287428042)) = box36647_13_gram808_run48 := by decide +kernel

private theorem box36647_13_gram808_run : box36647_13_gram806_right.bind (run row36647Orientation.signs 54 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a16571652165986495648654915461547492a052504242514051) = box36647_13_gram808_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a16571652165986495648654915461547492a052504242514051 box36647_13_gram808_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a1657165216598649564 box36647_13_gram808_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a96140515021 box36647_13_gram808_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742 box36647_13_gram808_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a9614051 box36647_13_gram808_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa0848073a062605287428042704250425041824082a940a892a67465 box36647_13_gram808_run40_eq (box36647_13_gram808_run48_eq))))))

def box36647_13_gram808 : Tree 11 := .close 54 0xa0848073a062605287428042704250425041824082a940a892a6746580738742a042804270427691a961405182a980a992a67165a084915480738742a0427042504290a17691a9614051502182a9a4654265a16571652165986495648654915461547492a052504242514051
private theorem box36647_13_gram808_checked : box36647_13_gram808.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram806_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram808_run (by decide +kernel)

def box36647_13_gram806 : Tree 11 := .split 16 0x769192a6765471547492a961502192a67495a2654265a1652165956461546152 4 5 (107402298732381) box36647_13_gram807 box36647_13_gram808
private theorem box36647_13_gram806_checked : box36647_13_gram806.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram805_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram806_run box36647_13_gram806_left_eq box36647_13_gram806_right_eq box36647_13_gram807_checked box36647_13_gram808_checked

private def box36647_13_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram805_right.bind (run row36647Orientation.signs 8 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a4657465a265426571652165956461546152))).map Grid.toRows)
private def box36647_13_gram809_run0 : Option (Grid 11) := box36647_13_gram809_run0Rows.map Grid.ofRows
private theorem box36647_13_gram809_run0_eq : (box36647_13_gram805_right.bind (run row36647Orientation.signs 8 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a4657465a265426571652165956461546152)) = box36647_13_gram809_run0 := by decide +kernel

private def box36647_13_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram809_run0.bind (run row36647Orientation.signs 8 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a465))).map Grid.toRows)
private def box36647_13_gram809_run8 : Option (Grid 11) := box36647_13_gram809_run8Rows.map Grid.ofRows
private theorem box36647_13_gram809_run8_eq : (box36647_13_gram809_run0.bind (run row36647Orientation.signs 8 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a465)) = box36647_13_gram809_run8 := by decide +kernel

private def box36647_13_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram809_run8.bind (run row36647Orientation.signs 8 0x7165769192a672a5a7657165a7917691a96176549154))).map Grid.toRows)
private def box36647_13_gram809_run16 : Option (Grid 11) := box36647_13_gram809_run16Rows.map Grid.ofRows
private theorem box36647_13_gram809_run16_eq : (box36647_13_gram809_run8.bind (run row36647Orientation.signs 8 0x7165769192a672a5a7657165a7917691a96176549154)) = box36647_13_gram809_run16 := by decide +kernel

private def box36647_13_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram809_run16.bind (run row36647Orientation.signs 3 0x7165769192a6))).map Grid.toRows)
private def box36647_13_gram809_run24 : Option (Grid 11) := box36647_13_gram809_run24Rows.map Grid.ofRows
private theorem box36647_13_gram809_run24_eq : (box36647_13_gram809_run16.bind (run row36647Orientation.signs 3 0x7165769192a6)) = box36647_13_gram809_run24 := by decide +kernel

private theorem box36647_13_gram809_run : box36647_13_gram805_right.bind (run row36647Orientation.signs 27 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a4657465a265426571652165956461546152) = box36647_13_gram809_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a4657465a265426571652165956461546152 box36647_13_gram809_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a465 box36647_13_gram809_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x7165769192a672a5a7657165a7917691a96176549154 box36647_13_gram809_run16_eq (box36647_13_gram809_run24_eq)))

private def box36647_13_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram809_run24 0 0 4 5 (107402298732381) false).map Grid.toRows)
private def box36647_13_gram809_left : Option (Grid 11) := box36647_13_gram809_leftRows.map Grid.ofRows
private theorem box36647_13_gram809_left_eq : splitChild? row36647Orientation.signs box36647_13_gram809_run24 0 0 4 5 (107402298732381) false = box36647_13_gram809_left := by decide +kernel

private def box36647_13_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram809_run24 0 0 4 5 (107402298732381) true).map Grid.toRows)
private def box36647_13_gram809_right : Option (Grid 11) := box36647_13_gram809_rightRows.map Grid.ofRows
private theorem box36647_13_gram809_right_eq : splitChild? row36647Orientation.signs box36647_13_gram809_run24 0 0 4 5 (107402298732381) true = box36647_13_gram809_right := by decide +kernel

private def box36647_13_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram809_left.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a46542657165216598649564865482549154615476914251))).map Grid.toRows)
private def box36647_13_gram810_run0 : Option (Grid 11) := box36647_13_gram810_run0Rows.map Grid.ofRows
private theorem box36647_13_gram810_run0_eq : (box36647_13_gram809_left.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a46542657165216598649564865482549154615476914251)) = box36647_13_gram810_run0 := by decide +kernel

private def box36647_13_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram810_run0.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a465426571652165))).map Grid.toRows)
private def box36647_13_gram810_run8 : Option (Grid 11) := box36647_13_gram810_run8Rows.map Grid.ofRows
private theorem box36647_13_gram810_run8_eq : (box36647_13_gram810_run0.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a465426571652165)) = box36647_13_gram810_run8 := by decide +kernel

private def box36647_13_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram810_run8.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a49154504276914051))).map Grid.toRows)
private def box36647_13_gram810_run16 : Option (Grid 11) := box36647_13_gram810_run16Rows.map Grid.ofRows
private theorem box36647_13_gram810_run16_eq : (box36647_13_gram810_run8.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a49154504276914051)) = box36647_13_gram810_run16 := by decide +kernel

private def box36647_13_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram810_run16.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a9614051))).map Grid.toRows)
private def box36647_13_gram810_run24 : Option (Grid 11) := box36647_13_gram810_run24Rows.map Grid.ofRows
private theorem box36647_13_gram810_run24_eq : (box36647_13_gram810_run16.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a9614051)) = box36647_13_gram810_run24 := by decide +kernel

private def box36647_13_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram810_run24.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084))).map Grid.toRows)
private def box36647_13_gram810_run32 : Option (Grid 11) := box36647_13_gram810_run32Rows.map Grid.ofRows
private theorem box36647_13_gram810_run32_eq : (box36647_13_gram810_run24.bind (run row36647Orientation.signs 8 0x8742873282403240431082a940a892a6746580a4a084)) = box36647_13_gram810_run32 := by decide +kernel

private def box36647_13_gram810_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram810_run32.bind (run row36647Orientation.signs 3 0x874287328240))).map Grid.toRows)
private def box36647_13_gram810_run40 : Option (Grid 11) := box36647_13_gram810_run40Rows.map Grid.ofRows
private theorem box36647_13_gram810_run40_eq : (box36647_13_gram810_run32.bind (run row36647Orientation.signs 3 0x874287328240)) = box36647_13_gram810_run40 := by decide +kernel

private theorem box36647_13_gram810_run : box36647_13_gram809_left.bind (run row36647Orientation.signs 43 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a46542657165216598649564865482549154615476914251) = box36647_13_gram810_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a46542657165216598649564865482549154615476914251 box36647_13_gram810_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a465426571652165 box36647_13_gram810_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a49154504276914051 box36647_13_gram810_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a9614051 box36647_13_gram810_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x8742873282403240431082a940a892a6746580a4a084 box36647_13_gram810_run32_eq (box36647_13_gram810_run40_eq)))))

def box36647_13_gram810 : Tree 11 := .close 43 0x8742873282403240431082a940a892a6746580a4a084986480738742a04270427691a961405180417465716586a491545042769140515021312082a981a9a46542657165216598649564865482549154615476914251
private theorem box36647_13_gram810_checked : box36647_13_gram810.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram809_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram810_run (by decide +kernel)

private def box36647_13_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram809_right.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254915461547492a0425042769142514051))).map Grid.toRows)
private def box36647_13_gram811_run0 : Option (Grid 11) := box36647_13_gram811_run0Rows.map Grid.ofRows
private theorem box36647_13_gram811_run0_eq : (box36647_13_gram809_right.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254915461547492a0425042769142514051)) = box36647_13_gram811_run0 := by decide +kernel

private def box36647_13_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram811_run0.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254))).map Grid.toRows)
private def box36647_13_gram811_run8 : Option (Grid 11) := box36647_13_gram811_run8Rows.map Grid.ofRows
private theorem box36647_13_gram811_run8_eq : (box36647_13_gram811_run0.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254)) = box36647_13_gram811_run8 := by decide +kernel

private def box36647_13_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram811_run8.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9))).map Grid.toRows)
private def box36647_13_gram811_run16 : Option (Grid 11) := box36647_13_gram811_run16Rows.map Grid.ofRows
private theorem box36647_13_gram811_run16_eq : (box36647_13_gram811_run8.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9)) = box36647_13_gram811_run16 := by decide +kernel

private def box36647_13_gram811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram811_run16.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742))).map Grid.toRows)
private def box36647_13_gram811_run24 : Option (Grid 11) := box36647_13_gram811_run24Rows.map Grid.ofRows
private theorem box36647_13_gram811_run24_eq : (box36647_13_gram811_run16.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742)) = box36647_13_gram811_run24 := by decide +kernel

private def box36647_13_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram811_run24.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691))).map Grid.toRows)
private def box36647_13_gram811_run32 : Option (Grid 11) := box36647_13_gram811_run32Rows.map Grid.ofRows
private theorem box36647_13_gram811_run32_eq : (box36647_13_gram811_run24.bind (run row36647Orientation.signs 8 0x8073874280427042824082a940a892a6746598648073a042804270427691)) = box36647_13_gram811_run32 := by decide +kernel

private def box36647_13_gram811_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram811_run32.bind (run row36647Orientation.signs 7 0x8073874280427042824082a940a8))).map Grid.toRows)
private def box36647_13_gram811_run40 : Option (Grid 11) := box36647_13_gram811_run40Rows.map Grid.ofRows
private theorem box36647_13_gram811_run40_eq : (box36647_13_gram811_run32.bind (run row36647Orientation.signs 7 0x8073874280427042824082a940a8)) = box36647_13_gram811_run40 := by decide +kernel

private theorem box36647_13_gram811_run : box36647_13_gram809_right.bind (run row36647Orientation.signs 47 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254915461547492a0425042769142514051) = box36647_13_gram811_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254915461547492a0425042769142514051 box36647_13_gram811_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254 box36647_13_gram811_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9 box36647_13_gram811_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742 box36647_13_gram811_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x8073874280427042824082a940a892a6746598648073a042804270427691 box36647_13_gram811_run32_eq (box36647_13_gram811_run40_eq)))))

def box36647_13_gram811 : Tree 11 := .close 47 0x8073874280427042824082a940a892a6746598648073a042804270427691a961405186a980a9a084915480738742a0427042504290a1a9614051502182a9a4654265716521659864956486548254915461547492a0425042769142514051
private theorem box36647_13_gram811_checked : box36647_13_gram811.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram809_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram811_run (by decide +kernel)

def box36647_13_gram809 : Tree 11 := .split 27 0x7165769192a672a5a7657165a7917691a9617654915471547492a0525042502192a67495a4657465a265426571652165956461546152 4 5 (107402298732381) box36647_13_gram810 box36647_13_gram811
private theorem box36647_13_gram809_checked : box36647_13_gram809.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram805_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram809_run box36647_13_gram809_left_eq box36647_13_gram809_right_eq box36647_13_gram810_checked box36647_13_gram811_checked

def box36647_13_gram805 : Tree 11 := .split 6 0xa96190519154504286949564 5 6 (64079977208826) box36647_13_gram806 box36647_13_gram809
private theorem box36647_13_gram805_checked : box36647_13_gram805.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram804_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram805_run box36647_13_gram805_left_eq box36647_13_gram805_right_eq box36647_13_gram806_checked box36647_13_gram809_checked

private def box36647_13_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram804_right.bind (run row36647Orientation.signs 8 0x7154749292a6a9619154749542659564))).map Grid.toRows)
private def box36647_13_gram812_run0 : Option (Grid 11) := box36647_13_gram812_run0Rows.map Grid.ofRows
private theorem box36647_13_gram812_run0_eq : (box36647_13_gram804_right.bind (run row36647Orientation.signs 8 0x7154749292a6a9619154749542659564)) = box36647_13_gram812_run0 := by decide +kernel

private theorem box36647_13_gram812_run : box36647_13_gram804_right.bind (run row36647Orientation.signs 8 0x7154749292a6a9619154749542659564) = box36647_13_gram812_run0 :=
  box36647_13_gram812_run0_eq

private def box36647_13_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram812_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram812_left : Option (Grid 11) := box36647_13_gram812_leftRows.map Grid.ofRows
private theorem box36647_13_gram812_left_eq : splitChild? row36647Orientation.signs box36647_13_gram812_run0 0 0 5 6 (64079977208826) false = box36647_13_gram812_left := by decide +kernel

private def box36647_13_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram812_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram812_right : Option (Grid 11) := box36647_13_gram812_rightRows.map Grid.ofRows
private theorem box36647_13_gram812_right_eq : splitChild? row36647Orientation.signs box36647_13_gram812_run0 0 0 5 6 (64079977208826) true = box36647_13_gram812_right := by decide +kernel

private def box36647_13_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram812_left.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_13_gram813_run0 : Option (Grid 11) := box36647_13_gram813_run0Rows.map Grid.ofRows
private theorem box36647_13_gram813_run0_eq : (box36647_13_gram812_left.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495a465a2654265a1652165956461546152)) = box36647_13_gram813_run0 := by decide +kernel

private def box36647_13_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram813_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495))).map Grid.toRows)
private def box36647_13_gram813_run8 : Option (Grid 11) := box36647_13_gram813_run8Rows.map Grid.ofRows
private theorem box36647_13_gram813_run8_eq : (box36647_13_gram813_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495)) = box36647_13_gram813_run8 := by decide +kernel

private def box36647_13_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram813_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154))).map Grid.toRows)
private def box36647_13_gram813_run16 : Option (Grid 11) := box36647_13_gram813_run16Rows.map Grid.ofRows
private theorem box36647_13_gram813_run16_eq : (box36647_13_gram813_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154)) = box36647_13_gram813_run16 := by decide +kernel

private def box36647_13_gram813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram813_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a674659864))).map Grid.toRows)
private def box36647_13_gram813_run24 : Option (Grid 11) := box36647_13_gram813_run24Rows.map Grid.ofRows
private theorem box36647_13_gram813_run24_eq : (box36647_13_gram813_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a08480738742704282a992a674659864)) = box36647_13_gram813_run24 := by decide +kernel

private def box36647_13_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram813_run24.bind (run row36647Orientation.signs 3 0x5042504140a8))).map Grid.toRows)
private def box36647_13_gram813_run32 : Option (Grid 11) := box36647_13_gram813_run32Rows.map Grid.ofRows
private theorem box36647_13_gram813_run32_eq : (box36647_13_gram813_run24.bind (run row36647Orientation.signs 3 0x5042504140a8)) = box36647_13_gram813_run32 := by decide +kernel

private theorem box36647_13_gram813_run : box36647_13_gram812_left.bind (run row36647Orientation.signs 35 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495a465a2654265a1652165956461546152) = box36647_13_gram813_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495a465a2654265a1652165956461546152 box36647_13_gram813_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495 box36647_13_gram813_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154 box36647_13_gram813_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x5042504140a8a08480738742704282a992a674659864 box36647_13_gram813_run24_eq (box36647_13_gram813_run32_eq))))

def box36647_13_gram813 : Tree 11 := .close 35 0x5042504140a8a08480738742704282a992a67465986476914051804181a998a486a491547154a06260525042a9617651405150217495a465a2654265a1652165956461546152
private theorem box36647_13_gram813_checked : box36647_13_gram813.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram812_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram813_run (by decide +kernel)

private def box36647_13_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram812_right.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a052605250427691765140515021a465a26542652165956461546152))).map Grid.toRows)
private def box36647_13_gram814_run0 : Option (Grid 11) := box36647_13_gram814_run0Rows.map Grid.ofRows
private theorem box36647_13_gram814_run0_eq : (box36647_13_gram812_right.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a052605250427691765140515021a465a26542652165956461546152)) = box36647_13_gram814_run0 := by decide +kernel

private def box36647_13_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram814_run0.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a05260525042769176514051))).map Grid.toRows)
private def box36647_13_gram814_run8 : Option (Grid 11) := box36647_13_gram814_run8Rows.map Grid.ofRows
private theorem box36647_13_gram814_run8_eq : (box36647_13_gram814_run0.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a05260525042769176514051)) = box36647_13_gram814_run8 := by decide +kernel

private def box36647_13_gram814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram814_run8.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a76140517165))).map Grid.toRows)
private def box36647_13_gram814_run16 : Option (Grid 11) := box36647_13_gram814_run16Rows.map Grid.ofRows
private theorem box36647_13_gram814_run16_eq : (box36647_13_gram814_run8.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a76140517165)) = box36647_13_gram814_run16 := by decide +kernel

private def box36647_13_gram814_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram814_run16.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a6))).map Grid.toRows)
private def box36647_13_gram814_run24 : Option (Grid 11) := box36647_13_gram814_run24Rows.map Grid.ofRows
private theorem box36647_13_gram814_run24_eq : (box36647_13_gram814_run16.bind (run row36647Orientation.signs 8 0x20a660a5a075a765a08470838073874280427042804182a981a992a6)) = box36647_13_gram814_run24 := by decide +kernel

private def box36647_13_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram814_run24.bind (run row36647Orientation.signs 6 0x20a660a5a075a765a0847083))).map Grid.toRows)
private def box36647_13_gram814_run32 : Option (Grid 11) := box36647_13_gram814_run32Rows.map Grid.ofRows
private theorem box36647_13_gram814_run32_eq : (box36647_13_gram814_run24.bind (run row36647Orientation.signs 6 0x20a660a5a075a765a0847083)) = box36647_13_gram814_run32 := by decide +kernel

private theorem box36647_13_gram814_run : box36647_13_gram812_right.bind (run row36647Orientation.signs 38 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a052605250427691765140515021a465a26542652165956461546152) = box36647_13_gram814_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a052605250427691765140515021a465a26542652165956461546152 box36647_13_gram814_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a05260525042769176514051 box36647_13_gram814_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a76140517165 box36647_13_gram814_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x20a660a5a075a765a08470838073874280427042804182a981a992a6 box36647_13_gram814_run24_eq (box36647_13_gram814_run32_eq))))

def box36647_13_gram814 : Tree 11 := .close 38 0x20a660a5a075a765a08470838073874280427042804182a981a992a672a5746598647691a961a7614051716586a49154a052605250427691765140515021a465a26542652165956461546152
private theorem box36647_13_gram814_checked : box36647_13_gram814.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram812_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram814_run (by decide +kernel)

def box36647_13_gram812 : Tree 11 := .split 8 0x7154749292a6a9619154749542659564 5 6 (64079977208826) box36647_13_gram813 box36647_13_gram814
private theorem box36647_13_gram812_checked : box36647_13_gram812.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram804_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram812_run box36647_13_gram812_left_eq box36647_13_gram812_right_eq box36647_13_gram813_checked box36647_13_gram814_checked

def box36647_13_gram804 : Tree 11 := .split 10 0x6152425121a661546194a964915442a6a4659564 4 6 (-187858038704700) box36647_13_gram805 box36647_13_gram812
private theorem box36647_13_gram804_checked : box36647_13_gram804.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram803_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram804_run box36647_13_gram804_left_eq box36647_13_gram804_right_eq box36647_13_gram805_checked box36647_13_gram812_checked

private def box36647_13_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram803_right.bind (run row36647Orientation.signs 3 0x86549154a451))).map Grid.toRows)
private def box36647_13_gram815_run0 : Option (Grid 11) := box36647_13_gram815_run0Rows.map Grid.ofRows
private theorem box36647_13_gram815_run0_eq : (box36647_13_gram803_right.bind (run row36647Orientation.signs 3 0x86549154a451)) = box36647_13_gram815_run0 := by decide +kernel

private theorem box36647_13_gram815_run : box36647_13_gram803_right.bind (run row36647Orientation.signs 3 0x86549154a451) = box36647_13_gram815_run0 :=
  box36647_13_gram815_run0_eq

private def box36647_13_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram815_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram815_left : Option (Grid 11) := box36647_13_gram815_leftRows.map Grid.ofRows
private theorem box36647_13_gram815_left_eq : splitChild? row36647Orientation.signs box36647_13_gram815_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram815_left := by decide +kernel

private def box36647_13_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram815_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram815_right : Option (Grid 11) := box36647_13_gram815_rightRows.map Grid.ofRows
private theorem box36647_13_gram815_right_eq : splitChild? row36647Orientation.signs box36647_13_gram815_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram815_right := by decide +kernel

private def box36647_13_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram815_left.bind (run row36647Orientation.signs 8 0x42519051618421545042425181a921a66184915481a942a6a496a964986495648654))).map Grid.toRows)
private def box36647_13_gram816_run0 : Option (Grid 11) := box36647_13_gram816_run0Rows.map Grid.ofRows
private theorem box36647_13_gram816_run0_eq : (box36647_13_gram815_left.bind (run row36647Orientation.signs 8 0x42519051618421545042425181a921a66184915481a942a6a496a964986495648654)) = box36647_13_gram816_run0 := by decide +kernel

private def box36647_13_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram816_run0.bind (run row36647Orientation.signs 8 0x42519051618421545042425181a921a66184))).map Grid.toRows)
private def box36647_13_gram816_run8 : Option (Grid 11) := box36647_13_gram816_run8Rows.map Grid.ofRows
private theorem box36647_13_gram816_run8_eq : (box36647_13_gram816_run0.bind (run row36647Orientation.signs 8 0x42519051618421545042425181a921a66184)) = box36647_13_gram816_run8 := by decide +kernel

private def box36647_13_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram816_run8.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram816_run16 : Option (Grid 11) := box36647_13_gram816_run16Rows.map Grid.ofRows
private theorem box36647_13_gram816_run16_eq : (box36647_13_gram816_run8.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram816_run16 := by decide +kernel

private theorem box36647_13_gram816_run : box36647_13_gram815_left.bind (run row36647Orientation.signs 17 0x42519051618421545042425181a921a66184915481a942a6a496a964986495648654) = box36647_13_gram816_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x42519051618421545042425181a921a66184915481a942a6a496a964986495648654 box36647_13_gram816_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x42519051618421545042425181a921a66184 box36647_13_gram816_run8_eq (box36647_13_gram816_run16_eq))

private def box36647_13_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram816_run16 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram816_left : Option (Grid 11) := box36647_13_gram816_leftRows.map Grid.ofRows
private theorem box36647_13_gram816_left_eq : splitChild? row36647Orientation.signs box36647_13_gram816_run16 0 0 5 6 (64079977208826) false = box36647_13_gram816_left := by decide +kernel

private def box36647_13_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram816_run16 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram816_right : Option (Grid 11) := box36647_13_gram816_rightRows.map Grid.ofRows
private theorem box36647_13_gram816_right_eq : splitChild? row36647Orientation.signs box36647_13_gram816_run16 0 0 5 6 (64079977208826) true = box36647_13_gram816_right := by decide +kernel

private def box36647_13_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram816_left.bind (run row36647Orientation.signs 8 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_13_gram817_run0 : Option (Grid 11) := box36647_13_gram817_run0Rows.map Grid.ofRows
private theorem box36647_13_gram817_run0_eq : (box36647_13_gram816_left.bind (run row36647Orientation.signs 8 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495a465a2654265a1652165956461546152)) = box36647_13_gram817_run0 := by decide +kernel

private def box36647_13_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram817_run0.bind (run row36647Orientation.signs 8 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495))).map Grid.toRows)
private def box36647_13_gram817_run8 : Option (Grid 11) := box36647_13_gram817_run8Rows.map Grid.ofRows
private theorem box36647_13_gram817_run8_eq : (box36647_13_gram817_run0.bind (run row36647Orientation.signs 8 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495)) = box36647_13_gram817_run8 := by decide +kernel

private def box36647_13_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram817_run8.bind (run row36647Orientation.signs 8 0x769192a67154749290a1a96192a67654))).map Grid.toRows)
private def box36647_13_gram817_run16 : Option (Grid 11) := box36647_13_gram817_run16Rows.map Grid.ofRows
private theorem box36647_13_gram817_run16_eq : (box36647_13_gram817_run8.bind (run row36647Orientation.signs 8 0x769192a67154749290a1a96192a67654)) = box36647_13_gram817_run16 := by decide +kernel

private theorem box36647_13_gram817_run : box36647_13_gram816_left.bind (run row36647Orientation.signs 24 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495a465a2654265a1652165956461546152) = box36647_13_gram817_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495a465a2654265a1652165956461546152 box36647_13_gram817_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495 box36647_13_gram817_run8_eq (box36647_13_gram817_run16_eq))

private def box36647_13_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram817_run16 0 0 4 5 (119780104881968) false).map Grid.toRows)
private def box36647_13_gram817_left : Option (Grid 11) := box36647_13_gram817_leftRows.map Grid.ofRows
private theorem box36647_13_gram817_left_eq : splitChild? row36647Orientation.signs box36647_13_gram817_run16 0 0 4 5 (119780104881968) false = box36647_13_gram817_left := by decide +kernel

private def box36647_13_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram817_run16 0 0 4 5 (119780104881968) true).map Grid.toRows)
private def box36647_13_gram817_right : Option (Grid 11) := box36647_13_gram817_rightRows.map Grid.ofRows
private theorem box36647_13_gram817_right_eq : splitChild? row36647Orientation.signs box36647_13_gram817_run16 0 0 4 5 (119780104881968) true = box36647_13_gram817_right := by decide +kernel

private def box36647_13_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram817_left.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a465426571652165915461547492a042504242514051))).map Grid.toRows)
private def box36647_13_gram818_run0 : Option (Grid 11) := box36647_13_gram818_run0Rows.map Grid.ofRows
private theorem box36647_13_gram818_run0_eq : (box36647_13_gram817_left.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a465426571652165915461547492a042504242514051)) = box36647_13_gram818_run0 := by decide +kernel

private def box36647_13_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram818_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a46542657165))).map Grid.toRows)
private def box36647_13_gram818_run8 : Option (Grid 11) := box36647_13_gram818_run8Rows.map Grid.ofRows
private theorem box36647_13_gram818_run8_eq : (box36647_13_gram818_run0.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a46542657165)) = box36647_13_gram818_run8 := by decide +kernel

private def box36647_13_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram818_run8.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691))).map Grid.toRows)
private def box36647_13_gram818_run16 : Option (Grid 11) := box36647_13_gram818_run16Rows.map Grid.ofRows
private theorem box36647_13_gram818_run16_eq : (box36647_13_gram818_run8.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691)) = box36647_13_gram818_run16 := by decide +kernel

private def box36647_13_gram818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram818_run16.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8))).map Grid.toRows)
private def box36647_13_gram818_run24 : Option (Grid 11) := box36647_13_gram818_run24Rows.map Grid.ofRows
private theorem box36647_13_gram818_run24_eq : (box36647_13_gram818_run16.bind (run row36647Orientation.signs 8 0x20848073874280427042824082a940a8)) = box36647_13_gram818_run24 := by decide +kernel

private theorem box36647_13_gram818_run : box36647_13_gram817_left.bind (run row36647Orientation.signs 32 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a465426571652165915461547492a042504242514051) = box36647_13_gram818_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a465426571652165915461547492a042504242514051 box36647_13_gram818_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a46542657165 box36647_13_gram818_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691 box36647_13_gram818_run16_eq (box36647_13_gram818_run24_eq)))

def box36647_13_gram818 : Tree 11 := .close 32 0x20848073874280427042824082a940a8746580a4a08480738742a04270427691a9614051502182a980a9a465426571652165915461547492a042504242514051
private theorem box36647_13_gram818_checked : box36647_13_gram818.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram817_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram818_run (by decide +kernel)

private def box36647_13_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram817_right.bind (run row36647Orientation.signs 8 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a46542658254915461547492a042504242514051))).map Grid.toRows)
private def box36647_13_gram819_run0 : Option (Grid 11) := box36647_13_gram819_run0Rows.map Grid.ofRows
private theorem box36647_13_gram819_run0_eq : (box36647_13_gram817_right.bind (run row36647Orientation.signs 8 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a46542658254915461547492a042504242514051)) = box36647_13_gram819_run0 := by decide +kernel

private def box36647_13_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram819_run0.bind (run row36647Orientation.signs 8 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a4654265))).map Grid.toRows)
private def box36647_13_gram819_run8 : Option (Grid 11) := box36647_13_gram819_run8Rows.map Grid.ofRows
private theorem box36647_13_gram819_run8_eq : (box36647_13_gram819_run0.bind (run row36647Orientation.signs 8 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a4654265)) = box36647_13_gram819_run8 := by decide +kernel

private def box36647_13_gram819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram819_run8.bind (run row36647Orientation.signs 8 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a0428042))).map Grid.toRows)
private def box36647_13_gram819_run16 : Option (Grid 11) := box36647_13_gram819_run16Rows.map Grid.ofRows
private theorem box36647_13_gram819_run16_eq : (box36647_13_gram819_run8.bind (run row36647Orientation.signs 8 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a0428042)) = box36647_13_gram819_run16 := by decide +kernel

private def box36647_13_gram819_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram819_run16.bind (run row36647Orientation.signs 8 0x80738743749274824382437280427042873232404310))).map Grid.toRows)
private def box36647_13_gram819_run24 : Option (Grid 11) := box36647_13_gram819_run24Rows.map Grid.ofRows
private theorem box36647_13_gram819_run24_eq : (box36647_13_gram819_run16.bind (run row36647Orientation.signs 8 0x80738743749274824382437280427042873232404310)) = box36647_13_gram819_run24 := by decide +kernel

private def box36647_13_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram819_run24.bind (run row36647Orientation.signs 3 0x807387437492))).map Grid.toRows)
private def box36647_13_gram819_run32 : Option (Grid 11) := box36647_13_gram819_run32Rows.map Grid.ofRows
private theorem box36647_13_gram819_run32_eq : (box36647_13_gram819_run24.bind (run row36647Orientation.signs 3 0x807387437492)) = box36647_13_gram819_run32 := by decide +kernel

private theorem box36647_13_gram819_run : box36647_13_gram817_right.bind (run row36647Orientation.signs 35 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a46542658254915461547492a042504242514051) = box36647_13_gram819_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a46542658254915461547492a042504242514051 box36647_13_gram819_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a4654265 box36647_13_gram819_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a0428042 box36647_13_gram819_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x80738743749274824382437280427042873232404310 box36647_13_gram819_run24_eq (box36647_13_gram819_run32_eq))))

def box36647_13_gram819 : Tree 11 := .close 35 0x8073874374927482438243728042704287323240431082a940a892a6708380738742a04280427042a9614051312082a980a9a46542658254915461547492a042504242514051
private theorem box36647_13_gram819_checked : box36647_13_gram819.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram817_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram819_run (by decide +kernel)

def box36647_13_gram817 : Tree 11 := .split 24 0x769192a67154749290a1a96192a676549154a06260525042a961405150217495a465a2654265a1652165956461546152 4 5 (119780104881968) box36647_13_gram818 box36647_13_gram819
private theorem box36647_13_gram817_checked : box36647_13_gram817.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram816_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram817_run box36647_13_gram817_left_eq box36647_13_gram817_right_eq box36647_13_gram818_checked box36647_13_gram819_checked

private def box36647_13_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram816_right.bind (run row36647Orientation.signs 8 0xa96176949154a052502142a6a4657465a2652165956461546152))).map Grid.toRows)
private def box36647_13_gram820_run0 : Option (Grid 11) := box36647_13_gram820_run0Rows.map Grid.ofRows
private theorem box36647_13_gram820_run0_eq : (box36647_13_gram816_right.bind (run row36647Orientation.signs 8 0xa96176949154a052502142a6a4657465a2652165956461546152)) = box36647_13_gram820_run0 := by decide +kernel

private def box36647_13_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram820_run0.bind (run row36647Orientation.signs 5 0xa96176949154a0525021))).map Grid.toRows)
private def box36647_13_gram820_run8 : Option (Grid 11) := box36647_13_gram820_run8Rows.map Grid.ofRows
private theorem box36647_13_gram820_run8_eq : (box36647_13_gram820_run0.bind (run row36647Orientation.signs 5 0xa96176949154a0525021)) = box36647_13_gram820_run8 := by decide +kernel

private theorem box36647_13_gram820_run : box36647_13_gram816_right.bind (run row36647Orientation.signs 13 0xa96176949154a052502142a6a4657465a2652165956461546152) = box36647_13_gram820_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa96176949154a052502142a6a4657465a2652165956461546152 box36647_13_gram820_run0_eq (box36647_13_gram820_run8_eq)

private def box36647_13_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram820_run8 0 0 4 5 (119780104881968) false).map Grid.toRows)
private def box36647_13_gram820_left : Option (Grid 11) := box36647_13_gram820_leftRows.map Grid.ofRows
private theorem box36647_13_gram820_left_eq : splitChild? row36647Orientation.signs box36647_13_gram820_run8 0 0 4 5 (119780104881968) false = box36647_13_gram820_left := by decide +kernel

private def box36647_13_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram820_run8 0 0 4 5 (119780104881968) true).map Grid.toRows)
private def box36647_13_gram820_right : Option (Grid 11) := box36647_13_gram820_rightRows.map Grid.ofRows
private theorem box36647_13_gram820_right_eq : splitChild? row36647Orientation.signs box36647_13_gram820_run8 0 0 4 5 (119780104881968) true = box36647_13_gram820_right := by decide +kernel

private def box36647_13_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram820_left.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a465426521659564825491546154504242514051))).map Grid.toRows)
private def box36647_13_gram821_run0 : Option (Grid 11) := box36647_13_gram821_run0Rows.map Grid.ofRows
private theorem box36647_13_gram821_run0_eq : (box36647_13_gram820_left.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a465426521659564825491546154504242514051)) = box36647_13_gram821_run0 := by decide +kernel

private def box36647_13_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram821_run0.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a4654265))).map Grid.toRows)
private def box36647_13_gram821_run8 : Option (Grid 11) := box36647_13_gram821_run8Rows.map Grid.ofRows
private theorem box36647_13_gram821_run8_eq : (box36647_13_gram821_run0.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a4654265)) = box36647_13_gram821_run8 := by decide +kernel

private def box36647_13_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram821_run8.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691))).map Grid.toRows)
private def box36647_13_gram821_run16 : Option (Grid 11) := box36647_13_gram821_run16Rows.map Grid.ofRows
private theorem box36647_13_gram821_run16_eq : (box36647_13_gram821_run8.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691)) = box36647_13_gram821_run16 := by decide +kernel

private def box36647_13_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram821_run16.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a49864))).map Grid.toRows)
private def box36647_13_gram821_run24 : Option (Grid 11) := box36647_13_gram821_run24Rows.map Grid.ofRows
private theorem box36647_13_gram821_run24_eq : (box36647_13_gram821_run16.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a49864)) = box36647_13_gram821_run24 := by decide +kernel

private def box36647_13_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram821_run24.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691))).map Grid.toRows)
private def box36647_13_gram821_run32 : Option (Grid 11) := box36647_13_gram821_run32Rows.map Grid.ofRows
private theorem box36647_13_gram821_run32_eq : (box36647_13_gram821_run24.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691716574927691)) = box36647_13_gram821_run32 := by decide +kernel

private def box36647_13_gram821_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram821_run32.bind (run row36647Orientation.signs 3 0x217071207165))).map Grid.toRows)
private def box36647_13_gram821_run40 : Option (Grid 11) := box36647_13_gram821_run40Rows.map Grid.ofRows
private theorem box36647_13_gram821_run40_eq : (box36647_13_gram821_run32.bind (run row36647Orientation.signs 3 0x217071207165)) = box36647_13_gram821_run40 := by decide +kernel

private theorem box36647_13_gram821_run : box36647_13_gram820_left.bind (run row36647Orientation.signs 43 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a465426521659564825491546154504242514051) = box36647_13_gram821_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a465426521659564825491546154504242514051 box36647_13_gram821_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a4654265 box36647_13_gram821_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691 box36647_13_gram821_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a49864 box36647_13_gram821_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x21707120716570838742804270427691716574927691 box36647_13_gram821_run32_eq (box36647_13_gram821_run40_eq)))))

def box36647_13_gram821 : Tree 11 := .close 43 0x21707120716570838742804270427691716574927691405182a980a992a672a5716592a4986491549054a0626052a0425042a7917691a9614051502186a974957195a465426521659564825491546154504242514051
private theorem box36647_13_gram821_checked : box36647_13_gram821.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram820_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram821_run (by decide +kernel)

private def box36647_13_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram820_right.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a46574654265216595648654825491546154504242514051))).map Grid.toRows)
private def box36647_13_gram822_run0 : Option (Grid 11) := box36647_13_gram822_run0Rows.map Grid.ofRows
private theorem box36647_13_gram822_run0_eq : (box36647_13_gram820_right.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a46574654265216595648654825491546154504242514051)) = box36647_13_gram822_run0 := by decide +kernel

private def box36647_13_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram822_run0.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a465746542652165))).map Grid.toRows)
private def box36647_13_gram822_run8 : Option (Grid 11) := box36647_13_gram822_run8Rows.map Grid.ofRows
private theorem box36647_13_gram822_run8_eq : (box36647_13_gram822_run0.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a465746542652165)) = box36647_13_gram822_run8 := by decide +kernel

private def box36647_13_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram822_run8.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a9614051))).map Grid.toRows)
private def box36647_13_gram822_run16 : Option (Grid 11) := box36647_13_gram822_run16Rows.map Grid.ofRows
private theorem box36647_13_gram822_run16_eq : (box36647_13_gram822_run8.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a9614051)) = box36647_13_gram822_run16 := by decide +kernel

private def box36647_13_gram822_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram822_run16.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a49864))).map Grid.toRows)
private def box36647_13_gram822_run24 : Option (Grid 11) := box36647_13_gram822_run24Rows.map Grid.ofRows
private theorem box36647_13_gram822_run24_eq : (box36647_13_gram822_run16.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a49864)) = box36647_13_gram822_run24 := by decide +kernel

private def box36647_13_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram822_run24.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a9))).map Grid.toRows)
private def box36647_13_gram822_run32 : Option (Grid 11) := box36647_13_gram822_run32Rows.map Grid.ofRows
private theorem box36647_13_gram822_run32_eq : (box36647_13_gram822_run24.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a9)) = box36647_13_gram822_run32 := by decide +kernel

private def box36647_13_gram822_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram822_run32.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a874967165708380738742804270427691))).map Grid.toRows)
private def box36647_13_gram822_run40 : Option (Grid 11) := box36647_13_gram822_run40Rows.map Grid.ofRows
private theorem box36647_13_gram822_run40_eq : (box36647_13_gram822_run32.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a874967165708380738742804270427691)) = box36647_13_gram822_run40 := by decide +kernel

private def box36647_13_gram822_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram822_run40.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a8))).map Grid.toRows)
private def box36647_13_gram822_run48 : Option (Grid 11) := box36647_13_gram822_run48Rows.map Grid.ofRows
private theorem box36647_13_gram822_run48_eq : (box36647_13_gram822_run40.bind (run row36647Orientation.signs 8 0x87428732425121708240724032407120431040a8)) = box36647_13_gram822_run48 := by decide +kernel

private def box36647_13_gram822_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram822_run48.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_13_gram822_run56 : Option (Grid 11) := box36647_13_gram822_run56Rows.map Grid.ofRows
private theorem box36647_13_gram822_run56_eq : (box36647_13_gram822_run48.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_13_gram822_run56 := by decide +kernel

private theorem box36647_13_gram822_run : box36647_13_gram820_right.bind (run row36647Orientation.signs 58 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a46574654265216595648654825491546154504242514051) = box36647_13_gram822_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a46574654265216595648654825491546154504242514051 box36647_13_gram822_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a465746542652165 box36647_13_gram822_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a9614051 box36647_13_gram822_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a49864 box36647_13_gram822_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a9 box36647_13_gram822_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x87428732425121708240724032407120431040a874967165708380738742804270427691 box36647_13_gram822_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x87428732425121708240724032407120431040a8 box36647_13_gram822_run48_eq (box36647_13_gram822_run56_eq)))))))

def box36647_13_gram822 : Tree 11 := .close 58 0x87428732425121708240724032407120431040a87496716570838073874280427042769182a992a6986471547492a961405186a980a992a6749672a5a765716592a4986491549054a0425042a7917691a96140515021312086a97195a46574654265216595648654825491546154504242514051
private theorem box36647_13_gram822_checked : box36647_13_gram822.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram820_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram822_run (by decide +kernel)

def box36647_13_gram820 : Tree 11 := .split 13 0xa96176949154a052502142a6a4657465a2652165956461546152 4 5 (119780104881968) box36647_13_gram821 box36647_13_gram822
private theorem box36647_13_gram820_checked : box36647_13_gram820.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram816_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram820_run box36647_13_gram820_left_eq box36647_13_gram820_right_eq box36647_13_gram821_checked box36647_13_gram822_checked

def box36647_13_gram816 : Tree 11 := .split 17 0x42519051618421545042425181a921a66184915481a942a6a496a964986495648654 5 6 (64079977208826) box36647_13_gram817 box36647_13_gram820
private theorem box36647_13_gram816_checked : box36647_13_gram816.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram815_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram816_run box36647_13_gram816_left_eq box36647_13_gram816_right_eq box36647_13_gram817_checked box36647_13_gram820_checked

private def box36647_13_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram815_right.bind (run row36647Orientation.signs 8 0xa961825461546152425121a66194915442a698649564))).map Grid.toRows)
private def box36647_13_gram823_run0 : Option (Grid 11) := box36647_13_gram823_run0Rows.map Grid.ofRows
private theorem box36647_13_gram823_run0_eq : (box36647_13_gram815_right.bind (run row36647Orientation.signs 8 0xa961825461546152425121a66194915442a698649564)) = box36647_13_gram823_run0 := by decide +kernel

private def box36647_13_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram823_run0.bind (run row36647Orientation.signs 3 0xa96182546154))).map Grid.toRows)
private def box36647_13_gram823_run8 : Option (Grid 11) := box36647_13_gram823_run8Rows.map Grid.ofRows
private theorem box36647_13_gram823_run8_eq : (box36647_13_gram823_run0.bind (run row36647Orientation.signs 3 0xa96182546154)) = box36647_13_gram823_run8 := by decide +kernel

private theorem box36647_13_gram823_run : box36647_13_gram815_right.bind (run row36647Orientation.signs 11 0xa961825461546152425121a66194915442a698649564) = box36647_13_gram823_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa961825461546152425121a66194915442a698649564 box36647_13_gram823_run0_eq (box36647_13_gram823_run8_eq)

private def box36647_13_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram823_run8 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram823_left : Option (Grid 11) := box36647_13_gram823_leftRows.map Grid.ofRows
private theorem box36647_13_gram823_left_eq : splitChild? row36647Orientation.signs box36647_13_gram823_run8 0 0 5 6 (64079977208826) false = box36647_13_gram823_left := by decide +kernel

private def box36647_13_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram823_run8 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram823_right : Option (Grid 11) := box36647_13_gram823_rightRows.map Grid.ofRows
private theorem box36647_13_gram823_right_eq : splitChild? row36647Orientation.signs box36647_13_gram823_run8 0 0 5 6 (64079977208826) true = box36647_13_gram823_right := by decide +kernel

private def box36647_13_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram823_left.bind (run row36647Orientation.signs 8 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a674957195a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_13_gram824_run0 : Option (Grid 11) := box36647_13_gram824_run0Rows.map Grid.ofRows
private theorem box36647_13_gram824_run0_eq : (box36647_13_gram823_left.bind (run row36647Orientation.signs 8 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a674957195a2654265a1652165956461546152)) = box36647_13_gram824_run0 := by decide +kernel

private def box36647_13_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram824_run0.bind (run row36647Orientation.signs 8 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a67495))).map Grid.toRows)
private def box36647_13_gram824_run8 : Option (Grid 11) := box36647_13_gram824_run8Rows.map Grid.ofRows
private theorem box36647_13_gram824_run8_eq : (box36647_13_gram824_run0.bind (run row36647Orientation.signs 8 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a67495)) = box36647_13_gram824_run8 := by decide +kernel

private def box36647_13_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram824_run8.bind (run row36647Orientation.signs 8 0x5421217071207210716570838742804270427691405182a992a671657492))).map Grid.toRows)
private def box36647_13_gram824_run16 : Option (Grid 11) := box36647_13_gram824_run16Rows.map Grid.ofRows
private theorem box36647_13_gram824_run16_eq : (box36647_13_gram824_run8.bind (run row36647Orientation.signs 8 0x5421217071207210716570838742804270427691405182a992a671657492)) = box36647_13_gram824_run16 := by decide +kernel

private def box36647_13_gram824_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram824_run16.bind (run row36647Orientation.signs 7 0x5421217071207210716570838742))).map Grid.toRows)
private def box36647_13_gram824_run24 : Option (Grid 11) := box36647_13_gram824_run24Rows.map Grid.ofRows
private theorem box36647_13_gram824_run24_eq : (box36647_13_gram824_run16.bind (run row36647Orientation.signs 7 0x5421217071207210716570838742)) = box36647_13_gram824_run24 := by decide +kernel

private theorem box36647_13_gram824_run : box36647_13_gram823_left.bind (run row36647Orientation.signs 31 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a674957195a2654265a1652165956461546152) = box36647_13_gram824_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a674957195a2654265a1652165956461546152 box36647_13_gram824_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a67495 box36647_13_gram824_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x5421217071207210716570838742804270427691405182a992a671657492 box36647_13_gram824_run16_eq (box36647_13_gram824_run24_eq)))

def box36647_13_gram824 : Tree 11 := .close 31 0x5421217071207210716570838742804270427691405182a992a67165749250427691a96176514051502192a674957195a2654265a1652165956461546152
private theorem box36647_13_gram824_checked : box36647_13_gram824.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram823_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram824_run (by decide +kernel)

private def box36647_13_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram823_right.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152))).map Grid.toRows)
private def box36647_13_gram825_run0 : Option (Grid 11) := box36647_13_gram825_run0Rows.map Grid.ofRows
private theorem box36647_13_gram825_run0_eq : (box36647_13_gram823_right.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152)) = box36647_13_gram825_run0 := by decide +kernel

private def box36647_13_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram825_run0.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465))).map Grid.toRows)
private def box36647_13_gram825_run8 : Option (Grid 11) := box36647_13_gram825_run8Rows.map Grid.ofRows
private theorem box36647_13_gram825_run8_eq : (box36647_13_gram825_run0.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465)) = box36647_13_gram825_run8 := by decide +kernel

private def box36647_13_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram825_run8.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691))).map Grid.toRows)
private def box36647_13_gram825_run16 : Option (Grid 11) := box36647_13_gram825_run16Rows.map Grid.ofRows
private theorem box36647_13_gram825_run16_eq : (box36647_13_gram825_run8.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691)) = box36647_13_gram825_run16 := by decide +kernel

private def box36647_13_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram825_run16.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5))).map Grid.toRows)
private def box36647_13_gram825_run24 : Option (Grid 11) := box36647_13_gram825_run24Rows.map Grid.ofRows
private theorem box36647_13_gram825_run24_eq : (box36647_13_gram825_run16.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5)) = box36647_13_gram825_run24 := by decide +kernel

private def box36647_13_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram825_run24.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042))).map Grid.toRows)
private def box36647_13_gram825_run32 : Option (Grid 11) := box36647_13_gram825_run32Rows.map Grid.ofRows
private theorem box36647_13_gram825_run32_eq : (box36647_13_gram825_run24.bind (run row36647Orientation.signs 8 0x40a88073874270428240746580738742a0428042)) = box36647_13_gram825_run32 := by decide +kernel

private def box36647_13_gram825_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram825_run32.bind (run row36647Orientation.signs 2 0x40a88073))).map Grid.toRows)
private def box36647_13_gram825_run40 : Option (Grid 11) := box36647_13_gram825_run40Rows.map Grid.ofRows
private theorem box36647_13_gram825_run40_eq : (box36647_13_gram825_run32.bind (run row36647Orientation.signs 2 0x40a88073)) = box36647_13_gram825_run40 := by decide +kernel

private theorem box36647_13_gram825_run : box36647_13_gram823_right.bind (run row36647Orientation.signs 42 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152) = box36647_13_gram825_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152 box36647_13_gram825_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465 box36647_13_gram825_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691 box36647_13_gram825_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5 box36647_13_gram825_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x40a88073874270428240746580738742a0428042 box36647_13_gram825_run32_eq (box36647_13_gram825_run40_eq)))))

def box36647_13_gram825 : Tree 11 := .close 42 0x40a88073874270428240746580738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152
private theorem box36647_13_gram825_checked : box36647_13_gram825.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram823_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram825_run (by decide +kernel)

def box36647_13_gram823 : Tree 11 := .split 11 0xa961825461546152425121a66194915442a698649564 5 6 (64079977208826) box36647_13_gram824 box36647_13_gram825
private theorem box36647_13_gram823_checked : box36647_13_gram823.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram815_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram823_run box36647_13_gram823_left_eq box36647_13_gram823_right_eq box36647_13_gram824_checked box36647_13_gram825_checked

def box36647_13_gram815 : Tree 11 := .split 3 0x86549154a451 4 6 (-187858038704700) box36647_13_gram816 box36647_13_gram823
private theorem box36647_13_gram815_checked : box36647_13_gram815.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram803_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram815_run box36647_13_gram815_left_eq box36647_13_gram815_right_eq box36647_13_gram816_checked box36647_13_gram823_checked

def box36647_13_gram803 : Tree 11 := .split 2 0x82a6a265 4 5 (113591201807175) box36647_13_gram804 box36647_13_gram815
theorem box36647_13_gram803_checked : box36647_13_gram803.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram802_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram803_run box36647_13_gram803_left_eq box36647_13_gram803_right_eq box36647_13_gram804_checked box36647_13_gram815_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
