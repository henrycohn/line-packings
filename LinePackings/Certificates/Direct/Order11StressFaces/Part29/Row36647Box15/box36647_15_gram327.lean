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
private def box36647_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram326_left.bind (run row36647Orientation.signs 6 0x2154425121a6426561949154))).map Grid.toRows)
private def box36647_15_gram327_run0 : Option (Grid 11) := box36647_15_gram327_run0Rows.map Grid.ofRows
private theorem box36647_15_gram327_run0_eq : (box36647_15_gram326_left.bind (run row36647Orientation.signs 6 0x2154425121a6426561949154)) = box36647_15_gram327_run0 := by decide +kernel

private theorem box36647_15_gram327_run : box36647_15_gram326_left.bind (run row36647Orientation.signs 6 0x2154425121a6426561949154) = box36647_15_gram327_run0 :=
  box36647_15_gram327_run0_eq

private def box36647_15_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram327_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram327_left : Option (Grid 11) := box36647_15_gram327_leftRows.map Grid.ofRows
private theorem box36647_15_gram327_left_eq : splitChild? row36647Orientation.signs box36647_15_gram327_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram327_left := by decide +kernel

private def box36647_15_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram327_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram327_right : Option (Grid 11) := box36647_15_gram327_rightRows.map Grid.ofRows
private theorem box36647_15_gram327_right_eq : splitChild? row36647Orientation.signs box36647_15_gram327_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram327_right := by decide +kernel

private def box36647_15_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram327_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_15_gram328_run0 : Option (Grid 11) := box36647_15_gram328_run0Rows.map Grid.ofRows
private theorem box36647_15_gram328_run0_eq : (box36647_15_gram327_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram328_run0 := by decide +kernel

private theorem box36647_15_gram328_run : box36647_15_gram327_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram328_run0 :=
  box36647_15_gram328_run0_eq

private def box36647_15_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram328_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram328_left : Option (Grid 11) := box36647_15_gram328_leftRows.map Grid.ofRows
private theorem box36647_15_gram328_left_eq : splitChild? row36647Orientation.signs box36647_15_gram328_run0 0 0 5 6 (66030530111298) false = box36647_15_gram328_left := by decide +kernel

private def box36647_15_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram328_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram328_right : Option (Grid 11) := box36647_15_gram328_rightRows.map Grid.ofRows
private theorem box36647_15_gram328_right_eq : splitChild? row36647Orientation.signs box36647_15_gram328_run0 0 0 5 6 (66030530111298) true = box36647_15_gram328_right := by decide +kernel

private def box36647_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram328_left.bind (run row36647Orientation.signs 4 0x90515021a2659564))).map Grid.toRows)
private def box36647_15_gram329_run0 : Option (Grid 11) := box36647_15_gram329_run0Rows.map Grid.ofRows
private theorem box36647_15_gram329_run0_eq : (box36647_15_gram328_left.bind (run row36647Orientation.signs 4 0x90515021a2659564)) = box36647_15_gram329_run0 := by decide +kernel

private theorem box36647_15_gram329_run : box36647_15_gram328_left.bind (run row36647Orientation.signs 4 0x90515021a2659564) = box36647_15_gram329_run0 :=
  box36647_15_gram329_run0_eq

private def box36647_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram329_run0 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram329_left : Option (Grid 11) := box36647_15_gram329_leftRows.map Grid.ofRows
private theorem box36647_15_gram329_left_eq : splitChild? row36647Orientation.signs box36647_15_gram329_run0 0 0 4 5 (84448490776068) false = box36647_15_gram329_left := by decide +kernel

private def box36647_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram329_run0 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram329_right : Option (Grid 11) := box36647_15_gram329_rightRows.map Grid.ofRows
private theorem box36647_15_gram329_right_eq : splitChild? row36647Orientation.signs box36647_15_gram329_run0 0 0 4 5 (84448490776068) true = box36647_15_gram329_right := by decide +kernel

private def box36647_15_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram329_left.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram330_run0 : Option (Grid 11) := box36647_15_gram330_run0Rows.map Grid.ofRows
private theorem box36647_15_gram330_run0_eq : (box36647_15_gram329_left.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251)) = box36647_15_gram330_run0 := by decide +kernel

private def box36647_15_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram330_run0.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_15_gram330_run8 : Option (Grid 11) := box36647_15_gram330_run8Rows.map Grid.ofRows
private theorem box36647_15_gram330_run8_eq : (box36647_15_gram330_run0.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a0626052504240515021)) = box36647_15_gram330_run8 := by decide +kernel

private def box36647_15_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram330_run8.bind (run row36647Orientation.signs 3 0x90a186a4a964))).map Grid.toRows)
private def box36647_15_gram330_run16 : Option (Grid 11) := box36647_15_gram330_run16Rows.map Grid.ofRows
private theorem box36647_15_gram330_run16_eq : (box36647_15_gram330_run8.bind (run row36647Orientation.signs 3 0x90a186a4a964)) = box36647_15_gram330_run16 := by decide +kernel

private theorem box36647_15_gram330_run : box36647_15_gram329_left.bind (run row36647Orientation.signs 19 0x90a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251) = box36647_15_gram330_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x90a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251 box36647_15_gram330_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x90a186a4a964925472549154a0626052504240515021 box36647_15_gram330_run8_eq (box36647_15_gram330_run16_eq))

private def box36647_15_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram330_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram330_left : Option (Grid 11) := box36647_15_gram330_leftRows.map Grid.ofRows
private theorem box36647_15_gram330_left_eq : splitChild? row36647Orientation.signs box36647_15_gram330_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram330_left := by decide +kernel

private def box36647_15_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram330_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram330_right : Option (Grid 11) := box36647_15_gram330_rightRows.map Grid.ofRows
private theorem box36647_15_gram330_right_eq : splitChild? row36647Orientation.signs box36647_15_gram330_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram330_right := by decide +kernel

private def box36647_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram330_left.bind (run row36647Orientation.signs 8 0x7210725471547083874282a980a97495a96498649564))).map Grid.toRows)
private def box36647_15_gram331_run0 : Option (Grid 11) := box36647_15_gram331_run0Rows.map Grid.ofRows
private theorem box36647_15_gram331_run0_eq : (box36647_15_gram330_left.bind (run row36647Orientation.signs 8 0x7210725471547083874282a980a97495a96498649564)) = box36647_15_gram331_run0 := by decide +kernel

private def box36647_15_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram331_run0.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_15_gram331_run8 : Option (Grid 11) := box36647_15_gram331_run8Rows.map Grid.ofRows
private theorem box36647_15_gram331_run8_eq : (box36647_15_gram331_run0.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_15_gram331_run8 := by decide +kernel

private theorem box36647_15_gram331_run : box36647_15_gram330_left.bind (run row36647Orientation.signs 11 0x7210725471547083874282a980a97495a96498649564) = box36647_15_gram331_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x7210725471547083874282a980a97495a96498649564 box36647_15_gram331_run0_eq (box36647_15_gram331_run8_eq)

def box36647_15_gram331 : Tree 11 := .close 11 0x7210725471547083874282a980a97495a96498649564
private theorem box36647_15_gram331_checked : box36647_15_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram330_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram331_run (by decide +kernel)

private def box36647_15_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram330_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a46592654265216586a4a964986495646154))).map Grid.toRows)
private def box36647_15_gram332_run0 : Option (Grid 11) := box36647_15_gram332_run0Rows.map Grid.ofRows
private theorem box36647_15_gram332_run0_eq : (box36647_15_gram330_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a46592654265216586a4a964986495646154)) = box36647_15_gram332_run0 := by decide +kernel

private def box36647_15_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram332_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a465))).map Grid.toRows)
private def box36647_15_gram332_run8 : Option (Grid 11) := box36647_15_gram332_run8Rows.map Grid.ofRows
private theorem box36647_15_gram332_run8_eq : (box36647_15_gram332_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a465)) = box36647_15_gram332_run8 := by decide +kernel

private def box36647_15_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram332_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a06260528742))).map Grid.toRows)
private def box36647_15_gram332_run16 : Option (Grid 11) := box36647_15_gram332_run16Rows.map Grid.ofRows
private theorem box36647_15_gram332_run16_eq : (box36647_15_gram332_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a06260528742)) = box36647_15_gram332_run16 := by decide +kernel

private def box36647_15_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram332_run16.bind (run row36647Orientation.signs 2 0x40a990a8))).map Grid.toRows)
private def box36647_15_gram332_run24 : Option (Grid 11) := box36647_15_gram332_run24Rows.map Grid.ofRows
private theorem box36647_15_gram332_run24_eq : (box36647_15_gram332_run16.bind (run row36647Orientation.signs 2 0x40a990a8)) = box36647_15_gram332_run24 := by decide +kernel

private theorem box36647_15_gram332_run : box36647_15_gram330_right.bind (run row36647Orientation.signs 26 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a46592654265216586a4a964986495646154) = box36647_15_gram332_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a46592654265216586a4a964986495646154 box36647_15_gram332_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a465 box36647_15_gram332_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40a990a840a8a098a96498648073a06260528742 box36647_15_gram332_run16_eq (box36647_15_gram332_run24_eq)))

def box36647_15_gram332 : Tree 11 := .close 26 0x40a990a840a8a098a96498648073a06260528742704250424051502182a980a97495a46592654265216586a4a964986495646154
private theorem box36647_15_gram332_checked : box36647_15_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram330_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram332_run (by decide +kernel)

def box36647_15_gram330 : Tree 11 := .split 19 0x90a186a4a964925472549154a06260525042405150217495a4654265a1652165956461544251 4 6 (-194956254764688) box36647_15_gram331 box36647_15_gram332
private theorem box36647_15_gram330_checked : box36647_15_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram329_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram330_run box36647_15_gram330_left_eq box36647_15_gram330_right_eq box36647_15_gram331_checked box36647_15_gram332_checked

private def box36647_15_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram329_right.bind (run row36647Orientation.signs 8 0x90a186a4a964a0626052504240515021a46542652165915461544251))).map Grid.toRows)
private def box36647_15_gram333_run0 : Option (Grid 11) := box36647_15_gram333_run0Rows.map Grid.ofRows
private theorem box36647_15_gram333_run0_eq : (box36647_15_gram329_right.bind (run row36647Orientation.signs 8 0x90a186a4a964a0626052504240515021a46542652165915461544251)) = box36647_15_gram333_run0 := by decide +kernel

private def box36647_15_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram333_run0.bind (run row36647Orientation.signs 6 0x90a186a4a964a06260525042))).map Grid.toRows)
private def box36647_15_gram333_run8 : Option (Grid 11) := box36647_15_gram333_run8Rows.map Grid.ofRows
private theorem box36647_15_gram333_run8_eq : (box36647_15_gram333_run0.bind (run row36647Orientation.signs 6 0x90a186a4a964a06260525042)) = box36647_15_gram333_run8 := by decide +kernel

private theorem box36647_15_gram333_run : box36647_15_gram329_right.bind (run row36647Orientation.signs 14 0x90a186a4a964a0626052504240515021a46542652165915461544251) = box36647_15_gram333_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x90a186a4a964a0626052504240515021a46542652165915461544251 box36647_15_gram333_run0_eq (box36647_15_gram333_run8_eq)

private def box36647_15_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram333_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram333_left : Option (Grid 11) := box36647_15_gram333_leftRows.map Grid.ofRows
private theorem box36647_15_gram333_left_eq : splitChild? row36647Orientation.signs box36647_15_gram333_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram333_left := by decide +kernel

private def box36647_15_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram333_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram333_right : Option (Grid 11) := box36647_15_gram333_rightRows.map Grid.ofRows
private theorem box36647_15_gram333_right_eq : splitChild? row36647Orientation.signs box36647_15_gram333_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram333_right := by decide +kernel

private def box36647_15_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram333_left.bind (run row36647Orientation.signs 8 0x2170712072107154705470838742405182a980a974959265a96498649564))).map Grid.toRows)
private def box36647_15_gram334_run0 : Option (Grid 11) := box36647_15_gram334_run0Rows.map Grid.ofRows
private theorem box36647_15_gram334_run0_eq : (box36647_15_gram333_left.bind (run row36647Orientation.signs 8 0x2170712072107154705470838742405182a980a974959265a96498649564)) = box36647_15_gram334_run0 := by decide +kernel

private def box36647_15_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram334_run0.bind (run row36647Orientation.signs 7 0x2170712072107154705470838742))).map Grid.toRows)
private def box36647_15_gram334_run8 : Option (Grid 11) := box36647_15_gram334_run8Rows.map Grid.ofRows
private theorem box36647_15_gram334_run8_eq : (box36647_15_gram334_run0.bind (run row36647Orientation.signs 7 0x2170712072107154705470838742)) = box36647_15_gram334_run8 := by decide +kernel

private theorem box36647_15_gram334_run : box36647_15_gram333_left.bind (run row36647Orientation.signs 15 0x2170712072107154705470838742405182a980a974959265a96498649564) = box36647_15_gram334_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x2170712072107154705470838742405182a980a974959265a96498649564 box36647_15_gram334_run0_eq (box36647_15_gram334_run8_eq)

def box36647_15_gram334 : Tree 11 := .close 15 0x2170712072107154705470838742405182a980a974959265a96498649564
private theorem box36647_15_gram334_checked : box36647_15_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram333_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram334_run (by decide +kernel)

private def box36647_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram333_right.bind (run row36647Orientation.signs 8 0x40a8a098807387427042405182a980a97495a46592654265a96498649564))).map Grid.toRows)
private def box36647_15_gram335_run0 : Option (Grid 11) := box36647_15_gram335_run0Rows.map Grid.ofRows
private theorem box36647_15_gram335_run0_eq : (box36647_15_gram333_right.bind (run row36647Orientation.signs 8 0x40a8a098807387427042405182a980a97495a46592654265a96498649564)) = box36647_15_gram335_run0 := by decide +kernel

private def box36647_15_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram335_run0.bind (run row36647Orientation.signs 7 0x40a8a098807387427042405182a9))).map Grid.toRows)
private def box36647_15_gram335_run8 : Option (Grid 11) := box36647_15_gram335_run8Rows.map Grid.ofRows
private theorem box36647_15_gram335_run8_eq : (box36647_15_gram335_run0.bind (run row36647Orientation.signs 7 0x40a8a098807387427042405182a9)) = box36647_15_gram335_run8 := by decide +kernel

private theorem box36647_15_gram335_run : box36647_15_gram333_right.bind (run row36647Orientation.signs 15 0x40a8a098807387427042405182a980a97495a46592654265a96498649564) = box36647_15_gram335_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40a8a098807387427042405182a980a97495a46592654265a96498649564 box36647_15_gram335_run0_eq (box36647_15_gram335_run8_eq)

def box36647_15_gram335 : Tree 11 := .close 15 0x40a8a098807387427042405182a980a97495a46592654265a96498649564
private theorem box36647_15_gram335_checked : box36647_15_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram333_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram335_run (by decide +kernel)

def box36647_15_gram333 : Tree 11 := .split 14 0x90a186a4a964a0626052504240515021a46542652165915461544251 4 6 (-194956254764688) box36647_15_gram334 box36647_15_gram335
private theorem box36647_15_gram333_checked : box36647_15_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram329_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram333_run box36647_15_gram333_left_eq box36647_15_gram333_right_eq box36647_15_gram334_checked box36647_15_gram335_checked

def box36647_15_gram329 : Tree 11 := .split 4 0x90515021a2659564 4 5 (84448490776068) box36647_15_gram330 box36647_15_gram333
private theorem box36647_15_gram329_checked : box36647_15_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram328_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram329_run box36647_15_gram329_left_eq box36647_15_gram329_right_eq box36647_15_gram330_checked box36647_15_gram333_checked

private def box36647_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram328_right.bind (run row36647Orientation.signs 8 0x9051504250217495a2654265716595646152))).map Grid.toRows)
private def box36647_15_gram336_run0 : Option (Grid 11) := box36647_15_gram336_run0Rows.map Grid.ofRows
private theorem box36647_15_gram336_run0_eq : (box36647_15_gram328_right.bind (run row36647Orientation.signs 8 0x9051504250217495a2654265716595646152)) = box36647_15_gram336_run0 := by decide +kernel

private def box36647_15_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram336_run0.bind (run row36647Orientation.signs 1 0x9051))).map Grid.toRows)
private def box36647_15_gram336_run8 : Option (Grid 11) := box36647_15_gram336_run8Rows.map Grid.ofRows
private theorem box36647_15_gram336_run8_eq : (box36647_15_gram336_run0.bind (run row36647Orientation.signs 1 0x9051)) = box36647_15_gram336_run8 := by decide +kernel

private theorem box36647_15_gram336_run : box36647_15_gram328_right.bind (run row36647Orientation.signs 9 0x9051504250217495a2654265716595646152) = box36647_15_gram336_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x9051504250217495a2654265716595646152 box36647_15_gram336_run0_eq (box36647_15_gram336_run8_eq)

private def box36647_15_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram336_run8 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram336_left : Option (Grid 11) := box36647_15_gram336_leftRows.map Grid.ofRows
private theorem box36647_15_gram336_left_eq : splitChild? row36647Orientation.signs box36647_15_gram336_run8 0 0 4 5 (84448490776068) false = box36647_15_gram336_left := by decide +kernel

private def box36647_15_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram336_run8 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram336_right : Option (Grid 11) := box36647_15_gram336_rightRows.map Grid.ofRows
private theorem box36647_15_gram336_right_eq : splitChild? row36647Orientation.signs box36647_15_gram336_run8 0 0 4 5 (84448490776068) true = box36647_15_gram336_right := by decide +kernel

private def box36647_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram336_left.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_15_gram337_run0 : Option (Grid 11) := box36647_15_gram337_run0Rows.map Grid.ofRows
private theorem box36647_15_gram337_run0_eq : (box36647_15_gram336_left.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251)) = box36647_15_gram337_run0 := by decide +kernel

private def box36647_15_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram337_run0.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a062a0526052504240515021))).map Grid.toRows)
private def box36647_15_gram337_run8 : Option (Grid 11) := box36647_15_gram337_run8Rows.map Grid.ofRows
private theorem box36647_15_gram337_run8_eq : (box36647_15_gram337_run0.bind (run row36647Orientation.signs 8 0x90a186a4a964925472549154a062a0526052504240515021)) = box36647_15_gram337_run8 := by decide +kernel

private def box36647_15_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram337_run8.bind (run row36647Orientation.signs 4 0x90a186a4a9649254))).map Grid.toRows)
private def box36647_15_gram337_run16 : Option (Grid 11) := box36647_15_gram337_run16Rows.map Grid.ofRows
private theorem box36647_15_gram337_run16_eq : (box36647_15_gram337_run8.bind (run row36647Orientation.signs 4 0x90a186a4a9649254)) = box36647_15_gram337_run16 := by decide +kernel

private theorem box36647_15_gram337_run : box36647_15_gram336_left.bind (run row36647Orientation.signs 20 0x90a186a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251) = box36647_15_gram337_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x90a186a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251 box36647_15_gram337_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x90a186a4a964925472549154a062a0526052504240515021 box36647_15_gram337_run8_eq (box36647_15_gram337_run16_eq))

private def box36647_15_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram337_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram337_left : Option (Grid 11) := box36647_15_gram337_leftRows.map Grid.ofRows
private theorem box36647_15_gram337_left_eq : splitChild? row36647Orientation.signs box36647_15_gram337_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram337_left := by decide +kernel

private def box36647_15_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram337_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram337_right : Option (Grid 11) := box36647_15_gram337_rightRows.map Grid.ofRows
private theorem box36647_15_gram337_right_eq : splitChild? row36647Orientation.signs box36647_15_gram337_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram337_right := by decide +kernel

private def box36647_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram337_left.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a67495a46521658694a964986495646154))).map Grid.toRows)
private def box36647_15_gram338_run0 : Option (Grid 11) := box36647_15_gram338_run0Rows.map Grid.ofRows
private theorem box36647_15_gram338_run0_eq : (box36647_15_gram337_left.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a67495a46521658694a964986495646154)) = box36647_15_gram338_run0 := by decide +kernel

private def box36647_15_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram338_run0.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a6))).map Grid.toRows)
private def box36647_15_gram338_run8 : Option (Grid 11) := box36647_15_gram338_run8Rows.map Grid.ofRows
private theorem box36647_15_gram338_run8_eq : (box36647_15_gram338_run0.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a6)) = box36647_15_gram338_run8 := by decide +kernel

private def box36647_15_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram338_run8.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5a765a964986476549254715490547054))).map Grid.toRows)
private def box36647_15_gram338_run16 : Option (Grid 11) := box36647_15_gram338_run16Rows.map Grid.ofRows
private theorem box36647_15_gram338_run16_eq : (box36647_15_gram338_run8.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5a765a964986476549254715490547054)) = box36647_15_gram338_run16 := by decide +kernel

private def box36647_15_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram338_run16.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5))).map Grid.toRows)
private def box36647_15_gram338_run24 : Option (Grid 11) := box36647_15_gram338_run24Rows.map Grid.ofRows
private theorem box36647_15_gram338_run24_eq : (box36647_15_gram338_run16.bind (run row36647Orientation.signs 8 0x807380728742704240717451712082a980a972a5)) = box36647_15_gram338_run24 := by decide +kernel

private def box36647_15_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram338_run24.bind (run row36647Orientation.signs 2 0x80738072))).map Grid.toRows)
private def box36647_15_gram338_run32 : Option (Grid 11) := box36647_15_gram338_run32Rows.map Grid.ofRows
private theorem box36647_15_gram338_run32_eq : (box36647_15_gram338_run24.bind (run row36647Orientation.signs 2 0x80738072)) = box36647_15_gram338_run32 := by decide +kernel

private theorem box36647_15_gram338_run : box36647_15_gram337_left.bind (run row36647Orientation.signs 34 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a67495a46521658694a964986495646154) = box36647_15_gram338_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a67495a46521658694a964986495646154 box36647_15_gram338_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a6 box36647_15_gram338_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x807380728742704240717451712082a980a972a5a765a964986476549254715490547054 box36647_15_gram338_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x807380728742704240717451712082a980a972a5 box36647_15_gram338_run24_eq (box36647_15_gram338_run32_eq))))

def box36647_15_gram338 : Tree 11 := .close 34 0x807380728742704240717451712082a980a972a5a765a9649864765492547154905470547083a74287424051502182a980a942a67495a46521658694a964986495646154
private theorem box36647_15_gram338_checked : box36647_15_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram337_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram338_run (by decide +kernel)

private def box36647_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram337_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0528742704250424051502182a980a942a67495a4652165a964986495646154))).map Grid.toRows)
private def box36647_15_gram339_run0 : Option (Grid 11) := box36647_15_gram339_run0Rows.map Grid.ofRows
private theorem box36647_15_gram339_run0_eq : (box36647_15_gram337_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0528742704250424051502182a980a942a67495a4652165a964986495646154)) = box36647_15_gram339_run0 := by decide +kernel

private def box36647_15_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram339_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0528742704250424051502182a980a9))).map Grid.toRows)
private def box36647_15_gram339_run8 : Option (Grid 11) := box36647_15_gram339_run8Rows.map Grid.ofRows
private theorem box36647_15_gram339_run8_eq : (box36647_15_gram339_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0988073a0528742704250424051502182a980a9)) = box36647_15_gram339_run8 := by decide +kernel

private def box36647_15_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram339_run8.bind (run row36647Orientation.signs 5 0x40a990a840a8a0988073))).map Grid.toRows)
private def box36647_15_gram339_run16 : Option (Grid 11) := box36647_15_gram339_run16Rows.map Grid.ofRows
private theorem box36647_15_gram339_run16_eq : (box36647_15_gram339_run8.bind (run row36647Orientation.signs 5 0x40a990a840a8a0988073)) = box36647_15_gram339_run16 := by decide +kernel

private theorem box36647_15_gram339_run : box36647_15_gram337_right.bind (run row36647Orientation.signs 21 0x40a990a840a8a0988073a0528742704250424051502182a980a942a67495a4652165a964986495646154) = box36647_15_gram339_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a990a840a8a0988073a0528742704250424051502182a980a942a67495a4652165a964986495646154 box36647_15_gram339_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a990a840a8a0988073a0528742704250424051502182a980a9 box36647_15_gram339_run8_eq (box36647_15_gram339_run16_eq))

def box36647_15_gram339 : Tree 11 := .close 21 0x40a990a840a8a0988073a0528742704250424051502182a980a942a67495a4652165a964986495646154
private theorem box36647_15_gram339_checked : box36647_15_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram337_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram339_run (by decide +kernel)

def box36647_15_gram337 : Tree 11 := .split 20 0x90a186a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251 4 6 (-194956254764688) box36647_15_gram338 box36647_15_gram339
private theorem box36647_15_gram337_checked : box36647_15_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram336_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram337_run box36647_15_gram337_left_eq box36647_15_gram337_right_eq box36647_15_gram338_checked box36647_15_gram339_checked

private def box36647_15_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram336_right.bind (run row36647Orientation.signs 8 0x72a5a76590a1a7917691a96186a4a96491547154a062a05260525042405150217495a465426521659564765461544251))).map Grid.toRows)
private def box36647_15_gram340_run0 : Option (Grid 11) := box36647_15_gram340_run0Rows.map Grid.ofRows
private theorem box36647_15_gram340_run0_eq : (box36647_15_gram336_right.bind (run row36647Orientation.signs 8 0x72a5a76590a1a7917691a96186a4a96491547154a062a05260525042405150217495a465426521659564765461544251)) = box36647_15_gram340_run0 := by decide +kernel

private def box36647_15_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram340_run0.bind (run row36647Orientation.signs 8 0x72a5a76590a1a7917691a96186a4a96491547154a062a0526052504240515021))).map Grid.toRows)
private def box36647_15_gram340_run8 : Option (Grid 11) := box36647_15_gram340_run8Rows.map Grid.ofRows
private theorem box36647_15_gram340_run8_eq : (box36647_15_gram340_run0.bind (run row36647Orientation.signs 8 0x72a5a76590a1a7917691a96186a4a96491547154a062a0526052504240515021)) = box36647_15_gram340_run8 := by decide +kernel

private def box36647_15_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram340_run8.bind (run row36647Orientation.signs 8 0x72a5a76590a1a7917691a96186a4a964))).map Grid.toRows)
private def box36647_15_gram340_run16 : Option (Grid 11) := box36647_15_gram340_run16Rows.map Grid.ofRows
private theorem box36647_15_gram340_run16_eq : (box36647_15_gram340_run8.bind (run row36647Orientation.signs 8 0x72a5a76590a1a7917691a96186a4a964)) = box36647_15_gram340_run16 := by decide +kernel

private theorem box36647_15_gram340_run : box36647_15_gram336_right.bind (run row36647Orientation.signs 24 0x72a5a76590a1a7917691a96186a4a96491547154a062a05260525042405150217495a465426521659564765461544251) = box36647_15_gram340_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x72a5a76590a1a7917691a96186a4a96491547154a062a05260525042405150217495a465426521659564765461544251 box36647_15_gram340_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x72a5a76590a1a7917691a96186a4a96491547154a062a0526052504240515021 box36647_15_gram340_run8_eq (box36647_15_gram340_run16_eq))

private def box36647_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram340_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram340_left : Option (Grid 11) := box36647_15_gram340_leftRows.map Grid.ofRows
private theorem box36647_15_gram340_left_eq : splitChild? row36647Orientation.signs box36647_15_gram340_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram340_left := by decide +kernel

private def box36647_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram340_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram340_right : Option (Grid 11) := box36647_15_gram340_rightRows.map Grid.ofRows
private theorem box36647_15_gram340_right_eq : splitChild? row36647Orientation.signs box36647_15_gram340_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram340_right := by decide +kernel

private def box36647_15_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram340_left.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495a465a16586a48694a964986495646154))).map Grid.toRows)
private def box36647_15_gram341_run0 : Option (Grid 11) := box36647_15_gram341_run0Rows.map Grid.ofRows
private theorem box36647_15_gram341_run0_eq : (box36647_15_gram340_left.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495a465a16586a48694a964986495646154)) = box36647_15_gram341_run0 := by decide +kernel

private def box36647_15_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram341_run0.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495))).map Grid.toRows)
private def box36647_15_gram341_run8 : Option (Grid 11) := box36647_15_gram341_run8Rows.map Grid.ofRows
private theorem box36647_15_gram341_run8_eq : (box36647_15_gram341_run0.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495)) = box36647_15_gram341_run8 := by decide +kernel

private def box36647_15_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram341_run8.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a96498649154715470838073))).map Grid.toRows)
private def box36647_15_gram341_run16 : Option (Grid 11) := box36647_15_gram341_run16Rows.map Grid.ofRows
private theorem box36647_15_gram341_run16_eq : (box36647_15_gram341_run8.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a96498649154715470838073)) = box36647_15_gram341_run16 := by decide +kernel

private def box36647_15_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram341_run16.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8))).map Grid.toRows)
private def box36647_15_gram341_run24 : Option (Grid 11) := box36647_15_gram341_run24Rows.map Grid.ofRows
private theorem box36647_15_gram341_run24_eq : (box36647_15_gram341_run16.bind (run row36647Orientation.signs 8 0x6075708360725062874260a1769174517120821081a980a990a8)) = box36647_15_gram341_run24 := by decide +kernel

private def box36647_15_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram341_run24.bind (run row36647Orientation.signs 5 0x60757083607250628742))).map Grid.toRows)
private def box36647_15_gram341_run32 : Option (Grid 11) := box36647_15_gram341_run32Rows.map Grid.ofRows
private theorem box36647_15_gram341_run32_eq : (box36647_15_gram341_run24.bind (run row36647Orientation.signs 5 0x60757083607250628742)) = box36647_15_gram341_run32 := by decide +kernel

private theorem box36647_15_gram341_run : box36647_15_gram340_left.bind (run row36647Orientation.signs 37 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495a465a16586a48694a964986495646154) = box36647_15_gram341_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495a465a16586a48694a964986495646154 box36647_15_gram341_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495 box36647_15_gram341_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a96498649154715470838073 box36647_15_gram341_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x6075708360725062874260a1769174517120821081a980a990a8 box36647_15_gram341_run24_eq (box36647_15_gram341_run32_eq))))

def box36647_15_gram341 : Tree 11 := .close 37 0x6075708360725062874260a1769174517120821081a980a990a8a098a084a964986491547154708380738742704290a1405180a982a642a67495a465a16586a48694a964986495646154
private theorem box36647_15_gram341_checked : box36647_15_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram340_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram341_run (by decide +kernel)

private def box36647_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram340_right.bind (run row36647Orientation.signs 8 0x40a88073a052874270425042405182a980a942a67495a465a96498649564))).map Grid.toRows)
private def box36647_15_gram342_run0 : Option (Grid 11) := box36647_15_gram342_run0Rows.map Grid.ofRows
private theorem box36647_15_gram342_run0_eq : (box36647_15_gram340_right.bind (run row36647Orientation.signs 8 0x40a88073a052874270425042405182a980a942a67495a465a96498649564)) = box36647_15_gram342_run0 := by decide +kernel

private def box36647_15_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram342_run0.bind (run row36647Orientation.signs 7 0x40a88073a0528742704250424051))).map Grid.toRows)
private def box36647_15_gram342_run8 : Option (Grid 11) := box36647_15_gram342_run8Rows.map Grid.ofRows
private theorem box36647_15_gram342_run8_eq : (box36647_15_gram342_run0.bind (run row36647Orientation.signs 7 0x40a88073a0528742704250424051)) = box36647_15_gram342_run8 := by decide +kernel

private theorem box36647_15_gram342_run : box36647_15_gram340_right.bind (run row36647Orientation.signs 15 0x40a88073a052874270425042405182a980a942a67495a465a96498649564) = box36647_15_gram342_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40a88073a052874270425042405182a980a942a67495a465a96498649564 box36647_15_gram342_run0_eq (box36647_15_gram342_run8_eq)

def box36647_15_gram342 : Tree 11 := .close 15 0x40a88073a052874270425042405182a980a942a67495a465a96498649564
private theorem box36647_15_gram342_checked : box36647_15_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram340_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram342_run (by decide +kernel)

def box36647_15_gram340 : Tree 11 := .split 24 0x72a5a76590a1a7917691a96186a4a96491547154a062a05260525042405150217495a465426521659564765461544251 4 6 (-194956254764688) box36647_15_gram341 box36647_15_gram342
private theorem box36647_15_gram340_checked : box36647_15_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram336_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram340_run box36647_15_gram340_left_eq box36647_15_gram340_right_eq box36647_15_gram341_checked box36647_15_gram342_checked

def box36647_15_gram336 : Tree 11 := .split 9 0x9051504250217495a2654265716595646152 4 5 (84448490776068) box36647_15_gram337 box36647_15_gram340
private theorem box36647_15_gram336_checked : box36647_15_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram328_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram336_run box36647_15_gram336_left_eq box36647_15_gram336_right_eq box36647_15_gram337_checked box36647_15_gram340_checked

def box36647_15_gram328 : Tree 11 := .split 1 0x8694 5 6 (66030530111298) box36647_15_gram329 box36647_15_gram336
private theorem box36647_15_gram328_checked : box36647_15_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram327_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram328_run box36647_15_gram328_left_eq box36647_15_gram328_right_eq box36647_15_gram329_checked box36647_15_gram336_checked

private def box36647_15_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram327_right.bind (run row36647Orientation.signs 5 0x90515042405150219564))).map Grid.toRows)
private def box36647_15_gram343_run0 : Option (Grid 11) := box36647_15_gram343_run0Rows.map Grid.ofRows
private theorem box36647_15_gram343_run0_eq : (box36647_15_gram327_right.bind (run row36647Orientation.signs 5 0x90515042405150219564)) = box36647_15_gram343_run0 := by decide +kernel

private theorem box36647_15_gram343_run : box36647_15_gram327_right.bind (run row36647Orientation.signs 5 0x90515042405150219564) = box36647_15_gram343_run0 :=
  box36647_15_gram343_run0_eq

private def box36647_15_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram343_run0 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram343_left : Option (Grid 11) := box36647_15_gram343_leftRows.map Grid.ofRows
private theorem box36647_15_gram343_left_eq : splitChild? row36647Orientation.signs box36647_15_gram343_run0 0 0 5 6 (66030530111298) false = box36647_15_gram343_left := by decide +kernel

private def box36647_15_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram343_run0 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram343_right : Option (Grid 11) := box36647_15_gram343_rightRows.map Grid.ofRows
private theorem box36647_15_gram343_right_eq : splitChild? row36647Orientation.signs box36647_15_gram343_run0 0 0 5 6 (66030530111298) true = box36647_15_gram343_right := by decide +kernel

private def box36647_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram343_left.bind (run row36647Orientation.signs 8 0x986490a186a4a96492549154a0525021a465a2654265216595646154))).map Grid.toRows)
private def box36647_15_gram344_run0 : Option (Grid 11) := box36647_15_gram344_run0Rows.map Grid.ofRows
private theorem box36647_15_gram344_run0_eq : (box36647_15_gram343_left.bind (run row36647Orientation.signs 8 0x986490a186a4a96492549154a0525021a465a2654265216595646154)) = box36647_15_gram344_run0 := by decide +kernel

private def box36647_15_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram344_run0.bind (run row36647Orientation.signs 6 0x986490a186a4a96492549154))).map Grid.toRows)
private def box36647_15_gram344_run8 : Option (Grid 11) := box36647_15_gram344_run8Rows.map Grid.ofRows
private theorem box36647_15_gram344_run8_eq : (box36647_15_gram344_run0.bind (run row36647Orientation.signs 6 0x986490a186a4a96492549154)) = box36647_15_gram344_run8 := by decide +kernel

private theorem box36647_15_gram344_run : box36647_15_gram343_left.bind (run row36647Orientation.signs 14 0x986490a186a4a96492549154a0525021a465a2654265216595646154) = box36647_15_gram344_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x986490a186a4a96492549154a0525021a465a2654265216595646154 box36647_15_gram344_run0_eq (box36647_15_gram344_run8_eq)

private def box36647_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram344_run8 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram344_left : Option (Grid 11) := box36647_15_gram344_leftRows.map Grid.ofRows
private theorem box36647_15_gram344_left_eq : splitChild? row36647Orientation.signs box36647_15_gram344_run8 0 0 4 5 (84448490776068) false = box36647_15_gram344_left := by decide +kernel

private def box36647_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram344_run8 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram344_right : Option (Grid 11) := box36647_15_gram344_rightRows.map Grid.ofRows
private theorem box36647_15_gram344_right_eq : splitChild? row36647Orientation.signs box36647_15_gram344_run8 0 0 4 5 (84448490776068) true = box36647_15_gram344_right := by decide +kernel

private def box36647_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram344_left.bind (run row36647Orientation.signs 8 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254915461547492a0626052504242514051))).map Grid.toRows)
private def box36647_15_gram345_run0 : Option (Grid 11) := box36647_15_gram345_run0Rows.map Grid.ofRows
private theorem box36647_15_gram345_run0_eq : (box36647_15_gram344_left.bind (run row36647Orientation.signs 8 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254915461547492a0626052504242514051)) = box36647_15_gram345_run0 := by decide +kernel

private def box36647_15_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram345_run0.bind (run row36647Orientation.signs 8 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254))).map Grid.toRows)
private def box36647_15_gram345_run8 : Option (Grid 11) := box36647_15_gram345_run8Rows.map Grid.ofRows
private theorem box36647_15_gram345_run8_eq : (box36647_15_gram345_run0.bind (run row36647Orientation.signs 8 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254)) = box36647_15_gram345_run8 := by decide +kernel

private def box36647_15_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram345_run8.bind (run row36647Orientation.signs 8 0x804181a940a88073a062605298428742704250424051502182a9))).map Grid.toRows)
private def box36647_15_gram345_run16 : Option (Grid 11) := box36647_15_gram345_run16Rows.map Grid.ofRows
private theorem box36647_15_gram345_run16_eq : (box36647_15_gram345_run8.bind (run row36647Orientation.signs 8 0x804181a940a88073a062605298428742704250424051502182a9)) = box36647_15_gram345_run16 := by decide +kernel

private def box36647_15_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram345_run16.bind (run row36647Orientation.signs 5 0x804181a940a88073a062))).map Grid.toRows)
private def box36647_15_gram345_run24 : Option (Grid 11) := box36647_15_gram345_run24Rows.map Grid.ofRows
private theorem box36647_15_gram345_run24_eq : (box36647_15_gram345_run16.bind (run row36647Orientation.signs 5 0x804181a940a88073a062)) = box36647_15_gram345_run24 := by decide +kernel

private theorem box36647_15_gram345_run : box36647_15_gram344_left.bind (run row36647Orientation.signs 29 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254915461547492a0626052504242514051) = box36647_15_gram345_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254915461547492a0626052504242514051 box36647_15_gram345_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254 box36647_15_gram345_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x804181a940a88073a062605298428742704250424051502182a9 box36647_15_gram345_run16_eq (box36647_15_gram345_run24_eq)))

def box36647_15_gram345 : Tree 11 := .close 29 0x804181a940a88073a062605298428742704250424051502182a980a97495a46542652165956492547254915461547492a0626052504242514051
private theorem box36647_15_gram345_checked : box36647_15_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram344_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram345_run (by decide +kernel)

private def box36647_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram344_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a980a97495a4654265216595649254725461547492a052504242514051))).map Grid.toRows)
private def box36647_15_gram346_run0 : Option (Grid 11) := box36647_15_gram346_run0Rows.map Grid.ofRows
private theorem box36647_15_gram346_run0_eq : (box36647_15_gram344_right.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a980a97495a4654265216595649254725461547492a052504242514051)) = box36647_15_gram346_run0 := by decide +kernel

private def box36647_15_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram346_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a980a97495a465426521659564))).map Grid.toRows)
private def box36647_15_gram346_run8 : Option (Grid 11) := box36647_15_gram346_run8Rows.map Grid.ofRows
private theorem box36647_15_gram346_run8_eq : (box36647_15_gram346_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051502182a980a97495a465426521659564)) = box36647_15_gram346_run8 := by decide +kernel

private def box36647_15_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram346_run8.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051))).map Grid.toRows)
private def box36647_15_gram346_run16 : Option (Grid 11) := box36647_15_gram346_run16Rows.map Grid.ofRows
private theorem box36647_15_gram346_run16_eq : (box36647_15_gram346_run8.bind (run row36647Orientation.signs 8 0x40a880a4a0848073a06260528742704250424051)) = box36647_15_gram346_run16 := by decide +kernel

private def box36647_15_gram346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram346_run16.bind (run row36647Orientation.signs 2 0x40a880a4))).map Grid.toRows)
private def box36647_15_gram346_run24 : Option (Grid 11) := box36647_15_gram346_run24Rows.map Grid.ofRows
private theorem box36647_15_gram346_run24_eq : (box36647_15_gram346_run16.bind (run row36647Orientation.signs 2 0x40a880a4)) = box36647_15_gram346_run24 := by decide +kernel

private theorem box36647_15_gram346_run : box36647_15_gram344_right.bind (run row36647Orientation.signs 26 0x40a880a4a0848073a06260528742704250424051502182a980a97495a4654265216595649254725461547492a052504242514051) = box36647_15_gram346_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40a880a4a0848073a06260528742704250424051502182a980a97495a4654265216595649254725461547492a052504242514051 box36647_15_gram346_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40a880a4a0848073a06260528742704250424051502182a980a97495a465426521659564 box36647_15_gram346_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40a880a4a0848073a06260528742704250424051 box36647_15_gram346_run16_eq (box36647_15_gram346_run24_eq)))

def box36647_15_gram346 : Tree 11 := .close 26 0x40a880a4a0848073a06260528742704250424051502182a980a97495a4654265216595649254725461547492a052504242514051
private theorem box36647_15_gram346_checked : box36647_15_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram344_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram346_run (by decide +kernel)

def box36647_15_gram344 : Tree 11 := .split 14 0x986490a186a4a96492549154a0525021a465a2654265216595646154 4 5 (84448490776068) box36647_15_gram345 box36647_15_gram346
private theorem box36647_15_gram344_checked : box36647_15_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram343_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram344_run box36647_15_gram344_left_eq box36647_15_gram344_right_eq box36647_15_gram345_checked box36647_15_gram346_checked

private def box36647_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram343_right.bind (run row36647Orientation.signs 8 0x986486a4a96450217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram347_run0 : Option (Grid 11) := box36647_15_gram347_run0Rows.map Grid.ofRows
private theorem box36647_15_gram347_run0_eq : (box36647_15_gram343_right.bind (run row36647Orientation.signs 8 0x986486a4a96450217495a465a26542652165956461546152)) = box36647_15_gram347_run0 := by decide +kernel

private def box36647_15_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram347_run0.bind (run row36647Orientation.signs 4 0x986486a4a9645021))).map Grid.toRows)
private def box36647_15_gram347_run8 : Option (Grid 11) := box36647_15_gram347_run8Rows.map Grid.ofRows
private theorem box36647_15_gram347_run8_eq : (box36647_15_gram347_run0.bind (run row36647Orientation.signs 4 0x986486a4a9645021)) = box36647_15_gram347_run8 := by decide +kernel

private theorem box36647_15_gram347_run : box36647_15_gram343_right.bind (run row36647Orientation.signs 12 0x986486a4a96450217495a465a26542652165956461546152) = box36647_15_gram347_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x986486a4a96450217495a465a26542652165956461546152 box36647_15_gram347_run0_eq (box36647_15_gram347_run8_eq)

private def box36647_15_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram347_run8 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram347_left : Option (Grid 11) := box36647_15_gram347_leftRows.map Grid.ofRows
private theorem box36647_15_gram347_left_eq : splitChild? row36647Orientation.signs box36647_15_gram347_run8 0 0 4 5 (84448490776068) false = box36647_15_gram347_left := by decide +kernel

private def box36647_15_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram347_run8 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram347_right : Option (Grid 11) := box36647_15_gram347_rightRows.map Grid.ofRows
private theorem box36647_15_gram347_right_eq : splitChild? row36647Orientation.signs box36647_15_gram347_run8 0 0 4 5 (84448490776068) true = box36647_15_gram347_right := by decide +kernel

private def box36647_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram347_left.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a16521659564925472549154615442514051))).map Grid.toRows)
private def box36647_15_gram348_run0 : Option (Grid 11) := box36647_15_gram348_run0Rows.map Grid.ofRows
private theorem box36647_15_gram348_run0_eq : (box36647_15_gram347_left.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a16521659564925472549154615442514051)) = box36647_15_gram348_run0 := by decide +kernel

private def box36647_15_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram348_run0.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a165))).map Grid.toRows)
private def box36647_15_gram348_run8 : Option (Grid 11) := box36647_15_gram348_run8Rows.map Grid.ofRows
private theorem box36647_15_gram348_run8_eq : (box36647_15_gram348_run0.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a165)) = box36647_15_gram348_run8 := by decide +kernel

private def box36647_15_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram348_run8.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a084915490548073a062a45260529842874270424051))).map Grid.toRows)
private def box36647_15_gram348_run16 : Option (Grid 11) := box36647_15_gram348_run16Rows.map Grid.ofRows
private theorem box36647_15_gram348_run16_eq : (box36647_15_gram348_run8.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a084915490548073a062a45260529842874270424051)) = box36647_15_gram348_run16 := by decide +kernel

private def box36647_15_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram348_run16.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a08491549054))).map Grid.toRows)
private def box36647_15_gram348_run24 : Option (Grid 11) := box36647_15_gram348_run24Rows.map Grid.ofRows
private theorem box36647_15_gram348_run24_eq : (box36647_15_gram348_run16.bind (run row36647Orientation.signs 8 0x814081a980a990a840a880a4a08491549054)) = box36647_15_gram348_run24 := by decide +kernel

private def box36647_15_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram348_run24.bind (run row36647Orientation.signs 1 0x8140))).map Grid.toRows)
private def box36647_15_gram348_run32 : Option (Grid 11) := box36647_15_gram348_run32Rows.map Grid.ofRows
private theorem box36647_15_gram348_run32_eq : (box36647_15_gram348_run24.bind (run row36647Orientation.signs 1 0x8140)) = box36647_15_gram348_run32 := by decide +kernel

private theorem box36647_15_gram348_run : box36647_15_gram347_left.bind (run row36647Orientation.signs 33 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a16521659564925472549154615442514051) = box36647_15_gram348_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a16521659564925472549154615442514051 box36647_15_gram348_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a165 box36647_15_gram348_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x814081a980a990a840a880a4a084915490548073a062a45260529842874270424051 box36647_15_gram348_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x814081a980a990a840a880a4a08491549054 box36647_15_gram348_run24_eq (box36647_15_gram348_run32_eq))))

def box36647_15_gram348 : Tree 11 := .close 33 0x814081a980a990a840a880a4a084915490548073a062a452605298428742704240518041502182a981a97495a4654265a16521659564925472549154615442514051
private theorem box36647_15_gram348_checked : box36647_15_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram347_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram348_run (by decide +kernel)

private def box36647_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram347_right.bind (run row36647Orientation.signs 8 0x40a880a4a084807387427042405182a980a97495a46542659564925472549054a052504242514051))).map Grid.toRows)
private def box36647_15_gram349_run0 : Option (Grid 11) := box36647_15_gram349_run0Rows.map Grid.ofRows
private theorem box36647_15_gram349_run0_eq : (box36647_15_gram347_right.bind (run row36647Orientation.signs 8 0x40a880a4a084807387427042405182a980a97495a46542659564925472549054a052504242514051)) = box36647_15_gram349_run0 := by decide +kernel

private def box36647_15_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram349_run0.bind (run row36647Orientation.signs 8 0x40a880a4a084807387427042405182a980a97495a4654265))).map Grid.toRows)
private def box36647_15_gram349_run8 : Option (Grid 11) := box36647_15_gram349_run8Rows.map Grid.ofRows
private theorem box36647_15_gram349_run8_eq : (box36647_15_gram349_run0.bind (run row36647Orientation.signs 8 0x40a880a4a084807387427042405182a980a97495a4654265)) = box36647_15_gram349_run8 := by decide +kernel

private def box36647_15_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram349_run8.bind (run row36647Orientation.signs 4 0x40a880a4a0848073))).map Grid.toRows)
private def box36647_15_gram349_run16 : Option (Grid 11) := box36647_15_gram349_run16Rows.map Grid.ofRows
private theorem box36647_15_gram349_run16_eq : (box36647_15_gram349_run8.bind (run row36647Orientation.signs 4 0x40a880a4a0848073)) = box36647_15_gram349_run16 := by decide +kernel

private theorem box36647_15_gram349_run : box36647_15_gram347_right.bind (run row36647Orientation.signs 20 0x40a880a4a084807387427042405182a980a97495a46542659564925472549054a052504242514051) = box36647_15_gram349_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a880a4a084807387427042405182a980a97495a46542659564925472549054a052504242514051 box36647_15_gram349_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a880a4a084807387427042405182a980a97495a4654265 box36647_15_gram349_run8_eq (box36647_15_gram349_run16_eq))

def box36647_15_gram349 : Tree 11 := .close 20 0x40a880a4a084807387427042405182a980a97495a46542659564925472549054a052504242514051
private theorem box36647_15_gram349_checked : box36647_15_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram347_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram349_run (by decide +kernel)

def box36647_15_gram347 : Tree 11 := .split 12 0x986486a4a96450217495a465a26542652165956461546152 4 5 (84448490776068) box36647_15_gram348 box36647_15_gram349
private theorem box36647_15_gram347_checked : box36647_15_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram343_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram347_run box36647_15_gram347_left_eq box36647_15_gram347_right_eq box36647_15_gram348_checked box36647_15_gram349_checked

def box36647_15_gram343 : Tree 11 := .split 5 0x90515042405150219564 5 6 (66030530111298) box36647_15_gram344 box36647_15_gram347
private theorem box36647_15_gram343_checked : box36647_15_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram327_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram343_run box36647_15_gram343_left_eq box36647_15_gram343_right_eq box36647_15_gram344_checked box36647_15_gram347_checked

def box36647_15_gram327 : Tree 11 := .split 6 0x2154425121a6426561949154 4 6 (-188816934543098) box36647_15_gram328 box36647_15_gram343
theorem box36647_15_gram327_checked : box36647_15_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram326_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram327_run box36647_15_gram327_left_eq box36647_15_gram327_right_eq box36647_15_gram328_checked box36647_15_gram343_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
