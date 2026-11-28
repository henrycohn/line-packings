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
private def box36647_12_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram702_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box36647_12_gram703_run0 : Option (Grid 11) := box36647_12_gram703_run0Rows.map Grid.ofRows
private theorem box36647_12_gram703_run0_eq : (box36647_12_gram702_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_12_gram703_run0 := by decide +kernel

private theorem box36647_12_gram703_run : box36647_12_gram702_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_12_gram703_run0 :=
  box36647_12_gram703_run0_eq

private def box36647_12_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram703_run0 0 0 4 5 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram703_left : Option (Grid 11) := box36647_12_gram703_leftRows.map Grid.ofRows
private theorem box36647_12_gram703_left_eq : splitChild? row36647Orientation.signs box36647_12_gram703_run0 0 0 4 5 (112815980040712) false = box36647_12_gram703_left := by decide +kernel

private def box36647_12_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram703_run0 0 0 4 5 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram703_right : Option (Grid 11) := box36647_12_gram703_rightRows.map Grid.ofRows
private theorem box36647_12_gram703_right_eq : splitChild? row36647Orientation.signs box36647_12_gram703_run0 0 0 4 5 (112815980040712) true = box36647_12_gram703_right := by decide +kernel

private def box36647_12_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram703_left.bind (run row36647Orientation.signs 8 0x61524251905150212154425121a642656194a964915442a6a4659564))).map Grid.toRows)
private def box36647_12_gram704_run0 : Option (Grid 11) := box36647_12_gram704_run0Rows.map Grid.ofRows
private theorem box36647_12_gram704_run0_eq : (box36647_12_gram703_left.bind (run row36647Orientation.signs 8 0x61524251905150212154425121a642656194a964915442a6a4659564)) = box36647_12_gram704_run0 := by decide +kernel

private def box36647_12_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram704_run0.bind (run row36647Orientation.signs 6 0x615242519051502121544251))).map Grid.toRows)
private def box36647_12_gram704_run8 : Option (Grid 11) := box36647_12_gram704_run8Rows.map Grid.ofRows
private theorem box36647_12_gram704_run8_eq : (box36647_12_gram704_run0.bind (run row36647Orientation.signs 6 0x615242519051502121544251)) = box36647_12_gram704_run8 := by decide +kernel

private theorem box36647_12_gram704_run : box36647_12_gram703_left.bind (run row36647Orientation.signs 14 0x61524251905150212154425121a642656194a964915442a6a4659564) = box36647_12_gram704_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x61524251905150212154425121a642656194a964915442a6a4659564 box36647_12_gram704_run0_eq (box36647_12_gram704_run8_eq)

private def box36647_12_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram704_run8 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram704_left : Option (Grid 11) := box36647_12_gram704_leftRows.map Grid.ofRows
private theorem box36647_12_gram704_left_eq : splitChild? row36647Orientation.signs box36647_12_gram704_run8 0 0 4 6 (-187378836967209) false = box36647_12_gram704_left := by decide +kernel

private def box36647_12_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram704_run8 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram704_right : Option (Grid 11) := box36647_12_gram704_rightRows.map Grid.ofRows
private theorem box36647_12_gram704_right_eq : splitChild? row36647Orientation.signs box36647_12_gram704_run8 0 0 4 6 (-187378836967209) true = box36647_12_gram704_right := by decide +kernel

private def box36647_12_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram704_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram705_run0 : Option (Grid 11) := box36647_12_gram705_run0Rows.map Grid.ofRows
private theorem box36647_12_gram705_run0_eq : (box36647_12_gram704_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram705_run0 := by decide +kernel

private theorem box36647_12_gram705_run : box36647_12_gram704_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram705_run0 :=
  box36647_12_gram705_run0_eq

private def box36647_12_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram705_run0 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram705_left : Option (Grid 11) := box36647_12_gram705_leftRows.map Grid.ofRows
private theorem box36647_12_gram705_left_eq : splitChild? row36647Orientation.signs box36647_12_gram705_run0 0 0 5 6 (63107408756382) false = box36647_12_gram705_left := by decide +kernel

private def box36647_12_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram705_run0 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram705_right : Option (Grid 11) := box36647_12_gram705_rightRows.map Grid.ofRows
private theorem box36647_12_gram705_right_eq : splitChild? row36647Orientation.signs box36647_12_gram705_run0 0 0 5 6 (63107408756382) true = box36647_12_gram705_right := by decide +kernel

private def box36647_12_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram705_left.bind (run row36647Orientation.signs 8 0x82a992a6986490a1a96186a49154a0525042405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_12_gram706_run0 : Option (Grid 11) := box36647_12_gram706_run0Rows.map Grid.ofRows
private theorem box36647_12_gram706_run0_eq : (box36647_12_gram705_left.bind (run row36647Orientation.signs 8 0x82a992a6986490a1a96186a49154a0525042405150217495a465a2654265a1652165956461546152)) = box36647_12_gram706_run0 := by decide +kernel

private def box36647_12_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram706_run0.bind (run row36647Orientation.signs 8 0x82a992a6986490a1a96186a49154a0525042405150217495))).map Grid.toRows)
private def box36647_12_gram706_run8 : Option (Grid 11) := box36647_12_gram706_run8Rows.map Grid.ofRows
private theorem box36647_12_gram706_run8_eq : (box36647_12_gram706_run0.bind (run row36647Orientation.signs 8 0x82a992a6986490a1a96186a49154a0525042405150217495)) = box36647_12_gram706_run8 := by decide +kernel

private def box36647_12_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram706_run8.bind (run row36647Orientation.signs 4 0x82a992a6986490a1))).map Grid.toRows)
private def box36647_12_gram706_run16 : Option (Grid 11) := box36647_12_gram706_run16Rows.map Grid.ofRows
private theorem box36647_12_gram706_run16_eq : (box36647_12_gram706_run8.bind (run row36647Orientation.signs 4 0x82a992a6986490a1)) = box36647_12_gram706_run16 := by decide +kernel

private theorem box36647_12_gram706_run : box36647_12_gram705_left.bind (run row36647Orientation.signs 20 0x82a992a6986490a1a96186a49154a0525042405150217495a465a2654265a1652165956461546152) = box36647_12_gram706_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x82a992a6986490a1a96186a49154a0525042405150217495a465a2654265a1652165956461546152 box36647_12_gram706_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x82a992a6986490a1a96186a49154a0525042405150217495 box36647_12_gram706_run8_eq (box36647_12_gram706_run16_eq))

private def box36647_12_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram706_run16 0 0 4 5 (106602408630171) false).map Grid.toRows)
private def box36647_12_gram706_left : Option (Grid 11) := box36647_12_gram706_leftRows.map Grid.ofRows
private theorem box36647_12_gram706_left_eq : splitChild? row36647Orientation.signs box36647_12_gram706_run16 0 0 4 5 (106602408630171) false = box36647_12_gram706_left := by decide +kernel

private def box36647_12_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram706_run16 0 0 4 5 (106602408630171) true).map Grid.toRows)
private def box36647_12_gram706_right : Option (Grid 11) := box36647_12_gram706_rightRows.map Grid.ofRows
private theorem box36647_12_gram706_right_eq : splitChild? row36647Orientation.signs box36647_12_gram706_run16 0 0 4 5 (106602408630171) true = box36647_12_gram706_right := by decide +kernel

private def box36647_12_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram706_left.bind (run row36647Orientation.signs 8 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265216561547492a0626052504242514051))).map Grid.toRows)
private def box36647_12_gram707_run0 : Option (Grid 11) := box36647_12_gram707_run0Rows.map Grid.ofRows
private theorem box36647_12_gram707_run0_eq : (box36647_12_gram706_left.bind (run row36647Orientation.signs 8 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265216561547492a0626052504242514051)) = box36647_12_gram707_run0 := by decide +kernel

private def box36647_12_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram707_run0.bind (run row36647Orientation.signs 8 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265))).map Grid.toRows)
private def box36647_12_gram707_run8 : Option (Grid 11) := box36647_12_gram707_run8Rows.map Grid.ofRows
private theorem box36647_12_gram707_run8_eq : (box36647_12_gram707_run0.bind (run row36647Orientation.signs 8 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265)) = box36647_12_gram707_run8 := by decide +kernel

private def box36647_12_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram707_run8.bind (run row36647Orientation.signs 8 0x5042504140a880a4a0848073a0626052))).map Grid.toRows)
private def box36647_12_gram707_run16 : Option (Grid 11) := box36647_12_gram707_run16Rows.map Grid.ofRows
private theorem box36647_12_gram707_run16_eq : (box36647_12_gram707_run8.bind (run row36647Orientation.signs 8 0x5042504140a880a4a0848073a0626052)) = box36647_12_gram707_run16 := by decide +kernel

private theorem box36647_12_gram707_run : box36647_12_gram706_left.bind (run row36647Orientation.signs 24 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265216561547492a0626052504242514051) = box36647_12_gram707_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265216561547492a0626052504242514051 box36647_12_gram707_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265 box36647_12_gram707_run8_eq (box36647_12_gram707_run16_eq))

def box36647_12_gram707 : Tree 11 := .close 24 0x5042504140a880a4a0848073a06260528742704250424051502180a9a4654265216561547492a0626052504242514051
private theorem box36647_12_gram707_checked : box36647_12_gram707.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram706_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram707_run (by decide +kernel)

private def box36647_12_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram706_right.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a08480738742a0427042a961405150213120a4654265216591546154749250424251))).map Grid.toRows)
private def box36647_12_gram708_run0 : Option (Grid 11) := box36647_12_gram708_run0Rows.map Grid.ofRows
private theorem box36647_12_gram708_run0_eq : (box36647_12_gram706_right.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a08480738742a0427042a961405150213120a4654265216591546154749250424251)) = box36647_12_gram708_run0 := by decide +kernel

private def box36647_12_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram708_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a08480738742a0427042a961405150213120))).map Grid.toRows)
private def box36647_12_gram708_run8 : Option (Grid 11) := box36647_12_gram708_run8Rows.map Grid.ofRows
private theorem box36647_12_gram708_run8_eq : (box36647_12_gram708_run0.bind (run row36647Orientation.signs 8 0x87323240431082a940a8a08480738742a0427042a961405150213120)) = box36647_12_gram708_run8 := by decide +kernel

private def box36647_12_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram708_run8.bind (run row36647Orientation.signs 6 0x87323240431082a940a8a084))).map Grid.toRows)
private def box36647_12_gram708_run16 : Option (Grid 11) := box36647_12_gram708_run16Rows.map Grid.ofRows
private theorem box36647_12_gram708_run16_eq : (box36647_12_gram708_run8.bind (run row36647Orientation.signs 6 0x87323240431082a940a8a084)) = box36647_12_gram708_run16 := by decide +kernel

private theorem box36647_12_gram708_run : box36647_12_gram706_right.bind (run row36647Orientation.signs 22 0x87323240431082a940a8a08480738742a0427042a961405150213120a4654265216591546154749250424251) = box36647_12_gram708_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x87323240431082a940a8a08480738742a0427042a961405150213120a4654265216591546154749250424251 box36647_12_gram708_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x87323240431082a940a8a08480738742a0427042a961405150213120 box36647_12_gram708_run8_eq (box36647_12_gram708_run16_eq))

def box36647_12_gram708 : Tree 11 := .close 22 0x87323240431082a940a8a08480738742a0427042a961405150213120a4654265216591546154749250424251
private theorem box36647_12_gram708_checked : box36647_12_gram708.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram706_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram708_run (by decide +kernel)

def box36647_12_gram706 : Tree 11 := .split 20 0x82a992a6986490a1a96186a49154a0525042405150217495a465a2654265a1652165956461546152 4 5 (106602408630171) box36647_12_gram707 box36647_12_gram708
private theorem box36647_12_gram706_checked : box36647_12_gram706.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram705_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram706_run box36647_12_gram706_left_eq box36647_12_gram706_right_eq box36647_12_gram707_checked box36647_12_gram708_checked

private def box36647_12_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram705_right.bind (run row36647Orientation.signs 8 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a67495a265426521659864956461546152))).map Grid.toRows)
private def box36647_12_gram709_run0 : Option (Grid 11) := box36647_12_gram709_run0Rows.map Grid.ofRows
private theorem box36647_12_gram709_run0_eq : (box36647_12_gram705_right.bind (run row36647Orientation.signs 8 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a67495a265426521659864956461546152)) = box36647_12_gram709_run0 := by decide +kernel

private def box36647_12_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram709_run0.bind (run row36647Orientation.signs 8 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a6))).map Grid.toRows)
private def box36647_12_gram709_run8 : Option (Grid 11) := box36647_12_gram709_run8Rows.map Grid.ofRows
private theorem box36647_12_gram709_run8_eq : (box36647_12_gram709_run0.bind (run row36647Orientation.signs 8 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a6)) = box36647_12_gram709_run8 := by decide +kernel

private def box36647_12_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram709_run8.bind (run row36647Orientation.signs 8 0x76917165769171657492769192a672a5a7657165a7917691a9617654))).map Grid.toRows)
private def box36647_12_gram709_run16 : Option (Grid 11) := box36647_12_gram709_run16Rows.map Grid.ofRows
private theorem box36647_12_gram709_run16_eq : (box36647_12_gram709_run8.bind (run row36647Orientation.signs 8 0x76917165769171657492769192a672a5a7657165a7917691a9617654)) = box36647_12_gram709_run16 := by decide +kernel

private def box36647_12_gram709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram709_run16.bind (run row36647Orientation.signs 6 0x769171657691716574927691))).map Grid.toRows)
private def box36647_12_gram709_run24 : Option (Grid 11) := box36647_12_gram709_run24Rows.map Grid.ofRows
private theorem box36647_12_gram709_run24_eq : (box36647_12_gram709_run16.bind (run row36647Orientation.signs 6 0x769171657691716574927691)) = box36647_12_gram709_run24 := by decide +kernel

private theorem box36647_12_gram709_run : box36647_12_gram705_right.bind (run row36647Orientation.signs 30 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a67495a265426521659864956461546152) = box36647_12_gram709_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a67495a265426521659864956461546152 box36647_12_gram709_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a6 box36647_12_gram709_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x76917165769171657492769192a672a5a7657165a7917691a9617654 box36647_12_gram709_run16_eq (box36647_12_gram709_run24_eq)))

private def box36647_12_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram709_run24 0 0 5 6 (69320980166923) false).map Grid.toRows)
private def box36647_12_gram709_left : Option (Grid 11) := box36647_12_gram709_leftRows.map Grid.ofRows
private theorem box36647_12_gram709_left_eq : splitChild? row36647Orientation.signs box36647_12_gram709_run24 0 0 5 6 (69320980166923) false = box36647_12_gram709_left := by decide +kernel

private def box36647_12_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram709_run24 0 0 5 6 (69320980166923) true).map Grid.toRows)
private def box36647_12_gram709_right : Option (Grid 11) := box36647_12_gram709_rightRows.map Grid.ofRows
private theorem box36647_12_gram709_right_eq : splitChild? row36647Orientation.signs box36647_12_gram709_run24 0 0 5 6 (69320980166923) true = box36647_12_gram709_right := by decide +kernel

private def box36647_12_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram709_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874240517021502182a9a4657465a2654265716521656154))).map Grid.toRows)
private def box36647_12_gram710_run0 : Option (Grid 11) := box36647_12_gram710_run0Rows.map Grid.ofRows
private theorem box36647_12_gram710_run0_eq : (box36647_12_gram709_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0626052874240517021502182a9a4657465a2654265716521656154)) = box36647_12_gram710_run0 := by decide +kernel

private def box36647_12_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram710_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a06260528742405170215021))).map Grid.toRows)
private def box36647_12_gram710_run8 : Option (Grid 11) := box36647_12_gram710_run8Rows.map Grid.ofRows
private theorem box36647_12_gram710_run8_eq : (box36647_12_gram710_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a06260528742405170215021)) = box36647_12_gram710_run8 := by decide +kernel

private def box36647_12_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram710_run8.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_12_gram710_run16 : Option (Grid 11) := box36647_12_gram710_run16Rows.map Grid.ofRows
private theorem box36647_12_gram710_run16_eq : (box36647_12_gram710_run8.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_12_gram710_run16 := by decide +kernel

private theorem box36647_12_gram710_run : box36647_12_gram709_left.bind (run row36647Orientation.signs 17 0x40a8a0848073a0626052874240517021502182a9a4657465a2654265716521656154) = box36647_12_gram710_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x40a8a0848073a0626052874240517021502182a9a4657465a2654265716521656154 box36647_12_gram710_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a0848073a06260528742405170215021 box36647_12_gram710_run8_eq (box36647_12_gram710_run16_eq))

def box36647_12_gram710 : Tree 11 := .close 17 0x40a8a0848073a0626052874240517021502182a9a4657465a2654265716521656154
private theorem box36647_12_gram710_checked : box36647_12_gram710.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram709_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram710_run (by decide +kernel)

private def box36647_12_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram709_right.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a2654265a165716521659864865461546152))).map Grid.toRows)
private def box36647_12_gram711_run0 : Option (Grid 11) := box36647_12_gram711_run0Rows.map Grid.ofRows
private theorem box36647_12_gram711_run0_eq : (box36647_12_gram709_right.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a2654265a165716521659864865461546152)) = box36647_12_gram711_run0 := by decide +kernel

private def box36647_12_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram711_run0.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a265))).map Grid.toRows)
private def box36647_12_gram711_run8 : Option (Grid 11) := box36647_12_gram711_run8Rows.map Grid.ofRows
private theorem box36647_12_gram711_run8_eq : (box36647_12_gram711_run0.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a265)) = box36647_12_gram711_run8 := by decide +kernel

private def box36647_12_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram711_run8.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041))).map Grid.toRows)
private def box36647_12_gram711_run16 : Option (Grid 11) := box36647_12_gram711_run16Rows.map Grid.ofRows
private theorem box36647_12_gram711_run16_eq : (box36647_12_gram711_run8.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041)) = box36647_12_gram711_run16 := by decide +kernel

private def box36647_12_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram711_run16.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084))).map Grid.toRows)
private def box36647_12_gram711_run24 : Option (Grid 11) := box36647_12_gram711_run24Rows.map Grid.ofRows
private theorem box36647_12_gram711_run24_eq : (box36647_12_gram711_run16.bind (run row36647Orientation.signs 8 0x807387428042704240a1a480821080a9a084)) = box36647_12_gram711_run24 := by decide +kernel

private def box36647_12_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram711_run24.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_12_gram711_run32 : Option (Grid 11) := box36647_12_gram711_run32Rows.map Grid.ofRows
private theorem box36647_12_gram711_run32_eq : (box36647_12_gram711_run24.bind (run row36647Orientation.signs 1 0x8073)) = box36647_12_gram711_run32 := by decide +kernel

private theorem box36647_12_gram711_run : box36647_12_gram709_right.bind (run row36647Orientation.signs 33 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a2654265a165716521659864865461546152) = box36647_12_gram711_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a2654265a165716521659864865461546152 box36647_12_gram711_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a265 box36647_12_gram711_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041 box36647_12_gram711_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x807387428042704240a1a480821080a9a084 box36647_12_gram711_run24_eq (box36647_12_gram711_run32_eq))))

def box36647_12_gram711 : Tree 11 := .close 33 0x807387428042704240a1a480821080a9a084807374928742a04290a1a96140518041a0217021502182a981a972a5a465a2654265a165716521659864865461546152
private theorem box36647_12_gram711_checked : box36647_12_gram711.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram709_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram711_run (by decide +kernel)

def box36647_12_gram709 : Tree 11 := .split 30 0x76917165769171657492769192a672a5a7657165a7917691a9617654915471547492a05250424051502192a67495a265426521659864956461546152 5 6 (69320980166923) box36647_12_gram710 box36647_12_gram711
private theorem box36647_12_gram709_checked : box36647_12_gram709.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram705_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram709_run box36647_12_gram709_left_eq box36647_12_gram709_right_eq box36647_12_gram710_checked box36647_12_gram711_checked

def box36647_12_gram705 : Tree 11 := .split 1 0x8694 5 6 (63107408756382) box36647_12_gram706 box36647_12_gram709
private theorem box36647_12_gram705_checked : box36647_12_gram705.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram704_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram705_run box36647_12_gram705_left_eq box36647_12_gram705_right_eq box36647_12_gram706_checked box36647_12_gram709_checked

private def box36647_12_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram704_right.bind (run row36647Orientation.signs 5 0xa9619154986495646154))).map Grid.toRows)
private def box36647_12_gram712_run0 : Option (Grid 11) := box36647_12_gram712_run0Rows.map Grid.ofRows
private theorem box36647_12_gram712_run0_eq : (box36647_12_gram704_right.bind (run row36647Orientation.signs 5 0xa9619154986495646154)) = box36647_12_gram712_run0 := by decide +kernel

private theorem box36647_12_gram712_run : box36647_12_gram704_right.bind (run row36647Orientation.signs 5 0xa9619154986495646154) = box36647_12_gram712_run0 :=
  box36647_12_gram712_run0_eq

private def box36647_12_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram712_run0 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram712_left : Option (Grid 11) := box36647_12_gram712_leftRows.map Grid.ofRows
private theorem box36647_12_gram712_left_eq : splitChild? row36647Orientation.signs box36647_12_gram712_run0 0 0 5 6 (63107408756382) false = box36647_12_gram712_left := by decide +kernel

private def box36647_12_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram712_run0 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram712_right : Option (Grid 11) := box36647_12_gram712_rightRows.map Grid.ofRows
private theorem box36647_12_gram712_right_eq : splitChild? row36647Orientation.signs box36647_12_gram712_run0 0 0 5 6 (63107408756382) true = box36647_12_gram712_right := by decide +kernel

private def box36647_12_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram712_left.bind (run row36647Orientation.signs 8 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a992a67495a465a2654265216595646154))).map Grid.toRows)
private def box36647_12_gram713_run0 : Option (Grid 11) := box36647_12_gram713_run0Rows.map Grid.ofRows
private theorem box36647_12_gram713_run0_eq : (box36647_12_gram712_left.bind (run row36647Orientation.signs 8 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a992a67495a465a2654265216595646154)) = box36647_12_gram713_run0 := by decide +kernel

private def box36647_12_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram713_run0.bind (run row36647Orientation.signs 8 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a9))).map Grid.toRows)
private def box36647_12_gram713_run8 : Option (Grid 11) := box36647_12_gram713_run8Rows.map Grid.ofRows
private theorem box36647_12_gram713_run8_eq : (box36647_12_gram713_run0.bind (run row36647Orientation.signs 8 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a9)) = box36647_12_gram713_run8 := by decide +kernel

private def box36647_12_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram713_run8.bind (run row36647Orientation.signs 8 0x2051504140a8216580a4a08461548073a4625462))).map Grid.toRows)
private def box36647_12_gram713_run16 : Option (Grid 11) := box36647_12_gram713_run16Rows.map Grid.ofRows
private theorem box36647_12_gram713_run16_eq : (box36647_12_gram713_run8.bind (run row36647Orientation.signs 8 0x2051504140a8216580a4a08461548073a4625462)) = box36647_12_gram713_run16 := by decide +kernel

private def box36647_12_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram713_run16.bind (run row36647Orientation.signs 2 0x20515041))).map Grid.toRows)
private def box36647_12_gram713_run24 : Option (Grid 11) := box36647_12_gram713_run24Rows.map Grid.ofRows
private theorem box36647_12_gram713_run24_eq : (box36647_12_gram713_run16.bind (run row36647Orientation.signs 2 0x20515041)) = box36647_12_gram713_run24 := by decide +kernel

private theorem box36647_12_gram713_run : box36647_12_gram712_left.bind (run row36647Orientation.signs 26 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a992a67495a465a2654265216595646154) = box36647_12_gram713_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a992a67495a465a2654265216595646154 box36647_12_gram713_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a9 box36647_12_gram713_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x2051504140a8216580a4a08461548073a4625462 box36647_12_gram713_run16_eq (box36647_12_gram713_run24_eq)))

def box36647_12_gram713 : Tree 11 := .close 26 0x2051504140a8216580a4a08461548073a4625462a06260528742704250424051502182a992a67495a465a2654265216595646154
private theorem box36647_12_gram713_checked : box36647_12_gram713.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram712_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram713_run (by decide +kernel)

private def box36647_12_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram712_right.bind (run row36647Orientation.signs 4 0x6542546142656152))).map Grid.toRows)
private def box36647_12_gram714_run0 : Option (Grid 11) := box36647_12_gram714_run0Rows.map Grid.ofRows
private theorem box36647_12_gram714_run0_eq : (box36647_12_gram712_right.bind (run row36647Orientation.signs 4 0x6542546142656152)) = box36647_12_gram714_run0 := by decide +kernel

private theorem box36647_12_gram714_run : box36647_12_gram712_right.bind (run row36647Orientation.signs 4 0x6542546142656152) = box36647_12_gram714_run0 :=
  box36647_12_gram714_run0_eq

def box36647_12_gram714 : Tree 11 := .close 4 0x6542546142656152
private theorem box36647_12_gram714_checked : box36647_12_gram714.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram712_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram714_run (by decide +kernel)

def box36647_12_gram712 : Tree 11 := .split 5 0xa9619154986495646154 5 6 (63107408756382) box36647_12_gram713 box36647_12_gram714
private theorem box36647_12_gram712_checked : box36647_12_gram712.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram704_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram712_run box36647_12_gram712_left_eq box36647_12_gram712_right_eq box36647_12_gram713_checked box36647_12_gram714_checked

def box36647_12_gram704 : Tree 11 := .split 14 0x61524251905150212154425121a642656194a964915442a6a4659564 4 6 (-187378836967209) box36647_12_gram705 box36647_12_gram712
private theorem box36647_12_gram704_checked : box36647_12_gram704.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram703_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram704_run box36647_12_gram704_left_eq box36647_12_gram704_right_eq box36647_12_gram705_checked box36647_12_gram712_checked

private def box36647_12_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram703_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_12_gram715_run0 : Option (Grid 11) := box36647_12_gram715_run0Rows.map Grid.ofRows
private theorem box36647_12_gram715_run0_eq : (box36647_12_gram703_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_12_gram715_run0 := by decide +kernel

private theorem box36647_12_gram715_run : box36647_12_gram703_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_12_gram715_run0 :=
  box36647_12_gram715_run0_eq

private def box36647_12_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram715_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram715_left : Option (Grid 11) := box36647_12_gram715_leftRows.map Grid.ofRows
private theorem box36647_12_gram715_left_eq : splitChild? row36647Orientation.signs box36647_12_gram715_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram715_left := by decide +kernel

private def box36647_12_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram715_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram715_right : Option (Grid 11) := box36647_12_gram715_rightRows.map Grid.ofRows
private theorem box36647_12_gram715_right_eq : splitChild? row36647Orientation.signs box36647_12_gram715_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram715_right := by decide +kernel

private def box36647_12_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram715_left.bind (run row36647Orientation.signs 8 0x4251905121545042425121a66184915481a942a6a496a964986495648654))).map Grid.toRows)
private def box36647_12_gram716_run0 : Option (Grid 11) := box36647_12_gram716_run0Rows.map Grid.ofRows
private theorem box36647_12_gram716_run0_eq : (box36647_12_gram715_left.bind (run row36647Orientation.signs 8 0x4251905121545042425121a66184915481a942a6a496a964986495648654)) = box36647_12_gram716_run0 := by decide +kernel

private def box36647_12_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram716_run0.bind (run row36647Orientation.signs 7 0x4251905121545042425121a66184))).map Grid.toRows)
private def box36647_12_gram716_run8 : Option (Grid 11) := box36647_12_gram716_run8Rows.map Grid.ofRows
private theorem box36647_12_gram716_run8_eq : (box36647_12_gram716_run0.bind (run row36647Orientation.signs 7 0x4251905121545042425121a66184)) = box36647_12_gram716_run8 := by decide +kernel

private theorem box36647_12_gram716_run : box36647_12_gram715_left.bind (run row36647Orientation.signs 15 0x4251905121545042425121a66184915481a942a6a496a964986495648654) = box36647_12_gram716_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x4251905121545042425121a66184915481a942a6a496a964986495648654 box36647_12_gram716_run0_eq (box36647_12_gram716_run8_eq)

private def box36647_12_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram716_run8 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram716_left : Option (Grid 11) := box36647_12_gram716_leftRows.map Grid.ofRows
private theorem box36647_12_gram716_left_eq : splitChild? row36647Orientation.signs box36647_12_gram716_run8 0 0 5 6 (63107408756382) false = box36647_12_gram716_left := by decide +kernel

private def box36647_12_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram716_run8 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram716_right : Option (Grid 11) := box36647_12_gram716_rightRows.map Grid.ofRows
private theorem box36647_12_gram716_right_eq : splitChild? row36647Orientation.signs box36647_12_gram716_run8 0 0 5 6 (63107408756382) true = box36647_12_gram716_right := by decide +kernel

private def box36647_12_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram716_left.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_12_gram717_run0 : Option (Grid 11) := box36647_12_gram717_run0Rows.map Grid.ofRows
private theorem box36647_12_gram717_run0_eq : (box36647_12_gram716_left.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495a465a2654265a1652165956461546152)) = box36647_12_gram717_run0 := by decide +kernel

private def box36647_12_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run0.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495))).map Grid.toRows)
private def box36647_12_gram717_run8 : Option (Grid 11) := box36647_12_gram717_run8Rows.map Grid.ofRows
private theorem box36647_12_gram717_run8_eq : (box36647_12_gram717_run0.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495)) = box36647_12_gram717_run8 := by decide +kernel

private def box36647_12_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run8.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492))).map Grid.toRows)
private def box36647_12_gram717_run16 : Option (Grid 11) := box36647_12_gram717_run16Rows.map Grid.ofRows
private theorem box36647_12_gram717_run16_eq : (box36647_12_gram717_run8.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492)) = box36647_12_gram717_run16 := by decide +kernel

private def box36647_12_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run16.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1))).map Grid.toRows)
private def box36647_12_gram717_run24 : Option (Grid 11) := box36647_12_gram717_run24Rows.map Grid.ofRows
private theorem box36647_12_gram717_run24_eq : (box36647_12_gram717_run16.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1)) = box36647_12_gram717_run24 := by decide +kernel

private def box36647_12_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run24.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a9))).map Grid.toRows)
private def box36647_12_gram717_run32 : Option (Grid 11) := box36647_12_gram717_run32Rows.map Grid.ofRows
private theorem box36647_12_gram717_run32_eq : (box36647_12_gram717_run24.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a9)) = box36647_12_gram717_run32 := by decide +kernel

private def box36647_12_gram717_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run32.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a084))).map Grid.toRows)
private def box36647_12_gram717_run40 : Option (Grid 11) := box36647_12_gram717_run40Rows.map Grid.ofRows
private theorem box36647_12_gram717_run40_eq : (box36647_12_gram717_run32.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a084)) = box36647_12_gram717_run40 := by decide +kernel

private def box36647_12_gram717_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run40.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a08480738742))).map Grid.toRows)
private def box36647_12_gram717_run48 : Option (Grid 11) := box36647_12_gram717_run48Rows.map Grid.ofRows
private theorem box36647_12_gram717_run48_eq : (box36647_12_gram717_run40.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732769182408230321080a9a08480738742)) = box36647_12_gram717_run48 := by decide +kernel

private def box36647_12_gram717_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run48.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732))).map Grid.toRows)
private def box36647_12_gram717_run56 : Option (Grid 11) := box36647_12_gram717_run56Rows.map Grid.ofRows
private theorem box36647_12_gram717_run56_eq : (box36647_12_gram717_run48.bind (run row36647Orientation.signs 8 0x312032103176716576946384328474824382637243728732)) = box36647_12_gram717_run56 := by decide +kernel

private def box36647_12_gram717_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram717_run56.bind (run row36647Orientation.signs 4 0x3120321031767165))).map Grid.toRows)
private def box36647_12_gram717_run64 : Option (Grid 11) := box36647_12_gram717_run64Rows.map Grid.ofRows
private theorem box36647_12_gram717_run64_eq : (box36647_12_gram717_run56.bind (run row36647Orientation.signs 4 0x3120321031767165)) = box36647_12_gram717_run64 := by decide +kernel

private theorem box36647_12_gram717_run : box36647_12_gram716_left.bind (run row36647Orientation.signs 68 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495a465a2654265a1652165956461546152) = box36647_12_gram717_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495a465a2654265a1652165956461546152 box36647_12_gram717_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495 box36647_12_gram717_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492 box36647_12_gram717_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1 box36647_12_gram717_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a9 box36647_12_gram717_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a084 box36647_12_gram717_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x312032103176716576946384328474824382637243728732769182408230321080a9a08480738742 box36647_12_gram717_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x312032103176716576946384328474824382637243728732 box36647_12_gram717_run56_eq (box36647_12_gram717_run64_eq))))))))

def box36647_12_gram717 : Tree 11 := .close 68 0x312032103176716576946384328474824382637243728732769182408230321080a9a0848073874270423180312082a981a980a990a8a08498648073749287427042327086a982a980a992a6986471547492a042704290a1a961405186a992a692a4765491547492a06260525042a9614051502192a67495a465a2654265a1652165956461546152
private theorem box36647_12_gram717_checked : box36647_12_gram717.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram716_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram717_run (by decide +kernel)

private def box36647_12_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram716_right.bind (run row36647Orientation.signs 8 0x92a6a9619154a062605250425021a465a2652165956461546152))).map Grid.toRows)
private def box36647_12_gram718_run0 : Option (Grid 11) := box36647_12_gram718_run0Rows.map Grid.ofRows
private theorem box36647_12_gram718_run0_eq : (box36647_12_gram716_right.bind (run row36647Orientation.signs 8 0x92a6a9619154a062605250425021a465a2652165956461546152)) = box36647_12_gram718_run0 := by decide +kernel

private def box36647_12_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram718_run0.bind (run row36647Orientation.signs 5 0x92a6a9619154a0626052))).map Grid.toRows)
private def box36647_12_gram718_run8 : Option (Grid 11) := box36647_12_gram718_run8Rows.map Grid.ofRows
private theorem box36647_12_gram718_run8_eq : (box36647_12_gram718_run0.bind (run row36647Orientation.signs 5 0x92a6a9619154a0626052)) = box36647_12_gram718_run8 := by decide +kernel

private theorem box36647_12_gram718_run : box36647_12_gram716_right.bind (run row36647Orientation.signs 13 0x92a6a9619154a062605250425021a465a2652165956461546152) = box36647_12_gram718_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x92a6a9619154a062605250425021a465a2652165956461546152 box36647_12_gram718_run0_eq (box36647_12_gram718_run8_eq)

private def box36647_12_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram718_run8 0 0 4 5 (119029551451253) false).map Grid.toRows)
private def box36647_12_gram718_left : Option (Grid 11) := box36647_12_gram718_leftRows.map Grid.ofRows
private theorem box36647_12_gram718_left_eq : splitChild? row36647Orientation.signs box36647_12_gram718_run8 0 0 4 5 (119029551451253) false = box36647_12_gram718_left := by decide +kernel

private def box36647_12_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram718_run8 0 0 4 5 (119029551451253) true).map Grid.toRows)
private def box36647_12_gram718_right : Option (Grid 11) := box36647_12_gram718_rightRows.map Grid.ofRows
private theorem box36647_12_gram718_right_eq : splitChild? row36647Orientation.signs box36647_12_gram718_run8 0 0 4 5 (119029551451253) true = box36647_12_gram718_right := by decide +kernel

private def box36647_12_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram718_left.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a961765140515021749571954265216595648254915461544251))).map Grid.toRows)
private def box36647_12_gram719_run0 : Option (Grid 11) := box36647_12_gram719_run0Rows.map Grid.ofRows
private theorem box36647_12_gram719_run0_eq : (box36647_12_gram718_left.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a961765140515021749571954265216595648254915461544251)) = box36647_12_gram719_run0 := by decide +kernel

private def box36647_12_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram719_run0.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a9617651405150217495))).map Grid.toRows)
private def box36647_12_gram719_run8 : Option (Grid 11) := box36647_12_gram719_run8Rows.map Grid.ofRows
private theorem box36647_12_gram719_run8_eq : (box36647_12_gram719_run0.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a9617651405150217495)) = box36647_12_gram719_run8 := by decide +kernel

private def box36647_12_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram719_run8.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691405182a980a972a5716590547492a042))).map Grid.toRows)
private def box36647_12_gram719_run16 : Option (Grid 11) := box36647_12_gram719_run16Rows.map Grid.ofRows
private theorem box36647_12_gram719_run16_eq : (box36647_12_gram719_run8.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691405182a980a972a5716590547492a042)) = box36647_12_gram719_run16 := by decide +kernel

private def box36647_12_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram719_run16.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691))).map Grid.toRows)
private def box36647_12_gram719_run24 : Option (Grid 11) := box36647_12_gram719_run24Rows.map Grid.ofRows
private theorem box36647_12_gram719_run24_eq : (box36647_12_gram719_run16.bind (run row36647Orientation.signs 8 0x21707120716570838742804270427691)) = box36647_12_gram719_run24 := by decide +kernel

private theorem box36647_12_gram719_run : box36647_12_gram718_left.bind (run row36647Orientation.signs 32 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a961765140515021749571954265216595648254915461544251) = box36647_12_gram719_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a961765140515021749571954265216595648254915461544251 box36647_12_gram719_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a9617651405150217495 box36647_12_gram719_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x21707120716570838742804270427691405182a980a972a5716590547492a042 box36647_12_gram719_run16_eq (box36647_12_gram719_run24_eq)))

def box36647_12_gram719 : Tree 11 := .close 32 0x21707120716570838742804270427691405182a980a972a5716590547492a0425042a7917691a961765140515021749571954265216595648254915461544251
private theorem box36647_12_gram719_checked : box36647_12_gram719.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram718_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram719_run (by decide +kernel)

private def box36647_12_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram718_right.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a974957195746542652165956486548254915461549054a04242514051))).map Grid.toRows)
private def box36647_12_gram720_run0 : Option (Grid 11) := box36647_12_gram720_run0Rows.map Grid.ofRows
private theorem box36647_12_gram720_run0_eq : (box36647_12_gram718_right.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a974957195746542652165956486548254915461549054a04242514051)) = box36647_12_gram720_run0 := by decide +kernel

private def box36647_12_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram720_run0.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a9749571957465426521659564))).map Grid.toRows)
private def box36647_12_gram720_run8 : Option (Grid 11) := box36647_12_gram720_run8Rows.map Grid.ofRows
private theorem box36647_12_gram720_run8_eq : (box36647_12_gram720_run0.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a9749571957465426521659564)) = box36647_12_gram720_run8 := by decide +kernel

private def box36647_12_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram720_run8.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a96140515021))).map Grid.toRows)
private def box36647_12_gram720_run16 : Option (Grid 11) := box36647_12_gram720_run16Rows.map Grid.ofRows
private theorem box36647_12_gram720_run16_eq : (box36647_12_gram720_run8.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a96140515021)) = box36647_12_gram720_run16 := by decide +kernel

private def box36647_12_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram720_run16.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a59864))).map Grid.toRows)
private def box36647_12_gram720_run24 : Option (Grid 11) := box36647_12_gram720_run24Rows.map Grid.ofRows
private theorem box36647_12_gram720_run24_eq : (box36647_12_gram720_run16.bind (run row36647Orientation.signs 8 0x542121707120716570838742804270427691405182a992a672a59864)) = box36647_12_gram720_run24 := by decide +kernel

private def box36647_12_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram720_run24.bind (run row36647Orientation.signs 6 0x542121707120716570838742))).map Grid.toRows)
private def box36647_12_gram720_run32 : Option (Grid 11) := box36647_12_gram720_run32Rows.map Grid.ofRows
private theorem box36647_12_gram720_run32_eq : (box36647_12_gram720_run24.bind (run row36647Orientation.signs 6 0x542121707120716570838742)) = box36647_12_gram720_run32 := by decide +kernel

private theorem box36647_12_gram720_run : box36647_12_gram718_right.bind (run row36647Orientation.signs 38 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a974957195746542652165956486548254915461549054a04242514051) = box36647_12_gram720_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a974957195746542652165956486548254915461549054a04242514051 box36647_12_gram720_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a9749571957465426521659564 box36647_12_gram720_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a96140515021 box36647_12_gram720_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x542121707120716570838742804270427691405182a992a672a59864 box36647_12_gram720_run24_eq (box36647_12_gram720_run32_eq))))

def box36647_12_gram720 : Tree 11 := .close 38 0x542121707120716570838742804270427691405182a992a672a598649154715474925042a791a9614051502186a980a974957195746542652165956486548254915461549054a04242514051
private theorem box36647_12_gram720_checked : box36647_12_gram720.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram718_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram720_run (by decide +kernel)

def box36647_12_gram718 : Tree 11 := .split 13 0x92a6a9619154a062605250425021a465a2652165956461546152 4 5 (119029551451253) box36647_12_gram719 box36647_12_gram720
private theorem box36647_12_gram718_checked : box36647_12_gram718.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram716_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram718_run box36647_12_gram718_left_eq box36647_12_gram718_right_eq box36647_12_gram719_checked box36647_12_gram720_checked

def box36647_12_gram716 : Tree 11 := .split 15 0x4251905121545042425121a66184915481a942a6a496a964986495648654 5 6 (63107408756382) box36647_12_gram717 box36647_12_gram718
private theorem box36647_12_gram716_checked : box36647_12_gram716.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram715_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram716_run box36647_12_gram716_left_eq box36647_12_gram716_right_eq box36647_12_gram717_checked box36647_12_gram718_checked

private def box36647_12_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram715_right.bind (run row36647Orientation.signs 8 0xa961825461546152425121a66194915442a698649564))).map Grid.toRows)
private def box36647_12_gram721_run0 : Option (Grid 11) := box36647_12_gram721_run0Rows.map Grid.ofRows
private theorem box36647_12_gram721_run0_eq : (box36647_12_gram715_right.bind (run row36647Orientation.signs 8 0xa961825461546152425121a66194915442a698649564)) = box36647_12_gram721_run0 := by decide +kernel

private def box36647_12_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram721_run0.bind (run row36647Orientation.signs 3 0xa96182546154))).map Grid.toRows)
private def box36647_12_gram721_run8 : Option (Grid 11) := box36647_12_gram721_run8Rows.map Grid.ofRows
private theorem box36647_12_gram721_run8_eq : (box36647_12_gram721_run0.bind (run row36647Orientation.signs 3 0xa96182546154)) = box36647_12_gram721_run8 := by decide +kernel

private theorem box36647_12_gram721_run : box36647_12_gram715_right.bind (run row36647Orientation.signs 11 0xa961825461546152425121a66194915442a698649564) = box36647_12_gram721_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa961825461546152425121a66194915442a698649564 box36647_12_gram721_run0_eq (box36647_12_gram721_run8_eq)

private def box36647_12_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram721_run8 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram721_left : Option (Grid 11) := box36647_12_gram721_leftRows.map Grid.ofRows
private theorem box36647_12_gram721_left_eq : splitChild? row36647Orientation.signs box36647_12_gram721_run8 0 0 5 6 (63107408756382) false = box36647_12_gram721_left := by decide +kernel

private def box36647_12_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram721_run8 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram721_right : Option (Grid 11) := box36647_12_gram721_rightRows.map Grid.ofRows
private theorem box36647_12_gram721_right_eq : splitChild? row36647Orientation.signs box36647_12_gram721_run8 0 0 5 6 (63107408756382) true = box36647_12_gram721_right := by decide +kernel

private def box36647_12_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram721_left.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a06260528742654270424051749250424051502182a992a6a26542652165))).map Grid.toRows)
private def box36647_12_gram722_run0 : Option (Grid 11) := box36647_12_gram722_run0Rows.map Grid.ofRows
private theorem box36647_12_gram722_run0_eq : (box36647_12_gram721_left.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a06260528742654270424051749250424051502182a992a6a26542652165)) = box36647_12_gram722_run0 := by decide +kernel

private def box36647_12_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram722_run0.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a062605287426542704240517492))).map Grid.toRows)
private def box36647_12_gram722_run8 : Option (Grid 11) := box36647_12_gram722_run8Rows.map Grid.ofRows
private theorem box36647_12_gram722_run8_eq : (box36647_12_gram722_run0.bind (run row36647Orientation.signs 8 0x40a8a465a0848073a062605287426542704240517492)) = box36647_12_gram722_run8 := by decide +kernel

private def box36647_12_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram722_run8.bind (run row36647Orientation.signs 3 0x40a8a465a084))).map Grid.toRows)
private def box36647_12_gram722_run16 : Option (Grid 11) := box36647_12_gram722_run16Rows.map Grid.ofRows
private theorem box36647_12_gram722_run16_eq : (box36647_12_gram722_run8.bind (run row36647Orientation.signs 3 0x40a8a465a084)) = box36647_12_gram722_run16 := by decide +kernel

private theorem box36647_12_gram722_run : box36647_12_gram721_left.bind (run row36647Orientation.signs 19 0x40a8a465a0848073a06260528742654270424051749250424051502182a992a6a26542652165) = box36647_12_gram722_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a8a465a0848073a06260528742654270424051749250424051502182a992a6a26542652165 box36647_12_gram722_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8a465a0848073a062605287426542704240517492 box36647_12_gram722_run8_eq (box36647_12_gram722_run16_eq))

def box36647_12_gram722 : Tree 11 := .close 19 0x40a8a465a0848073a06260528742654270424051749250424051502182a992a6a26542652165
private theorem box36647_12_gram722_checked : box36647_12_gram722.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram721_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram722_run (by decide +kernel)

private def box36647_12_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram721_right.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152))).map Grid.toRows)
private def box36647_12_gram723_run0 : Option (Grid 11) := box36647_12_gram723_run0Rows.map Grid.ofRows
private theorem box36647_12_gram723_run0_eq : (box36647_12_gram721_right.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152)) = box36647_12_gram723_run0 := by decide +kernel

private def box36647_12_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram723_run0.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465))).map Grid.toRows)
private def box36647_12_gram723_run8 : Option (Grid 11) := box36647_12_gram723_run8Rows.map Grid.ofRows
private theorem box36647_12_gram723_run8_eq : (box36647_12_gram723_run0.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465)) = box36647_12_gram723_run8 := by decide +kernel

private def box36647_12_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram723_run8.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691))).map Grid.toRows)
private def box36647_12_gram723_run16 : Option (Grid 11) := box36647_12_gram723_run16Rows.map Grid.ofRows
private theorem box36647_12_gram723_run16_eq : (box36647_12_gram723_run8.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691)) = box36647_12_gram723_run16 := by decide +kernel

private def box36647_12_gram723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram723_run16.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5))).map Grid.toRows)
private def box36647_12_gram723_run24 : Option (Grid 11) := box36647_12_gram723_run24Rows.map Grid.ofRows
private theorem box36647_12_gram723_run24_eq : (box36647_12_gram723_run16.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5)) = box36647_12_gram723_run24 := by decide +kernel

private def box36647_12_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram723_run24.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042))).map Grid.toRows)
private def box36647_12_gram723_run32 : Option (Grid 11) := box36647_12_gram723_run32Rows.map Grid.ofRows
private theorem box36647_12_gram723_run32_eq : (box36647_12_gram723_run24.bind (run row36647Orientation.signs 8 0x7120721070a5a7657165a084708380738742a0428042)) = box36647_12_gram723_run32 := by decide +kernel

private def box36647_12_gram723_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram723_run32.bind (run row36647Orientation.signs 3 0x7120721070a5))).map Grid.toRows)
private def box36647_12_gram723_run40 : Option (Grid 11) := box36647_12_gram723_run40Rows.map Grid.ofRows
private theorem box36647_12_gram723_run40_eq : (box36647_12_gram723_run32.bind (run row36647Orientation.signs 3 0x7120721070a5)) = box36647_12_gram723_run40 := by decide +kernel

private theorem box36647_12_gram723_run : box36647_12_gram721_right.bind (run row36647Orientation.signs 43 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152) = box36647_12_gram723_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152 box36647_12_gram723_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465 box36647_12_gram723_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691 box36647_12_gram723_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5 box36647_12_gram723_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x7120721070a5a7657165a084708380738742a0428042 box36647_12_gram723_run32_eq (box36647_12_gram723_run40_eq)))))

def box36647_12_gram723 : Tree 11 := .close 43 0x7120721070a5a7657165a084708380738742a0428042704276914051804182a981a992a672a5a765716591547492a0525042a7917691a96176514051502192a674957195a465a2654265216598649564865461546152
private theorem box36647_12_gram723_checked : box36647_12_gram723.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram721_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram723_run (by decide +kernel)

def box36647_12_gram721 : Tree 11 := .split 11 0xa961825461546152425121a66194915442a698649564 5 6 (63107408756382) box36647_12_gram722 box36647_12_gram723
private theorem box36647_12_gram721_checked : box36647_12_gram721.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram715_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram721_run box36647_12_gram721_left_eq box36647_12_gram721_right_eq box36647_12_gram722_checked box36647_12_gram723_checked

def box36647_12_gram715 : Tree 11 := .split 2 0x9154a451 4 6 (-187378836967209) box36647_12_gram716 box36647_12_gram721
private theorem box36647_12_gram715_checked : box36647_12_gram715.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram703_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram715_run box36647_12_gram715_left_eq box36647_12_gram715_right_eq box36647_12_gram716_checked box36647_12_gram721_checked

def box36647_12_gram703 : Tree 11 := .split 2 0x82a6a265 4 5 (112815980040712) box36647_12_gram704 box36647_12_gram715
theorem box36647_12_gram703_checked : box36647_12_gram703.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram702_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram703_run box36647_12_gram703_left_eq box36647_12_gram703_right_eq box36647_12_gram704_checked box36647_12_gram715_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
