module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram71_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_3_gram72_run0 : Option (Grid 11) := box36647_3_gram72_run0Rows.map Grid.ofRows
private theorem box36647_3_gram72_run0_eq : (box36647_3_gram71_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_3_gram72_run0 := by decide +kernel

private theorem box36647_3_gram72_run : box36647_3_gram71_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_3_gram72_run0 :=
  box36647_3_gram72_run0_eq

private def box36647_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram72_run0 0 0 4 6 (-144482044541166) false).map Grid.toRows)
private def box36647_3_gram72_left : Option (Grid 11) := box36647_3_gram72_leftRows.map Grid.ofRows
private theorem box36647_3_gram72_left_eq : splitChild? row36647Orientation.signs box36647_3_gram72_run0 0 0 4 6 (-144482044541166) false = box36647_3_gram72_left := by decide +kernel

private def box36647_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram72_run0 0 0 4 6 (-144482044541166) true).map Grid.toRows)
private def box36647_3_gram72_right : Option (Grid 11) := box36647_3_gram72_rightRows.map Grid.ofRows
private theorem box36647_3_gram72_right_eq : splitChild? row36647Orientation.signs box36647_3_gram72_run0 0 0 4 6 (-144482044541166) true = box36647_3_gram72_right := by decide +kernel

private def box36647_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram72_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_3_gram73_run0 : Option (Grid 11) := box36647_3_gram73_run0Rows.map Grid.ofRows
private theorem box36647_3_gram73_run0_eq : (box36647_3_gram72_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_3_gram73_run0 := by decide +kernel

private theorem box36647_3_gram73_run : box36647_3_gram72_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_3_gram73_run0 :=
  box36647_3_gram73_run0_eq

private def box36647_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram73_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram73_left : Option (Grid 11) := box36647_3_gram73_leftRows.map Grid.ofRows
private theorem box36647_3_gram73_left_eq : splitChild? row36647Orientation.signs box36647_3_gram73_run0 0 0 4 5 (15844170408247) false = box36647_3_gram73_left := by decide +kernel

private def box36647_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram73_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram73_right : Option (Grid 11) := box36647_3_gram73_rightRows.map Grid.ofRows
private theorem box36647_3_gram73_right_eq : splitChild? row36647Orientation.signs box36647_3_gram73_run0 0 0 4 5 (15844170408247) true = box36647_3_gram73_right := by decide +kernel

private def box36647_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram73_left.bind (run row36647Orientation.signs 3 0x61529154a451))).map Grid.toRows)
private def box36647_3_gram74_run0 : Option (Grid 11) := box36647_3_gram74_run0Rows.map Grid.ofRows
private theorem box36647_3_gram74_run0_eq : (box36647_3_gram73_left.bind (run row36647Orientation.signs 3 0x61529154a451)) = box36647_3_gram74_run0 := by decide +kernel

private theorem box36647_3_gram74_run : box36647_3_gram73_left.bind (run row36647Orientation.signs 3 0x61529154a451) = box36647_3_gram74_run0 :=
  box36647_3_gram74_run0_eq

private def box36647_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram74_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram74_left : Option (Grid 11) := box36647_3_gram74_leftRows.map Grid.ofRows
private theorem box36647_3_gram74_left_eq : splitChild? row36647Orientation.signs box36647_3_gram74_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram74_left := by decide +kernel

private def box36647_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram74_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram74_right : Option (Grid 11) := box36647_3_gram74_rightRows.map Grid.ofRows
private theorem box36647_3_gram74_right_eq : splitChild? row36647Orientation.signs box36647_3_gram74_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram74_right := by decide +kernel

private def box36647_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram74_left.bind (run row36647Orientation.signs 6 0x21a66194915485a686949564))).map Grid.toRows)
private def box36647_3_gram75_run0 : Option (Grid 11) := box36647_3_gram75_run0Rows.map Grid.ofRows
private theorem box36647_3_gram75_run0_eq : (box36647_3_gram74_left.bind (run row36647Orientation.signs 6 0x21a66194915485a686949564)) = box36647_3_gram75_run0 := by decide +kernel

private theorem box36647_3_gram75_run : box36647_3_gram74_left.bind (run row36647Orientation.signs 6 0x21a66194915485a686949564) = box36647_3_gram75_run0 :=
  box36647_3_gram75_run0_eq

private def box36647_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram75_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram75_left : Option (Grid 11) := box36647_3_gram75_leftRows.map Grid.ofRows
private theorem box36647_3_gram75_left_eq : splitChild? row36647Orientation.signs box36647_3_gram75_run0 0 0 5 6 (118754469714581) false = box36647_3_gram75_left := by decide +kernel

private def box36647_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram75_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram75_right : Option (Grid 11) := box36647_3_gram75_rightRows.map Grid.ofRows
private theorem box36647_3_gram75_right_eq : splitChild? row36647Orientation.signs box36647_3_gram75_run0 0 0 5 6 (118754469714581) true = box36647_3_gram75_right := by decide +kernel

private def box36647_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram75_left.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a642a686a5a465a2654265216585646152))).map Grid.toRows)
private def box36647_3_gram76_run0 : Option (Grid 11) := box36647_3_gram76_run0Rows.map Grid.ofRows
private theorem box36647_3_gram76_run0_eq : (box36647_3_gram75_left.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a642a686a5a465a2654265216585646152)) = box36647_3_gram76_run0 := by decide +kernel

private def box36647_3_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run0.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a6))).map Grid.toRows)
private def box36647_3_gram76_run8 : Option (Grid 11) := box36647_3_gram76_run8Rows.map Grid.ofRows
private theorem box36647_3_gram76_run8_eq : (box36647_3_gram76_run0.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a6)) = box36647_3_gram76_run8 := by decide +kernel

private def box36647_3_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run8.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a6958698648654605250613210))).map Grid.toRows)
private def box36647_3_gram76_run16 : Option (Grid 11) := box36647_3_gram76_run16Rows.map Grid.ofRows
private theorem box36647_3_gram76_run16_eq : (box36647_3_gram76_run8.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a6958698648654605250613210)) = box36647_3_gram76_run16 := by decide +kernel

private def box36647_3_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run16.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254))).map Grid.toRows)
private def box36647_3_gram76_run24 : Option (Grid 11) := box36647_3_gram76_run24Rows.map Grid.ofRows
private theorem box36647_3_gram76_run24_eq : (box36647_3_gram76_run16.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254)) = box36647_3_gram76_run24 := by decide +kernel

private def box36647_3_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run24.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a986))).map Grid.toRows)
private def box36647_3_gram76_run32 : Option (Grid 11) := box36647_3_gram76_run32Rows.map Grid.ofRows
private theorem box36647_3_gram76_run32_eq : (box36647_3_gram76_run24.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a986)) = box36647_3_gram76_run32 := by decide +kernel

private def box36647_3_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run32.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654))).map Grid.toRows)
private def box36647_3_gram76_run40 : Option (Grid 11) := box36647_3_gram76_run40Rows.map Grid.ofRows
private theorem box36647_3_gram76_run40_eq : (box36647_3_gram76_run32.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654)) = box36647_3_gram76_run40 := by decide +kernel

private def box36647_3_gram76_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run40.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210))).map Grid.toRows)
private def box36647_3_gram76_run48 : Option (Grid 11) := box36647_3_gram76_run48Rows.map Grid.ofRows
private theorem box36647_3_gram76_run48_eq : (box36647_3_gram76_run40.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210)) = box36647_3_gram76_run48 := by decide +kernel

private def box36647_3_gram76_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run48.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a69586749543858165))).map Grid.toRows)
private def box36647_3_gram76_run56 : Option (Grid 11) := box36647_3_gram76_run56Rows.map Grid.ofRows
private theorem box36647_3_gram76_run56_eq : (box36647_3_gram76_run48.bind (run row36647Orientation.signs 8 0x90859075957490547083508387537453805340535062874253426081804181208210539782a69586749543858165)) = box36647_3_gram76_run56 := by decide +kernel

private def box36647_3_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run56.bind (run row36647Orientation.signs 8 0x908590759574905470835083875374538053405350628742534260818041))).map Grid.toRows)
private def box36647_3_gram76_run64 : Option (Grid 11) := box36647_3_gram76_run64Rows.map Grid.ofRows
private theorem box36647_3_gram76_run64_eq : (box36647_3_gram76_run56.bind (run row36647Orientation.signs 8 0x908590759574905470835083875374538053405350628742534260818041)) = box36647_3_gram76_run64 := by decide +kernel

private def box36647_3_gram76_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram76_run64.bind (run row36647Orientation.signs 7 0x9085907595749054708350838753))).map Grid.toRows)
private def box36647_3_gram76_run72 : Option (Grid 11) := box36647_3_gram76_run72Rows.map Grid.ofRows
private theorem box36647_3_gram76_run72_eq : (box36647_3_gram76_run64.bind (run row36647Orientation.signs 7 0x9085907595749054708350838753)) = box36647_3_gram76_run72 := by decide +kernel

private theorem box36647_3_gram76_run : box36647_3_gram75_left.bind (run row36647Orientation.signs 79 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a642a686a5a465a2654265216585646152) = box36647_3_gram76_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a642a686a5a465a2654265216585646152 box36647_3_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a6 box36647_3_gram76_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a6958698648654605250613210 box36647_3_gram76_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254 box36647_3_gram76_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a986 box36647_3_gram76_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654 box36647_3_gram76_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210 box36647_3_gram76_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x90859075957490547083508387537453805340535062874253426081804181208210539782a69586749543858165 box36647_3_gram76_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x908590759574905470835083875374538053405350628742534260818041 box36647_3_gram76_run64_eq (box36647_3_gram76_run72_eq)))))))))

def box36647_3_gram76 : Tree 11 := .close 79 0x90859075957490547083508387537453805340535062874253426081804181208210539782a6958674954385816585948194865491548054938290418210539785a6958680658594819498648654925491549382821085a692a682a6a98695868165806585948194986486549254915485a695869864865460525061321085a68654615240515021312043a885a642a686a5a465a2654265216585646152
private theorem box36647_3_gram76_checked : box36647_3_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram75_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram76_run (by decide +kernel)

private def box36647_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram75_right.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a6865486a4615285a642a6a465216550626152))).map Grid.toRows)
private def box36647_3_gram77_run0 : Option (Grid 11) := box36647_3_gram77_run0Rows.map Grid.ofRows
private theorem box36647_3_gram77_run0_eq : (box36647_3_gram75_right.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a6865486a4615285a642a6a465216550626152)) = box36647_3_gram77_run0 := by decide +kernel

private def box36647_3_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram77_run0.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a68654))).map Grid.toRows)
private def box36647_3_gram77_run8 : Option (Grid 11) := box36647_3_gram77_run8Rows.map Grid.ofRows
private theorem box36647_3_gram77_run8_eq : (box36647_3_gram77_run0.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a68654)) = box36647_3_gram77_run8 := by decide +kernel

private def box36647_3_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram77_run8.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a69586865485a6))).map Grid.toRows)
private def box36647_3_gram77_run16 : Option (Grid 11) := box36647_3_gram77_run16Rows.map Grid.ofRows
private theorem box36647_3_gram77_run16_eq : (box36647_3_gram77_run8.bind (run row36647Orientation.signs 8 0x85a6958685949864865485a69586865485a6)) = box36647_3_gram77_run16 := by decide +kernel

private def box36647_3_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram77_run16.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_3_gram77_run24 : Option (Grid 11) := box36647_3_gram77_run24Rows.map Grid.ofRows
private theorem box36647_3_gram77_run24_eq : (box36647_3_gram77_run16.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_3_gram77_run24 := by decide +kernel

private theorem box36647_3_gram77_run : box36647_3_gram75_right.bind (run row36647Orientation.signs 25 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a6865486a4615285a642a6a465216550626152) = box36647_3_gram77_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a6865486a4615285a642a6a465216550626152 box36647_3_gram77_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a68654 box36647_3_gram77_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6958685949864865485a69586865485a6 box36647_3_gram77_run16_eq (box36647_3_gram77_run24_eq)))

private def box36647_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram77_run24 0 0 5 6 (131618257127873) false).map Grid.toRows)
private def box36647_3_gram77_left : Option (Grid 11) := box36647_3_gram77_leftRows.map Grid.ofRows
private theorem box36647_3_gram77_left_eq : splitChild? row36647Orientation.signs box36647_3_gram77_run24 0 0 5 6 (131618257127873) false = box36647_3_gram77_left := by decide +kernel

private def box36647_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram77_run24 0 0 5 6 (131618257127873) true).map Grid.toRows)
private def box36647_3_gram77_right : Option (Grid 11) := box36647_3_gram77_rightRows.map Grid.ofRows
private theorem box36647_3_gram77_right_eq : splitChild? row36647Orientation.signs box36647_3_gram77_run24 0 0 5 6 (131618257127873) true = box36647_3_gram77_right := by decide +kernel

private def box36647_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram77_left.bind (run row36647Orientation.signs 8 0x508450424081405150218120821085a682a642a6a465a265426581652165806585948194986495648654915460525061))).map Grid.toRows)
private def box36647_3_gram78_run0 : Option (Grid 11) := box36647_3_gram78_run0Rows.map Grid.ofRows
private theorem box36647_3_gram78_run0_eq : (box36647_3_gram77_left.bind (run row36647Orientation.signs 8 0x508450424081405150218120821085a682a642a6a465a265426581652165806585948194986495648654915460525061)) = box36647_3_gram78_run0 := by decide +kernel

private def box36647_3_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram78_run0.bind (run row36647Orientation.signs 8 0x508450424081405150218120821085a682a642a6a465a2654265816521658065))).map Grid.toRows)
private def box36647_3_gram78_run8 : Option (Grid 11) := box36647_3_gram78_run8Rows.map Grid.ofRows
private theorem box36647_3_gram78_run8_eq : (box36647_3_gram78_run0.bind (run row36647Orientation.signs 8 0x508450424081405150218120821085a682a642a6a465a2654265816521658065)) = box36647_3_gram78_run8 := by decide +kernel

private def box36647_3_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram78_run8.bind (run row36647Orientation.signs 8 0x508450424081405150218120821085a6))).map Grid.toRows)
private def box36647_3_gram78_run16 : Option (Grid 11) := box36647_3_gram78_run16Rows.map Grid.ofRows
private theorem box36647_3_gram78_run16_eq : (box36647_3_gram78_run8.bind (run row36647Orientation.signs 8 0x508450424081405150218120821085a6)) = box36647_3_gram78_run16 := by decide +kernel

private theorem box36647_3_gram78_run : box36647_3_gram77_left.bind (run row36647Orientation.signs 24 0x508450424081405150218120821085a682a642a6a465a265426581652165806585948194986495648654915460525061) = box36647_3_gram78_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x508450424081405150218120821085a682a642a6a465a265426581652165806585948194986495648654915460525061 box36647_3_gram78_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x508450424081405150218120821085a682a642a6a465a2654265816521658065 box36647_3_gram78_run8_eq (box36647_3_gram78_run16_eq))

def box36647_3_gram78 : Tree 11 := .close 24 0x508450424081405150218120821085a682a642a6a465a265426581652165806585948194986495648654915460525061
private theorem box36647_3_gram78_checked : box36647_3_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram77_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram78_run (by decide +kernel)

private def box36647_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram77_right.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a681a6a26542658065506260525061))).map Grid.toRows)
private def box36647_3_gram79_run0 : Option (Grid 11) := box36647_3_gram79_run0Rows.map Grid.ofRows
private theorem box36647_3_gram79_run0_eq : (box36647_3_gram77_right.bind (run row36647Orientation.signs 8 0x508450424081405185418120821082a681a6a26542658065506260525061)) = box36647_3_gram79_run0 := by decide +kernel

private def box36647_3_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram79_run0.bind (run row36647Orientation.signs 7 0x5084504240814051854181208210))).map Grid.toRows)
private def box36647_3_gram79_run8 : Option (Grid 11) := box36647_3_gram79_run8Rows.map Grid.ofRows
private theorem box36647_3_gram79_run8_eq : (box36647_3_gram79_run0.bind (run row36647Orientation.signs 7 0x5084504240814051854181208210)) = box36647_3_gram79_run8 := by decide +kernel

private theorem box36647_3_gram79_run : box36647_3_gram77_right.bind (run row36647Orientation.signs 15 0x508450424081405185418120821082a681a6a26542658065506260525061) = box36647_3_gram79_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x508450424081405185418120821082a681a6a26542658065506260525061 box36647_3_gram79_run0_eq (box36647_3_gram79_run8_eq)

def box36647_3_gram79 : Tree 11 := .close 15 0x508450424081405185418120821082a681a6a26542658065506260525061
private theorem box36647_3_gram79_checked : box36647_3_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram77_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram79_run (by decide +kernel)

def box36647_3_gram77 : Tree 11 := .split 25 0x85a6958685949864865485a69586865485a6865485a6865485a69864865485a6865486a4615285a642a6a465216550626152 5 6 (131618257127873) box36647_3_gram78 box36647_3_gram79
private theorem box36647_3_gram77_checked : box36647_3_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram75_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram77_run box36647_3_gram77_left_eq box36647_3_gram77_right_eq box36647_3_gram78_checked box36647_3_gram79_checked

def box36647_3_gram75 : Tree 11 := .split 6 0x21a66194915485a686949564 5 6 (118754469714581) box36647_3_gram76 box36647_3_gram77
private theorem box36647_3_gram75_checked : box36647_3_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram74_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram75_run box36647_3_gram75_left_eq box36647_3_gram75_right_eq box36647_3_gram76_checked box36647_3_gram77_checked

private def box36647_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram74_right.bind (run row36647Orientation.signs 7 0x216561949154615221a661949564))).map Grid.toRows)
private def box36647_3_gram80_run0 : Option (Grid 11) := box36647_3_gram80_run0Rows.map Grid.ofRows
private theorem box36647_3_gram80_run0_eq : (box36647_3_gram74_right.bind (run row36647Orientation.signs 7 0x216561949154615221a661949564)) = box36647_3_gram80_run0 := by decide +kernel

private theorem box36647_3_gram80_run : box36647_3_gram74_right.bind (run row36647Orientation.signs 7 0x216561949154615221a661949564) = box36647_3_gram80_run0 :=
  box36647_3_gram80_run0_eq

private def box36647_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram80_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram80_left : Option (Grid 11) := box36647_3_gram80_leftRows.map Grid.ofRows
private theorem box36647_3_gram80_left_eq : splitChild? row36647Orientation.signs box36647_3_gram80_run0 0 0 5 6 (118754469714581) false = box36647_3_gram80_left := by decide +kernel

private def box36647_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram80_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram80_right : Option (Grid 11) := box36647_3_gram80_rightRows.map Grid.ofRows
private theorem box36647_3_gram80_right_eq : splitChild? row36647Orientation.signs box36647_3_gram80_run0 0 0 5 6 (118754469714581) true = box36647_3_gram80_right := by decide +kernel

private def box36647_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram80_left.bind (run row36647Orientation.signs 8 0x806181a6605286a1506160418194986440515021a265a165216591646152))).map Grid.toRows)
private def box36647_3_gram81_run0 : Option (Grid 11) := box36647_3_gram81_run0Rows.map Grid.ofRows
private theorem box36647_3_gram81_run0_eq : (box36647_3_gram80_left.bind (run row36647Orientation.signs 8 0x806181a6605286a1506160418194986440515021a265a165216591646152)) = box36647_3_gram81_run0 := by decide +kernel

private def box36647_3_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram81_run0.bind (run row36647Orientation.signs 7 0x806181a6605286a1506160418194))).map Grid.toRows)
private def box36647_3_gram81_run8 : Option (Grid 11) := box36647_3_gram81_run8Rows.map Grid.ofRows
private theorem box36647_3_gram81_run8_eq : (box36647_3_gram81_run0.bind (run row36647Orientation.signs 7 0x806181a6605286a1506160418194)) = box36647_3_gram81_run8 := by decide +kernel

private theorem box36647_3_gram81_run : box36647_3_gram80_left.bind (run row36647Orientation.signs 15 0x806181a6605286a1506160418194986440515021a265a165216591646152) = box36647_3_gram81_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x806181a6605286a1506160418194986440515021a265a165216591646152 box36647_3_gram81_run0_eq (box36647_3_gram81_run8_eq)

private def box36647_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram81_run8 0 0 4 6 (-157345831954458) false).map Grid.toRows)
private def box36647_3_gram81_left : Option (Grid 11) := box36647_3_gram81_leftRows.map Grid.ofRows
private theorem box36647_3_gram81_left_eq : splitChild? row36647Orientation.signs box36647_3_gram81_run8 0 0 4 6 (-157345831954458) false = box36647_3_gram81_left := by decide +kernel

private def box36647_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram81_run8 0 0 4 6 (-157345831954458) true).map Grid.toRows)
private def box36647_3_gram81_right : Option (Grid 11) := box36647_3_gram81_rightRows.map Grid.ofRows
private theorem box36647_3_gram81_right_eq : splitChild? row36647Orientation.signs box36647_3_gram81_run8 0 0 4 6 (-157345831954458) true = box36647_3_gram81_right := by decide +kernel

private def box36647_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram81_left.bind (run row36647Orientation.signs 8 0x52a6a28686a58562865286a1821085a682a681a6a16586948194619498649164))).map Grid.toRows)
private def box36647_3_gram82_run0 : Option (Grid 11) := box36647_3_gram82_run0Rows.map Grid.ofRows
private theorem box36647_3_gram82_run0_eq : (box36647_3_gram81_left.bind (run row36647Orientation.signs 8 0x52a6a28686a58562865286a1821085a682a681a6a16586948194619498649164)) = box36647_3_gram82_run0 := by decide +kernel

private def box36647_3_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram82_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a58562865286a1821085a6))).map Grid.toRows)
private def box36647_3_gram82_run8 : Option (Grid 11) := box36647_3_gram82_run8Rows.map Grid.ofRows
private theorem box36647_3_gram82_run8_eq : (box36647_3_gram82_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a58562865286a1821085a6)) = box36647_3_gram82_run8 := by decide +kernel

private theorem box36647_3_gram82_run : box36647_3_gram81_left.bind (run row36647Orientation.signs 16 0x52a6a28686a58562865286a1821085a682a681a6a16586948194619498649164) = box36647_3_gram82_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x52a6a28686a58562865286a1821085a682a681a6a16586948194619498649164 box36647_3_gram82_run0_eq (box36647_3_gram82_run8_eq)

def box36647_3_gram82 : Tree 11 := .close 16 0x52a6a28686a58562865286a1821085a682a681a6a16586948194619498649164
private theorem box36647_3_gram82_checked : box36647_3_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram81_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram82_run (by decide +kernel)

private def box36647_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram81_right.bind (run row36647Orientation.signs 8 0x907570835062874280615061904160418210421042a681a682a57495a465a1656194956485649164816440616041))).map Grid.toRows)
private def box36647_3_gram83_run0 : Option (Grid 11) := box36647_3_gram83_run0Rows.map Grid.ofRows
private theorem box36647_3_gram83_run0_eq : (box36647_3_gram81_right.bind (run row36647Orientation.signs 8 0x907570835062874280615061904160418210421042a681a682a57495a465a1656194956485649164816440616041)) = box36647_3_gram83_run0 := by decide +kernel

private def box36647_3_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram83_run0.bind (run row36647Orientation.signs 8 0x907570835062874280615061904160418210421042a681a682a57495a465))).map Grid.toRows)
private def box36647_3_gram83_run8 : Option (Grid 11) := box36647_3_gram83_run8Rows.map Grid.ofRows
private theorem box36647_3_gram83_run8_eq : (box36647_3_gram83_run0.bind (run row36647Orientation.signs 8 0x907570835062874280615061904160418210421042a681a682a57495a465)) = box36647_3_gram83_run8 := by decide +kernel

private def box36647_3_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram83_run8.bind (run row36647Orientation.signs 7 0x9075708350628742806150619041))).map Grid.toRows)
private def box36647_3_gram83_run16 : Option (Grid 11) := box36647_3_gram83_run16Rows.map Grid.ofRows
private theorem box36647_3_gram83_run16_eq : (box36647_3_gram83_run8.bind (run row36647Orientation.signs 7 0x9075708350628742806150619041)) = box36647_3_gram83_run16 := by decide +kernel

private theorem box36647_3_gram83_run : box36647_3_gram81_right.bind (run row36647Orientation.signs 23 0x907570835062874280615061904160418210421042a681a682a57495a465a1656194956485649164816440616041) = box36647_3_gram83_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x907570835062874280615061904160418210421042a681a682a57495a465a1656194956485649164816440616041 box36647_3_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x907570835062874280615061904160418210421042a681a682a57495a465 box36647_3_gram83_run8_eq (box36647_3_gram83_run16_eq))

def box36647_3_gram83 : Tree 11 := .close 23 0x907570835062874280615061904160418210421042a681a682a57495a465a1656194956485649164816440616041
private theorem box36647_3_gram83_checked : box36647_3_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram81_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram83_run (by decide +kernel)

def box36647_3_gram81 : Tree 11 := .split 15 0x806181a6605286a1506160418194986440515021a265a165216591646152 4 6 (-157345831954458) box36647_3_gram82 box36647_3_gram83
private theorem box36647_3_gram81_checked : box36647_3_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram81_run box36647_3_gram81_left_eq box36647_3_gram81_right_eq box36647_3_gram82_checked box36647_3_gram83_checked

private def box36647_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram80_right.bind (run row36647Orientation.signs 8 0x8061605286a15061819498649164615250212165))).map Grid.toRows)
private def box36647_3_gram84_run0 : Option (Grid 11) := box36647_3_gram84_run0Rows.map Grid.ofRows
private theorem box36647_3_gram84_run0_eq : (box36647_3_gram80_right.bind (run row36647Orientation.signs 8 0x8061605286a15061819498649164615250212165)) = box36647_3_gram84_run0 := by decide +kernel

private def box36647_3_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram84_run0.bind (run row36647Orientation.signs 2 0x80616052))).map Grid.toRows)
private def box36647_3_gram84_run8 : Option (Grid 11) := box36647_3_gram84_run8Rows.map Grid.ofRows
private theorem box36647_3_gram84_run8_eq : (box36647_3_gram84_run0.bind (run row36647Orientation.signs 2 0x80616052)) = box36647_3_gram84_run8 := by decide +kernel

private theorem box36647_3_gram84_run : box36647_3_gram80_right.bind (run row36647Orientation.signs 10 0x8061605286a15061819498649164615250212165) = box36647_3_gram84_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x8061605286a15061819498649164615250212165 box36647_3_gram84_run0_eq (box36647_3_gram84_run8_eq)

private def box36647_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram84_run8 0 0 4 6 (-157345831954458) false).map Grid.toRows)
private def box36647_3_gram84_left : Option (Grid 11) := box36647_3_gram84_leftRows.map Grid.ofRows
private theorem box36647_3_gram84_left_eq : splitChild? row36647Orientation.signs box36647_3_gram84_run8 0 0 4 6 (-157345831954458) false = box36647_3_gram84_left := by decide +kernel

private def box36647_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram84_run8 0 0 4 6 (-157345831954458) true).map Grid.toRows)
private def box36647_3_gram84_right : Option (Grid 11) := box36647_3_gram84_rightRows.map Grid.ofRows
private theorem box36647_3_gram84_right_eq : splitChild? row36647Orientation.signs box36647_3_gram84_run8 0 0 4 6 (-157345831954458) true = box36647_3_gram84_right := by decide +kernel

private def box36647_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram84_left.bind (run row36647Orientation.signs 8 0xa285a26582656582856286a1821085a682a681a686948194619498649164))).map Grid.toRows)
private def box36647_3_gram85_run0 : Option (Grid 11) := box36647_3_gram85_run0Rows.map Grid.ofRows
private theorem box36647_3_gram85_run0_eq : (box36647_3_gram84_left.bind (run row36647Orientation.signs 8 0xa285a26582656582856286a1821085a682a681a686948194619498649164)) = box36647_3_gram85_run0 := by decide +kernel

private def box36647_3_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram85_run0.bind (run row36647Orientation.signs 7 0xa285a26582656582856286a18210))).map Grid.toRows)
private def box36647_3_gram85_run8 : Option (Grid 11) := box36647_3_gram85_run8Rows.map Grid.ofRows
private theorem box36647_3_gram85_run8_eq : (box36647_3_gram85_run0.bind (run row36647Orientation.signs 7 0xa285a26582656582856286a18210)) = box36647_3_gram85_run8 := by decide +kernel

private theorem box36647_3_gram85_run : box36647_3_gram84_left.bind (run row36647Orientation.signs 15 0xa285a26582656582856286a1821085a682a681a686948194619498649164) = box36647_3_gram85_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa285a26582656582856286a1821085a682a681a686948194619498649164 box36647_3_gram85_run0_eq (box36647_3_gram85_run8_eq)

def box36647_3_gram85 : Tree 11 := .close 15 0xa285a26582656582856286a1821085a682a681a686948194619498649164
private theorem box36647_3_gram85_checked : box36647_3_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram85_run (by decide +kernel)

private def box36647_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram84_right.bind (run row36647Orientation.signs 8 0xa09880969086a065a9649864a0625062605286a1506190416041a465a165406561949164))).map Grid.toRows)
private def box36647_3_gram86_run0 : Option (Grid 11) := box36647_3_gram86_run0Rows.map Grid.ofRows
private theorem box36647_3_gram86_run0_eq : (box36647_3_gram84_right.bind (run row36647Orientation.signs 8 0xa09880969086a065a9649864a0625062605286a1506190416041a465a165406561949164)) = box36647_3_gram86_run0 := by decide +kernel

private def box36647_3_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram86_run0.bind (run row36647Orientation.signs 8 0xa09880969086a065a9649864a0625062605286a1))).map Grid.toRows)
private def box36647_3_gram86_run8 : Option (Grid 11) := box36647_3_gram86_run8Rows.map Grid.ofRows
private theorem box36647_3_gram86_run8_eq : (box36647_3_gram86_run0.bind (run row36647Orientation.signs 8 0xa09880969086a065a9649864a0625062605286a1)) = box36647_3_gram86_run8 := by decide +kernel

private def box36647_3_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram86_run8.bind (run row36647Orientation.signs 2 0xa0988096))).map Grid.toRows)
private def box36647_3_gram86_run16 : Option (Grid 11) := box36647_3_gram86_run16Rows.map Grid.ofRows
private theorem box36647_3_gram86_run16_eq : (box36647_3_gram86_run8.bind (run row36647Orientation.signs 2 0xa0988096)) = box36647_3_gram86_run16 := by decide +kernel

private theorem box36647_3_gram86_run : box36647_3_gram84_right.bind (run row36647Orientation.signs 18 0xa09880969086a065a9649864a0625062605286a1506190416041a465a165406561949164) = box36647_3_gram86_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa09880969086a065a9649864a0625062605286a1506190416041a465a165406561949164 box36647_3_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa09880969086a065a9649864a0625062605286a1 box36647_3_gram86_run8_eq (box36647_3_gram86_run16_eq))

def box36647_3_gram86 : Tree 11 := .close 18 0xa09880969086a065a9649864a0625062605286a1506190416041a465a165406561949164
private theorem box36647_3_gram86_checked : box36647_3_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram84_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram86_run (by decide +kernel)

def box36647_3_gram84 : Tree 11 := .split 10 0x8061605286a15061819498649164615250212165 4 6 (-157345831954458) box36647_3_gram85 box36647_3_gram86
private theorem box36647_3_gram84_checked : box36647_3_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram80_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram84_run box36647_3_gram84_left_eq box36647_3_gram84_right_eq box36647_3_gram85_checked box36647_3_gram86_checked

def box36647_3_gram80 : Tree 11 := .split 7 0x216561949154615221a661949564 5 6 (118754469714581) box36647_3_gram81 box36647_3_gram84
private theorem box36647_3_gram80_checked : box36647_3_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram74_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram80_run box36647_3_gram80_left_eq box36647_3_gram80_right_eq box36647_3_gram81_checked box36647_3_gram84_checked

def box36647_3_gram74 : Tree 11 := .split 3 0x61529154a451 4 6 (-170209619367750) box36647_3_gram75 box36647_3_gram80
private theorem box36647_3_gram74_checked : box36647_3_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram73_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram74_run box36647_3_gram74_left_eq box36647_3_gram74_right_eq box36647_3_gram75_checked box36647_3_gram80_checked

private theorem box36647_3_gram87_run : box36647_3_gram73_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram73_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram73_right

private def box36647_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram73_right 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram87_left : Option (Grid 11) := box36647_3_gram87_leftRows.map Grid.ofRows
private theorem box36647_3_gram87_left_eq : splitChild? row36647Orientation.signs box36647_3_gram73_right 0 0 4 6 (-170209619367750) false = box36647_3_gram87_left := by decide +kernel

private def box36647_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram73_right 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram87_right : Option (Grid 11) := box36647_3_gram87_rightRows.map Grid.ofRows
private theorem box36647_3_gram87_right_eq : splitChild? row36647Orientation.signs box36647_3_gram73_right 0 0 4 6 (-170209619367750) true = box36647_3_gram87_right := by decide +kernel

private def box36647_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram87_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564))).map Grid.toRows)
private def box36647_3_gram88_run0 : Option (Grid 11) := box36647_3_gram88_run0Rows.map Grid.ofRows
private theorem box36647_3_gram88_run0_eq : (box36647_3_gram87_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564)) = box36647_3_gram88_run0 := by decide +kernel

private theorem box36647_3_gram88_run : box36647_3_gram87_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564) = box36647_3_gram88_run0 :=
  box36647_3_gram88_run0_eq

private def box36647_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram88_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram88_left : Option (Grid 11) := box36647_3_gram88_leftRows.map Grid.ofRows
private theorem box36647_3_gram88_left_eq : splitChild? row36647Orientation.signs box36647_3_gram88_run0 0 0 5 6 (118754469714581) false = box36647_3_gram88_left := by decide +kernel

private def box36647_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram88_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram88_right : Option (Grid 11) := box36647_3_gram88_rightRows.map Grid.ofRows
private theorem box36647_3_gram88_right_eq : splitChild? row36647Orientation.signs box36647_3_gram88_run0 0 0 5 6 (118754469714581) true = box36647_3_gram88_right := by decide +kernel

private def box36647_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram88_left.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a4619491546152425143a842a621a6a465a2659564))).map Grid.toRows)
private def box36647_3_gram89_run0 : Option (Grid 11) := box36647_3_gram89_run0Rows.map Grid.ofRows
private theorem box36647_3_gram89_run0_eq : (box36647_3_gram88_left.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a4619491546152425143a842a621a6a465a2659564)) = box36647_3_gram89_run0 := by decide +kernel

private def box36647_3_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram89_run0.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a461949154))).map Grid.toRows)
private def box36647_3_gram89_run8 : Option (Grid 11) := box36647_3_gram89_run8Rows.map Grid.ofRows
private theorem box36647_3_gram89_run8_eq : (box36647_3_gram89_run0.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a461949154)) = box36647_3_gram89_run8 := by decide +kernel

private def box36647_3_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram89_run8.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a68654))).map Grid.toRows)
private def box36647_3_gram89_run16 : Option (Grid 11) := box36647_3_gram89_run16Rows.map Grid.ofRows
private theorem box36647_3_gram89_run16_eq : (box36647_3_gram89_run8.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a68654)) = box36647_3_gram89_run16 := by decide +kernel

private def box36647_3_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram89_run16.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120))).map Grid.toRows)
private def box36647_3_gram89_run24 : Option (Grid 11) := box36647_3_gram89_run24Rows.map Grid.ofRows
private theorem box36647_3_gram89_run24_eq : (box36647_3_gram89_run16.bind (run row36647Orientation.signs 8 0x85a686543120321085a686543120321085a686543120321085a686543120)) = box36647_3_gram89_run24 := by decide +kernel

private def box36647_3_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram89_run24.bind (run row36647Orientation.signs 7 0x85a686543120321085a686543120))).map Grid.toRows)
private def box36647_3_gram89_run32 : Option (Grid 11) := box36647_3_gram89_run32Rows.map Grid.ofRows
private theorem box36647_3_gram89_run32_eq : (box36647_3_gram89_run24.bind (run row36647Orientation.signs 7 0x85a686543120321085a686543120)) = box36647_3_gram89_run32 := by decide +kernel

private theorem box36647_3_gram89_run : box36647_3_gram88_left.bind (run row36647Orientation.signs 39 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a4619491546152425143a842a621a6a465a2659564) = box36647_3_gram89_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a4619491546152425143a842a621a6a465a2659564 box36647_3_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a461949154 box36647_3_gram89_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a68654 box36647_3_gram89_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x85a686543120321085a686543120321085a686543120321085a686543120 box36647_3_gram89_run24_eq (box36647_3_gram89_run32_eq))))

private def box36647_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram89_run32 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram89_left : Option (Grid 11) := box36647_3_gram89_leftRows.map Grid.ofRows
private theorem box36647_3_gram89_left_eq : splitChild? row36647Orientation.signs box36647_3_gram89_run32 0 0 4 5 (28707957821539) false = box36647_3_gram89_left := by decide +kernel

private def box36647_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram89_run32 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram89_right : Option (Grid 11) := box36647_3_gram89_rightRows.map Grid.ofRows
private theorem box36647_3_gram89_right_eq : splitChild? row36647Orientation.signs box36647_3_gram89_run32 0 0 4 5 (28707957821539) true = box36647_3_gram89_right := by decide +kernel

private def box36647_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram89_left.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a686949564865461542154a452645242514051))).map Grid.toRows)
private def box36647_3_gram90_run0 : Option (Grid 11) := box36647_3_gram90_run0Rows.map Grid.ofRows
private theorem box36647_3_gram90_run0_eq : (box36647_3_gram89_left.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a686949564865461542154a452645242514051)) = box36647_3_gram90_run0 := by decide +kernel

private def box36647_3_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram90_run0.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a68694))).map Grid.toRows)
private def box36647_3_gram90_run8 : Option (Grid 11) := box36647_3_gram90_run8Rows.map Grid.ofRows
private theorem box36647_3_gram90_run8_eq : (box36647_3_gram90_run0.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a68694)) = box36647_3_gram90_run8 := by decide +kernel

private def box36647_3_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram90_run8.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054))).map Grid.toRows)
private def box36647_3_gram90_run16 : Option (Grid 11) := box36647_3_gram90_run16Rows.map Grid.ofRows
private theorem box36647_3_gram90_run16_eq : (box36647_3_gram90_run8.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054)) = box36647_3_gram90_run16 := by decide +kernel

private def box36647_3_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram90_run16.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a68694))).map Grid.toRows)
private def box36647_3_gram90_run24 : Option (Grid 11) := box36647_3_gram90_run24Rows.map Grid.ofRows
private theorem box36647_3_gram90_run24_eq : (box36647_3_gram90_run16.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a68654805493824081405150218120821085a682a68694)) = box36647_3_gram90_run24 := by decide +kernel

private def box36647_3_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram90_run24.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a6865480549382))).map Grid.toRows)
private def box36647_3_gram90_run32 : Option (Grid 11) := box36647_3_gram90_run32Rows.map Grid.ofRows
private theorem box36647_3_gram90_run32_eq : (box36647_3_gram90_run24.bind (run row36647Orientation.signs 8 0x504343825042408181208210539782a6865480549382)) = box36647_3_gram90_run32 := by decide +kernel

private def box36647_3_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram90_run32.bind (run row36647Orientation.signs 3 0x504343825042))).map Grid.toRows)
private def box36647_3_gram90_run40 : Option (Grid 11) := box36647_3_gram90_run40Rows.map Grid.ofRows
private theorem box36647_3_gram90_run40_eq : (box36647_3_gram90_run32.bind (run row36647Orientation.signs 3 0x504343825042)) = box36647_3_gram90_run40 := by decide +kernel

private theorem box36647_3_gram90_run : box36647_3_gram89_left.bind (run row36647Orientation.signs 43 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a686949564865461542154a452645242514051) = box36647_3_gram90_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a686949564865461542154a452645242514051 box36647_3_gram90_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a68694 box36647_3_gram90_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054 box36647_3_gram90_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x504343825042408181208210539782a68654805493824081405150218120821085a682a68694 box36647_3_gram90_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x504343825042408181208210539782a6865480549382 box36647_3_gram90_run32_eq (box36647_3_gram90_run40_eq)))))

def box36647_3_gram90 : Tree 11 := .close 43 0x504343825042408181208210539782a68654805493824081405150218120821085a682a6869481949864916486549254915421548054645240518041502185a642a681a686949564865461542154a452645242514051
private theorem box36647_3_gram90_checked : box36647_3_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram90_run (by decide +kernel)

private def box36647_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram89_right.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6a4658694865461542154645242513210))).map Grid.toRows)
private def box36647_3_gram91_run0 : Option (Grid 11) := box36647_3_gram91_run0Rows.map Grid.ofRows
private theorem box36647_3_gram91_run0_eq : (box36647_3_gram89_right.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6a4658694865461542154645242513210)) = box36647_3_gram91_run0 := by decide +kernel

private def box36647_3_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram91_run0.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6))).map Grid.toRows)
private def box36647_3_gram91_run8 : Option (Grid 11) := box36647_3_gram91_run8Rows.map Grid.ofRows
private theorem box36647_3_gram91_run8_eq : (box36647_3_gram91_run0.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6)) = box36647_3_gram91_run8 := by decide +kernel

private def box36647_3_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram91_run8.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a46586949564865481542154))).map Grid.toRows)
private def box36647_3_gram91_run16 : Option (Grid 11) := box36647_3_gram91_run16Rows.map Grid.ofRows
private theorem box36647_3_gram91_run16_eq : (box36647_3_gram91_run8.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a46586949564865481542154)) = box36647_3_gram91_run16 := by decide +kernel

private def box36647_3_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram91_run16.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a6))).map Grid.toRows)
private def box36647_3_gram91_run24 : Option (Grid 11) := box36647_3_gram91_run24Rows.map Grid.ofRows
private theorem box36647_3_gram91_run24_eq : (box36647_3_gram91_run16.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a6)) = box36647_3_gram91_run24 := by decide +kernel

private def box36647_3_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram91_run24.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a46586949384918498649564865481548054))).map Grid.toRows)
private def box36647_3_gram91_run32 : Option (Grid 11) := box36647_3_gram91_run32Rows.map Grid.ofRows
private theorem box36647_3_gram91_run32_eq : (box36647_3_gram91_run24.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a46586949384918498649564865481548054)) = box36647_3_gram91_run32 := by decide +kernel

private def box36647_3_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram91_run32.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a465))).map Grid.toRows)
private def box36647_3_gram91_run40 : Option (Grid 11) := box36647_3_gram91_run40Rows.map Grid.ofRows
private theorem box36647_3_gram91_run40_eq : (box36647_3_gram91_run32.bind (run row36647Orientation.signs 8 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a465)) = box36647_3_gram91_run40 := by decide +kernel

private def box36647_3_gram91_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram91_run40.bind (run row36647Orientation.signs 8 0x539885975397958793759864956486549354875364528742))).map Grid.toRows)
private def box36647_3_gram91_run48 : Option (Grid 11) := box36647_3_gram91_run48Rows.map Grid.ofRows
private theorem box36647_3_gram91_run48_eq : (box36647_3_gram91_run40.bind (run row36647Orientation.signs 8 0x539885975397958793759864956486549354875364528742)) = box36647_3_gram91_run48 := by decide +kernel

private def box36647_3_gram91_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram91_run48.bind (run row36647Orientation.signs 4 0x5398859753979587))).map Grid.toRows)
private def box36647_3_gram91_run56 : Option (Grid 11) := box36647_3_gram91_run56Rows.map Grid.ofRows
private theorem box36647_3_gram91_run56_eq : (box36647_3_gram91_run48.bind (run row36647Orientation.signs 4 0x5398859753979587)) = box36647_3_gram91_run56 := by decide +kernel

private theorem box36647_3_gram91_run : box36647_3_gram89_right.bind (run row36647Orientation.signs 60 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6a4658694865461542154645242513210) = box36647_3_gram91_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6a4658694865461542154645242513210 box36647_3_gram91_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6 box36647_3_gram91_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a46586949564865481542154 box36647_3_gram91_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a6 box36647_3_gram91_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a46586949384918498649564865481548054 box36647_3_gram91_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a465 box36647_3_gram91_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x539885975397958793759864956486549354875364528742 box36647_3_gram91_run48_eq (box36647_3_gram91_run56_eq)))))))

def box36647_3_gram91 : Tree 11 := .close 60 0x5398859753979587937598649564865493548753645287428542534295418210539785a642a6a4658694938491849864956486548154805443826452408140515021821085a682a642a67495a465869495648654815421548054645240518041502185a642a681a6a4658694865461542154645242513210
private theorem box36647_3_gram91_checked : box36647_3_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram89_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram91_run (by decide +kernel)

def box36647_3_gram89 : Tree 11 := .split 39 0x85a686543120321085a686543120321085a686543120321085a686543120321085a68654312085a6865485a686544051502185a62154216586a4619491546152425143a842a621a6a465a2659564 4 5 (28707957821539) box36647_3_gram90 box36647_3_gram91
private theorem box36647_3_gram89_checked : box36647_3_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram88_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram89_run box36647_3_gram89_left_eq box36647_3_gram89_right_eq box36647_3_gram90_checked box36647_3_gram91_checked

private def box36647_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram88_right.bind (run row36647Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box36647_3_gram92_run0 : Option (Grid 11) := box36647_3_gram92_run0Rows.map Grid.ofRows
private theorem box36647_3_gram92_run0_eq : (box36647_3_gram88_right.bind (run row36647Orientation.signs 3 0x82a642a6a265)) = box36647_3_gram92_run0 := by decide +kernel

private theorem box36647_3_gram92_run : box36647_3_gram88_right.bind (run row36647Orientation.signs 3 0x82a642a6a265) = box36647_3_gram92_run0 :=
  box36647_3_gram92_run0_eq

private def box36647_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram92_run0 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram92_left : Option (Grid 11) := box36647_3_gram92_leftRows.map Grid.ofRows
private theorem box36647_3_gram92_left_eq : splitChild? row36647Orientation.signs box36647_3_gram92_run0 0 0 4 5 (28707957821539) false = box36647_3_gram92_left := by decide +kernel

private def box36647_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram92_run0 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram92_right : Option (Grid 11) := box36647_3_gram92_rightRows.map Grid.ofRows
private theorem box36647_3_gram92_right_eq : splitChild? row36647Orientation.signs box36647_3_gram92_run0 0 0 4 5 (28707957821539) true = box36647_3_gram92_right := by decide +kernel

private def box36647_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram92_left.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a4619491546452425121a6a4654265619495649154))).map Grid.toRows)
private def box36647_3_gram93_run0 : Option (Grid 11) := box36647_3_gram93_run0Rows.map Grid.ofRows
private theorem box36647_3_gram93_run0_eq : (box36647_3_gram92_left.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a4619491546452425121a6a4654265619495649154)) = box36647_3_gram93_run0 := by decide +kernel

private def box36647_3_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram93_run0.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a461949154))).map Grid.toRows)
private def box36647_3_gram93_run8 : Option (Grid 11) := box36647_3_gram93_run8Rows.map Grid.ofRows
private theorem box36647_3_gram93_run8_eq : (box36647_3_gram93_run0.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a461949154)) = box36647_3_gram93_run8 := by decide +kernel

private def box36647_3_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram93_run8.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a62165869495648654))).map Grid.toRows)
private def box36647_3_gram93_run16 : Option (Grid 11) := box36647_3_gram93_run16Rows.map Grid.ofRows
private theorem box36647_3_gram93_run16_eq : (box36647_3_gram93_run8.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a62165869495648654)) = box36647_3_gram93_run16 := by decide +kernel

private def box36647_3_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram93_run16.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154))).map Grid.toRows)
private def box36647_3_gram93_run24 : Option (Grid 11) := box36647_3_gram93_run24Rows.map Grid.ofRows
private theorem box36647_3_gram93_run24_eq : (box36647_3_gram93_run16.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154)) = box36647_3_gram93_run24 := by decide +kernel

private def box36647_3_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram93_run24.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a6806586546152))).map Grid.toRows)
private def box36647_3_gram93_run32 : Option (Grid 11) := box36647_3_gram93_run32Rows.map Grid.ofRows
private theorem box36647_3_gram93_run32_eq : (box36647_3_gram93_run24.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a6806586546152)) = box36647_3_gram93_run32 := by decide +kernel

private def box36647_3_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram93_run32.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a6))).map Grid.toRows)
private def box36647_3_gram93_run40 : Option (Grid 11) := box36647_3_gram93_run40Rows.map Grid.ofRows
private theorem box36647_3_gram93_run40_eq : (box36647_3_gram93_run32.bind (run row36647Orientation.signs 8 0x542040a84085a0845084504240818041812082108254805485a6)) = box36647_3_gram93_run40 := by decide +kernel

private def box36647_3_gram93_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram93_run40.bind (run row36647Orientation.signs 5 0x542040a84085a0845084))).map Grid.toRows)
private def box36647_3_gram93_run48 : Option (Grid 11) := box36647_3_gram93_run48Rows.map Grid.ofRows
private theorem box36647_3_gram93_run48_eq : (box36647_3_gram93_run40.bind (run row36647Orientation.signs 5 0x542040a84085a0845084)) = box36647_3_gram93_run48 := by decide +kernel

private theorem box36647_3_gram93_run : box36647_3_gram92_left.bind (run row36647Orientation.signs 53 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a4619491546452425121a6a4654265619495649154) = box36647_3_gram93_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a4619491546452425121a6a4654265619495649154 box36647_3_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a461949154 box36647_3_gram93_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a62165869495648654 box36647_3_gram93_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154 box36647_3_gram93_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a6806586546152 box36647_3_gram93_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x542040a84085a0845084504240818041812082108254805485a6 box36647_3_gram93_run40_eq (box36647_3_gram93_run48_eq))))))

def box36647_3_gram93 : Tree 11 := .close 53 0x542040a84085a0845084504240818041812082108254805485a681a6865485a6865485a68065865461524051a021502185a66194865491542154a0626052506185a6216586949564865464526152425185a621a686a4619491546452425121a6a4654265619495649154
private theorem box36647_3_gram93_checked : box36647_3_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram92_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram93_run (by decide +kernel)

private def box36647_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram92_right.bind (run row36647Orientation.signs 8 0x91549041804181a68694a964956464526152a0524251405150212154425121a66194915442659564))).map Grid.toRows)
private def box36647_3_gram94_run0 : Option (Grid 11) := box36647_3_gram94_run0Rows.map Grid.ofRows
private theorem box36647_3_gram94_run0_eq : (box36647_3_gram92_right.bind (run row36647Orientation.signs 8 0x91549041804181a68694a964956464526152a0524251405150212154425121a66194915442659564)) = box36647_3_gram94_run0 := by decide +kernel

private def box36647_3_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram94_run0.bind (run row36647Orientation.signs 8 0x91549041804181a68694a964956464526152a05242514051))).map Grid.toRows)
private def box36647_3_gram94_run8 : Option (Grid 11) := box36647_3_gram94_run8Rows.map Grid.ofRows
private theorem box36647_3_gram94_run8_eq : (box36647_3_gram94_run0.bind (run row36647Orientation.signs 8 0x91549041804181a68694a964956464526152a05242514051)) = box36647_3_gram94_run8 := by decide +kernel

private def box36647_3_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram94_run8.bind (run row36647Orientation.signs 4 0x91549041804181a6))).map Grid.toRows)
private def box36647_3_gram94_run16 : Option (Grid 11) := box36647_3_gram94_run16Rows.map Grid.ofRows
private theorem box36647_3_gram94_run16_eq : (box36647_3_gram94_run8.bind (run row36647Orientation.signs 4 0x91549041804181a6)) = box36647_3_gram94_run16 := by decide +kernel

private theorem box36647_3_gram94_run : box36647_3_gram92_right.bind (run row36647Orientation.signs 20 0x91549041804181a68694a964956464526152a0524251405150212154425121a66194915442659564) = box36647_3_gram94_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x91549041804181a68694a964956464526152a0524251405150212154425121a66194915442659564 box36647_3_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x91549041804181a68694a964956464526152a05242514051 box36647_3_gram94_run8_eq (box36647_3_gram94_run16_eq))

private def box36647_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram94_run16 0 0 5 6 (131618257127873) false).map Grid.toRows)
private def box36647_3_gram94_left : Option (Grid 11) := box36647_3_gram94_leftRows.map Grid.ofRows
private theorem box36647_3_gram94_left_eq : splitChild? row36647Orientation.signs box36647_3_gram94_run16 0 0 5 6 (131618257127873) false = box36647_3_gram94_left := by decide +kernel

private def box36647_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram94_run16 0 0 5 6 (131618257127873) true).map Grid.toRows)
private def box36647_3_gram94_right : Option (Grid 11) := box36647_3_gram94_rightRows.map Grid.ofRows
private theorem box36647_3_gram94_right_eq : splitChild? row36647Orientation.signs box36647_3_gram94_run16 0 0 5 6 (131618257127873) true = box36647_3_gram94_right := by decide +kernel

private def box36647_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram94_left.bind (run row36647Orientation.signs 8 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a4654265a165216586949564615464526152))).map Grid.toRows)
private def box36647_3_gram95_run0 : Option (Grid 11) := box36647_3_gram95_run0Rows.map Grid.ofRows
private theorem box36647_3_gram95_run0_eq : (box36647_3_gram94_left.bind (run row36647Orientation.signs 8 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a4654265a165216586949564615464526152)) = box36647_3_gram95_run0 := by decide +kernel

private def box36647_3_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram95_run0.bind (run row36647Orientation.signs 8 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a465))).map Grid.toRows)
private def box36647_3_gram95_run8 : Option (Grid 11) := box36647_3_gram95_run8Rows.map Grid.ofRows
private theorem box36647_3_gram95_run8_eq : (box36647_3_gram95_run0.bind (run row36647Orientation.signs 8 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a465)) = box36647_3_gram95_run8 := by decide +kernel

private def box36647_3_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram95_run8.bind (run row36647Orientation.signs 8 0xa065a08450848073a452605287427042504240815061))).map Grid.toRows)
private def box36647_3_gram95_run16 : Option (Grid 11) := box36647_3_gram95_run16Rows.map Grid.ofRows
private theorem box36647_3_gram95_run16_eq : (box36647_3_gram95_run8.bind (run row36647Orientation.signs 8 0xa065a08450848073a452605287427042504240815061)) = box36647_3_gram95_run16 := by decide +kernel

private def box36647_3_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram95_run16.bind (run row36647Orientation.signs 3 0xa065a0845084))).map Grid.toRows)
private def box36647_3_gram95_run24 : Option (Grid 11) := box36647_3_gram95_run24Rows.map Grid.ofRows
private theorem box36647_3_gram95_run24_eq : (box36647_3_gram95_run16.bind (run row36647Orientation.signs 3 0xa065a0845084)) = box36647_3_gram95_run24 := by decide +kernel

private theorem box36647_3_gram95_run : box36647_3_gram94_left.bind (run row36647Orientation.signs 27 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a4654265a165216586949564615464526152) = box36647_3_gram95_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a4654265a165216586949564615464526152 box36647_3_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a465 box36647_3_gram95_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa065a08450848073a452605287427042504240815061 box36647_3_gram95_run16_eq (box36647_3_gram95_run24_eq)))

def box36647_3_gram95 : Tree 11 := .close 27 0xa065a08450848073a4526052874270425042408150614051854180415021821081a67495a4654265a165216586949564615464526152
private theorem box36647_3_gram95_checked : box36647_3_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram94_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram95_run (by decide +kernel)

private def box36647_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram94_right.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a16586949564615476526452615260525061))).map Grid.toRows)
private def box36647_3_gram96_run0 : Option (Grid 11) := box36647_3_gram96_run0Rows.map Grid.ofRows
private theorem box36647_3_gram96_run0_eq : (box36647_3_gram94_right.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a16586949564615476526452615260525061)) = box36647_3_gram96_run0 := by decide +kernel

private def box36647_3_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram96_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a165))).map Grid.toRows)
private def box36647_3_gram96_run8 : Option (Grid 11) := box36647_3_gram96_run8Rows.map Grid.ofRows
private theorem box36647_3_gram96_run8_eq : (box36647_3_gram96_run0.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a165)) = box36647_3_gram96_run8 := by decide +kernel

private def box36647_3_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram96_run8.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a084985421549054a4524081a961))).map Grid.toRows)
private def box36647_3_gram96_run16 : Option (Grid 11) := box36647_3_gram96_run16Rows.map Grid.ofRows
private theorem box36647_3_gram96_run16_eq : (box36647_3_gram96_run8.bind (run row36647Orientation.signs 8 0x9420421090a840a89276a084985421549054a4524081a961)) = box36647_3_gram96_run16 := by decide +kernel

private def box36647_3_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram96_run16.bind (run row36647Orientation.signs 4 0x9420421090a840a8))).map Grid.toRows)
private def box36647_3_gram96_run24 : Option (Grid 11) := box36647_3_gram96_run24Rows.map Grid.ofRows
private theorem box36647_3_gram96_run24_eq : (box36647_3_gram96_run16.bind (run row36647Orientation.signs 4 0x9420421090a840a8)) = box36647_3_gram96_run24 := by decide +kernel

private theorem box36647_3_gram96_run : box36647_3_gram94_right.bind (run row36647Orientation.signs 28 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a16586949564615476526452615260525061) = box36647_3_gram96_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a16586949564615476526452615260525061 box36647_3_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a165 box36647_3_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x9420421090a840a89276a084985421549054a4524081a961 box36647_3_gram96_run16_eq (box36647_3_gram96_run24_eq)))

def box36647_3_gram96 : Tree 11 := .close 28 0x9420421090a840a89276a084985421549054a4524081a961a061804185a681a6a465a2654265a16586949564615476526452615260525061
private theorem box36647_3_gram96_checked : box36647_3_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram96_run (by decide +kernel)

def box36647_3_gram94 : Tree 11 := .split 20 0x91549041804181a68694a964956464526152a0524251405150212154425121a66194915442659564 5 6 (131618257127873) box36647_3_gram95 box36647_3_gram96
private theorem box36647_3_gram94_checked : box36647_3_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram92_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram94_run box36647_3_gram94_left_eq box36647_3_gram94_right_eq box36647_3_gram95_checked box36647_3_gram96_checked

def box36647_3_gram92 : Tree 11 := .split 3 0x82a642a6a265 4 5 (28707957821539) box36647_3_gram93 box36647_3_gram94
private theorem box36647_3_gram92_checked : box36647_3_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram88_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram92_run box36647_3_gram92_left_eq box36647_3_gram92_right_eq box36647_3_gram93_checked box36647_3_gram94_checked

def box36647_3_gram88 : Tree 11 := .split 6 0x619498649154a49686949564 5 6 (118754469714581) box36647_3_gram89 box36647_3_gram92
private theorem box36647_3_gram88_checked : box36647_3_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram87_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram88_run box36647_3_gram88_left_eq box36647_3_gram88_right_eq box36647_3_gram89_checked box36647_3_gram92_checked

private def box36647_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram87_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_3_gram97_run0 : Option (Grid 11) := box36647_3_gram97_run0Rows.map Grid.ofRows
private theorem box36647_3_gram97_run0_eq : (box36647_3_gram87_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_3_gram97_run0 := by decide +kernel

private theorem box36647_3_gram97_run : box36647_3_gram87_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_3_gram97_run0 :=
  box36647_3_gram97_run0_eq

private def box36647_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram97_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram97_left : Option (Grid 11) := box36647_3_gram97_leftRows.map Grid.ofRows
private theorem box36647_3_gram97_left_eq : splitChild? row36647Orientation.signs box36647_3_gram97_run0 0 0 5 6 (118754469714581) false = box36647_3_gram97_left := by decide +kernel

private def box36647_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram97_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram97_right : Option (Grid 11) := box36647_3_gram97_rightRows.map Grid.ofRows
private theorem box36647_3_gram97_right_eq : splitChild? row36647Orientation.signs box36647_3_gram97_run0 0 0 5 6 (118754469714581) true = box36647_3_gram97_right := by decide +kernel

private def box36647_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram97_left.bind (run row36647Orientation.signs 6 0x6542425142a6a46521656152))).map Grid.toRows)
private def box36647_3_gram98_run0 : Option (Grid 11) := box36647_3_gram98_run0Rows.map Grid.ofRows
private theorem box36647_3_gram98_run0_eq : (box36647_3_gram97_left.bind (run row36647Orientation.signs 6 0x6542425142a6a46521656152)) = box36647_3_gram98_run0 := by decide +kernel

private theorem box36647_3_gram98_run : box36647_3_gram97_left.bind (run row36647Orientation.signs 6 0x6542425142a6a46521656152) = box36647_3_gram98_run0 :=
  box36647_3_gram98_run0_eq

def box36647_3_gram98 : Tree 11 := .close 6 0x6542425142a6a46521656152
private theorem box36647_3_gram98_checked : box36647_3_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram97_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram98_run (by decide +kernel)

private def box36647_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram97_right.bind (run row36647Orientation.signs 3 0x654242514265))).map Grid.toRows)
private def box36647_3_gram99_run0 : Option (Grid 11) := box36647_3_gram99_run0Rows.map Grid.ofRows
private theorem box36647_3_gram99_run0_eq : (box36647_3_gram97_right.bind (run row36647Orientation.signs 3 0x654242514265)) = box36647_3_gram99_run0 := by decide +kernel

private theorem box36647_3_gram99_run : box36647_3_gram97_right.bind (run row36647Orientation.signs 3 0x654242514265) = box36647_3_gram99_run0 :=
  box36647_3_gram99_run0_eq

def box36647_3_gram99 : Tree 11 := .close 3 0x654242514265
private theorem box36647_3_gram99_checked : box36647_3_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram97_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram99_run (by decide +kernel)

def box36647_3_gram97 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (118754469714581) box36647_3_gram98 box36647_3_gram99
private theorem box36647_3_gram97_checked : box36647_3_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram97_run box36647_3_gram97_left_eq box36647_3_gram97_right_eq box36647_3_gram98_checked box36647_3_gram99_checked

def box36647_3_gram87 : Tree 11 := .split 0 0x0 4 6 (-170209619367750) box36647_3_gram88 box36647_3_gram97
private theorem box36647_3_gram87_checked : box36647_3_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram73_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram87_run box36647_3_gram87_left_eq box36647_3_gram87_right_eq box36647_3_gram88_checked box36647_3_gram97_checked

def box36647_3_gram73 : Tree 11 := .split 2 0xa4968694 4 5 (15844170408247) box36647_3_gram74 box36647_3_gram87
private theorem box36647_3_gram73_checked : box36647_3_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram73_run box36647_3_gram73_left_eq box36647_3_gram73_right_eq box36647_3_gram74_checked box36647_3_gram87_checked

private def box36647_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram72_right.bind (run row36647Orientation.signs 6 0xa45221a64265615242a66194))).map Grid.toRows)
private def box36647_3_gram100_run0 : Option (Grid 11) := box36647_3_gram100_run0Rows.map Grid.ofRows
private theorem box36647_3_gram100_run0_eq : (box36647_3_gram72_right.bind (run row36647Orientation.signs 6 0xa45221a64265615242a66194)) = box36647_3_gram100_run0 := by decide +kernel

private theorem box36647_3_gram100_run : box36647_3_gram72_right.bind (run row36647Orientation.signs 6 0xa45221a64265615242a66194) = box36647_3_gram100_run0 :=
  box36647_3_gram100_run0_eq

private def box36647_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram100_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram100_left : Option (Grid 11) := box36647_3_gram100_leftRows.map Grid.ofRows
private theorem box36647_3_gram100_left_eq : splitChild? row36647Orientation.signs box36647_3_gram100_run0 0 0 4 5 (15844170408247) false = box36647_3_gram100_left := by decide +kernel

private def box36647_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram100_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram100_right : Option (Grid 11) := box36647_3_gram100_rightRows.map Grid.ofRows
private theorem box36647_3_gram100_right_eq : splitChild? row36647Orientation.signs box36647_3_gram100_run0 0 0 4 5 (15844170408247) true = box36647_3_gram100_right := by decide +kernel

private def box36647_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram100_left.bind (run row36647Orientation.signs 6 0x615221a6a465619491544251))).map Grid.toRows)
private def box36647_3_gram101_run0 : Option (Grid 11) := box36647_3_gram101_run0Rows.map Grid.ofRows
private theorem box36647_3_gram101_run0_eq : (box36647_3_gram100_left.bind (run row36647Orientation.signs 6 0x615221a6a465619491544251)) = box36647_3_gram101_run0 := by decide +kernel

private theorem box36647_3_gram101_run : box36647_3_gram100_left.bind (run row36647Orientation.signs 6 0x615221a6a465619491544251) = box36647_3_gram101_run0 :=
  box36647_3_gram101_run0_eq

private def box36647_3_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram101_run0 0 0 4 6 (-118754469714583) false).map Grid.toRows)
private def box36647_3_gram101_left : Option (Grid 11) := box36647_3_gram101_leftRows.map Grid.ofRows
private theorem box36647_3_gram101_left_eq : splitChild? row36647Orientation.signs box36647_3_gram101_run0 0 0 4 6 (-118754469714583) false = box36647_3_gram101_left := by decide +kernel

private def box36647_3_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram101_run0 0 0 4 6 (-118754469714583) true).map Grid.toRows)
private def box36647_3_gram101_right : Option (Grid 11) := box36647_3_gram101_rightRows.map Grid.ofRows
private theorem box36647_3_gram101_right_eq : splitChild? row36647Orientation.signs box36647_3_gram101_run0 0 0 4 6 (-118754469714583) true = box36647_3_gram101_right := by decide +kernel

private def box36647_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram101_left.bind (run row36647Orientation.signs 8 0x6384615286a140515021312043a821658194619498649164))).map Grid.toRows)
private def box36647_3_gram102_run0 : Option (Grid 11) := box36647_3_gram102_run0Rows.map Grid.ofRows
private theorem box36647_3_gram102_run0_eq : (box36647_3_gram101_left.bind (run row36647Orientation.signs 8 0x6384615286a140515021312043a821658194619498649164)) = box36647_3_gram102_run0 := by decide +kernel

private def box36647_3_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram102_run0.bind (run row36647Orientation.signs 4 0x6384615286a14051))).map Grid.toRows)
private def box36647_3_gram102_run8 : Option (Grid 11) := box36647_3_gram102_run8Rows.map Grid.ofRows
private theorem box36647_3_gram102_run8_eq : (box36647_3_gram102_run0.bind (run row36647Orientation.signs 4 0x6384615286a14051)) = box36647_3_gram102_run8 := by decide +kernel

private theorem box36647_3_gram102_run : box36647_3_gram101_left.bind (run row36647Orientation.signs 12 0x6384615286a140515021312043a821658194619498649164) = box36647_3_gram102_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6384615286a140515021312043a821658194619498649164 box36647_3_gram102_run0_eq (box36647_3_gram102_run8_eq)

private def box36647_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram102_run8 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram102_left : Option (Grid 11) := box36647_3_gram102_leftRows.map Grid.ofRows
private theorem box36647_3_gram102_left_eq : splitChild? row36647Orientation.signs box36647_3_gram102_run8 0 0 5 6 (118754469714581) false = box36647_3_gram102_left := by decide +kernel

private def box36647_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram102_run8 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram102_right : Option (Grid 11) := box36647_3_gram102_rightRows.map Grid.ofRows
private theorem box36647_3_gram102_right_eq : splitChild? row36647Orientation.signs box36647_3_gram102_run8 0 0 5 6 (118754469714581) true = box36647_3_gram102_right := by decide +kernel

private def box36647_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram102_left.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210a465a2654265a1652165856481646152))).map Grid.toRows)
private def box36647_3_gram103_run0 : Option (Grid 11) := box36647_3_gram103_run0Rows.map Grid.ofRows
private theorem box36647_3_gram103_run0_eq : (box36647_3_gram102_left.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210a465a2654265a1652165856481646152)) = box36647_3_gram103_run0 := by decide +kernel

private def box36647_3_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram103_run0.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210))).map Grid.toRows)
private def box36647_3_gram103_run8 : Option (Grid 11) := box36647_3_gram103_run8Rows.map Grid.ofRows
private theorem box36647_3_gram103_run8_eq : (box36647_3_gram103_run0.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210)) = box36647_3_gram103_run8 := by decide +kernel

private def box36647_3_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram103_run8.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062))).map Grid.toRows)
private def box36647_3_gram103_run16 : Option (Grid 11) := box36647_3_gram103_run16Rows.map Grid.ofRows
private theorem box36647_3_gram103_run16_eq : (box36647_3_gram103_run8.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062)) = box36647_3_gram103_run16 := by decide +kernel

private def box36647_3_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram103_run16.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a5))).map Grid.toRows)
private def box36647_3_gram103_run24 : Option (Grid 11) := box36647_3_gram103_run24Rows.map Grid.ofRows
private theorem box36647_3_gram103_run24_eq : (box36647_3_gram103_run16.bind (run row36647Orientation.signs 8 0xa073a792a0626052703232a1a381a9615061604181603160928682a5)) = box36647_3_gram103_run24 := by decide +kernel

private def box36647_3_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram103_run24.bind (run row36647Orientation.signs 6 0xa073a792a0626052703232a1))).map Grid.toRows)
private def box36647_3_gram103_run32 : Option (Grid 11) := box36647_3_gram103_run32Rows.map Grid.ofRows
private theorem box36647_3_gram103_run32_eq : (box36647_3_gram103_run24.bind (run row36647Orientation.signs 6 0xa073a792a0626052703232a1)) = box36647_3_gram103_run32 := by decide +kernel

private theorem box36647_3_gram103_run : box36647_3_gram102_left.bind (run row36647Orientation.signs 38 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210a465a2654265a1652165856481646152) = box36647_3_gram103_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210a465a2654265a1652165856481646152 box36647_3_gram103_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210 box36647_3_gram103_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062 box36647_3_gram103_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa073a792a0626052703232a1a381a9615061604181603160928682a5 box36647_3_gram103_run24_eq (box36647_3_gram103_run32_eq))))

def box36647_3_gram103 : Tree 11 := .close 38 0xa073a792a0626052703232a1a381a9615061604181603160928682a580654065a96498648164925460545062605286a1638150616041823031203210a465a2654265a1652165856481646152
private theorem box36647_3_gram103_checked : box36647_3_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram102_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram103_run (by decide +kernel)

private def box36647_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram102_right.bind (run row36647Orientation.signs 8 0x60a5a084506260528061506140616041a4654065615260525061))).map Grid.toRows)
private def box36647_3_gram104_run0 : Option (Grid 11) := box36647_3_gram104_run0Rows.map Grid.ofRows
private theorem box36647_3_gram104_run0_eq : (box36647_3_gram102_right.bind (run row36647Orientation.signs 8 0x60a5a084506260528061506140616041a4654065615260525061)) = box36647_3_gram104_run0 := by decide +kernel

private def box36647_3_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram104_run0.bind (run row36647Orientation.signs 5 0x60a5a084506260528061))).map Grid.toRows)
private def box36647_3_gram104_run8 : Option (Grid 11) := box36647_3_gram104_run8Rows.map Grid.ofRows
private theorem box36647_3_gram104_run8_eq : (box36647_3_gram104_run0.bind (run row36647Orientation.signs 5 0x60a5a084506260528061)) = box36647_3_gram104_run8 := by decide +kernel

private theorem box36647_3_gram104_run : box36647_3_gram102_right.bind (run row36647Orientation.signs 13 0x60a5a084506260528061506140616041a4654065615260525061) = box36647_3_gram104_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x60a5a084506260528061506140616041a4654065615260525061 box36647_3_gram104_run0_eq (box36647_3_gram104_run8_eq)

def box36647_3_gram104 : Tree 11 := .close 13 0x60a5a084506260528061506140616041a4654065615260525061
private theorem box36647_3_gram104_checked : box36647_3_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram102_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram104_run (by decide +kernel)

def box36647_3_gram102 : Tree 11 := .split 12 0x6384615286a140515021312043a821658194619498649164 5 6 (118754469714581) box36647_3_gram103 box36647_3_gram104
private theorem box36647_3_gram102_checked : box36647_3_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram101_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram102_run box36647_3_gram102_left_eq box36647_3_gram102_right_eq box36647_3_gram103_checked box36647_3_gram104_checked

private def box36647_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram101_right.bind (run row36647Orientation.signs 8 0x50645062605265425061604142106152405150212165619491646542))).map Grid.toRows)
private def box36647_3_gram105_run0 : Option (Grid 11) := box36647_3_gram105_run0Rows.map Grid.ofRows
private theorem box36647_3_gram105_run0_eq : (box36647_3_gram101_right.bind (run row36647Orientation.signs 8 0x50645062605265425061604142106152405150212165619491646542)) = box36647_3_gram105_run0 := by decide +kernel

private def box36647_3_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram105_run0.bind (run row36647Orientation.signs 6 0x506450626052654250616041))).map Grid.toRows)
private def box36647_3_gram105_run8 : Option (Grid 11) := box36647_3_gram105_run8Rows.map Grid.ofRows
private theorem box36647_3_gram105_run8_eq : (box36647_3_gram105_run0.bind (run row36647Orientation.signs 6 0x506450626052654250616041)) = box36647_3_gram105_run8 := by decide +kernel

private theorem box36647_3_gram105_run : box36647_3_gram101_right.bind (run row36647Orientation.signs 14 0x50645062605265425061604142106152405150212165619491646542) = box36647_3_gram105_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x50645062605265425061604142106152405150212165619491646542 box36647_3_gram105_run0_eq (box36647_3_gram105_run8_eq)

def box36647_3_gram105 : Tree 11 := .close 14 0x50645062605265425061604142106152405150212165619491646542
private theorem box36647_3_gram105_checked : box36647_3_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram101_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram105_run (by decide +kernel)

def box36647_3_gram101 : Tree 11 := .split 6 0x615221a6a465619491544251 4 6 (-118754469714583) box36647_3_gram102 box36647_3_gram105
private theorem box36647_3_gram101_checked : box36647_3_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram100_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram101_run box36647_3_gram101_left_eq box36647_3_gram101_right_eq box36647_3_gram102_checked box36647_3_gram105_checked

private def box36647_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram100_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram106_run0 : Option (Grid 11) := box36647_3_gram106_run0Rows.map Grid.ofRows
private theorem box36647_3_gram106_run0_eq : (box36647_3_gram100_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram106_run0 := by decide +kernel

private theorem box36647_3_gram106_run : box36647_3_gram100_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_3_gram106_run0 :=
  box36647_3_gram106_run0_eq

def box36647_3_gram106 : Tree 11 := .close 2 0x65424251
private theorem box36647_3_gram106_checked : box36647_3_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram106_run (by decide +kernel)

def box36647_3_gram100 : Tree 11 := .split 6 0xa45221a64265615242a66194 4 5 (15844170408247) box36647_3_gram101 box36647_3_gram106
private theorem box36647_3_gram100_checked : box36647_3_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram72_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram100_run box36647_3_gram100_left_eq box36647_3_gram100_right_eq box36647_3_gram101_checked box36647_3_gram106_checked

def box36647_3_gram72 : Tree 11 := .split 2 0x91544251 4 6 (-144482044541166) box36647_3_gram73 box36647_3_gram100
theorem box36647_3_gram72_checked : box36647_3_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram72_run box36647_3_gram72_left_eq box36647_3_gram72_right_eq box36647_3_gram73_checked box36647_3_gram100_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
