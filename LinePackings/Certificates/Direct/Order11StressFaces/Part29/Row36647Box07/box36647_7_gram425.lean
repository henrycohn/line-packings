module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram424_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_7_gram425_run0 : Option (Grid 11) := box36647_7_gram425_run0Rows.map Grid.ofRows
private theorem box36647_7_gram425_run0_eq : (box36647_7_gram424_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_7_gram425_run0 := by decide +kernel

private theorem box36647_7_gram425_run : box36647_7_gram424_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_7_gram425_run0 :=
  box36647_7_gram425_run0_eq

private def box36647_7_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram425_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram425_left : Option (Grid 11) := box36647_7_gram425_leftRows.map Grid.ofRows
private theorem box36647_7_gram425_left_eq : splitChild? row36647Orientation.signs box36647_7_gram425_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram425_left := by decide +kernel

private def box36647_7_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram425_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram425_right : Option (Grid 11) := box36647_7_gram425_rightRows.map Grid.ofRows
private theorem box36647_7_gram425_right_eq : splitChild? row36647Orientation.signs box36647_7_gram425_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram425_right := by decide +kernel

private def box36647_7_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram425_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_7_gram426_run0 : Option (Grid 11) := box36647_7_gram426_run0Rows.map Grid.ofRows
private theorem box36647_7_gram426_run0_eq : (box36647_7_gram425_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_7_gram426_run0 := by decide +kernel

private theorem box36647_7_gram426_run : box36647_7_gram425_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_7_gram426_run0 :=
  box36647_7_gram426_run0_eq

private def box36647_7_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram426_run0 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram426_left : Option (Grid 11) := box36647_7_gram426_leftRows.map Grid.ofRows
private theorem box36647_7_gram426_left_eq : splitChild? row36647Orientation.signs box36647_7_gram426_run0 0 0 5 6 (70943010843551) false = box36647_7_gram426_left := by decide +kernel

private def box36647_7_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram426_run0 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram426_right : Option (Grid 11) := box36647_7_gram426_rightRows.map Grid.ofRows
private theorem box36647_7_gram426_right_eq : splitChild? row36647Orientation.signs box36647_7_gram426_run0 0 0 5 6 (70943010843551) true = box36647_7_gram426_right := by decide +kernel

private def box36647_7_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram426_left.bind (run row36647Orientation.signs 4 0x42a661a5a2659564))).map Grid.toRows)
private def box36647_7_gram427_run0 : Option (Grid 11) := box36647_7_gram427_run0Rows.map Grid.ofRows
private theorem box36647_7_gram427_run0_eq : (box36647_7_gram426_left.bind (run row36647Orientation.signs 4 0x42a661a5a2659564)) = box36647_7_gram427_run0 := by decide +kernel

private theorem box36647_7_gram427_run : box36647_7_gram426_left.bind (run row36647Orientation.signs 4 0x42a661a5a2659564) = box36647_7_gram427_run0 :=
  box36647_7_gram427_run0_eq

private def box36647_7_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram427_run0 0 0 4 5 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram427_left : Option (Grid 11) := box36647_7_gram427_leftRows.map Grid.ofRows
private theorem box36647_7_gram427_left_eq : splitChild? row36647Orientation.signs box36647_7_gram427_run0 0 0 4 5 (108957103927980) false = box36647_7_gram427_left := by decide +kernel

private def box36647_7_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram427_run0 0 0 4 5 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram427_right : Option (Grid 11) := box36647_7_gram427_rightRows.map Grid.ofRows
private theorem box36647_7_gram427_right_eq : splitChild? row36647Orientation.signs box36647_7_gram427_run0 0 0 4 5 (108957103927980) true = box36647_7_gram427_right := by decide +kernel

private def box36647_7_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram427_left.bind (run row36647Orientation.signs 8 0x92a6a96461546152425121a6a465426561949154))).map Grid.toRows)
private def box36647_7_gram428_run0 : Option (Grid 11) := box36647_7_gram428_run0Rows.map Grid.ofRows
private theorem box36647_7_gram428_run0_eq : (box36647_7_gram427_left.bind (run row36647Orientation.signs 8 0x92a6a96461546152425121a6a465426561949154)) = box36647_7_gram428_run0 := by decide +kernel

private def box36647_7_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram428_run0.bind (run row36647Orientation.signs 2 0x92a6a964))).map Grid.toRows)
private def box36647_7_gram428_run8 : Option (Grid 11) := box36647_7_gram428_run8Rows.map Grid.ofRows
private theorem box36647_7_gram428_run8_eq : (box36647_7_gram428_run0.bind (run row36647Orientation.signs 2 0x92a6a964)) = box36647_7_gram428_run8 := by decide +kernel

private theorem box36647_7_gram428_run : box36647_7_gram427_left.bind (run row36647Orientation.signs 10 0x92a6a96461546152425121a6a465426561949154) = box36647_7_gram428_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x92a6a96461546152425121a6a465426561949154 box36647_7_gram428_run0_eq (box36647_7_gram428_run8_eq)

private def box36647_7_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram428_run8 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram428_left : Option (Grid 11) := box36647_7_gram428_leftRows.map Grid.ofRows
private theorem box36647_7_gram428_left_eq : splitChild? row36647Orientation.signs box36647_7_gram428_run8 0 0 4 6 (-184985290096839) false = box36647_7_gram428_left := by decide +kernel

private def box36647_7_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram428_run8 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram428_right : Option (Grid 11) := box36647_7_gram428_rightRows.map Grid.ofRows
private theorem box36647_7_gram428_right_eq : splitChild? row36647Orientation.signs box36647_7_gram428_run8 0 0 4 6 (-184985290096839) true = box36647_7_gram428_right := by decide +kernel

private def box36647_7_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram428_left.bind (run row36647Orientation.signs 8 0x76917154749292a6986476547492a96182a674959564))).map Grid.toRows)
private def box36647_7_gram429_run0 : Option (Grid 11) := box36647_7_gram429_run0Rows.map Grid.ofRows
private theorem box36647_7_gram429_run0_eq : (box36647_7_gram428_left.bind (run row36647Orientation.signs 8 0x76917154749292a6986476547492a96182a674959564)) = box36647_7_gram429_run0 := by decide +kernel

private def box36647_7_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram429_run0.bind (run row36647Orientation.signs 3 0x769171547492))).map Grid.toRows)
private def box36647_7_gram429_run8 : Option (Grid 11) := box36647_7_gram429_run8Rows.map Grid.ofRows
private theorem box36647_7_gram429_run8_eq : (box36647_7_gram429_run0.bind (run row36647Orientation.signs 3 0x769171547492)) = box36647_7_gram429_run8 := by decide +kernel

private theorem box36647_7_gram429_run : box36647_7_gram428_left.bind (run row36647Orientation.signs 11 0x76917154749292a6986476547492a96182a674959564) = box36647_7_gram429_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x76917154749292a6986476547492a96182a674959564 box36647_7_gram429_run0_eq (box36647_7_gram429_run8_eq)

private def box36647_7_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram429_run8 0 0 5 6 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram429_left : Option (Grid 11) := box36647_7_gram429_leftRows.map Grid.ofRows
private theorem box36647_7_gram429_left_eq : splitChild? row36647Orientation.signs box36647_7_gram429_run8 0 0 5 6 (58271646482075) false = box36647_7_gram429_left := by decide +kernel

private def box36647_7_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram429_run8 0 0 5 6 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram429_right : Option (Grid 11) := box36647_7_gram429_rightRows.map Grid.ofRows
private theorem box36647_7_gram429_right_eq : splitChild? row36647Orientation.signs box36647_7_gram429_run8 0 0 5 6 (58271646482075) true = box36647_7_gram429_right := by decide +kernel

private def box36647_7_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram429_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a06260528742504240517021502182a9a465a2654265716521656154))).map Grid.toRows)
private def box36647_7_gram430_run0 : Option (Grid 11) := box36647_7_gram430_run0Rows.map Grid.ofRows
private theorem box36647_7_gram430_run0_eq : (box36647_7_gram429_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a06260528742504240517021502182a9a465a2654265716521656154)) = box36647_7_gram430_run0 := by decide +kernel

private def box36647_7_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram430_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a06260528742504240517021))).map Grid.toRows)
private def box36647_7_gram430_run8 : Option (Grid 11) := box36647_7_gram430_run8Rows.map Grid.ofRows
private theorem box36647_7_gram430_run8_eq : (box36647_7_gram430_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a06260528742504240517021)) = box36647_7_gram430_run8 := by decide +kernel

private def box36647_7_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram430_run8.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_7_gram430_run16 : Option (Grid 11) := box36647_7_gram430_run16Rows.map Grid.ofRows
private theorem box36647_7_gram430_run16_eq : (box36647_7_gram430_run8.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_7_gram430_run16 := by decide +kernel

private theorem box36647_7_gram430_run : box36647_7_gram429_left.bind (run row36647Orientation.signs 17 0x40a8a0848073a06260528742504240517021502182a9a465a2654265716521656154) = box36647_7_gram430_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x40a8a0848073a06260528742504240517021502182a9a465a2654265716521656154 box36647_7_gram430_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a0848073a06260528742504240517021 box36647_7_gram430_run8_eq (box36647_7_gram430_run16_eq))

def box36647_7_gram430 : Tree 11 := .close 17 0x40a8a0848073a06260528742504240517021502182a9a465a2654265716521656154
private theorem box36647_7_gram430_checked : box36647_7_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram429_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram430_run (by decide +kernel)

private def box36647_7_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram429_right.bind (run row36647Orientation.signs 8 0x40a8806586a4a0848073a052605287428542704250424051502182a9a465a265426521656154))).map Grid.toRows)
private def box36647_7_gram431_run0 : Option (Grid 11) := box36647_7_gram431_run0Rows.map Grid.ofRows
private theorem box36647_7_gram431_run0_eq : (box36647_7_gram429_right.bind (run row36647Orientation.signs 8 0x40a8806586a4a0848073a052605287428542704250424051502182a9a465a265426521656154)) = box36647_7_gram431_run0 := by decide +kernel

private def box36647_7_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram431_run0.bind (run row36647Orientation.signs 8 0x40a8806586a4a0848073a05260528742854270425042))).map Grid.toRows)
private def box36647_7_gram431_run8 : Option (Grid 11) := box36647_7_gram431_run8Rows.map Grid.ofRows
private theorem box36647_7_gram431_run8_eq : (box36647_7_gram431_run0.bind (run row36647Orientation.signs 8 0x40a8806586a4a0848073a05260528742854270425042)) = box36647_7_gram431_run8 := by decide +kernel

private def box36647_7_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram431_run8.bind (run row36647Orientation.signs 3 0x40a8806586a4))).map Grid.toRows)
private def box36647_7_gram431_run16 : Option (Grid 11) := box36647_7_gram431_run16Rows.map Grid.ofRows
private theorem box36647_7_gram431_run16_eq : (box36647_7_gram431_run8.bind (run row36647Orientation.signs 3 0x40a8806586a4)) = box36647_7_gram431_run16 := by decide +kernel

private theorem box36647_7_gram431_run : box36647_7_gram429_right.bind (run row36647Orientation.signs 19 0x40a8806586a4a0848073a052605287428542704250424051502182a9a465a265426521656154) = box36647_7_gram431_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a8806586a4a0848073a052605287428542704250424051502182a9a465a265426521656154 box36647_7_gram431_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8806586a4a0848073a05260528742854270425042 box36647_7_gram431_run8_eq (box36647_7_gram431_run16_eq))

def box36647_7_gram431 : Tree 11 := .close 19 0x40a8806586a4a0848073a052605287428542704250424051502182a9a465a265426521656154
private theorem box36647_7_gram431_checked : box36647_7_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram429_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram431_run (by decide +kernel)

def box36647_7_gram429 : Tree 11 := .split 11 0x76917154749292a6986476547492a96182a674959564 5 6 (58271646482075) box36647_7_gram430 box36647_7_gram431
private theorem box36647_7_gram429_checked : box36647_7_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram428_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram429_run box36647_7_gram429_left_eq box36647_7_gram429_right_eq box36647_7_gram430_checked box36647_7_gram431_checked

private def box36647_7_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram428_right.bind (run row36647Orientation.signs 2 0x65426541))).map Grid.toRows)
private def box36647_7_gram432_run0 : Option (Grid 11) := box36647_7_gram432_run0Rows.map Grid.ofRows
private theorem box36647_7_gram432_run0_eq : (box36647_7_gram428_right.bind (run row36647Orientation.signs 2 0x65426541)) = box36647_7_gram432_run0 := by decide +kernel

private theorem box36647_7_gram432_run : box36647_7_gram428_right.bind (run row36647Orientation.signs 2 0x65426541) = box36647_7_gram432_run0 :=
  box36647_7_gram432_run0_eq

def box36647_7_gram432 : Tree 11 := .close 2 0x65426541
private theorem box36647_7_gram432_checked : box36647_7_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram428_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram432_run (by decide +kernel)

def box36647_7_gram428 : Tree 11 := .split 10 0x92a6a96461546152425121a6a465426561949154 4 6 (-184985290096839) box36647_7_gram429 box36647_7_gram432
private theorem box36647_7_gram428_checked : box36647_7_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram427_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram428_run box36647_7_gram428_left_eq box36647_7_gram428_right_eq box36647_7_gram429_checked box36647_7_gram432_checked

private def box36647_7_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram427_right.bind (run row36647Orientation.signs 8 0x82544251905121546152425142a621a6a46561949154))).map Grid.toRows)
private def box36647_7_gram433_run0 : Option (Grid 11) := box36647_7_gram433_run0Rows.map Grid.ofRows
private theorem box36647_7_gram433_run0_eq : (box36647_7_gram427_right.bind (run row36647Orientation.signs 8 0x82544251905121546152425142a621a6a46561949154)) = box36647_7_gram433_run0 := by decide +kernel

private def box36647_7_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram433_run0.bind (run row36647Orientation.signs 3 0x825442519051))).map Grid.toRows)
private def box36647_7_gram433_run8 : Option (Grid 11) := box36647_7_gram433_run8Rows.map Grid.ofRows
private theorem box36647_7_gram433_run8_eq : (box36647_7_gram433_run0.bind (run row36647Orientation.signs 3 0x825442519051)) = box36647_7_gram433_run8 := by decide +kernel

private theorem box36647_7_gram433_run : box36647_7_gram427_right.bind (run row36647Orientation.signs 11 0x82544251905121546152425142a621a6a46561949154) = box36647_7_gram433_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x82544251905121546152425142a621a6a46561949154 box36647_7_gram433_run0_eq (box36647_7_gram433_run8_eq)

private def box36647_7_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram433_run8 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram433_left : Option (Grid 11) := box36647_7_gram433_leftRows.map Grid.ofRows
private theorem box36647_7_gram433_left_eq : splitChild? row36647Orientation.signs box36647_7_gram433_run8 0 0 4 6 (-184985290096839) false = box36647_7_gram433_left := by decide +kernel

private def box36647_7_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram433_run8 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram433_right : Option (Grid 11) := box36647_7_gram433_rightRows.map Grid.ofRows
private theorem box36647_7_gram433_right_eq : splitChild? row36647Orientation.signs box36647_7_gram433_run8 0 0 4 6 (-184985290096839) true = box36647_7_gram433_right := by decide +kernel

private def box36647_7_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram433_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154))).map Grid.toRows)
private def box36647_7_gram434_run0 : Option (Grid 11) := box36647_7_gram434_run0Rows.map Grid.ofRows
private theorem box36647_7_gram434_run0_eq : (box36647_7_gram433_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154)) = box36647_7_gram434_run0 := by decide +kernel

private theorem box36647_7_gram434_run : box36647_7_gram433_left.bind (run row36647Orientation.signs 6 0xa96198649154869495646154) = box36647_7_gram434_run0 :=
  box36647_7_gram434_run0_eq

private def box36647_7_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram434_run0 0 0 5 6 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram434_left : Option (Grid 11) := box36647_7_gram434_leftRows.map Grid.ofRows
private theorem box36647_7_gram434_left_eq : splitChild? row36647Orientation.signs box36647_7_gram434_run0 0 0 5 6 (58271646482075) false = box36647_7_gram434_left := by decide +kernel

private def box36647_7_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram434_run0 0 0 5 6 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram434_right : Option (Grid 11) := box36647_7_gram434_rightRows.map Grid.ofRows
private theorem box36647_7_gram434_right_eq : splitChild? row36647Orientation.signs box36647_7_gram434_run0 0 0 5 6 (58271646482075) true = box36647_7_gram434_right := by decide +kernel

private def box36647_7_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram434_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265216561546152))).map Grid.toRows)
private def box36647_7_gram435_run0 : Option (Grid 11) := box36647_7_gram435_run0Rows.map Grid.ofRows
private theorem box36647_7_gram435_run0_eq : (box36647_7_gram434_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265216561546152)) = box36647_7_gram435_run0 := by decide +kernel

private def box36647_7_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram435_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a961))).map Grid.toRows)
private def box36647_7_gram435_run8 : Option (Grid 11) := box36647_7_gram435_run8Rows.map Grid.ofRows
private theorem box36647_7_gram435_run8_eq : (box36647_7_gram435_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a980a97492a06260525042a961)) = box36647_7_gram435_run8 := by decide +kernel

private def box36647_7_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram435_run8.bind (run row36647Orientation.signs 4 0x8073874280427042))).map Grid.toRows)
private def box36647_7_gram435_run16 : Option (Grid 11) := box36647_7_gram435_run16Rows.map Grid.ofRows
private theorem box36647_7_gram435_run16_eq : (box36647_7_gram435_run8.bind (run row36647Orientation.signs 4 0x8073874280427042)) = box36647_7_gram435_run16 := by decide +kernel

private theorem box36647_7_gram435_run : box36647_7_gram434_left.bind (run row36647Orientation.signs 20 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265216561546152) = box36647_7_gram435_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265216561546152 box36647_7_gram435_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x8073874280427042405182a980a97492a06260525042a961 box36647_7_gram435_run8_eq (box36647_7_gram435_run16_eq))

def box36647_7_gram435 : Tree 11 := .close 20 0x8073874280427042405182a980a97492a06260525042a9614051502192a6a2654265216561546152
private theorem box36647_7_gram435_checked : box36647_7_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram434_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram435_run (by decide +kernel)

private def box36647_7_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram434_right.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a974925042a9614051502192a67495a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_7_gram436_run0 : Option (Grid 11) := box36647_7_gram436_run0Rows.map Grid.ofRows
private theorem box36647_7_gram436_run0_eq : (box36647_7_gram434_right.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a974925042a9614051502192a67495a2654265a1652165956461546152)) = box36647_7_gram436_run0 := by decide +kernel

private def box36647_7_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram436_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a974925042a9614051502192a6))).map Grid.toRows)
private def box36647_7_gram436_run8 : Option (Grid 11) := box36647_7_gram436_run8Rows.map Grid.ofRows
private theorem box36647_7_gram436_run8_eq : (box36647_7_gram436_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a974925042a9614051502192a6)) = box36647_7_gram436_run8 := by decide +kernel

private def box36647_7_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram436_run8.bind (run row36647Orientation.signs 6 0x807387428042704240518041))).map Grid.toRows)
private def box36647_7_gram436_run16 : Option (Grid 11) := box36647_7_gram436_run16Rows.map Grid.ofRows
private theorem box36647_7_gram436_run16_eq : (box36647_7_gram436_run8.bind (run row36647Orientation.signs 6 0x807387428042704240518041)) = box36647_7_gram436_run16 := by decide +kernel

private theorem box36647_7_gram436_run : box36647_7_gram434_right.bind (run row36647Orientation.signs 22 0x80738742804270424051804182a981a974925042a9614051502192a67495a2654265a1652165956461546152) = box36647_7_gram436_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x80738742804270424051804182a981a974925042a9614051502192a67495a2654265a1652165956461546152 box36647_7_gram436_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x80738742804270424051804182a981a974925042a9614051502192a6 box36647_7_gram436_run8_eq (box36647_7_gram436_run16_eq))

def box36647_7_gram436 : Tree 11 := .close 22 0x80738742804270424051804182a981a974925042a9614051502192a67495a2654265a1652165956461546152
private theorem box36647_7_gram436_checked : box36647_7_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram434_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram436_run (by decide +kernel)

def box36647_7_gram434 : Tree 11 := .split 6 0xa96198649154869495646154 5 6 (58271646482075) box36647_7_gram435 box36647_7_gram436
private theorem box36647_7_gram434_checked : box36647_7_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram433_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram434_run box36647_7_gram434_left_eq box36647_7_gram434_right_eq box36647_7_gram435_checked box36647_7_gram436_checked

private def box36647_7_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram433_right.bind (run row36647Orientation.signs 2 0x65424265))).map Grid.toRows)
private def box36647_7_gram437_run0 : Option (Grid 11) := box36647_7_gram437_run0Rows.map Grid.ofRows
private theorem box36647_7_gram437_run0_eq : (box36647_7_gram433_right.bind (run row36647Orientation.signs 2 0x65424265)) = box36647_7_gram437_run0 := by decide +kernel

private theorem box36647_7_gram437_run : box36647_7_gram433_right.bind (run row36647Orientation.signs 2 0x65424265) = box36647_7_gram437_run0 :=
  box36647_7_gram437_run0_eq

def box36647_7_gram437 : Tree 11 := .close 2 0x65424265
private theorem box36647_7_gram437_checked : box36647_7_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram433_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram437_run (by decide +kernel)

def box36647_7_gram433 : Tree 11 := .split 11 0x82544251905121546152425142a621a6a46561949154 4 6 (-184985290096839) box36647_7_gram434 box36647_7_gram437
private theorem box36647_7_gram433_checked : box36647_7_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram427_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram433_run box36647_7_gram433_left_eq box36647_7_gram433_right_eq box36647_7_gram434_checked box36647_7_gram437_checked

def box36647_7_gram427 : Tree 11 := .split 4 0x42a661a5a2659564 4 5 (108957103927980) box36647_7_gram428 box36647_7_gram433
private theorem box36647_7_gram427_checked : box36647_7_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram426_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram427_run box36647_7_gram427_left_eq box36647_7_gram427_right_eq box36647_7_gram428_checked box36647_7_gram433_checked

private theorem box36647_7_gram438_run : box36647_7_gram426_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram426_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram426_right

private def box36647_7_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram426_right 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram438_left : Option (Grid 11) := box36647_7_gram438_leftRows.map Grid.ofRows
private theorem box36647_7_gram438_left_eq : splitChild? row36647Orientation.signs box36647_7_gram426_right 0 0 5 6 (83614375205027) false = box36647_7_gram438_left := by decide +kernel

private def box36647_7_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram426_right 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram438_right : Option (Grid 11) := box36647_7_gram438_rightRows.map Grid.ofRows
private theorem box36647_7_gram438_right_eq : splitChild? row36647Orientation.signs box36647_7_gram426_right 0 0 5 6 (83614375205027) true = box36647_7_gram438_right := by decide +kernel

private def box36647_7_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram438_left.bind (run row36647Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box36647_7_gram439_run0 : Option (Grid 11) := box36647_7_gram439_run0Rows.map Grid.ofRows
private theorem box36647_7_gram439_run0_eq : (box36647_7_gram438_left.bind (run row36647Orientation.signs 3 0x82a642a6a265)) = box36647_7_gram439_run0 := by decide +kernel

private theorem box36647_7_gram439_run : box36647_7_gram438_left.bind (run row36647Orientation.signs 3 0x82a642a6a265) = box36647_7_gram439_run0 :=
  box36647_7_gram439_run0_eq

private def box36647_7_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram439_run0 0 0 4 5 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram439_left : Option (Grid 11) := box36647_7_gram439_leftRows.map Grid.ofRows
private theorem box36647_7_gram439_left_eq : splitChild? row36647Orientation.signs box36647_7_gram439_run0 0 0 4 5 (108957103927980) false = box36647_7_gram439_left := by decide +kernel

private def box36647_7_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram439_run0 0 0 4 5 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram439_right : Option (Grid 11) := box36647_7_gram439_rightRows.map Grid.ofRows
private theorem box36647_7_gram439_right_eq : splitChild? row36647Orientation.signs box36647_7_gram439_run0 0 0 4 5 (108957103927980) true = box36647_7_gram439_right := by decide +kernel

private def box36647_7_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram439_left.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152425121a66194a9649154a46542659564))).map Grid.toRows)
private def box36647_7_gram440_run0 : Option (Grid 11) := box36647_7_gram440_run0Rows.map Grid.ofRows
private theorem box36647_7_gram440_run0_eq : (box36647_7_gram439_left.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152425121a66194a9649154a46542659564)) = box36647_7_gram440_run0 := by decide +kernel

private def box36647_7_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run0.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152))).map Grid.toRows)
private def box36647_7_gram440_run8 : Option (Grid 11) := box36647_7_gram440_run8Rows.map Grid.ofRows
private theorem box36647_7_gram440_run8_eq : (box36647_7_gram440_run0.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152)) = box36647_7_gram440_run8 := by decide +kernel

private def box36647_7_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run8.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4))).map Grid.toRows)
private def box36647_7_gram440_run16 : Option (Grid 11) := box36647_7_gram440_run16Rows.map Grid.ofRows
private theorem box36647_7_gram440_run16_eq : (box36647_7_gram440_run8.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4)) = box36647_7_gram440_run16 := by decide +kernel

private def box36647_7_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run16.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a961))).map Grid.toRows)
private def box36647_7_gram440_run24 : Option (Grid 11) := box36647_7_gram440_run24Rows.map Grid.ofRows
private theorem box36647_7_gram440_run24_eq : (box36647_7_gram440_run16.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a961)) = box36647_7_gram440_run24 := by decide +kernel

private def box36647_7_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run24.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a9))).map Grid.toRows)
private def box36647_7_gram440_run32 : Option (Grid 11) := box36647_7_gram440_run32Rows.map Grid.ofRows
private theorem box36647_7_gram440_run32_eq : (box36647_7_gram440_run24.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a9)) = box36647_7_gram440_run32 := by decide +kernel

private def box36647_7_gram440_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run32.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a9))).map Grid.toRows)
private def box36647_7_gram440_run40 : Option (Grid 11) := box36647_7_gram440_run40Rows.map Grid.ofRows
private theorem box36647_7_gram440_run40_eq : (box36647_7_gram440_run32.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a9)) = box36647_7_gram440_run40 := by decide +kernel

private def box36647_7_gram440_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run40.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561))).map Grid.toRows)
private def box36647_7_gram440_run48 : Option (Grid 11) := box36647_7_gram440_run48Rows.map Grid.ofRows
private theorem box36647_7_gram440_run48_eq : (box36647_7_gram440_run40.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561)) = box36647_7_gram440_run48 := by decide +kernel

private def box36647_7_gram440_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run48.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a6))).map Grid.toRows)
private def box36647_7_gram440_run56 : Option (Grid 11) := box36647_7_gram440_run56Rows.map Grid.ofRows
private theorem box36647_7_gram440_run56_eq : (box36647_7_gram440_run48.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a6)) = box36647_7_gram440_run56 := by decide +kernel

private def box36647_7_gram440_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run56.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a4))).map Grid.toRows)
private def box36647_7_gram440_run64 : Option (Grid 11) := box36647_7_gram440_run64Rows.map Grid.ofRows
private theorem box36647_7_gram440_run64_eq : (box36647_7_gram440_run56.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a4)) = box36647_7_gram440_run64 := by decide +kernel

private def box36647_7_gram440_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run64.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791))).map Grid.toRows)
private def box36647_7_gram440_run72 : Option (Grid 11) := box36647_7_gram440_run72Rows.map Grid.ofRows
private theorem box36647_7_gram440_run72_eq : (box36647_7_gram440_run64.bind (run row36647Orientation.signs 8 0x208482738073874280427042327082a972a5705474929842a791)) = box36647_7_gram440_run72 := by decide +kernel

private def box36647_7_gram440_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram440_run72.bind (run row36647Orientation.signs 5 0x20848273807387428042))).map Grid.toRows)
private def box36647_7_gram440_run80 : Option (Grid 11) := box36647_7_gram440_run80Rows.map Grid.ofRows
private theorem box36647_7_gram440_run80_eq : (box36647_7_gram440_run72.bind (run row36647Orientation.signs 5 0x20848273807387428042)) = box36647_7_gram440_run80 := by decide +kernel

private theorem box36647_7_gram440_run : box36647_7_gram439_left.bind (run row36647Orientation.signs 85 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152425121a66194a9649154a46542659564) = box36647_7_gram440_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152425121a66194a9649154a46542659564 box36647_7_gram440_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152 box36647_7_gram440_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4 box36647_7_gram440_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a961 box36647_7_gram440_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a9 box36647_7_gram440_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a9 box36647_7_gram440_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561 box36647_7_gram440_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a6 box36647_7_gram440_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a4 box36647_7_gram440_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x208482738073874280427042327082a972a5705474929842a791 box36647_7_gram440_run72_eq (box36647_7_gram440_run80_eq))))))))))

def box36647_7_gram440 : Tree 11 := .close 85 0x208482738073874280427042327082a972a5705474929842a791a961405182a942a672a57495719592a49154a45298425042a79182a992a642a67195a9619561645191546154a4529561a465a1659564915495616451804181a942a691549842a96195614051502182a992a62165825491546154a4529842a9619561854192a642a681a6a465a16582a4869482549154956164516154a4526152425121a66194a9649154a46542659564
private theorem box36647_7_gram440_checked : box36647_7_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram439_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram440_run (by decide +kernel)

private def box36647_7_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram439_right.bind (run row36647Orientation.signs 8 0x31203210745131203210716582546152425131202154425121a992a64265a9649154a451))).map Grid.toRows)
private def box36647_7_gram441_run0 : Option (Grid 11) := box36647_7_gram441_run0Rows.map Grid.ofRows
private theorem box36647_7_gram441_run0_eq : (box36647_7_gram439_right.bind (run row36647Orientation.signs 8 0x31203210745131203210716582546152425131202154425121a992a64265a9649154a451)) = box36647_7_gram441_run0 := by decide +kernel

private def box36647_7_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram441_run0.bind (run row36647Orientation.signs 8 0x3120321074513120321071658254615242513120))).map Grid.toRows)
private def box36647_7_gram441_run8 : Option (Grid 11) := box36647_7_gram441_run8Rows.map Grid.ofRows
private theorem box36647_7_gram441_run8_eq : (box36647_7_gram441_run0.bind (run row36647Orientation.signs 8 0x3120321074513120321071658254615242513120)) = box36647_7_gram441_run8 := by decide +kernel

private def box36647_7_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram441_run8.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_7_gram441_run16 : Option (Grid 11) := box36647_7_gram441_run16Rows.map Grid.ofRows
private theorem box36647_7_gram441_run16_eq : (box36647_7_gram441_run8.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_7_gram441_run16 := by decide +kernel

private theorem box36647_7_gram441_run : box36647_7_gram439_right.bind (run row36647Orientation.signs 18 0x31203210745131203210716582546152425131202154425121a992a64265a9649154a451) = box36647_7_gram441_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x31203210745131203210716582546152425131202154425121a992a64265a9649154a451 box36647_7_gram441_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x3120321074513120321071658254615242513120 box36647_7_gram441_run8_eq (box36647_7_gram441_run16_eq))

private def box36647_7_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram441_run16 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram441_left : Option (Grid 11) := box36647_7_gram441_leftRows.map Grid.ofRows
private theorem box36647_7_gram441_left_eq : splitChild? row36647Orientation.signs box36647_7_gram441_run16 0 0 4 6 (-184985290096839) false = box36647_7_gram441_left := by decide +kernel

private def box36647_7_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram441_run16 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram441_right : Option (Grid 11) := box36647_7_gram441_rightRows.map Grid.ofRows
private theorem box36647_7_gram441_right_eq : splitChild? row36647Orientation.signs box36647_7_gram441_run16 0 0 4 6 (-184985290096839) true = box36647_7_gram441_right := by decide +kernel

private def box36647_7_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram441_left.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a961956171959154a452a496a1657694956486546154))).map Grid.toRows)
private def box36647_7_gram442_run0 : Option (Grid 11) := box36647_7_gram442_run0Rows.map Grid.ofRows
private theorem box36647_7_gram442_run0_eq : (box36647_7_gram441_left.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a961956171959154a452a496a1657694956486546154)) = box36647_7_gram442_run0 := by decide +kernel

private def box36647_7_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram442_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a96195617195))).map Grid.toRows)
private def box36647_7_gram442_run8 : Option (Grid 11) := box36647_7_gram442_run8Rows.map Grid.ofRows
private theorem box36647_7_gram442_run8_eq : (box36647_7_gram442_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a96195617195)) = box36647_7_gram442_run8 := by decide +kernel

private def box36647_7_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram442_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a67496))).map Grid.toRows)
private def box36647_7_gram442_run16 : Option (Grid 11) := box36647_7_gram442_run16Rows.map Grid.ofRows
private theorem box36647_7_gram442_run16_eq : (box36647_7_gram442_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a67496)) = box36647_7_gram442_run16 := by decide +kernel

private def box36647_7_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram442_run16.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154))).map Grid.toRows)
private def box36647_7_gram442_run24 : Option (Grid 11) := box36647_7_gram442_run24Rows.map Grid.ofRows
private theorem box36647_7_gram442_run24_eq : (box36647_7_gram442_run16.bind (run row36647Orientation.signs 8 0x87428732321082a9319742a672a5a765986491547154)) = box36647_7_gram442_run24 := by decide +kernel

private def box36647_7_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram442_run24.bind (run row36647Orientation.signs 3 0x874287323210))).map Grid.toRows)
private def box36647_7_gram442_run32 : Option (Grid 11) := box36647_7_gram442_run32Rows.map Grid.ofRows
private theorem box36647_7_gram442_run32_eq : (box36647_7_gram442_run24.bind (run row36647Orientation.signs 3 0x874287323210)) = box36647_7_gram442_run32 := by decide +kernel

private theorem box36647_7_gram442_run : box36647_7_gram441_left.bind (run row36647Orientation.signs 35 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a961956171959154a452a496a1657694956486546154) = box36647_7_gram442_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a961956171959154a452a496a1657694956486546154 box36647_7_gram442_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a96195617195 box36647_7_gram442_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a67496 box36647_7_gram442_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x87428732321082a9319742a672a5a765986491547154 box36647_7_gram442_run24_eq (box36647_7_gram442_run32_eq))))

def box36647_7_gram442 : Tree 11 := .close 35 0x87428732321082a9319742a672a5a765986491547154749293a1a791a961956186a992a6749672a598649154a7917691a961956171959154a452a496a1657694956486546154
private theorem box36647_7_gram442_checked : box36647_7_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram441_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram442_run (by decide +kernel)

private def box36647_7_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram441_right.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_7_gram443_run0 : Option (Grid 11) := box36647_7_gram443_run0Rows.map Grid.ofRows
private theorem box36647_7_gram443_run0_eq : (box36647_7_gram441_right.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_7_gram443_run0 := by decide +kernel

private theorem box36647_7_gram443_run : box36647_7_gram441_right.bind (run row36647Orientation.signs 2 0x51646154) = box36647_7_gram443_run0 :=
  box36647_7_gram443_run0_eq

def box36647_7_gram443 : Tree 11 := .close 2 0x51646154
private theorem box36647_7_gram443_checked : box36647_7_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram441_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram443_run (by decide +kernel)

def box36647_7_gram441 : Tree 11 := .split 18 0x31203210745131203210716582546152425131202154425121a992a64265a9649154a451 4 6 (-184985290096839) box36647_7_gram442 box36647_7_gram443
private theorem box36647_7_gram441_checked : box36647_7_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram439_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram441_run box36647_7_gram441_left_eq box36647_7_gram441_right_eq box36647_7_gram442_checked box36647_7_gram443_checked

def box36647_7_gram439 : Tree 11 := .split 3 0x82a642a6a265 4 5 (108957103927980) box36647_7_gram440 box36647_7_gram441
private theorem box36647_7_gram439_checked : box36647_7_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram438_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram439_run box36647_7_gram439_left_eq box36647_7_gram439_right_eq box36647_7_gram440_checked box36647_7_gram441_checked

private def box36647_7_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram438_right.bind (run row36647Orientation.signs 7 0x81a9a964915442a6a465a2659564))).map Grid.toRows)
private def box36647_7_gram444_run0 : Option (Grid 11) := box36647_7_gram444_run0Rows.map Grid.ofRows
private theorem box36647_7_gram444_run0_eq : (box36647_7_gram438_right.bind (run row36647Orientation.signs 7 0x81a9a964915442a6a465a2659564)) = box36647_7_gram444_run0 := by decide +kernel

private theorem box36647_7_gram444_run : box36647_7_gram438_right.bind (run row36647Orientation.signs 7 0x81a9a964915442a6a465a2659564) = box36647_7_gram444_run0 :=
  box36647_7_gram444_run0_eq

private def box36647_7_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram444_run0 0 0 4 5 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram444_left : Option (Grid 11) := box36647_7_gram444_leftRows.map Grid.ofRows
private theorem box36647_7_gram444_left_eq : splitChild? row36647Orientation.signs box36647_7_gram444_run0 0 0 4 5 (108957103927980) false = box36647_7_gram444_left := by decide +kernel

private def box36647_7_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram444_run0 0 0 4 5 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram444_right : Option (Grid 11) := box36647_7_gram444_rightRows.map Grid.ofRows
private theorem box36647_7_gram444_right_eq : splitChild? row36647Orientation.signs box36647_7_gram444_run0 0 0 4 5 (108957103927980) true = box36647_7_gram444_right := by decide +kernel

private def box36647_7_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram444_left.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495619154956161527451716582542154615242512154425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_7_gram445_run0 : Option (Grid 11) := box36647_7_gram445_run0Rows.map Grid.ofRows
private theorem box36647_7_gram445_run0_eq : (box36647_7_gram444_left.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495619154956161527451716582542154615242512154425121a66194915442a6a4659564)) = box36647_7_gram445_run0 := by decide +kernel

private def box36647_7_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram445_run0.bind (run row36647Orientation.signs 8 0x91549561915495619154956191549561915495616152745171658254215461524251))).map Grid.toRows)
private def box36647_7_gram445_run8 : Option (Grid 11) := box36647_7_gram445_run8Rows.map Grid.ofRows
private theorem box36647_7_gram445_run8_eq : (box36647_7_gram445_run0.bind (run row36647Orientation.signs 8 0x91549561915495619154956191549561915495616152745171658254215461524251)) = box36647_7_gram445_run8 := by decide +kernel

private def box36647_7_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram445_run8.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495619154))).map Grid.toRows)
private def box36647_7_gram445_run16 : Option (Grid 11) := box36647_7_gram445_run16Rows.map Grid.ofRows
private theorem box36647_7_gram445_run16_eq : (box36647_7_gram445_run8.bind (run row36647Orientation.signs 8 0x915495619154956191549561915495619154)) = box36647_7_gram445_run16 := by decide +kernel

private def box36647_7_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram445_run16.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_7_gram445_run24 : Option (Grid 11) := box36647_7_gram445_run24Rows.map Grid.ofRows
private theorem box36647_7_gram445_run24_eq : (box36647_7_gram445_run16.bind (run row36647Orientation.signs 1 0x9154)) = box36647_7_gram445_run24 := by decide +kernel

private theorem box36647_7_gram445_run : box36647_7_gram444_left.bind (run row36647Orientation.signs 25 0x915495619154956191549561915495619154956161527451716582542154615242512154425121a66194915442a6a4659564) = box36647_7_gram445_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x915495619154956191549561915495619154956161527451716582542154615242512154425121a66194915442a6a4659564 box36647_7_gram445_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x91549561915495619154956191549561915495616152745171658254215461524251 box36647_7_gram445_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x915495619154956191549561915495619154 box36647_7_gram445_run16_eq (box36647_7_gram445_run24_eq)))

private def box36647_7_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram445_run24 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram445_left : Option (Grid 11) := box36647_7_gram445_leftRows.map Grid.ofRows
private theorem box36647_7_gram445_left_eq : splitChild? row36647Orientation.signs box36647_7_gram445_run24 0 0 4 6 (-184985290096839) false = box36647_7_gram445_left := by decide +kernel

private def box36647_7_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram445_run24 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram445_right : Option (Grid 11) := box36647_7_gram445_rightRows.map Grid.ofRows
private theorem box36647_7_gram445_right_eq : splitChild? row36647Orientation.signs box36647_7_gram445_run24 0 0 4 6 (-184985290096839) true = box36647_7_gram445_right := by decide +kernel

private def box36647_7_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram445_left.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a165216576949864956486549154615495613120))).map Grid.toRows)
private def box36647_7_gram446_run0 : Option (Grid 11) := box36647_7_gram446_run0Rows.map Grid.ofRows
private theorem box36647_7_gram446_run0_eq : (box36647_7_gram445_left.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a165216576949864956486549154615495613120)) = box36647_7_gram446_run0 := by decide +kernel

private def box36647_7_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram446_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a1652165))).map Grid.toRows)
private def box36647_7_gram446_run8 : Option (Grid 11) := box36647_7_gram446_run8Rows.map Grid.ofRows
private theorem box36647_7_gram446_run8_eq : (box36647_7_gram446_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a1652165)) = box36647_7_gram446_run8 := by decide +kernel

private def box36647_7_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram446_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a9))).map Grid.toRows)
private def box36647_7_gram446_run16 : Option (Grid 11) := box36647_7_gram446_run16Rows.map Grid.ofRows
private theorem box36647_7_gram446_run16_eq : (box36647_7_gram446_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a9)) = box36647_7_gram446_run16 := by decide +kernel

private def box36647_7_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram446_run16.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195))).map Grid.toRows)
private def box36647_7_gram446_run24 : Option (Grid 11) := box36647_7_gram446_run24Rows.map Grid.ofRows
private theorem box36647_7_gram446_run24_eq : (box36647_7_gram446_run16.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195)) = box36647_7_gram446_run24 := by decide +kernel

private def box36647_7_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram446_run24.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a791))).map Grid.toRows)
private def box36647_7_gram446_run32 : Option (Grid 11) := box36647_7_gram446_run32Rows.map Grid.ofRows
private theorem box36647_7_gram446_run32_eq : (box36647_7_gram446_run24.bind (run row36647Orientation.signs 8 0x87428732321082a9319772a5a7657154749293a1a791)) = box36647_7_gram446_run32 := by decide +kernel

private def box36647_7_gram446_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram446_run32.bind (run row36647Orientation.signs 3 0x874287323210))).map Grid.toRows)
private def box36647_7_gram446_run40 : Option (Grid 11) := box36647_7_gram446_run40Rows.map Grid.ofRows
private theorem box36647_7_gram446_run40_eq : (box36647_7_gram446_run32.bind (run row36647Orientation.signs 3 0x874287323210)) = box36647_7_gram446_run40 := by decide +kernel

private theorem box36647_7_gram446_run : box36647_7_gram445_left.bind (run row36647Orientation.signs 43 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a165216576949864956486549154615495613120) = box36647_7_gram446_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a165216576949864956486549154615495613120 box36647_7_gram446_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a1652165 box36647_7_gram446_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a9 box36647_7_gram446_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195 box36647_7_gram446_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x87428732321082a9319772a5a7657154749293a1a791 box36647_7_gram446_run32_eq (box36647_7_gram446_run40_eq)))))

def box36647_7_gram446 : Tree 11 := .close 43 0x87428732321082a9319772a5a7657154749293a1a7917691a961312032107496927672a57195318498649154a7917691a961956186a981a982a671959154a9619561a165216576949864956486549154615495613120
private theorem box36647_7_gram446_checked : box36647_7_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram445_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram446_run (by decide +kernel)

private def box36647_7_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram445_right.bind (run row36647Orientation.signs 2 0x51646154))).map Grid.toRows)
private def box36647_7_gram447_run0 : Option (Grid 11) := box36647_7_gram447_run0Rows.map Grid.ofRows
private theorem box36647_7_gram447_run0_eq : (box36647_7_gram445_right.bind (run row36647Orientation.signs 2 0x51646154)) = box36647_7_gram447_run0 := by decide +kernel

private theorem box36647_7_gram447_run : box36647_7_gram445_right.bind (run row36647Orientation.signs 2 0x51646154) = box36647_7_gram447_run0 :=
  box36647_7_gram447_run0_eq

def box36647_7_gram447 : Tree 11 := .close 2 0x51646154
private theorem box36647_7_gram447_checked : box36647_7_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram445_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram447_run (by decide +kernel)

def box36647_7_gram445 : Tree 11 := .split 25 0x915495619154956191549561915495619154956161527451716582542154615242512154425121a66194915442a6a4659564 4 6 (-184985290096839) box36647_7_gram446 box36647_7_gram447
private theorem box36647_7_gram445_checked : box36647_7_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram444_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram445_run box36647_7_gram445_left_eq box36647_7_gram445_right_eq box36647_7_gram446_checked box36647_7_gram447_checked

private def box36647_7_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram444_right.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a982a621a6746561849864956486549154))).map Grid.toRows)
private def box36647_7_gram448_run0 : Option (Grid 11) := box36647_7_gram448_run0Rows.map Grid.ofRows
private theorem box36647_7_gram448_run0_eq : (box36647_7_gram444_right.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a982a621a6746561849864956486549154)) = box36647_7_gram448_run0 := by decide +kernel

private def box36647_7_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run0.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a9))).map Grid.toRows)
private def box36647_7_gram448_run8 : Option (Grid 11) := box36647_7_gram448_run8Rows.map Grid.ofRows
private theorem box36647_7_gram448_run8_eq : (box36647_7_gram448_run0.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a9)) = box36647_7_gram448_run8 := by decide +kernel

private def box36647_7_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run8.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a47694618482549154815461528542956142513120))).map Grid.toRows)
private def box36647_7_gram448_run16 : Option (Grid 11) := box36647_7_gram448_run16Rows.map Grid.ofRows
private theorem box36647_7_gram448_run16_eq : (box36647_7_gram448_run8.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a47694618482549154815461528542956142513120)) = box36647_7_gram448_run16 := by decide +kernel

private def box36647_7_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run16.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a476946184))).map Grid.toRows)
private def box36647_7_gram448_run24 : Option (Grid 11) := box36647_7_gram448_run24Rows.map Grid.ofRows
private theorem box36647_7_gram448_run24_eq : (box36647_7_gram448_run16.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a476946184)) = box36647_7_gram448_run24 := by decide +kernel

private def box36647_7_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run24.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a961956174969154769195617694915471549562956174513120))).map Grid.toRows)
private def box36647_7_gram448_run32 : Option (Grid 11) := box36647_7_gram448_run32Rows.map Grid.ofRows
private theorem box36647_7_gram448_run32_eq : (box36647_7_gram448_run24.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a961956174969154769195617694915471549562956174513120)) = box36647_7_gram448_run32 := by decide +kernel

private def box36647_7_gram448_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run32.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a9619561749691547691))).map Grid.toRows)
private def box36647_7_gram448_run40 : Option (Grid 11) := box36647_7_gram448_run40Rows.map Grid.ofRows
private theorem box36647_7_gram448_run40_eq : (box36647_7_gram448_run32.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a9619561749691547691)) = box36647_7_gram448_run40 := by decide +kernel

private def box36647_7_gram448_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run40.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a9619561429692769154))).map Grid.toRows)
private def box36647_7_gram448_run48 : Option (Grid 11) := box36647_7_gram448_run48Rows.map Grid.ofRows
private theorem box36647_7_gram448_run48_eq : (box36647_7_gram448_run40.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a9619561429692769154)) = box36647_7_gram448_run48 := by decide +kernel

private def box36647_7_gram448_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run48.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a7659154))).map Grid.toRows)
private def box36647_7_gram448_run56 : Option (Grid 11) := box36647_7_gram448_run56Rows.map Grid.ofRows
private theorem box36647_7_gram448_run56_eq : (box36647_7_gram448_run48.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a7659154)) = box36647_7_gram448_run56 := by decide +kernel

private def box36647_7_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run56.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691))).map Grid.toRows)
private def box36647_7_gram448_run64 : Option (Grid 11) := box36647_7_gram448_run64Rows.map Grid.ofRows
private theorem box36647_7_gram448_run64_eq : (box36647_7_gram448_run56.bind (run row36647Orientation.signs 8 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691)) = box36647_7_gram448_run64 := by decide +kernel

private def box36647_7_gram448_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run64.bind (run row36647Orientation.signs 8 0x8174748371838143438243723172874287323210))).map Grid.toRows)
private def box36647_7_gram448_run72 : Option (Grid 11) := box36647_7_gram448_run72Rows.map Grid.ofRows
private theorem box36647_7_gram448_run72_eq : (box36647_7_gram448_run64.bind (run row36647Orientation.signs 8 0x8174748371838143438243723172874287323210)) = box36647_7_gram448_run72 := by decide +kernel

private def box36647_7_gram448_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram448_run72.bind (run row36647Orientation.signs 2 0x81747483))).map Grid.toRows)
private def box36647_7_gram448_run80 : Option (Grid 11) := box36647_7_gram448_run80Rows.map Grid.ofRows
private theorem box36647_7_gram448_run80_eq : (box36647_7_gram448_run72.bind (run row36647Orientation.signs 2 0x81747483)) = box36647_7_gram448_run80 := by decide +kernel

private theorem box36647_7_gram448_run : box36647_7_gram444_right.bind (run row36647Orientation.signs 82 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a982a621a6746561849864956486549154) = box36647_7_gram448_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a982a621a6746561849864956486549154 box36647_7_gram448_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a9 box36647_7_gram448_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a47694618482549154815461528542956142513120 box36647_7_gram448_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a476946184 box36647_7_gram448_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a961956174969154769195617694915471549562956174513120 box36647_7_gram448_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a9619561749691547691 box36647_7_gram448_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a9619561429692769154 box36647_7_gram448_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a7659154 box36647_7_gram448_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691 box36647_7_gram448_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x8174748371838143438243723172874287323210 box36647_7_gram448_run72_eq (box36647_7_gram448_run80_eq))))))))))

def box36647_7_gram448 : Tree 11 := .close 82 0x817474837183814343824372317287428732321081a9319782a671547492745293a18691a961312032107496927672a5a76591542154a7917691a96195614296927691547154956292a1a96195617496915476919561769491547154956295617451312032109276a1657165216592a4769461848254915481546152854295614251312081a9618491542154a4526152425181a982a621a6746561849864956486549154
private theorem box36647_7_gram448_checked : box36647_7_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram444_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram448_run (by decide +kernel)

def box36647_7_gram444 : Tree 11 := .split 7 0x81a9a964915442a6a465a2659564 4 5 (108957103927980) box36647_7_gram445 box36647_7_gram448
private theorem box36647_7_gram444_checked : box36647_7_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram438_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram444_run box36647_7_gram444_left_eq box36647_7_gram444_right_eq box36647_7_gram445_checked box36647_7_gram448_checked

def box36647_7_gram438 : Tree 11 := .split 0 0x0 5 6 (83614375205027) box36647_7_gram439 box36647_7_gram444
private theorem box36647_7_gram438_checked : box36647_7_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram426_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram438_run box36647_7_gram438_left_eq box36647_7_gram438_right_eq box36647_7_gram439_checked box36647_7_gram444_checked

def box36647_7_gram426 : Tree 11 := .split 3 0x9864a4968694 5 6 (70943010843551) box36647_7_gram427 box36647_7_gram438
private theorem box36647_7_gram426_checked : box36647_7_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram425_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram426_run box36647_7_gram426_left_eq box36647_7_gram426_right_eq box36647_7_gram427_checked box36647_7_gram438_checked

private def box36647_7_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram425_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_7_gram449_run0 : Option (Grid 11) := box36647_7_gram449_run0Rows.map Grid.ofRows
private theorem box36647_7_gram449_run0_eq : (box36647_7_gram425_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_7_gram449_run0 := by decide +kernel

private theorem box36647_7_gram449_run : box36647_7_gram425_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_7_gram449_run0 :=
  box36647_7_gram449_run0_eq

private def box36647_7_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram449_run0 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram449_left : Option (Grid 11) := box36647_7_gram449_leftRows.map Grid.ofRows
private theorem box36647_7_gram449_left_eq : splitChild? row36647Orientation.signs box36647_7_gram449_run0 0 0 5 6 (70943010843551) false = box36647_7_gram449_left := by decide +kernel

private def box36647_7_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram449_run0 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram449_right : Option (Grid 11) := box36647_7_gram449_rightRows.map Grid.ofRows
private theorem box36647_7_gram449_right_eq : splitChild? row36647Orientation.signs box36647_7_gram449_run0 0 0 5 6 (70943010843551) true = box36647_7_gram449_right := by decide +kernel

private def box36647_7_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram449_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564))).map Grid.toRows)
private def box36647_7_gram450_run0 : Option (Grid 11) := box36647_7_gram450_run0Rows.map Grid.ofRows
private theorem box36647_7_gram450_run0_eq : (box36647_7_gram449_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564)) = box36647_7_gram450_run0 := by decide +kernel

private theorem box36647_7_gram450_run : box36647_7_gram449_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564) = box36647_7_gram450_run0 :=
  box36647_7_gram450_run0_eq

def box36647_7_gram450 : Tree 11 := .close 7 0x6542425121a66194915442659564
private theorem box36647_7_gram450_checked : box36647_7_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram449_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram450_run (by decide +kernel)

private def box36647_7_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram449_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_7_gram451_run0 : Option (Grid 11) := box36647_7_gram451_run0Rows.map Grid.ofRows
private theorem box36647_7_gram451_run0_eq : (box36647_7_gram449_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_7_gram451_run0 := by decide +kernel

private theorem box36647_7_gram451_run : box36647_7_gram449_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_7_gram451_run0 :=
  box36647_7_gram451_run0_eq

private def box36647_7_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram451_run0 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram451_left : Option (Grid 11) := box36647_7_gram451_leftRows.map Grid.ofRows
private theorem box36647_7_gram451_left_eq : splitChild? row36647Orientation.signs box36647_7_gram451_run0 0 0 4 6 (-159642561373887) false = box36647_7_gram451_left := by decide +kernel

private def box36647_7_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram451_run0 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram451_right : Option (Grid 11) := box36647_7_gram451_rightRows.map Grid.ofRows
private theorem box36647_7_gram451_right_eq : splitChild? row36647Orientation.signs box36647_7_gram451_run0 0 0 4 6 (-159642561373887) true = box36647_7_gram451_right := by decide +kernel

private def box36647_7_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram451_left.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154a4969564))).map Grid.toRows)
private def box36647_7_gram452_run0 : Option (Grid 11) := box36647_7_gram452_run0Rows.map Grid.ofRows
private theorem box36647_7_gram452_run0_eq : (box36647_7_gram451_left.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154a4969564)) = box36647_7_gram452_run0 := by decide +kernel

private theorem box36647_7_gram452_run : box36647_7_gram451_left.bind (run row36647Orientation.signs 8 0x6542425142a621a661949154a4969564) = box36647_7_gram452_run0 :=
  box36647_7_gram452_run0_eq

def box36647_7_gram452 : Tree 11 := .close 8 0x6542425142a621a661949154a4969564
private theorem box36647_7_gram452_checked : box36647_7_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram451_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram452_run (by decide +kernel)

private def box36647_7_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram451_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194))).map Grid.toRows)
private def box36647_7_gram453_run0 : Option (Grid 11) := box36647_7_gram453_run0Rows.map Grid.ofRows
private theorem box36647_7_gram453_run0_eq : (box36647_7_gram451_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194)) = box36647_7_gram453_run0 := by decide +kernel

private theorem box36647_7_gram453_run : box36647_7_gram451_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194) = box36647_7_gram453_run0 :=
  box36647_7_gram453_run0_eq

def box36647_7_gram453 : Tree 11 := .close 6 0x6542425142a621a6a4656194
private theorem box36647_7_gram453_checked : box36647_7_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram451_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram453_run (by decide +kernel)

def box36647_7_gram451 : Tree 11 := .split 1 0xa265 4 6 (-159642561373887) box36647_7_gram452 box36647_7_gram453
private theorem box36647_7_gram451_checked : box36647_7_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram449_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram451_run box36647_7_gram451_left_eq box36647_7_gram451_right_eq box36647_7_gram452_checked box36647_7_gram453_checked

def box36647_7_gram449 : Tree 11 := .split 1 0x42a6 5 6 (70943010843551) box36647_7_gram450 box36647_7_gram451
private theorem box36647_7_gram449_checked : box36647_7_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram425_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram449_run box36647_7_gram449_left_eq box36647_7_gram449_right_eq box36647_7_gram450_checked box36647_7_gram451_checked

def box36647_7_gram425 : Tree 11 := .split 1 0x9154 4 6 (-172313925735363) box36647_7_gram426 box36647_7_gram449
theorem box36647_7_gram425_checked : box36647_7_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram424_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram425_run box36647_7_gram425_left_eq box36647_7_gram425_right_eq box36647_7_gram426_checked box36647_7_gram449_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
