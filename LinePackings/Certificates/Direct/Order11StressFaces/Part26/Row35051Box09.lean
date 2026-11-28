module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (198086519524310, 198516384590305)))).map Grid.toRows)
private def box35051_9_start : Option (Grid 11) := box35051_9_startRows.map Grid.ofRows
private theorem box35051_9_start_eq : (some (angleStart row35051Pattern row35051Cuts (198086519524310, 198516384590305))) = box35051_9_start := by decide +kernel

private def box35051_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_start.bind (run row35051Orientation.signs 8 0x32102130321021303210213032102130321021303210213032102130a398918495636153))).map Grid.toRows)
private def box35051_9_gram0_run0 : Option (Grid 11) := box35051_9_gram0_run0Rows.map Grid.ofRows
private theorem box35051_9_gram0_run0_eq : (box35051_9_start.bind (run row35051Orientation.signs 8 0x32102130321021303210213032102130321021303210213032102130a398918495636153)) = box35051_9_gram0_run0 := by decide +kernel

private def box35051_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram0_run0.bind (run row35051Orientation.signs 8 0x3210213032102130321021303210213032102130))).map Grid.toRows)
private def box35051_9_gram0_run8 : Option (Grid 11) := box35051_9_gram0_run8Rows.map Grid.ofRows
private theorem box35051_9_gram0_run8_eq : (box35051_9_gram0_run0.bind (run row35051Orientation.signs 8 0x3210213032102130321021303210213032102130)) = box35051_9_gram0_run8 := by decide +kernel

private def box35051_9_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram0_run8.bind (run row35051Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box35051_9_gram0_run16 : Option (Grid 11) := box35051_9_gram0_run16Rows.map Grid.ofRows
private theorem box35051_9_gram0_run16_eq : (box35051_9_gram0_run8.bind (run row35051Orientation.signs 2 0x32102130)) = box35051_9_gram0_run16 := by decide +kernel

private theorem box35051_9_gram0_run : box35051_9_start.bind (run row35051Orientation.signs 18 0x32102130321021303210213032102130321021303210213032102130a398918495636153) = box35051_9_gram0_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x32102130321021303210213032102130321021303210213032102130a398918495636153 box35051_9_gram0_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x3210213032102130321021303210213032102130 box35051_9_gram0_run8_eq (box35051_9_gram0_run16_eq))

private def box35051_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram0_run16 0 0 5 9 (-100485953602794) false).map Grid.toRows)
private def box35051_9_gram0_left : Option (Grid 11) := box35051_9_gram0_leftRows.map Grid.ofRows
private theorem box35051_9_gram0_left_eq : splitChild? row35051Orientation.signs box35051_9_gram0_run16 0 0 5 9 (-100485953602794) false = box35051_9_gram0_left := by decide +kernel

private def box35051_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram0_run16 0 0 5 9 (-100485953602794) true).map Grid.toRows)
private def box35051_9_gram0_right : Option (Grid 11) := box35051_9_gram0_rightRows.map Grid.ofRows
private theorem box35051_9_gram0_right_eq : splitChild? row35051Orientation.signs box35051_9_gram0_run16 0 0 5 9 (-100485953602794) true = box35051_9_gram0_right := by decide +kernel

private def box35051_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram0_left.bind (run row35051Orientation.signs 2 0x52635296))).map Grid.toRows)
private def box35051_9_gram1_run0 : Option (Grid 11) := box35051_9_gram1_run0Rows.map Grid.ofRows
private theorem box35051_9_gram1_run0_eq : (box35051_9_gram0_left.bind (run row35051Orientation.signs 2 0x52635296)) = box35051_9_gram1_run0 := by decide +kernel

private theorem box35051_9_gram1_run : box35051_9_gram0_left.bind (run row35051Orientation.signs 2 0x52635296) = box35051_9_gram1_run0 :=
  box35051_9_gram1_run0_eq

private def box35051_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram1_run0 0 0 1 9 (91513829068738) false).map Grid.toRows)
private def box35051_9_gram1_left : Option (Grid 11) := box35051_9_gram1_leftRows.map Grid.ofRows
private theorem box35051_9_gram1_left_eq : splitChild? row35051Orientation.signs box35051_9_gram1_run0 0 0 1 9 (91513829068738) false = box35051_9_gram1_left := by decide +kernel

private def box35051_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram1_run0 0 0 1 9 (91513829068738) true).map Grid.toRows)
private def box35051_9_gram1_right : Option (Grid 11) := box35051_9_gram1_rightRows.map Grid.ofRows
private theorem box35051_9_gram1_right_eq : splitChild? row35051Orientation.signs box35051_9_gram1_run0 0 0 1 9 (91513829068738) true = box35051_9_gram1_right := by decide +kernel

private theorem box35051_9_gram2_run : box35051_9_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram1_left

private def box35051_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram1_left 0 0 5 9 (-149501169096550) false).map Grid.toRows)
private def box35051_9_gram2_left : Option (Grid 11) := box35051_9_gram2_leftRows.map Grid.ofRows
private theorem box35051_9_gram2_left_eq : splitChild? row35051Orientation.signs box35051_9_gram1_left 0 0 5 9 (-149501169096550) false = box35051_9_gram2_left := by decide +kernel

private def box35051_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram1_left 0 0 5 9 (-149501169096550) true).map Grid.toRows)
private def box35051_9_gram2_right : Option (Grid 11) := box35051_9_gram2_rightRows.map Grid.ofRows
private theorem box35051_9_gram2_right_eq : splitChild? row35051Orientation.signs box35051_9_gram1_left 0 0 5 9 (-149501169096550) true = box35051_9_gram2_right := by decide +kernel

private def box35051_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram2_left.bind (run row35051Orientation.signs 1 0xa965))).map Grid.toRows)
private def box35051_9_gram3_run0 : Option (Grid 11) := box35051_9_gram3_run0Rows.map Grid.ofRows
private theorem box35051_9_gram3_run0_eq : (box35051_9_gram2_left.bind (run row35051Orientation.signs 1 0xa965)) = box35051_9_gram3_run0 := by decide +kernel

private theorem box35051_9_gram3_run : box35051_9_gram2_left.bind (run row35051Orientation.signs 1 0xa965) = box35051_9_gram3_run0 :=
  box35051_9_gram3_run0_eq

private def box35051_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram3_run0 0 0 1 9 (61067894878138) false).map Grid.toRows)
private def box35051_9_gram3_left : Option (Grid 11) := box35051_9_gram3_leftRows.map Grid.ofRows
private theorem box35051_9_gram3_left_eq : splitChild? row35051Orientation.signs box35051_9_gram3_run0 0 0 1 9 (61067894878138) false = box35051_9_gram3_left := by decide +kernel

private def box35051_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram3_run0 0 0 1 9 (61067894878138) true).map Grid.toRows)
private def box35051_9_gram3_right : Option (Grid 11) := box35051_9_gram3_rightRows.map Grid.ofRows
private theorem box35051_9_gram3_right_eq : splitChild? row35051Orientation.signs box35051_9_gram3_run0 0 0 1 9 (61067894878138) true = box35051_9_gram3_right := by decide +kernel

private def box35051_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram3_left.bind (run row35051Orientation.signs 8 0x804140319510819384919184a98390838491439180918041a3988193a9838491a398))).map Grid.toRows)
private def box35051_9_gram4_run0 : Option (Grid 11) := box35051_9_gram4_run0Rows.map Grid.ofRows
private theorem box35051_9_gram4_run0_eq : (box35051_9_gram3_left.bind (run row35051Orientation.signs 8 0x804140319510819384919184a98390838491439180918041a3988193a9838491a398)) = box35051_9_gram4_run0 := by decide +kernel

private def box35051_9_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram4_run0.bind (run row35051Orientation.signs 8 0x804140319510819384919184a98390838491))).map Grid.toRows)
private def box35051_9_gram4_run8 : Option (Grid 11) := box35051_9_gram4_run8Rows.map Grid.ofRows
private theorem box35051_9_gram4_run8_eq : (box35051_9_gram4_run0.bind (run row35051Orientation.signs 8 0x804140319510819384919184a98390838491)) = box35051_9_gram4_run8 := by decide +kernel

private def box35051_9_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram4_run8.bind (run row35051Orientation.signs 1 0x8041))).map Grid.toRows)
private def box35051_9_gram4_run16 : Option (Grid 11) := box35051_9_gram4_run16Rows.map Grid.ofRows
private theorem box35051_9_gram4_run16_eq : (box35051_9_gram4_run8.bind (run row35051Orientation.signs 1 0x8041)) = box35051_9_gram4_run16 := by decide +kernel

private theorem box35051_9_gram4_run : box35051_9_gram3_left.bind (run row35051Orientation.signs 17 0x804140319510819384919184a98390838491439180918041a3988193a9838491a398) = box35051_9_gram4_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x804140319510819384919184a98390838491439180918041a3988193a9838491a398 box35051_9_gram4_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x804140319510819384919184a98390838491 box35051_9_gram4_run8_eq (box35051_9_gram4_run16_eq))

private def box35051_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram4_run16 0 0 5 9 (-173159667581411) false).map Grid.toRows)
private def box35051_9_gram4_left : Option (Grid 11) := box35051_9_gram4_leftRows.map Grid.ofRows
private theorem box35051_9_gram4_left_eq : splitChild? row35051Orientation.signs box35051_9_gram4_run16 0 0 5 9 (-173159667581411) false = box35051_9_gram4_left := by decide +kernel

private def box35051_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram4_run16 0 0 5 9 (-173159667581411) true).map Grid.toRows)
private def box35051_9_gram4_right : Option (Grid 11) := box35051_9_gram4_rightRows.map Grid.ofRows
private theorem box35051_9_gram4_right_eq : splitChild? row35051Orientation.signs box35051_9_gram4_run16 0 0 5 9 (-173159667581411) true = box35051_9_gram4_right := by decide +kernel

private def box35051_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram4_left.bind (run row35051Orientation.signs 8 0x4290928042809240824082a742a7a263a653a4538741a3985398859471548593a95354915391))).map Grid.toRows)
private def box35051_9_gram5_run0 : Option (Grid 11) := box35051_9_gram5_run0Rows.map Grid.ofRows
private theorem box35051_9_gram5_run0_eq : (box35051_9_gram4_left.bind (run row35051Orientation.signs 8 0x4290928042809240824082a742a7a263a653a4538741a3985398859471548593a95354915391)) = box35051_9_gram5_run0 := by decide +kernel

private def box35051_9_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram5_run0.bind (run row35051Orientation.signs 8 0x4290928042809240824082a742a7a263a653a4538741))).map Grid.toRows)
private def box35051_9_gram5_run8 : Option (Grid 11) := box35051_9_gram5_run8Rows.map Grid.ofRows
private theorem box35051_9_gram5_run8_eq : (box35051_9_gram5_run0.bind (run row35051Orientation.signs 8 0x4290928042809240824082a742a7a263a653a4538741)) = box35051_9_gram5_run8 := by decide +kernel

private def box35051_9_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram5_run8.bind (run row35051Orientation.signs 3 0x429092804280))).map Grid.toRows)
private def box35051_9_gram5_run16 : Option (Grid 11) := box35051_9_gram5_run16Rows.map Grid.ofRows
private theorem box35051_9_gram5_run16_eq : (box35051_9_gram5_run8.bind (run row35051Orientation.signs 3 0x429092804280)) = box35051_9_gram5_run16 := by decide +kernel

private theorem box35051_9_gram5_run : box35051_9_gram4_left.bind (run row35051Orientation.signs 19 0x4290928042809240824082a742a7a263a653a4538741a3985398859471548593a95354915391) = box35051_9_gram5_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x4290928042809240824082a742a7a263a653a4538741a3985398859471548593a95354915391 box35051_9_gram5_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x4290928042809240824082a742a7a263a653a4538741 box35051_9_gram5_run8_eq (box35051_9_gram5_run16_eq))

def box35051_9_gram5 : Tree 11 := .close 19 0x4290928042809240824082a742a7a263a653a4538741a3985398859471548593a95354915391
private theorem box35051_9_gram5_checked : box35051_9_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram5_run (by decide +kernel)

private theorem box35051_9_gram6_run : box35051_9_gram4_right.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram4_right :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram4_right

private def box35051_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram4_right 0 0 1 9 (47061278256926) false).map Grid.toRows)
private def box35051_9_gram6_left : Option (Grid 11) := box35051_9_gram6_leftRows.map Grid.ofRows
private theorem box35051_9_gram6_left_eq : splitChild? row35051Orientation.signs box35051_9_gram4_right 0 0 1 9 (47061278256926) false = box35051_9_gram6_left := by decide +kernel

private def box35051_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram4_right 0 0 1 9 (47061278256926) true).map Grid.toRows)
private def box35051_9_gram6_right : Option (Grid 11) := box35051_9_gram6_rightRows.map Grid.ofRows
private theorem box35051_9_gram6_right_eq : splitChild? row35051Orientation.signs box35051_9_gram4_right 0 0 1 9 (47061278256926) true = box35051_9_gram6_right := by decide +kernel

private def box35051_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram6_left.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a198869561958594819491848493819391434391))).map Grid.toRows)
private def box35051_9_gram7_run0 : Option (Grid 11) := box35051_9_gram7_run0Rows.map Grid.ofRows
private theorem box35051_9_gram7_run0_eq : (box35051_9_gram6_left.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a198869561958594819491848493819391434391)) = box35051_9_gram7_run0 := by decide +kernel

private def box35051_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram7_run0.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a1988695))).map Grid.toRows)
private def box35051_9_gram7_run8 : Option (Grid 11) := box35051_9_gram7_run8Rows.map Grid.ofRows
private theorem box35051_9_gram7_run8_eq : (box35051_9_gram7_run0.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a1988695)) = box35051_9_gram7_run8 := by decide +kernel

private def box35051_9_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram7_run8.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083))).map Grid.toRows)
private def box35051_9_gram7_run16 : Option (Grid 11) := box35051_9_gram7_run16Rows.map Grid.ofRows
private theorem box35051_9_gram7_run16_eq : (box35051_9_gram7_run8.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083)) = box35051_9_gram7_run16 := by decide +kernel

private def box35051_9_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram7_run16.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a653869182618041))).map Grid.toRows)
private def box35051_9_gram7_run24 : Option (Grid 11) := box35051_9_gram7_run24Rows.map Grid.ofRows
private theorem box35051_9_gram7_run24_eq : (box35051_9_gram7_run16.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a653869182618041)) = box35051_9_gram7_run24 := by decide +kernel

private def box35051_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram7_run24.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480))).map Grid.toRows)
private def box35051_9_gram7_run32 : Option (Grid 11) := box35051_9_gram7_run32Rows.map Grid.ofRows
private theorem box35051_9_gram7_run32_eq : (box35051_9_gram7_run24.bind (run row35051Orientation.signs 8 0xa0747092a082974292812180824042a7a263a65380918261a480)) = box35051_9_gram7_run32 := by decide +kernel

private def box35051_9_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram7_run32.bind (run row35051Orientation.signs 5 0xa0747092a08297429281))).map Grid.toRows)
private def box35051_9_gram7_run40 : Option (Grid 11) := box35051_9_gram7_run40Rows.map Grid.ofRows
private theorem box35051_9_gram7_run40_eq : (box35051_9_gram7_run32.bind (run row35051Orientation.signs 5 0xa0747092a08297429281)) = box35051_9_gram7_run40 := by decide +kernel

private theorem box35051_9_gram7_run : box35051_9_gram6_left.bind (run row35051Orientation.signs 45 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a198869561958594819491848493819391434391) = box35051_9_gram7_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a198869561958594819491848493819391434391 box35051_9_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 29 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a1988695 box35051_9_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 21 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083 box35051_9_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 13 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a653869182618041 box35051_9_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 5 0xa0747092a082974292812180824042a7a263a65380918261a480 box35051_9_gram7_run32_eq (box35051_9_gram7_run40_eq)))))

def box35051_9_gram7 : Tree 11 := .close 45 0xa0747092a082974292812180824042a7a263a65380918261a480428021803210a386a6538691826180414031218082306195918484938193a083914386914391a09180918041a198869561958594819491848493819391434391
private theorem box35051_9_gram7_checked : box35051_9_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram7_run (by decide +kernel)

private def box35051_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram6_right.bind (run row35051Orientation.signs 8 0x2180a386a65382612180a386a65382612180a386a653826186918091823086956195819354919031))).map Grid.toRows)
private def box35051_9_gram8_run0 : Option (Grid 11) := box35051_9_gram8_run0Rows.map Grid.ofRows
private theorem box35051_9_gram8_run0_eq : (box35051_9_gram6_right.bind (run row35051Orientation.signs 8 0x2180a386a65382612180a386a65382612180a386a653826186918091823086956195819354919031)) = box35051_9_gram8_run0 := by decide +kernel

private def box35051_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram8_run0.bind (run row35051Orientation.signs 8 0x2180a386a65382612180a386a65382612180a386a6538261))).map Grid.toRows)
private def box35051_9_gram8_run8 : Option (Grid 11) := box35051_9_gram8_run8Rows.map Grid.ofRows
private theorem box35051_9_gram8_run8_eq : (box35051_9_gram8_run0.bind (run row35051Orientation.signs 8 0x2180a386a65382612180a386a65382612180a386a6538261)) = box35051_9_gram8_run8 := by decide +kernel

private def box35051_9_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram8_run8.bind (run row35051Orientation.signs 4 0x2180a386a6538261))).map Grid.toRows)
private def box35051_9_gram8_run16 : Option (Grid 11) := box35051_9_gram8_run16Rows.map Grid.ofRows
private theorem box35051_9_gram8_run16_eq : (box35051_9_gram8_run8.bind (run row35051Orientation.signs 4 0x2180a386a6538261)) = box35051_9_gram8_run16 := by decide +kernel

private theorem box35051_9_gram8_run : box35051_9_gram6_right.bind (run row35051Orientation.signs 20 0x2180a386a65382612180a386a65382612180a386a653826186918091823086956195819354919031) = box35051_9_gram8_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x2180a386a65382612180a386a65382612180a386a653826186918091823086956195819354919031 box35051_9_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x2180a386a65382612180a386a65382612180a386a6538261 box35051_9_gram8_run8_eq (box35051_9_gram8_run16_eq))

private def box35051_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram8_run16 0 0 5 9 (-161330418338981) false).map Grid.toRows)
private def box35051_9_gram8_left : Option (Grid 11) := box35051_9_gram8_leftRows.map Grid.ofRows
private theorem box35051_9_gram8_left_eq : splitChild? row35051Orientation.signs box35051_9_gram8_run16 0 0 5 9 (-161330418338981) false = box35051_9_gram8_left := by decide +kernel

private def box35051_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram8_run16 0 0 5 9 (-161330418338981) true).map Grid.toRows)
private def box35051_9_gram8_right : Option (Grid 11) := box35051_9_gram8_rightRows.map Grid.ofRows
private theorem box35051_9_gram8_right_eq : splitChild? row35051Orientation.signs box35051_9_gram8_run16 0 0 5 9 (-161330418338981) true = box35051_9_gram8_right := by decide +kernel

private def box35051_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram8_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195a263a653a45385915491539150913210))).map Grid.toRows)
private def box35051_9_gram9_run0 : Option (Grid 11) := box35051_9_gram9_run0Rows.map Grid.ofRows
private theorem box35051_9_gram9_run0_eq : (box35051_9_gram8_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195a263a653a45385915491539150913210)) = box35051_9_gram9_run0 := by decide +kernel

private def box35051_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram9_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195))).map Grid.toRows)
private def box35051_9_gram9_run8 : Option (Grid 11) := box35051_9_gram9_run8Rows.map Grid.ofRows
private theorem box35051_9_gram9_run8_eq : (box35051_9_gram9_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195)) = box35051_9_gram9_run8 := by decide +kernel

private def box35051_9_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram9_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292814281a251a0512190))).map Grid.toRows)
private def box35051_9_gram9_run16 : Option (Grid 11) := box35051_9_gram9_run16Rows.map Grid.ofRows
private theorem box35051_9_gram9_run16_eq : (box35051_9_gram9_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a472974292814281a251a0512190)) = box35051_9_gram9_run16 := by decide +kernel

private def box35051_9_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram9_run16.bind (run row35051Orientation.signs 3 0xa074a054a453))).map Grid.toRows)
private def box35051_9_gram9_run24 : Option (Grid 11) := box35051_9_gram9_run24Rows.map Grid.ofRows
private theorem box35051_9_gram9_run24_eq : (box35051_9_gram9_run16.bind (run row35051Orientation.signs 3 0xa074a054a453)) = box35051_9_gram9_run24 := by decide +kernel

private theorem box35051_9_gram9_run : box35051_9_gram8_left.bind (run row35051Orientation.signs 27 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195a263a653a45385915491539150913210) = box35051_9_gram9_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195a263a653a45385915491539150913210 box35051_9_gram9_run0_eq (run_from_eq row35051Orientation.signs 8 11 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195 box35051_9_gram9_run8_eq (run_from_eq row35051Orientation.signs 8 3 0xa074a054a4537092a472974292814281a251a0512190 box35051_9_gram9_run16_eq (box35051_9_gram9_run24_eq)))

def box35051_9_gram9 : Tree 11 := .close 27 0xa074a054a4537092a472974292814281a251a051219092808240524042a7a386a18686956195a263a653a45385915491539150913210
private theorem box35051_9_gram9_checked : box35051_9_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram9_run (by decide +kernel)

private def box35051_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram8_right.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4533210a3868691218061958261))).map Grid.toRows)
private def box35051_9_gram10_run0 : Option (Grid 11) := box35051_9_gram10_run0Rows.map Grid.ofRows
private theorem box35051_9_gram10_run0_eq : (box35051_9_gram8_right.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4533210a3868691218061958261)) = box35051_9_gram10_run0 := by decide +kernel

private def box35051_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram10_run0.bind (run row35051Orientation.signs 5 0x92809240824042a7a263))).map Grid.toRows)
private def box35051_9_gram10_run8 : Option (Grid 11) := box35051_9_gram10_run8Rows.map Grid.ofRows
private theorem box35051_9_gram10_run8_eq : (box35051_9_gram10_run0.bind (run row35051Orientation.signs 5 0x92809240824042a7a263)) = box35051_9_gram10_run8 := by decide +kernel

private theorem box35051_9_gram10_run : box35051_9_gram8_right.bind (run row35051Orientation.signs 13 0x92809240824042a7a263a653a4533210a3868691218061958261) = box35051_9_gram10_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x92809240824042a7a263a653a4533210a3868691218061958261 box35051_9_gram10_run0_eq (box35051_9_gram10_run8_eq)

def box35051_9_gram10 : Tree 11 := .close 13 0x92809240824042a7a263a653a4533210a3868691218061958261
private theorem box35051_9_gram10_checked : box35051_9_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram10_run (by decide +kernel)

def box35051_9_gram8 : Tree 11 := .split 20 0x2180a386a65382612180a386a65382612180a386a653826186918091823086956195819354919031 5 9 (-161330418338981) box35051_9_gram9 box35051_9_gram10
private theorem box35051_9_gram8_checked : box35051_9_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram8_run box35051_9_gram8_left_eq box35051_9_gram8_right_eq box35051_9_gram9_checked box35051_9_gram10_checked

def box35051_9_gram6 : Tree 11 := .split 0 0x0 1 9 (47061278256926) box35051_9_gram7 box35051_9_gram8
private theorem box35051_9_gram6_checked : box35051_9_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram6_run box35051_9_gram6_left_eq box35051_9_gram6_right_eq box35051_9_gram7_checked box35051_9_gram8_checked

def box35051_9_gram4 : Tree 11 := .split 17 0x804140319510819384919184a98390838491439180918041a3988193a9838491a398 5 9 (-173159667581411) box35051_9_gram5 box35051_9_gram6
private theorem box35051_9_gram4_checked : box35051_9_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram4_run box35051_9_gram4_left_eq box35051_9_gram4_right_eq box35051_9_gram5_checked box35051_9_gram6_checked

private def box35051_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram3_right.bind (run row35051Orientation.signs 8 0xa653a39886956195a98385919510a398))).map Grid.toRows)
private def box35051_9_gram11_run0 : Option (Grid 11) := box35051_9_gram11_run0Rows.map Grid.ofRows
private theorem box35051_9_gram11_run0_eq : (box35051_9_gram3_right.bind (run row35051Orientation.signs 8 0xa653a39886956195a98385919510a398)) = box35051_9_gram11_run0 := by decide +kernel

private theorem box35051_9_gram11_run : box35051_9_gram3_right.bind (run row35051Orientation.signs 8 0xa653a39886956195a98385919510a398) = box35051_9_gram11_run0 :=
  box35051_9_gram11_run0_eq

private def box35051_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram11_run0 0 0 1 9 (76290861973438) false).map Grid.toRows)
private def box35051_9_gram11_left : Option (Grid 11) := box35051_9_gram11_leftRows.map Grid.ofRows
private theorem box35051_9_gram11_left_eq : splitChild? row35051Orientation.signs box35051_9_gram11_run0 0 0 1 9 (76290861973438) false = box35051_9_gram11_left := by decide +kernel

private def box35051_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram11_run0 0 0 1 9 (76290861973438) true).map Grid.toRows)
private def box35051_9_gram11_right : Option (Grid 11) := box35051_9_gram11_rightRows.map Grid.ofRows
private theorem box35051_9_gram11_right_eq : splitChild? row35051Orientation.signs box35051_9_gram11_run0 0 0 1 9 (76290861973438) true = box35051_9_gram11_right := by decide +kernel

private def box35051_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram11_left.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4538091826140318230a386819386915491439180919031))).map Grid.toRows)
private def box35051_9_gram12_run0 : Option (Grid 11) := box35051_9_gram12_run0Rows.map Grid.ofRows
private theorem box35051_9_gram12_run0_eq : (box35051_9_gram11_left.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a4538091826140318230a386819386915491439180919031)) = box35051_9_gram12_run0 := by decide +kernel

private def box35051_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram12_run0.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a453809182614031))).map Grid.toRows)
private def box35051_9_gram12_run8 : Option (Grid 11) := box35051_9_gram12_run8Rows.map Grid.ofRows
private theorem box35051_9_gram12_run8_eq : (box35051_9_gram12_run0.bind (run row35051Orientation.signs 8 0x92809240824042a7a263a653a453809182614031)) = box35051_9_gram12_run8 := by decide +kernel

private def box35051_9_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram12_run8.bind (run row35051Orientation.signs 2 0x92809240))).map Grid.toRows)
private def box35051_9_gram12_run16 : Option (Grid 11) := box35051_9_gram12_run16Rows.map Grid.ofRows
private theorem box35051_9_gram12_run16_eq : (box35051_9_gram12_run8.bind (run row35051Orientation.signs 2 0x92809240)) = box35051_9_gram12_run16 := by decide +kernel

private theorem box35051_9_gram12_run : box35051_9_gram11_left.bind (run row35051Orientation.signs 18 0x92809240824042a7a263a653a4538091826140318230a386819386915491439180919031) = box35051_9_gram12_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x92809240824042a7a263a653a4538091826140318230a386819386915491439180919031 box35051_9_gram12_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x92809240824042a7a263a653a453809182614031 box35051_9_gram12_run8_eq (box35051_9_gram12_run16_eq))

def box35051_9_gram12 : Tree 11 := .close 18 0x92809240824042a7a263a653a4538091826140318230a386819386915491439180919031
private theorem box35051_9_gram12_checked : box35051_9_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram12_run (by decide +kernel)

private def box35051_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram11_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_9_gram13_run0 : Option (Grid 11) := box35051_9_gram13_run0Rows.map Grid.ofRows
private theorem box35051_9_gram13_run0_eq : (box35051_9_gram11_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_9_gram13_run0 := by decide +kernel

private theorem box35051_9_gram13_run : box35051_9_gram11_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_9_gram13_run0 :=
  box35051_9_gram13_run0_eq

def box35051_9_gram13 : Tree 11 := .close 1 0x9051
private theorem box35051_9_gram13_checked : box35051_9_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram13_run (by decide +kernel)

def box35051_9_gram11 : Tree 11 := .split 8 0xa653a39886956195a98385919510a398 1 9 (76290861973438) box35051_9_gram12 box35051_9_gram13
private theorem box35051_9_gram11_checked : box35051_9_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram11_run box35051_9_gram11_left_eq box35051_9_gram11_right_eq box35051_9_gram12_checked box35051_9_gram13_checked

def box35051_9_gram3 : Tree 11 := .split 1 0xa965 1 9 (61067894878138) box35051_9_gram4 box35051_9_gram11
private theorem box35051_9_gram3_checked : box35051_9_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram3_run box35051_9_gram3_left_eq box35051_9_gram3_right_eq box35051_9_gram4_checked box35051_9_gram11_checked

private theorem box35051_9_gram14_run : box35051_9_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram2_right

private def box35051_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram2_right 0 0 1 9 (61067894878138) false).map Grid.toRows)
private def box35051_9_gram14_left : Option (Grid 11) := box35051_9_gram14_leftRows.map Grid.ofRows
private theorem box35051_9_gram14_left_eq : splitChild? row35051Orientation.signs box35051_9_gram2_right 0 0 1 9 (61067894878138) false = box35051_9_gram14_left := by decide +kernel

private def box35051_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram2_right 0 0 1 9 (61067894878138) true).map Grid.toRows)
private def box35051_9_gram14_right : Option (Grid 11) := box35051_9_gram14_rightRows.map Grid.ofRows
private theorem box35051_9_gram14_right_eq : splitChild? row35051Orientation.signs box35051_9_gram2_right 0 0 1 9 (61067894878138) true = box35051_9_gram14_right := by decide +kernel

private def box35051_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram14_left.bind (run row35051Orientation.signs 8 0x804185938193a0835041853140319184849381935491439180919041))).map Grid.toRows)
private def box35051_9_gram15_run0 : Option (Grid 11) := box35051_9_gram15_run0Rows.map Grid.ofRows
private theorem box35051_9_gram15_run0_eq : (box35051_9_gram14_left.bind (run row35051Orientation.signs 8 0x804185938193a0835041853140319184849381935491439180919041)) = box35051_9_gram15_run0 := by decide +kernel

private def box35051_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram15_run0.bind (run row35051Orientation.signs 6 0x804185938193a08350418531))).map Grid.toRows)
private def box35051_9_gram15_run8 : Option (Grid 11) := box35051_9_gram15_run8Rows.map Grid.ofRows
private theorem box35051_9_gram15_run8_eq : (box35051_9_gram15_run0.bind (run row35051Orientation.signs 6 0x804185938193a08350418531)) = box35051_9_gram15_run8 := by decide +kernel

private theorem box35051_9_gram15_run : box35051_9_gram14_left.bind (run row35051Orientation.signs 14 0x804185938193a0835041853140319184849381935491439180919041) = box35051_9_gram15_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x804185938193a0835041853140319184849381935491439180919041 box35051_9_gram15_run0_eq (box35051_9_gram15_run8_eq)

private def box35051_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram15_run8 0 0 5 9 (-124993561349672) false).map Grid.toRows)
private def box35051_9_gram15_left : Option (Grid 11) := box35051_9_gram15_leftRows.map Grid.ofRows
private theorem box35051_9_gram15_left_eq : splitChild? row35051Orientation.signs box35051_9_gram15_run8 0 0 5 9 (-124993561349672) false = box35051_9_gram15_left := by decide +kernel

private def box35051_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram15_run8 0 0 5 9 (-124993561349672) true).map Grid.toRows)
private def box35051_9_gram15_right : Option (Grid 11) := box35051_9_gram15_rightRows.map Grid.ofRows
private theorem box35051_9_gram15_right_eq : splitChild? row35051Orientation.signs box35051_9_gram15_run8 0 0 5 9 (-124993561349672) true = box35051_9_gram15_right := by decide +kernel

private def box35051_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram15_left.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_9_gram16_run0 : Option (Grid 11) := box35051_9_gram16_run0Rows.map Grid.ofRows
private theorem box35051_9_gram16_run0_eq : (box35051_9_gram15_left.bind (run row35051Orientation.signs 1 0x8593)) = box35051_9_gram16_run0 := by decide +kernel

private theorem box35051_9_gram16_run : box35051_9_gram15_left.bind (run row35051Orientation.signs 1 0x8593) = box35051_9_gram16_run0 :=
  box35051_9_gram16_run0_eq

private def box35051_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram16_run0 0 0 1 9 (47061278256926) false).map Grid.toRows)
private def box35051_9_gram16_left : Option (Grid 11) := box35051_9_gram16_leftRows.map Grid.ofRows
private theorem box35051_9_gram16_left_eq : splitChild? row35051Orientation.signs box35051_9_gram16_run0 0 0 1 9 (47061278256926) false = box35051_9_gram16_left := by decide +kernel

private def box35051_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram16_run0 0 0 1 9 (47061278256926) true).map Grid.toRows)
private def box35051_9_gram16_right : Option (Grid 11) := box35051_9_gram16_rightRows.map Grid.ofRows
private theorem box35051_9_gram16_right_eq : splitChild? row35051Orientation.signs box35051_9_gram16_run0 0 0 1 9 (47061278256926) true = box35051_9_gram16_right := by decide +kernel

private def box35051_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram16_left.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a98581949184849381938093914385914391809140919041))).map Grid.toRows)
private def box35051_9_gram17_run0 : Option (Grid 11) := box35051_9_gram17_run0Rows.map Grid.ofRows
private theorem box35051_9_gram17_run0_eq : (box35051_9_gram16_left.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a98581949184849381938093914385914391809140919041)) = box35051_9_gram17_run0 := by decide +kernel

private def box35051_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram17_run0.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a985819491848493))).map Grid.toRows)
private def box35051_9_gram17_run8 : Option (Grid 11) := box35051_9_gram17_run8Rows.map Grid.ofRows
private theorem box35051_9_gram17_run8_eq : (box35051_9_gram17_run0.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a985819491848493)) = box35051_9_gram17_run8 := by decide +kernel

private def box35051_9_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram17_run8.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263a6538591549153914391509140314280))).map Grid.toRows)
private def box35051_9_gram17_run16 : Option (Grid 11) := box35051_9_gram17_run16Rows.map Grid.ofRows
private theorem box35051_9_gram17_run16_eq : (box35051_9_gram17_run8.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263a6538591549153914391509140314280)) = box35051_9_gram17_run16 := by decide +kernel

private def box35051_9_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram17_run16.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263))).map Grid.toRows)
private def box35051_9_gram17_run24 : Option (Grid 11) := box35051_9_gram17_run24Rows.map Grid.ofRows
private theorem box35051_9_gram17_run24_eq : (box35051_9_gram17_run16.bind (run row35051Orientation.signs 8 0x60525240541042a76095a4855493a2635263)) = box35051_9_gram17_run24 := by decide +kernel

private def box35051_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram17_run24.bind (run row35051Orientation.signs 1 0x6052))).map Grid.toRows)
private def box35051_9_gram17_run32 : Option (Grid 11) := box35051_9_gram17_run32Rows.map Grid.ofRows
private theorem box35051_9_gram17_run32_eq : (box35051_9_gram17_run24.bind (run row35051Orientation.signs 1 0x6052)) = box35051_9_gram17_run32 := by decide +kernel

private theorem box35051_9_gram17_run : box35051_9_gram16_left.bind (run row35051Orientation.signs 33 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a98581949184849381938093914385914391809140919041) = box35051_9_gram17_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a98581949184849381938093914385914391809140919041 box35051_9_gram17_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a985819491848493 box35051_9_gram17_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x60525240541042a76095a4855493a2635263a6538591549153914391509140314280 box35051_9_gram17_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x60525240541042a76095a4855493a2635263 box35051_9_gram17_run24_eq (box35051_9_gram17_run32_eq))))

def box35051_9_gram17 : Tree 11 := .close 33 0x60525240541042a76095a4855493a2635263a65385915491539143915091403142808230a386a6958695a98581949184849381938093914385914391809140919041
private theorem box35051_9_gram17_checked : box35051_9_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram17_run (by decide +kernel)

private def box35051_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram16_right.bind (run row35051Orientation.signs 6 0x809182308193549180919031))).map Grid.toRows)
private def box35051_9_gram18_run0 : Option (Grid 11) := box35051_9_gram18_run0Rows.map Grid.ofRows
private theorem box35051_9_gram18_run0_eq : (box35051_9_gram16_right.bind (run row35051Orientation.signs 6 0x809182308193549180919031)) = box35051_9_gram18_run0 := by decide +kernel

private theorem box35051_9_gram18_run : box35051_9_gram16_right.bind (run row35051Orientation.signs 6 0x809182308193549180919031) = box35051_9_gram18_run0 :=
  box35051_9_gram18_run0_eq

private def box35051_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram18_run0 0 0 5 9 (-137247365223111) false).map Grid.toRows)
private def box35051_9_gram18_left : Option (Grid 11) := box35051_9_gram18_leftRows.map Grid.ofRows
private theorem box35051_9_gram18_left_eq : splitChild? row35051Orientation.signs box35051_9_gram18_run0 0 0 5 9 (-137247365223111) false = box35051_9_gram18_left := by decide +kernel

private def box35051_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram18_run0 0 0 5 9 (-137247365223111) true).map Grid.toRows)
private def box35051_9_gram18_right : Option (Grid 11) := box35051_9_gram18_rightRows.map Grid.ofRows
private theorem box35051_9_gram18_right_eq : splitChild? row35051Orientation.signs box35051_9_gram18_run0 0 0 5 9 (-137247365223111) true = box35051_9_gram18_right := by decide +kernel

private def box35051_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram18_left.bind (run row35051Orientation.signs 8 0x82612180a65382612180a386a653826121808261a386a695869561958593))).map Grid.toRows)
private def box35051_9_gram19_run0 : Option (Grid 11) := box35051_9_gram19_run0Rows.map Grid.ofRows
private theorem box35051_9_gram19_run0_eq : (box35051_9_gram18_left.bind (run row35051Orientation.signs 8 0x82612180a65382612180a386a653826121808261a386a695869561958593)) = box35051_9_gram19_run0 := by decide +kernel

private def box35051_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram19_run0.bind (run row35051Orientation.signs 7 0x82612180a65382612180a386a653))).map Grid.toRows)
private def box35051_9_gram19_run8 : Option (Grid 11) := box35051_9_gram19_run8Rows.map Grid.ofRows
private theorem box35051_9_gram19_run8_eq : (box35051_9_gram19_run0.bind (run row35051Orientation.signs 7 0x82612180a65382612180a386a653)) = box35051_9_gram19_run8 := by decide +kernel

private theorem box35051_9_gram19_run : box35051_9_gram18_left.bind (run row35051Orientation.signs 15 0x82612180a65382612180a386a653826121808261a386a695869561958593) = box35051_9_gram19_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x82612180a65382612180a386a653826121808261a386a695869561958593 box35051_9_gram19_run0_eq (box35051_9_gram19_run8_eq)

private def box35051_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram19_run8 0 0 1 9 (54064586567532) false).map Grid.toRows)
private def box35051_9_gram19_left : Option (Grid 11) := box35051_9_gram19_leftRows.map Grid.ofRows
private theorem box35051_9_gram19_left_eq : splitChild? row35051Orientation.signs box35051_9_gram19_run8 0 0 1 9 (54064586567532) false = box35051_9_gram19_left := by decide +kernel

private def box35051_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram19_run8 0 0 1 9 (54064586567532) true).map Grid.toRows)
private def box35051_9_gram19_right : Option (Grid 11) := box35051_9_gram19_rightRows.map Grid.ofRows
private theorem box35051_9_gram19_right_eq : splitChild? row35051Orientation.signs box35051_9_gram19_run8 0 0 1 9 (54064586567532) true = box35051_9_gram19_right := by decide +kernel

private def box35051_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram19_left.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180a386a1868193a0838691439180919031))).map Grid.toRows)
private def box35051_9_gram20_run0 : Option (Grid 11) := box35051_9_gram20_run0Rows.map Grid.ofRows
private theorem box35051_9_gram20_run0_eq : (box35051_9_gram19_left.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180a386a1868193a0838691439180919031)) = box35051_9_gram20_run0 := by decide +kernel

private def box35051_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram20_run0.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180))).map Grid.toRows)
private def box35051_9_gram20_run8 : Option (Grid 11) := box35051_9_gram20_run8Rows.map Grid.ofRows
private theorem box35051_9_gram20_run8_eq : (box35051_9_gram20_run0.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180)) = box35051_9_gram20_run8 := by decide +kernel

private def box35051_9_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram20_run8.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a480))).map Grid.toRows)
private def box35051_9_gram20_run16 : Option (Grid 11) := box35051_9_gram20_run16Rows.map Grid.ofRows
private theorem box35051_9_gram20_run16_eq : (box35051_9_gram20_run8.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a480)) = box35051_9_gram20_run16 := by decide +kernel

private def box35051_9_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram20_run16.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621))).map Grid.toRows)
private def box35051_9_gram20_run24 : Option (Grid 11) := box35051_9_gram20_run24Rows.map Grid.ofRows
private theorem box35051_9_gram20_run24_eq : (box35051_9_gram20_run16.bind (run row35051Orientation.signs 8 0x40a7a486a0747092a082974292818621)) = box35051_9_gram20_run24 := by decide +kernel

private theorem box35051_9_gram20_run : box35051_9_gram19_left.bind (run row35051Orientation.signs 32 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180a386a1868193a0838691439180919031) = box35051_9_gram20_run24 :=
  run_from_eq row35051Orientation.signs 8 24 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180a386a1868193a0838691439180919031 box35051_9_gram20_run0_eq (run_from_eq row35051Orientation.signs 8 16 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180 box35051_9_gram20_run8_eq (run_from_eq row35051Orientation.signs 8 8 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a480 box35051_9_gram20_run16_eq (box35051_9_gram20_run24_eq)))

def box35051_9_gram20 : Tree 11 := .close 32 0x40a7a486a0747092a082974292818621429021909280824042a7a263a653a4803210a386a653a0918091826140312180a386a1868193a0838691439180919031
private theorem box35051_9_gram20_checked : box35051_9_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram20_run (by decide +kernel)

private def box35051_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram19_right.bind (run row35051Orientation.signs 8 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193a0835491439180915091826190312180))).map Grid.toRows)
private def box35051_9_gram21_run0 : Option (Grid 11) := box35051_9_gram21_run0Rows.map Grid.ofRows
private theorem box35051_9_gram21_run0_eq : (box35051_9_gram19_right.bind (run row35051Orientation.signs 8 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193a0835491439180915091826190312180)) = box35051_9_gram21_run0 := by decide +kernel

private def box35051_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram21_run0.bind (run row35051Orientation.signs 8 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193))).map Grid.toRows)
private def box35051_9_gram21_run8 : Option (Grid 11) := box35051_9_gram21_run8Rows.map Grid.ofRows
private theorem box35051_9_gram21_run8_eq : (box35051_9_gram21_run0.bind (run row35051Orientation.signs 8 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193)) = box35051_9_gram21_run8 := by decide +kernel

private def box35051_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram21_run8.bind (run row35051Orientation.signs 8 0x95629241219092808240524042a7a2635263a653a4803210a3868691))).map Grid.toRows)
private def box35051_9_gram21_run16 : Option (Grid 11) := box35051_9_gram21_run16Rows.map Grid.ofRows
private theorem box35051_9_gram21_run16_eq : (box35051_9_gram21_run8.bind (run row35051Orientation.signs 8 0x95629241219092808240524042a7a2635263a653a4803210a3868691)) = box35051_9_gram21_run16 := by decide +kernel

private def box35051_9_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram21_run16.bind (run row35051Orientation.signs 6 0x956292412190928082405240))).map Grid.toRows)
private def box35051_9_gram21_run24 : Option (Grid 11) := box35051_9_gram21_run24Rows.map Grid.ofRows
private theorem box35051_9_gram21_run24_eq : (box35051_9_gram21_run16.bind (run row35051Orientation.signs 6 0x956292412190928082405240)) = box35051_9_gram21_run24 := by decide +kernel

private theorem box35051_9_gram21_run : box35051_9_gram19_right.bind (run row35051Orientation.signs 30 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193a0835491439180915091826190312180) = box35051_9_gram21_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193a0835491439180915091826190312180 box35051_9_gram21_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193 box35051_9_gram21_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x95629241219092808240524042a7a2635263a653a4803210a3868691 box35051_9_gram21_run16_eq (box35051_9_gram21_run24_eq)))

def box35051_9_gram21 : Tree 11 := .close 30 0x95629241219092808240524042a7a2635263a653a4803210a386869184918091a05140312180a18661958193a0835491439180915091826190312180
private theorem box35051_9_gram21_checked : box35051_9_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram21_run (by decide +kernel)

def box35051_9_gram19 : Tree 11 := .split 15 0x82612180a65382612180a386a653826121808261a386a695869561958593 1 9 (54064586567532) box35051_9_gram20 box35051_9_gram21
private theorem box35051_9_gram19_checked : box35051_9_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram19_run box35051_9_gram19_left_eq box35051_9_gram19_right_eq box35051_9_gram20_checked box35051_9_gram21_checked

private def box35051_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram18_right.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a480425032505410a386a69586956395a095a9858593526353915091))).map Grid.toRows)
private def box35051_9_gram22_run0 : Option (Grid 11) := box35051_9_gram22_run0Rows.map Grid.ofRows
private theorem box35051_9_gram22_run0_eq : (box35051_9_gram18_right.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a480425032505410a386a69586956395a095a9858593526353915091)) = box35051_9_gram22_run0 := by decide +kernel

private def box35051_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram22_run0.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a480425032505410a386a695))).map Grid.toRows)
private def box35051_9_gram22_run8 : Option (Grid 11) := box35051_9_gram22_run8Rows.map Grid.ofRows
private theorem box35051_9_gram22_run8_eq : (box35051_9_gram22_run0.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a480425032505410a386a695)) = box35051_9_gram22_run8 := by decide +kernel

private def box35051_9_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram22_run8.bind (run row35051Orientation.signs 3 0x32a632a5a274))).map Grid.toRows)
private def box35051_9_gram22_run16 : Option (Grid 11) := box35051_9_gram22_run16Rows.map Grid.ofRows
private theorem box35051_9_gram22_run16_eq : (box35051_9_gram22_run8.bind (run row35051Orientation.signs 3 0x32a632a5a274)) = box35051_9_gram22_run16 := by decide +kernel

private theorem box35051_9_gram22_run : box35051_9_gram18_right.bind (run row35051Orientation.signs 19 0x32a632a5a2745263a653a480425032505410a386a69586956395a095a9858593526353915091) = box35051_9_gram22_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x32a632a5a2745263a653a480425032505410a386a69586956395a095a9858593526353915091 box35051_9_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x32a632a5a2745263a653a480425032505410a386a695 box35051_9_gram22_run8_eq (box35051_9_gram22_run16_eq))

def box35051_9_gram22 : Tree 11 := .close 19 0x32a632a5a2745263a653a480425032505410a386a69586956395a095a9858593526353915091
private theorem box35051_9_gram22_checked : box35051_9_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram22_run (by decide +kernel)

def box35051_9_gram18 : Tree 11 := .split 6 0x809182308193549180919031 5 9 (-137247365223111) box35051_9_gram19 box35051_9_gram22
private theorem box35051_9_gram18_checked : box35051_9_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram18_run box35051_9_gram18_left_eq box35051_9_gram18_right_eq box35051_9_gram19_checked box35051_9_gram22_checked

def box35051_9_gram16 : Tree 11 := .split 1 0x8593 1 9 (47061278256926) box35051_9_gram17 box35051_9_gram18
private theorem box35051_9_gram16_checked : box35051_9_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram16_run box35051_9_gram16_left_eq box35051_9_gram16_right_eq box35051_9_gram17_checked box35051_9_gram18_checked

private def box35051_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram15_right.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a26350415490a48092503250a398a695a095a9855263859153915091))).map Grid.toRows)
private def box35051_9_gram23_run0 : Option (Grid 11) := box35051_9_gram23_run0Rows.map Grid.ofRows
private theorem box35051_9_gram23_run0_eq : (box35051_9_gram15_right.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a26350415490a48092503250a398a695a095a9855263859153915091)) = box35051_9_gram23_run0 := by decide +kernel

private def box35051_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram23_run0.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a26350415490a48092503250))).map Grid.toRows)
private def box35051_9_gram23_run8 : Option (Grid 11) := box35051_9_gram23_run8Rows.map Grid.ofRows
private theorem box35051_9_gram23_run8_eq : (box35051_9_gram23_run0.bind (run row35051Orientation.signs 8 0x6532534132505240542042a75296a26350415490a48092503250)) = box35051_9_gram23_run8 := by decide +kernel

private def box35051_9_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram23_run8.bind (run row35051Orientation.signs 5 0x65325341325052405420))).map Grid.toRows)
private def box35051_9_gram23_run16 : Option (Grid 11) := box35051_9_gram23_run16Rows.map Grid.ofRows
private theorem box35051_9_gram23_run16_eq : (box35051_9_gram23_run8.bind (run row35051Orientation.signs 5 0x65325341325052405420)) = box35051_9_gram23_run16 := by decide +kernel

private theorem box35051_9_gram23_run : box35051_9_gram15_right.bind (run row35051Orientation.signs 21 0x6532534132505240542042a75296a26350415490a48092503250a398a695a095a9855263859153915091) = box35051_9_gram23_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x6532534132505240542042a75296a26350415490a48092503250a398a695a095a9855263859153915091 box35051_9_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x6532534132505240542042a75296a26350415490a48092503250 box35051_9_gram23_run8_eq (box35051_9_gram23_run16_eq))

def box35051_9_gram23 : Tree 11 := .close 21 0x6532534132505240542042a75296a26350415490a48092503250a398a695a095a9855263859153915091
private theorem box35051_9_gram23_checked : box35051_9_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram23_run (by decide +kernel)

def box35051_9_gram15 : Tree 11 := .split 14 0x804185938193a0835041853140319184849381935491439180919041 5 9 (-124993561349672) box35051_9_gram16 box35051_9_gram23
private theorem box35051_9_gram15_checked : box35051_9_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram15_run box35051_9_gram15_left_eq box35051_9_gram15_right_eq box35051_9_gram16_checked box35051_9_gram23_checked

private def box35051_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram14_right.bind (run row35051Orientation.signs 2 0x85318193))).map Grid.toRows)
private def box35051_9_gram24_run0 : Option (Grid 11) := box35051_9_gram24_run0Rows.map Grid.ofRows
private theorem box35051_9_gram24_run0_eq : (box35051_9_gram14_right.bind (run row35051Orientation.signs 2 0x85318193)) = box35051_9_gram24_run0 := by decide +kernel

private theorem box35051_9_gram24_run : box35051_9_gram14_right.bind (run row35051Orientation.signs 2 0x85318193) = box35051_9_gram24_run0 :=
  box35051_9_gram24_run0_eq

private def box35051_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram24_run0 0 0 5 9 (-124993561349672) false).map Grid.toRows)
private def box35051_9_gram24_left : Option (Grid 11) := box35051_9_gram24_leftRows.map Grid.ofRows
private theorem box35051_9_gram24_left_eq : splitChild? row35051Orientation.signs box35051_9_gram24_run0 0 0 5 9 (-124993561349672) false = box35051_9_gram24_left := by decide +kernel

private def box35051_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram24_run0 0 0 5 9 (-124993561349672) true).map Grid.toRows)
private def box35051_9_gram24_right : Option (Grid 11) := box35051_9_gram24_rightRows.map Grid.ofRows
private theorem box35051_9_gram24_right_eq : splitChild? row35051Orientation.signs box35051_9_gram24_run0 0 0 5 9 (-124993561349672) true = box35051_9_gram24_right := by decide +kernel

private theorem box35051_9_gram25_run : box35051_9_gram24_left.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram24_left :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram24_left

private def box35051_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram24_left 0 0 1 9 (76290861973438) false).map Grid.toRows)
private def box35051_9_gram25_left : Option (Grid 11) := box35051_9_gram25_leftRows.map Grid.ofRows
private theorem box35051_9_gram25_left_eq : splitChild? row35051Orientation.signs box35051_9_gram24_left 0 0 1 9 (76290861973438) false = box35051_9_gram25_left := by decide +kernel

private def box35051_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram24_left 0 0 1 9 (76290861973438) true).map Grid.toRows)
private def box35051_9_gram25_right : Option (Grid 11) := box35051_9_gram25_rightRows.map Grid.ofRows
private theorem box35051_9_gram25_right_eq : splitChild? row35051Orientation.signs box35051_9_gram24_left 0 0 1 9 (76290861973438) true = box35051_9_gram25_right := by decide +kernel

private def box35051_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram25_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031))).map Grid.toRows)
private def box35051_9_gram26_run0 : Option (Grid 11) := box35051_9_gram26_run0Rows.map Grid.ofRows
private theorem box35051_9_gram26_run0_eq : (box35051_9_gram25_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031)) = box35051_9_gram26_run0 := by decide +kernel

private theorem box35051_9_gram26_run : box35051_9_gram25_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031) = box35051_9_gram26_run0 :=
  box35051_9_gram26_run0_eq

private def box35051_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram26_run0 0 0 5 9 (-137247365223111) false).map Grid.toRows)
private def box35051_9_gram26_left : Option (Grid 11) := box35051_9_gram26_leftRows.map Grid.ofRows
private theorem box35051_9_gram26_left_eq : splitChild? row35051Orientation.signs box35051_9_gram26_run0 0 0 5 9 (-137247365223111) false = box35051_9_gram26_left := by decide +kernel

private def box35051_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram26_run0 0 0 5 9 (-137247365223111) true).map Grid.toRows)
private def box35051_9_gram26_right : Option (Grid 11) := box35051_9_gram26_rightRows.map Grid.ofRows
private theorem box35051_9_gram26_right_eq : splitChild? row35051Orientation.signs box35051_9_gram26_run0 0 0 5 9 (-137247365223111) true = box35051_9_gram26_right := by decide +kernel

private def box35051_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram26_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186a6958695619560948593645354915091))).map Grid.toRows)
private def box35051_9_gram27_run0 : Option (Grid 11) := box35051_9_gram27_run0Rows.map Grid.ofRows
private theorem box35051_9_gram27_run0_eq : (box35051_9_gram26_left.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186a6958695619560948593645354915091)) = box35051_9_gram27_run0 := by decide +kernel

private def box35051_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram27_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186))).map Grid.toRows)
private def box35051_9_gram27_run8 : Option (Grid 11) := box35051_9_gram27_run8Rows.map Grid.ofRows
private theorem box35051_9_gram27_run8_eq : (box35051_9_gram27_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186)) = box35051_9_gram27_run8 := by decide +kernel

private def box35051_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram27_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180))).map Grid.toRows)
private def box35051_9_gram27_run16 : Option (Grid 11) := box35051_9_gram27_run16Rows.map Grid.ofRows
private theorem box35051_9_gram27_run16_eq : (box35051_9_gram27_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180)) = box35051_9_gram27_run16 := by decide +kernel

private def box35051_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram27_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7))).map Grid.toRows)
private def box35051_9_gram27_run24 : Option (Grid 11) := box35051_9_gram27_run24Rows.map Grid.ofRows
private theorem box35051_9_gram27_run24_eq : (box35051_9_gram27_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7)) = box35051_9_gram27_run24 := by decide +kernel

private def box35051_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram27_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210))).map Grid.toRows)
private def box35051_9_gram27_run32 : Option (Grid 11) := box35051_9_gram27_run32Rows.map Grid.ofRows
private theorem box35051_9_gram27_run32_eq : (box35051_9_gram27_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a082a4729742829192314231219092403210)) = box35051_9_gram27_run32 := by decide +kernel

private def box35051_9_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram27_run32.bind (run row35051Orientation.signs 5 0xa074a054a4537092a082))).map Grid.toRows)
private def box35051_9_gram27_run40 : Option (Grid 11) := box35051_9_gram27_run40Rows.map Grid.ofRows
private theorem box35051_9_gram27_run40_eq : (box35051_9_gram27_run32.bind (run row35051Orientation.signs 5 0xa074a054a4537092a082)) = box35051_9_gram27_run40 := by decide +kernel

private theorem box35051_9_gram27_run : box35051_9_gram26_left.bind (run row35051Orientation.signs 45 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186a6958695619560948593645354915091) = box35051_9_gram27_run40 :=
  run_from_eq row35051Orientation.signs 8 37 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186a6958695619560948593645354915091 box35051_9_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 29 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186 box35051_9_gram27_run8_eq (run_from_eq row35051Orientation.signs 8 21 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180 box35051_9_gram27_run16_eq (run_from_eq row35051Orientation.signs 8 13 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7 box35051_9_gram27_run24_eq (run_from_eq row35051Orientation.signs 8 5 0xa074a054a4537092a082a4729742829192314231219092403210 box35051_9_gram27_run32_eq (box35051_9_gram27_run40_eq)))))

def box35051_9_gram27 : Tree 11 := .close 45 0xa074a054a4537092a082a4729742829192314231219092403210a38692814231862121909280824042a7a263a653a45382613210a386a6532180a386a65386918261a0512160a386a186a6958695619560948593645354915091
private theorem box35051_9_gram27_checked : box35051_9_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram27_run (by decide +kernel)

private def box35051_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram26_right.bind (run row35051Orientation.signs 6 0xa983a386a6958695a9858593))).map Grid.toRows)
private def box35051_9_gram28_run0 : Option (Grid 11) := box35051_9_gram28_run0Rows.map Grid.ofRows
private theorem box35051_9_gram28_run0_eq : (box35051_9_gram26_right.bind (run row35051Orientation.signs 6 0xa983a386a6958695a9858593)) = box35051_9_gram28_run0 := by decide +kernel

private theorem box35051_9_gram28_run : box35051_9_gram26_right.bind (run row35051Orientation.signs 6 0xa983a386a6958695a9858593) = box35051_9_gram28_run0 :=
  box35051_9_gram28_run0_eq

private def box35051_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram28_run0 0 0 1 9 (68679378425788) false).map Grid.toRows)
private def box35051_9_gram28_left : Option (Grid 11) := box35051_9_gram28_leftRows.map Grid.ofRows
private theorem box35051_9_gram28_left_eq : splitChild? row35051Orientation.signs box35051_9_gram28_run0 0 0 1 9 (68679378425788) false = box35051_9_gram28_left := by decide +kernel

private def box35051_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram28_run0 0 0 1 9 (68679378425788) true).map Grid.toRows)
private def box35051_9_gram28_right : Option (Grid 11) := box35051_9_gram28_rightRows.map Grid.ofRows
private theorem box35051_9_gram28_right_eq : splitChild? row35051Orientation.signs box35051_9_gram28_run0 0 0 1 9 (68679378425788) true = box35051_9_gram28_right := by decide +kernel

private def box35051_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram28_left.bind (run row35051Orientation.signs 8 0x524042a7a4855493a2635263a653859154915391439150919031))).map Grid.toRows)
private def box35051_9_gram29_run0 : Option (Grid 11) := box35051_9_gram29_run0Rows.map Grid.ofRows
private theorem box35051_9_gram29_run0_eq : (box35051_9_gram28_left.bind (run row35051Orientation.signs 8 0x524042a7a4855493a2635263a653859154915391439150919031)) = box35051_9_gram29_run0 := by decide +kernel

private def box35051_9_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram29_run0.bind (run row35051Orientation.signs 5 0x524042a7a4855493a263))).map Grid.toRows)
private def box35051_9_gram29_run8 : Option (Grid 11) := box35051_9_gram29_run8Rows.map Grid.ofRows
private theorem box35051_9_gram29_run8_eq : (box35051_9_gram29_run0.bind (run row35051Orientation.signs 5 0x524042a7a4855493a263)) = box35051_9_gram29_run8 := by decide +kernel

private theorem box35051_9_gram29_run : box35051_9_gram28_left.bind (run row35051Orientation.signs 13 0x524042a7a4855493a2635263a653859154915391439150919031) = box35051_9_gram29_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x524042a7a4855493a2635263a653859154915391439150919031 box35051_9_gram29_run0_eq (box35051_9_gram29_run8_eq)

def box35051_9_gram29 : Tree 11 := .close 13 0x524042a7a4855493a2635263a653859154915391439150919031
private theorem box35051_9_gram29_checked : box35051_9_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram29_run (by decide +kernel)

private def box35051_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram28_right.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031))).map Grid.toRows)
private def box35051_9_gram30_run0 : Option (Grid 11) := box35051_9_gram30_run0Rows.map Grid.ofRows
private theorem box35051_9_gram30_run0_eq : (box35051_9_gram28_right.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031)) = box35051_9_gram30_run0 := by decide +kernel

private def box35051_9_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram30_run0.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a186))).map Grid.toRows)
private def box35051_9_gram30_run8 : Option (Grid 11) := box35051_9_gram30_run8Rows.map Grid.ofRows
private theorem box35051_9_gram30_run8_eq : (box35051_9_gram30_run0.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a186)) = box35051_9_gram30_run8 := by decide +kernel

private def box35051_9_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram30_run8.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a69586918491))).map Grid.toRows)
private def box35051_9_gram30_run16 : Option (Grid 11) := box35051_9_gram30_run16Rows.map Grid.ofRows
private theorem box35051_9_gram30_run16_eq : (box35051_9_gram30_run8.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a69586918491)) = box35051_9_gram30_run16 := by decide +kernel

private def box35051_9_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram30_run16.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7))).map Grid.toRows)
private def box35051_9_gram30_run24 : Option (Grid 11) := box35051_9_gram30_run24Rows.map Grid.ofRows
private theorem box35051_9_gram30_run24_eq : (box35051_9_gram30_run16.bind (run row35051Orientation.signs 8 0xa0747092a0829742928192314231219092808240321042a7)) = box35051_9_gram30_run24 := by decide +kernel

private def box35051_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram30_run24.bind (run row35051Orientation.signs 4 0xa0747092a0829742))).map Grid.toRows)
private def box35051_9_gram30_run32 : Option (Grid 11) := box35051_9_gram30_run32Rows.map Grid.ofRows
private theorem box35051_9_gram30_run32_eq : (box35051_9_gram30_run24.bind (run row35051Orientation.signs 4 0xa0747092a0829742)) = box35051_9_gram30_run32 := by decide +kernel

private theorem box35051_9_gram30_run : box35051_9_gram28_right.bind (run row35051Orientation.signs 36 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031) = box35051_9_gram30_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031 box35051_9_gram30_run0_eq (run_from_eq row35051Orientation.signs 8 20 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a186 box35051_9_gram30_run8_eq (run_from_eq row35051Orientation.signs 8 12 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a69586918491 box35051_9_gram30_run16_eq (run_from_eq row35051Orientation.signs 8 4 0xa0747092a0829742928192314231219092808240321042a7 box35051_9_gram30_run24_eq (box35051_9_gram30_run32_eq))))

def box35051_9_gram30 : Tree 11 := .close 36 0xa0747092a0829742928192314231219092808240321042a7a263a48021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031
private theorem box35051_9_gram30_checked : box35051_9_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram30_run (by decide +kernel)

def box35051_9_gram28 : Tree 11 := .split 6 0xa983a386a6958695a9858593 1 9 (68679378425788) box35051_9_gram29 box35051_9_gram30
private theorem box35051_9_gram28_checked : box35051_9_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram28_run box35051_9_gram28_left_eq box35051_9_gram28_right_eq box35051_9_gram29_checked box35051_9_gram30_checked

def box35051_9_gram26 : Tree 11 := .split 7 0x8091403182308193439180919031 5 9 (-137247365223111) box35051_9_gram27 box35051_9_gram28
private theorem box35051_9_gram26_checked : box35051_9_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram26_run box35051_9_gram26_left_eq box35051_9_gram26_right_eq box35051_9_gram27_checked box35051_9_gram28_checked

private def box35051_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram25_right.bind (run row35051Orientation.signs 8 0x612060948691809140318230619584938193645354914391809150919031))).map Grid.toRows)
private def box35051_9_gram31_run0 : Option (Grid 11) := box35051_9_gram31_run0Rows.map Grid.ofRows
private theorem box35051_9_gram31_run0_eq : (box35051_9_gram25_right.bind (run row35051Orientation.signs 8 0x612060948691809140318230619584938193645354914391809150919031)) = box35051_9_gram31_run0 := by decide +kernel

private def box35051_9_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram31_run0.bind (run row35051Orientation.signs 7 0x6120609486918091403182306195))).map Grid.toRows)
private def box35051_9_gram31_run8 : Option (Grid 11) := box35051_9_gram31_run8Rows.map Grid.ofRows
private theorem box35051_9_gram31_run8_eq : (box35051_9_gram31_run0.bind (run row35051Orientation.signs 7 0x6120609486918091403182306195)) = box35051_9_gram31_run8 := by decide +kernel

private theorem box35051_9_gram31_run : box35051_9_gram25_right.bind (run row35051Orientation.signs 15 0x612060948691809140318230619584938193645354914391809150919031) = box35051_9_gram31_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x612060948691809140318230619584938193645354914391809150919031 box35051_9_gram31_run0_eq (box35051_9_gram31_run8_eq)

private def box35051_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram31_run8 0 0 5 9 (-137247365223111) false).map Grid.toRows)
private def box35051_9_gram31_left : Option (Grid 11) := box35051_9_gram31_leftRows.map Grid.ofRows
private theorem box35051_9_gram31_left_eq : splitChild? row35051Orientation.signs box35051_9_gram31_run8 0 0 5 9 (-137247365223111) false = box35051_9_gram31_left := by decide +kernel

private def box35051_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram31_run8 0 0 5 9 (-137247365223111) true).map Grid.toRows)
private def box35051_9_gram31_right : Option (Grid 11) := box35051_9_gram31_rightRows.map Grid.ofRows
private theorem box35051_9_gram31_right_eq : splitChild? row35051Orientation.signs box35051_9_gram31_run8 0 0 5 9 (-137247365223111) true = box35051_9_gram31_right := by decide +kernel

private def box35051_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram31_left.bind (run row35051Orientation.signs 8 0x924042a7a263a653a4534253928182612160a386a69586956195a98585915491))).map Grid.toRows)
private def box35051_9_gram32_run0 : Option (Grid 11) := box35051_9_gram32_run0Rows.map Grid.ofRows
private theorem box35051_9_gram32_run0_eq : (box35051_9_gram31_left.bind (run row35051Orientation.signs 8 0x924042a7a263a653a4534253928182612160a386a69586956195a98585915491)) = box35051_9_gram32_run0 := by decide +kernel

private def box35051_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram32_run0.bind (run row35051Orientation.signs 8 0x924042a7a263a653a453425392818261))).map Grid.toRows)
private def box35051_9_gram32_run8 : Option (Grid 11) := box35051_9_gram32_run8Rows.map Grid.ofRows
private theorem box35051_9_gram32_run8_eq : (box35051_9_gram32_run0.bind (run row35051Orientation.signs 8 0x924042a7a263a653a453425392818261)) = box35051_9_gram32_run8 := by decide +kernel

private theorem box35051_9_gram32_run : box35051_9_gram31_left.bind (run row35051Orientation.signs 16 0x924042a7a263a653a4534253928182612160a386a69586956195a98585915491) = box35051_9_gram32_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x924042a7a263a653a4534253928182612160a386a69586956195a98585915491 box35051_9_gram32_run0_eq (box35051_9_gram32_run8_eq)

def box35051_9_gram32 : Tree 11 := .close 16 0x924042a7a263a653a4534253928182612160a386a69586956195a98585915491
private theorem box35051_9_gram32_checked : box35051_9_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram32_run (by decide +kernel)

private def box35051_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram31_right.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a0512160a386a186a69586956195a9858593))).map Grid.toRows)
private def box35051_9_gram33_run0 : Option (Grid 11) := box35051_9_gram33_run0Rows.map Grid.ofRows
private theorem box35051_9_gram33_run0_eq : (box35051_9_gram31_right.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a0512160a386a186a69586956195a9858593)) = box35051_9_gram33_run0 := by decide +kernel

private def box35051_9_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram33_run0.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a051))).map Grid.toRows)
private def box35051_9_gram33_run8 : Option (Grid 11) := box35051_9_gram33_run8Rows.map Grid.ofRows
private theorem box35051_9_gram33_run8_eq : (box35051_9_gram33_run0.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a051)) = box35051_9_gram33_run8 := by decide +kernel

private def box35051_9_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram33_run8.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210))).map Grid.toRows)
private def box35051_9_gram33_run16 : Option (Grid 11) := box35051_9_gram33_run16Rows.map Grid.ofRows
private theorem box35051_9_gram33_run16_eq : (box35051_9_gram33_run8.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210)) = box35051_9_gram33_run16 := by decide +kernel

private def box35051_9_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram33_run16.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240))).map Grid.toRows)
private def box35051_9_gram33_run24 : Option (Grid 11) := box35051_9_gram33_run24Rows.map Grid.ofRows
private theorem box35051_9_gram33_run24_eq : (box35051_9_gram33_run16.bind (run row35051Orientation.signs 8 0x9231219092404230321042a7a263a6532190928032808240)) = box35051_9_gram33_run24 := by decide +kernel

private def box35051_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram33_run24.bind (run row35051Orientation.signs 4 0x9231219092404230))).map Grid.toRows)
private def box35051_9_gram33_run32 : Option (Grid 11) := box35051_9_gram33_run32Rows.map Grid.ofRows
private theorem box35051_9_gram33_run32_eq : (box35051_9_gram33_run24.bind (run row35051Orientation.signs 4 0x9231219092404230)) = box35051_9_gram33_run32 := by decide +kernel

private theorem box35051_9_gram33_run : box35051_9_gram31_right.bind (run row35051Orientation.signs 36 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a0512160a386a186a69586956195a9858593) = box35051_9_gram33_run32 :=
  run_from_eq row35051Orientation.signs 8 28 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a0512160a386a186a69586956195a9858593 box35051_9_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 20 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a051 box35051_9_gram33_run8_eq (run_from_eq row35051Orientation.signs 8 12 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210 box35051_9_gram33_run16_eq (run_from_eq row35051Orientation.signs 8 4 0x9231219092404230321042a7a263a6532190928032808240 box35051_9_gram33_run24_eq (box35051_9_gram33_run32_eq))))

def box35051_9_gram33 : Tree 11 := .close 36 0x9231219092404230321042a7a263a6532190928032808240321042a7a386a263a6532190a4803210a386a65392818261428021808261a0512160a386a186a69586956195a9858593
private theorem box35051_9_gram33_checked : box35051_9_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram33_run (by decide +kernel)

def box35051_9_gram31 : Tree 11 := .split 15 0x612060948691809140318230619584938193645354914391809150919031 5 9 (-137247365223111) box35051_9_gram32 box35051_9_gram33
private theorem box35051_9_gram31_checked : box35051_9_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram31_run box35051_9_gram31_left_eq box35051_9_gram31_right_eq box35051_9_gram32_checked box35051_9_gram33_checked

def box35051_9_gram25 : Tree 11 := .split 0 0x0 1 9 (76290861973438) box35051_9_gram26 box35051_9_gram31
private theorem box35051_9_gram25_checked : box35051_9_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram25_run box35051_9_gram25_left_eq box35051_9_gram25_right_eq box35051_9_gram26_checked box35051_9_gram31_checked

private def box35051_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram24_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_9_gram34_run0 : Option (Grid 11) := box35051_9_gram34_run0Rows.map Grid.ofRows
private theorem box35051_9_gram34_run0_eq : (box35051_9_gram24_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_9_gram34_run0 := by decide +kernel

private theorem box35051_9_gram34_run : box35051_9_gram24_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_9_gram34_run0 :=
  box35051_9_gram34_run0_eq

private def box35051_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram34_run0 0 0 1 9 (76290861973438) false).map Grid.toRows)
private def box35051_9_gram34_left : Option (Grid 11) := box35051_9_gram34_leftRows.map Grid.ofRows
private theorem box35051_9_gram34_left_eq : splitChild? row35051Orientation.signs box35051_9_gram34_run0 0 0 1 9 (76290861973438) false = box35051_9_gram34_left := by decide +kernel

private def box35051_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram34_run0 0 0 1 9 (76290861973438) true).map Grid.toRows)
private def box35051_9_gram34_right : Option (Grid 11) := box35051_9_gram34_rightRows.map Grid.ofRows
private theorem box35051_9_gram34_right_eq : splitChild? row35051Orientation.signs box35051_9_gram34_run0 0 0 1 9 (76290861973438) true = box35051_9_gram34_right := by decide +kernel

private def box35051_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram34_left.bind (run row35051Orientation.signs 8 0x542042a7a26352635490a4803250a398a695a095a985a0838591809150919031))).map Grid.toRows)
private def box35051_9_gram35_run0 : Option (Grid 11) := box35051_9_gram35_run0Rows.map Grid.ofRows
private theorem box35051_9_gram35_run0_eq : (box35051_9_gram34_left.bind (run row35051Orientation.signs 8 0x542042a7a26352635490a4803250a398a695a095a985a0838591809150919031)) = box35051_9_gram35_run0 := by decide +kernel

private def box35051_9_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram35_run0.bind (run row35051Orientation.signs 8 0x542042a7a26352635490a4803250a398))).map Grid.toRows)
private def box35051_9_gram35_run8 : Option (Grid 11) := box35051_9_gram35_run8Rows.map Grid.ofRows
private theorem box35051_9_gram35_run8_eq : (box35051_9_gram35_run0.bind (run row35051Orientation.signs 8 0x542042a7a26352635490a4803250a398)) = box35051_9_gram35_run8 := by decide +kernel

private theorem box35051_9_gram35_run : box35051_9_gram34_left.bind (run row35051Orientation.signs 16 0x542042a7a26352635490a4803250a398a695a095a985a0838591809150919031) = box35051_9_gram35_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a7a26352635490a4803250a398a695a095a985a0838591809150919031 box35051_9_gram35_run0_eq (box35051_9_gram35_run8_eq)

def box35051_9_gram35 : Tree 11 := .close 16 0x542042a7a26352635490a4803250a398a695a095a985a0838591809150919031
private theorem box35051_9_gram35_checked : box35051_9_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram35_run (by decide +kernel)

private def box35051_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram34_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031))).map Grid.toRows)
private def box35051_9_gram36_run0 : Option (Grid 11) := box35051_9_gram36_run0Rows.map Grid.ofRows
private theorem box35051_9_gram36_run0_eq : (box35051_9_gram34_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031)) = box35051_9_gram36_run0 := by decide +kernel

private theorem box35051_9_gram36_run : box35051_9_gram34_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031) = box35051_9_gram36_run0 :=
  box35051_9_gram36_run0_eq

private def box35051_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram36_run0 0 0 5 9 (-112739757476233) false).map Grid.toRows)
private def box35051_9_gram36_left : Option (Grid 11) := box35051_9_gram36_leftRows.map Grid.ofRows
private theorem box35051_9_gram36_left_eq : splitChild? row35051Orientation.signs box35051_9_gram36_run0 0 0 5 9 (-112739757476233) false = box35051_9_gram36_left := by decide +kernel

private def box35051_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram36_run0 0 0 5 9 (-112739757476233) true).map Grid.toRows)
private def box35051_9_gram36_right : Option (Grid 11) := box35051_9_gram36_rightRows.map Grid.ofRows
private theorem box35051_9_gram36_right_eq : splitChild? row35051Orientation.signs box35051_9_gram36_run0 0 0 5 9 (-112739757476233) true = box35051_9_gram36_right := by decide +kernel

private def box35051_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram36_left.bind (run row35051Orientation.signs 7 0xa263a386a69586956195a9858593))).map Grid.toRows)
private def box35051_9_gram37_run0 : Option (Grid 11) := box35051_9_gram37_run0Rows.map Grid.ofRows
private theorem box35051_9_gram37_run0_eq : (box35051_9_gram36_left.bind (run row35051Orientation.signs 7 0xa263a386a69586956195a9858593)) = box35051_9_gram37_run0 := by decide +kernel

private theorem box35051_9_gram37_run : box35051_9_gram36_left.bind (run row35051Orientation.signs 7 0xa263a386a69586956195a9858593) = box35051_9_gram37_run0 :=
  box35051_9_gram37_run0_eq

private def box35051_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram37_run0 0 0 1 9 (83902345521088) false).map Grid.toRows)
private def box35051_9_gram37_left : Option (Grid 11) := box35051_9_gram37_leftRows.map Grid.ofRows
private theorem box35051_9_gram37_left_eq : splitChild? row35051Orientation.signs box35051_9_gram37_run0 0 0 1 9 (83902345521088) false = box35051_9_gram37_left := by decide +kernel

private def box35051_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram37_run0 0 0 1 9 (83902345521088) true).map Grid.toRows)
private def box35051_9_gram37_right : Option (Grid 11) := box35051_9_gram37_rightRows.map Grid.ofRows
private theorem box35051_9_gram37_right_eq : splitChild? row35051Orientation.signs box35051_9_gram37_run0 0 0 1 9 (83902345521088) true = box35051_9_gram37_right := by decide +kernel

private def box35051_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram37_left.bind (run row35051Orientation.signs 8 0x804282918091826140319250425021508230619842a78695a485849354938193a263a653859154915391439150919031))).map Grid.toRows)
private def box35051_9_gram38_run0 : Option (Grid 11) := box35051_9_gram38_run0Rows.map Grid.ofRows
private theorem box35051_9_gram38_run0_eq : (box35051_9_gram37_left.bind (run row35051Orientation.signs 8 0x804282918091826140319250425021508230619842a78695a485849354938193a263a653859154915391439150919031)) = box35051_9_gram38_run0 := by decide +kernel

private def box35051_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram38_run0.bind (run row35051Orientation.signs 8 0x804282918091826140319250425021508230619842a78695a485849354938193))).map Grid.toRows)
private def box35051_9_gram38_run8 : Option (Grid 11) := box35051_9_gram38_run8Rows.map Grid.ofRows
private theorem box35051_9_gram38_run8_eq : (box35051_9_gram38_run0.bind (run row35051Orientation.signs 8 0x804282918091826140319250425021508230619842a78695a485849354938193)) = box35051_9_gram38_run8 := by decide +kernel

private def box35051_9_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram38_run8.bind (run row35051Orientation.signs 8 0x80428291809182614031925042502150))).map Grid.toRows)
private def box35051_9_gram38_run16 : Option (Grid 11) := box35051_9_gram38_run16Rows.map Grid.ofRows
private theorem box35051_9_gram38_run16_eq : (box35051_9_gram38_run8.bind (run row35051Orientation.signs 8 0x80428291809182614031925042502150)) = box35051_9_gram38_run16 := by decide +kernel

private theorem box35051_9_gram38_run : box35051_9_gram37_left.bind (run row35051Orientation.signs 24 0x804282918091826140319250425021508230619842a78695a485849354938193a263a653859154915391439150919031) = box35051_9_gram38_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x804282918091826140319250425021508230619842a78695a485849354938193a263a653859154915391439150919031 box35051_9_gram38_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x804282918091826140319250425021508230619842a78695a485849354938193 box35051_9_gram38_run8_eq (box35051_9_gram38_run16_eq))

def box35051_9_gram38 : Tree 11 := .close 24 0x804282918091826140319250425021508230619842a78695a485849354938193a263a653859154915391439150919031
private theorem box35051_9_gram38_checked : box35051_9_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram38_run (by decide +kernel)

private def box35051_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram37_right.bind (run row35051Orientation.signs 8 0x328082403240321042a782614031a4802160823061206195a09560948493645354914391809150919031))).map Grid.toRows)
private def box35051_9_gram39_run0 : Option (Grid 11) := box35051_9_gram39_run0Rows.map Grid.ofRows
private theorem box35051_9_gram39_run0_eq : (box35051_9_gram37_right.bind (run row35051Orientation.signs 8 0x328082403240321042a782614031a4802160823061206195a09560948493645354914391809150919031)) = box35051_9_gram39_run0 := by decide +kernel

private def box35051_9_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram39_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a782614031a4802160823061206195a095))).map Grid.toRows)
private def box35051_9_gram39_run8 : Option (Grid 11) := box35051_9_gram39_run8Rows.map Grid.ofRows
private theorem box35051_9_gram39_run8_eq : (box35051_9_gram39_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a782614031a4802160823061206195a095)) = box35051_9_gram39_run8 := by decide +kernel

private def box35051_9_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram39_run8.bind (run row35051Orientation.signs 5 0x328082403240321042a7))).map Grid.toRows)
private def box35051_9_gram39_run16 : Option (Grid 11) := box35051_9_gram39_run16Rows.map Grid.ofRows
private theorem box35051_9_gram39_run16_eq : (box35051_9_gram39_run8.bind (run row35051Orientation.signs 5 0x328082403240321042a7)) = box35051_9_gram39_run16 := by decide +kernel

private theorem box35051_9_gram39_run : box35051_9_gram37_right.bind (run row35051Orientation.signs 21 0x328082403240321042a782614031a4802160823061206195a09560948493645354914391809150919031) = box35051_9_gram39_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x328082403240321042a782614031a4802160823061206195a09560948493645354914391809150919031 box35051_9_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x328082403240321042a782614031a4802160823061206195a095 box35051_9_gram39_run8_eq (box35051_9_gram39_run16_eq))

def box35051_9_gram39 : Tree 11 := .close 21 0x328082403240321042a782614031a4802160823061206195a09560948493645354914391809150919031
private theorem box35051_9_gram39_checked : box35051_9_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram39_run (by decide +kernel)

def box35051_9_gram37 : Tree 11 := .split 7 0xa263a386a69586956195a9858593 1 9 (83902345521088) box35051_9_gram38 box35051_9_gram39
private theorem box35051_9_gram37_checked : box35051_9_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram37_run box35051_9_gram37_left_eq box35051_9_gram37_right_eq box35051_9_gram38_checked box35051_9_gram39_checked

private def box35051_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram36_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a095a985549353915091))).map Grid.toRows)
private def box35051_9_gram40_run0 : Option (Grid 11) := box35051_9_gram40_run0Rows.map Grid.ofRows
private theorem box35051_9_gram40_run0_eq : (box35051_9_gram36_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a095a985549353915091)) = box35051_9_gram40_run0 := by decide +kernel

private def box35051_9_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram40_run0.bind (run row35051Orientation.signs 4 0x42a7a296a695a980))).map Grid.toRows)
private def box35051_9_gram40_run8 : Option (Grid 11) := box35051_9_gram40_run8Rows.map Grid.ofRows
private theorem box35051_9_gram40_run8_eq : (box35051_9_gram40_run0.bind (run row35051Orientation.signs 4 0x42a7a296a695a980)) = box35051_9_gram40_run8 := by decide +kernel

private theorem box35051_9_gram40_run : box35051_9_gram36_right.bind (run row35051Orientation.signs 12 0x42a7a296a695a980a48092504250a095a985549353915091) = box35051_9_gram40_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x42a7a296a695a980a48092504250a095a985549353915091 box35051_9_gram40_run0_eq (box35051_9_gram40_run8_eq)

def box35051_9_gram40 : Tree 11 := .close 12 0x42a7a296a695a980a48092504250a095a985549353915091
private theorem box35051_9_gram40_checked : box35051_9_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram40_run (by decide +kernel)

def box35051_9_gram36 : Tree 11 := .split 6 0x40318193a083439180919031 5 9 (-112739757476233) box35051_9_gram37 box35051_9_gram40
private theorem box35051_9_gram36_checked : box35051_9_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram36_run box35051_9_gram36_left_eq box35051_9_gram36_right_eq box35051_9_gram37_checked box35051_9_gram40_checked

def box35051_9_gram34 : Tree 11 := .split 1 0x8593 1 9 (76290861973438) box35051_9_gram35 box35051_9_gram36
private theorem box35051_9_gram34_checked : box35051_9_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram34_run box35051_9_gram34_left_eq box35051_9_gram34_right_eq box35051_9_gram35_checked box35051_9_gram36_checked

def box35051_9_gram24 : Tree 11 := .split 2 0x85318193 5 9 (-124993561349672) box35051_9_gram25 box35051_9_gram34
private theorem box35051_9_gram24_checked : box35051_9_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram24_run box35051_9_gram24_left_eq box35051_9_gram24_right_eq box35051_9_gram25_checked box35051_9_gram34_checked

def box35051_9_gram14 : Tree 11 := .split 0 0x0 1 9 (61067894878138) box35051_9_gram15 box35051_9_gram24
private theorem box35051_9_gram14_checked : box35051_9_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram14_run box35051_9_gram14_left_eq box35051_9_gram14_right_eq box35051_9_gram15_checked box35051_9_gram24_checked

def box35051_9_gram2 : Tree 11 := .split 0 0x0 5 9 (-149501169096550) box35051_9_gram3 box35051_9_gram14
private theorem box35051_9_gram2_checked : box35051_9_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram2_run box35051_9_gram2_left_eq box35051_9_gram2_right_eq box35051_9_gram3_checked box35051_9_gram14_checked

private theorem box35051_9_gram41_run : box35051_9_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram1_right

private def box35051_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram1_right 0 0 5 9 (-132988304050548) false).map Grid.toRows)
private def box35051_9_gram41_left : Option (Grid 11) := box35051_9_gram41_leftRows.map Grid.ofRows
private theorem box35051_9_gram41_left_eq : splitChild? row35051Orientation.signs box35051_9_gram1_right 0 0 5 9 (-132988304050548) false = box35051_9_gram41_left := by decide +kernel

private def box35051_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram1_right 0 0 5 9 (-132988304050548) true).map Grid.toRows)
private def box35051_9_gram41_right : Option (Grid 11) := box35051_9_gram41_rightRows.map Grid.ofRows
private theorem box35051_9_gram41_right_eq : splitChild? row35051Orientation.signs box35051_9_gram1_right 0 0 5 9 (-132988304050548) true = box35051_9_gram41_right := by decide +kernel

private def box35051_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram41_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_9_gram42_run0 : Option (Grid 11) := box35051_9_gram42_run0Rows.map Grid.ofRows
private theorem box35051_9_gram42_run0_eq : (box35051_9_gram41_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_9_gram42_run0 := by decide +kernel

private theorem box35051_9_gram42_run : box35051_9_gram41_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_9_gram42_run0 :=
  box35051_9_gram42_run0_eq

def box35051_9_gram42 : Tree 11 := .close 1 0x9051
private theorem box35051_9_gram42_checked : box35051_9_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram42_run (by decide +kernel)

private theorem box35051_9_gram43_run : box35051_9_gram41_right.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram41_right :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram41_right

private def box35051_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram41_right 0 0 1 9 (121959763259337) false).map Grid.toRows)
private def box35051_9_gram43_left : Option (Grid 11) := box35051_9_gram43_leftRows.map Grid.ofRows
private theorem box35051_9_gram43_left_eq : splitChild? row35051Orientation.signs box35051_9_gram41_right 0 0 1 9 (121959763259337) false = box35051_9_gram43_left := by decide +kernel

private def box35051_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram41_right 0 0 1 9 (121959763259337) true).map Grid.toRows)
private def box35051_9_gram43_right : Option (Grid 11) := box35051_9_gram43_rightRows.map Grid.ofRows
private theorem box35051_9_gram43_right_eq : splitChild? row35051Orientation.signs box35051_9_gram41_right 0 0 1 9 (121959763259337) true = box35051_9_gram43_right := by decide +kernel

private def box35051_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram43_left.bind (run row35051Orientation.signs 5 0x40318193439150919031))).map Grid.toRows)
private def box35051_9_gram44_run0 : Option (Grid 11) := box35051_9_gram44_run0Rows.map Grid.ofRows
private theorem box35051_9_gram44_run0_eq : (box35051_9_gram43_left.bind (run row35051Orientation.signs 5 0x40318193439150919031)) = box35051_9_gram44_run0 := by decide +kernel

private theorem box35051_9_gram44_run : box35051_9_gram43_left.bind (run row35051Orientation.signs 5 0x40318193439150919031) = box35051_9_gram44_run0 :=
  box35051_9_gram44_run0_eq

private def box35051_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram44_run0 0 0 5 9 (-116737128826671) false).map Grid.toRows)
private def box35051_9_gram44_left : Option (Grid 11) := box35051_9_gram44_leftRows.map Grid.ofRows
private theorem box35051_9_gram44_left_eq : splitChild? row35051Orientation.signs box35051_9_gram44_run0 0 0 5 9 (-116737128826671) false = box35051_9_gram44_left := by decide +kernel

private def box35051_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram44_run0 0 0 5 9 (-116737128826671) true).map Grid.toRows)
private def box35051_9_gram44_right : Option (Grid 11) := box35051_9_gram44_rightRows.map Grid.ofRows
private theorem box35051_9_gram44_right_eq : splitChild? row35051Orientation.signs box35051_9_gram44_run0 0 0 5 9 (-116737128826671) true = box35051_9_gram44_right := by decide +kernel

private def box35051_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram44_left.bind (run row35051Orientation.signs 8 0xa051a186a69586956195a98585935091))).map Grid.toRows)
private def box35051_9_gram45_run0 : Option (Grid 11) := box35051_9_gram45_run0Rows.map Grid.ofRows
private theorem box35051_9_gram45_run0_eq : (box35051_9_gram44_left.bind (run row35051Orientation.signs 8 0xa051a186a69586956195a98585935091)) = box35051_9_gram45_run0 := by decide +kernel

private theorem box35051_9_gram45_run : box35051_9_gram44_left.bind (run row35051Orientation.signs 8 0xa051a186a69586956195a98585935091) = box35051_9_gram45_run0 :=
  box35051_9_gram45_run0_eq

private def box35051_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram45_run0 0 0 1 9 (106736796164037) false).map Grid.toRows)
private def box35051_9_gram45_left : Option (Grid 11) := box35051_9_gram45_leftRows.map Grid.ofRows
private theorem box35051_9_gram45_left_eq : splitChild? row35051Orientation.signs box35051_9_gram45_run0 0 0 1 9 (106736796164037) false = box35051_9_gram45_left := by decide +kernel

private def box35051_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram45_run0 0 0 1 9 (106736796164037) true).map Grid.toRows)
private def box35051_9_gram45_right : Option (Grid 11) := box35051_9_gram45_rightRows.map Grid.ofRows
private theorem box35051_9_gram45_right_eq : splitChild? row35051Orientation.signs box35051_9_gram45_run0 0 0 1 9 (106736796164037) true = box35051_9_gram45_right := by decide +kernel

private def box35051_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram45_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a09560948493819364535491439180919031))).map Grid.toRows)
private def box35051_9_gram46_run0 : Option (Grid 11) := box35051_9_gram46_run0Rows.map Grid.ofRows
private theorem box35051_9_gram46_run0_eq : (box35051_9_gram45_left.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a09560948493819364535491439180919031)) = box35051_9_gram46_run0 := by decide +kernel

private def box35051_9_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram46_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a095))).map Grid.toRows)
private def box35051_9_gram46_run8 : Option (Grid 11) := box35051_9_gram46_run8Rows.map Grid.ofRows
private theorem box35051_9_gram46_run8_eq : (box35051_9_gram46_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a095)) = box35051_9_gram46_run8 := by decide +kernel

private def box35051_9_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram46_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160823061203210a386a695609442538691))).map Grid.toRows)
private def box35051_9_gram46_run16 : Option (Grid 11) := box35051_9_gram46_run16Rows.map Grid.ofRows
private theorem box35051_9_gram46_run16_eq : (box35051_9_gram46_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160823061203210a386a695609442538691)) = box35051_9_gram46_run16 := by decide +kernel

private def box35051_9_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram46_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160))).map Grid.toRows)
private def box35051_9_gram46_run24 : Option (Grid 11) := box35051_9_gram46_run24Rows.map Grid.ofRows
private theorem box35051_9_gram46_run24_eq : (box35051_9_gram46_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160)) = box35051_9_gram46_run24 := by decide +kernel

private def box35051_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram46_run24.bind (run row35051Orientation.signs 1 0x3280))).map Grid.toRows)
private def box35051_9_gram46_run32 : Option (Grid 11) := box35051_9_gram46_run32Rows.map Grid.ofRows
private theorem box35051_9_gram46_run32_eq : (box35051_9_gram46_run24.bind (run row35051Orientation.signs 1 0x3280)) = box35051_9_gram46_run32 := by decide +kernel

private theorem box35051_9_gram46_run : box35051_9_gram45_left.bind (run row35051Orientation.signs 33 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a09560948493819364535491439180919031) = box35051_9_gram46_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a09560948493819364535491439180919031 box35051_9_gram46_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a095 box35051_9_gram46_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x328082403240321042a7a2638261a4802160823061203210a386a695609442538691 box35051_9_gram46_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x328082403240321042a7a2638261a4802160 box35051_9_gram46_run24_eq (box35051_9_gram46_run32_eq))))

def box35051_9_gram46 : Tree 11 := .close 33 0x328082403240321042a7a2638261a4802160823061203210a386a69560944253869180916481a0514031a9802160a186a09560948493819364535491439180919031
private theorem box35051_9_gram46_checked : box35051_9_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram46_run (by decide +kernel)

private def box35051_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram45_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_9_gram47_run0 : Option (Grid 11) := box35051_9_gram47_run0Rows.map Grid.ofRows
private theorem box35051_9_gram47_run0_eq : (box35051_9_gram45_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_9_gram47_run0 := by decide +kernel

private theorem box35051_9_gram47_run : box35051_9_gram45_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_9_gram47_run0 :=
  box35051_9_gram47_run0_eq

def box35051_9_gram47 : Tree 11 := .close 1 0x9051
private theorem box35051_9_gram47_checked : box35051_9_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram47_run (by decide +kernel)

def box35051_9_gram45 : Tree 11 := .split 8 0xa051a186a69586956195a98585935091 1 9 (106736796164037) box35051_9_gram46 box35051_9_gram47
private theorem box35051_9_gram45_checked : box35051_9_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram45_run box35051_9_gram45_left_eq box35051_9_gram45_right_eq box35051_9_gram46_checked box35051_9_gram47_checked

private def box35051_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram44_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593))).map Grid.toRows)
private def box35051_9_gram48_run0 : Option (Grid 11) := box35051_9_gram48_run0Rows.map Grid.ofRows
private theorem box35051_9_gram48_run0_eq : (box35051_9_gram44_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593)) = box35051_9_gram48_run0 := by decide +kernel

private theorem box35051_9_gram48_run : box35051_9_gram44_right.bind (run row35051Orientation.signs 7 0x6481a0518695a1956195a9858593) = box35051_9_gram48_run0 :=
  box35051_9_gram48_run0_eq

private def box35051_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram48_run0 0 0 1 9 (106736796164037) false).map Grid.toRows)
private def box35051_9_gram48_left : Option (Grid 11) := box35051_9_gram48_leftRows.map Grid.ofRows
private theorem box35051_9_gram48_left_eq : splitChild? row35051Orientation.signs box35051_9_gram48_run0 0 0 1 9 (106736796164037) false = box35051_9_gram48_left := by decide +kernel

private def box35051_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram48_run0 0 0 1 9 (106736796164037) true).map Grid.toRows)
private def box35051_9_gram48_right : Option (Grid 11) := box35051_9_gram48_rightRows.map Grid.ofRows
private theorem box35051_9_gram48_right_eq : splitChild? row35051Orientation.signs box35051_9_gram48_run0 0 0 1 9 (106736796164037) true = box35051_9_gram48_right := by decide +kernel

private def box35051_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram48_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a095719497409784874070628091403160948493819343919031))).map Grid.toRows)
private def box35051_9_gram49_run0 : Option (Grid 11) := box35051_9_gram49_run0Rows.map Grid.ofRows
private theorem box35051_9_gram49_run0_eq : (box35051_9_gram48_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a095719497409784874070628091403160948493819343919031)) = box35051_9_gram49_run0 := by decide +kernel

private def box35051_9_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram49_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a0957194974097848740))).map Grid.toRows)
private def box35051_9_gram49_run8 : Option (Grid 11) := box35051_9_gram49_run8Rows.map Grid.ofRows
private theorem box35051_9_gram49_run8_eq : (box35051_9_gram49_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a0957194974097848740)) = box35051_9_gram49_run8 := by decide +kernel

private def box35051_9_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram49_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a480))).map Grid.toRows)
private def box35051_9_gram49_run16 : Option (Grid 11) := box35051_9_gram49_run16Rows.map Grid.ofRows
private theorem box35051_9_gram49_run16_eq : (box35051_9_gram49_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2633210a398a695a980a480)) = box35051_9_gram49_run16 := by decide +kernel

private def box35051_9_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram49_run16.bind (run row35051Orientation.signs 3 0x328082403240))).map Grid.toRows)
private def box35051_9_gram49_run24 : Option (Grid 11) := box35051_9_gram49_run24Rows.map Grid.ofRows
private theorem box35051_9_gram49_run24_eq : (box35051_9_gram49_run16.bind (run row35051Orientation.signs 3 0x328082403240)) = box35051_9_gram49_run24 := by decide +kernel

private theorem box35051_9_gram49_run : box35051_9_gram48_left.bind (run row35051Orientation.signs 27 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a095719497409784874070628091403160948493819343919031) = box35051_9_gram49_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a095719497409784874070628091403160948493819343919031 box35051_9_gram49_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a0957194974097848740 box35051_9_gram49_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x32808240324082a742a7a2633210a398a695a980a480 box35051_9_gram49_run16_eq (box35051_9_gram49_run24_eq)))

def box35051_9_gram49 : Tree 11 := .close 27 0x32808240324082a742a7a2633210a398a695a980a480218082a78741a095719497409784874070628091403160948493819343919031
private theorem box35051_9_gram49_checked : box35051_9_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram49_run (by decide +kernel)

private def box35051_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram48_right.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a09560948193645354914391809150919031))).map Grid.toRows)
private def box35051_9_gram50_run0 : Option (Grid 11) := box35051_9_gram50_run0Rows.map Grid.ofRows
private theorem box35051_9_gram50_run0_eq : (box35051_9_gram48_right.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a09560948193645354914391809150919031)) = box35051_9_gram50_run0 := by decide +kernel

private def box35051_9_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram50_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a095))).map Grid.toRows)
private def box35051_9_gram50_run8 : Option (Grid 11) := box35051_9_gram50_run8Rows.map Grid.ofRows
private theorem box35051_9_gram50_run8_eq : (box35051_9_gram50_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a095)) = box35051_9_gram50_run8 := by decide +kernel

private def box35051_9_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram50_run8.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a490a9803210a398a6956395))).map Grid.toRows)
private def box35051_9_gram50_run16 : Option (Grid 11) := box35051_9_gram50_run16Rows.map Grid.ofRows
private theorem box35051_9_gram50_run16_eq : (box35051_9_gram50_run8.bind (run row35051Orientation.signs 8 0x42a7a274a2634253a490a9803210a398a6956395)) = box35051_9_gram50_run16 := by decide +kernel

private def box35051_9_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram50_run16.bind (run row35051Orientation.signs 2 0x42a7a274))).map Grid.toRows)
private def box35051_9_gram50_run24 : Option (Grid 11) := box35051_9_gram50_run24Rows.map Grid.ofRows
private theorem box35051_9_gram50_run24_eq : (box35051_9_gram50_run16.bind (run row35051Orientation.signs 2 0x42a7a274)) = box35051_9_gram50_run24 := by decide +kernel

private theorem box35051_9_gram50_run : box35051_9_gram48_right.bind (run row35051Orientation.signs 26 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a09560948193645354914391809150919031) = box35051_9_gram50_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a09560948193645354914391809150919031 box35051_9_gram50_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a095 box35051_9_gram50_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x42a7a274a2634253a490a9803210a398a6956395 box35051_9_gram50_run16_eq (box35051_9_gram50_run24_eq)))

def box35051_9_gram50 : Tree 11 := .close 26 0x42a7a274a2634253a490a9803210a398a6956395a095809153414031a98021606195a09560948193645354914391809150919031
private theorem box35051_9_gram50_checked : box35051_9_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram50_run (by decide +kernel)

def box35051_9_gram48 : Tree 11 := .split 7 0x6481a0518695a1956195a9858593 1 9 (106736796164037) box35051_9_gram49 box35051_9_gram50
private theorem box35051_9_gram48_checked : box35051_9_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram48_run box35051_9_gram48_left_eq box35051_9_gram48_right_eq box35051_9_gram49_checked box35051_9_gram50_checked

def box35051_9_gram44 : Tree 11 := .split 5 0x40318193439150919031 5 9 (-116737128826671) box35051_9_gram45 box35051_9_gram48
private theorem box35051_9_gram44_checked : box35051_9_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram44_run box35051_9_gram44_left_eq box35051_9_gram44_right_eq box35051_9_gram45_checked box35051_9_gram48_checked

private def box35051_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram43_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_9_gram51_run0 : Option (Grid 11) := box35051_9_gram51_run0Rows.map Grid.ofRows
private theorem box35051_9_gram51_run0_eq : (box35051_9_gram43_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_9_gram51_run0 := by decide +kernel

private theorem box35051_9_gram51_run : box35051_9_gram43_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_9_gram51_run0 :=
  box35051_9_gram51_run0_eq

def box35051_9_gram51 : Tree 11 := .close 1 0x9051
private theorem box35051_9_gram51_checked : box35051_9_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram51_run (by decide +kernel)

def box35051_9_gram43 : Tree 11 := .split 0 0x0 1 9 (121959763259337) box35051_9_gram44 box35051_9_gram51
private theorem box35051_9_gram43_checked : box35051_9_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram43_run box35051_9_gram43_left_eq box35051_9_gram43_right_eq box35051_9_gram44_checked box35051_9_gram51_checked

def box35051_9_gram41 : Tree 11 := .split 0 0x0 5 9 (-132988304050548) box35051_9_gram42 box35051_9_gram43
private theorem box35051_9_gram41_checked : box35051_9_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram41_run box35051_9_gram41_left_eq box35051_9_gram41_right_eq box35051_9_gram42_checked box35051_9_gram43_checked

def box35051_9_gram1 : Tree 11 := .split 2 0x52635296 1 9 (91513829068738) box35051_9_gram2 box35051_9_gram41
private theorem box35051_9_gram1_checked : box35051_9_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram1_run box35051_9_gram1_left_eq box35051_9_gram1_right_eq box35051_9_gram2_checked box35051_9_gram41_checked

private theorem box35051_9_gram52_run : box35051_9_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram0_right

private def box35051_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram0_right 0 0 1 9 (114569172638922) false).map Grid.toRows)
private def box35051_9_gram52_left : Option (Grid 11) := box35051_9_gram52_leftRows.map Grid.ofRows
private theorem box35051_9_gram52_left_eq : splitChild? row35051Orientation.signs box35051_9_gram0_right 0 0 1 9 (114569172638922) false = box35051_9_gram52_left := by decide +kernel

private def box35051_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram0_right 0 0 1 9 (114569172638922) true).map Grid.toRows)
private def box35051_9_gram52_right : Option (Grid 11) := box35051_9_gram52_rightRows.map Grid.ofRows
private theorem box35051_9_gram52_right_eq : splitChild? row35051Orientation.signs box35051_9_gram0_right 0 0 1 9 (114569172638922) true = box35051_9_gram52_right := by decide +kernel

private theorem box35051_9_gram53_run : box35051_9_gram52_left.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram52_left :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram52_left

private def box35051_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram52_left 0 0 5 9 (-51470738109038) false).map Grid.toRows)
private def box35051_9_gram53_left : Option (Grid 11) := box35051_9_gram53_leftRows.map Grid.ofRows
private theorem box35051_9_gram53_left_eq : splitChild? row35051Orientation.signs box35051_9_gram52_left 0 0 5 9 (-51470738109038) false = box35051_9_gram53_left := by decide +kernel

private def box35051_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram52_left 0 0 5 9 (-51470738109038) true).map Grid.toRows)
private def box35051_9_gram53_right : Option (Grid 11) := box35051_9_gram53_rightRows.map Grid.ofRows
private theorem box35051_9_gram53_right_eq : splitChild? row35051Orientation.signs box35051_9_gram52_left 0 0 5 9 (-51470738109038) true = box35051_9_gram53_right := by decide +kernel

private theorem box35051_9_gram54_run : box35051_9_gram53_left.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram53_left :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram53_left

private def box35051_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram53_left 0 0 1 9 (72595566663230) false).map Grid.toRows)
private def box35051_9_gram54_left : Option (Grid 11) := box35051_9_gram54_leftRows.map Grid.ofRows
private theorem box35051_9_gram54_left_eq : splitChild? row35051Orientation.signs box35051_9_gram53_left 0 0 1 9 (72595566663230) false = box35051_9_gram54_left := by decide +kernel

private def box35051_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram53_left 0 0 1 9 (72595566663230) true).map Grid.toRows)
private def box35051_9_gram54_right : Option (Grid 11) := box35051_9_gram54_rightRows.map Grid.ofRows
private theorem box35051_9_gram54_right_eq : splitChild? row35051Orientation.signs box35051_9_gram53_left 0 0 1 9 (72595566663230) true = box35051_9_gram54_right := by decide +kernel

private def box35051_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram54_left.bind (run row35051Orientation.signs 8 0x61a9a398a695a981a195a190a095a9858541903154908193a083439180915091))).map Grid.toRows)
private def box35051_9_gram55_run0 : Option (Grid 11) := box35051_9_gram55_run0Rows.map Grid.ofRows
private theorem box35051_9_gram55_run0_eq : (box35051_9_gram54_left.bind (run row35051Orientation.signs 8 0x61a9a398a695a981a195a190a095a9858541903154908193a083439180915091)) = box35051_9_gram55_run0 := by decide +kernel

private def box35051_9_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram55_run0.bind (run row35051Orientation.signs 8 0x61a9a398a695a981a195a190a095a985))).map Grid.toRows)
private def box35051_9_gram55_run8 : Option (Grid 11) := box35051_9_gram55_run8Rows.map Grid.ofRows
private theorem box35051_9_gram55_run8_eq : (box35051_9_gram55_run0.bind (run row35051Orientation.signs 8 0x61a9a398a695a981a195a190a095a985)) = box35051_9_gram55_run8 := by decide +kernel

private theorem box35051_9_gram55_run : box35051_9_gram54_left.bind (run row35051Orientation.signs 16 0x61a9a398a695a981a195a190a095a9858541903154908193a083439180915091) = box35051_9_gram55_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x61a9a398a695a981a195a190a095a9858541903154908193a083439180915091 box35051_9_gram55_run0_eq (box35051_9_gram55_run8_eq)

private def box35051_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram55_run8 0 0 5 9 (-75978345855916) false).map Grid.toRows)
private def box35051_9_gram55_left : Option (Grid 11) := box35051_9_gram55_leftRows.map Grid.ofRows
private theorem box35051_9_gram55_left_eq : splitChild? row35051Orientation.signs box35051_9_gram55_run8 0 0 5 9 (-75978345855916) false = box35051_9_gram55_left := by decide +kernel

private def box35051_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram55_run8 0 0 5 9 (-75978345855916) true).map Grid.toRows)
private def box35051_9_gram55_right : Option (Grid 11) := box35051_9_gram55_rightRows.map Grid.ofRows
private theorem box35051_9_gram55_right_eq : splitChild? row35051Orientation.signs box35051_9_gram55_run8 0 0 5 9 (-75978345855916) true = box35051_9_gram55_right := by decide +kernel

private def box35051_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram55_left.bind (run row35051Orientation.signs 8 0x3120326521655341524042a7a263a48150415490a695a1956195))).map Grid.toRows)
private def box35051_9_gram56_run0 : Option (Grid 11) := box35051_9_gram56_run0Rows.map Grid.ofRows
private theorem box35051_9_gram56_run0_eq : (box35051_9_gram55_left.bind (run row35051Orientation.signs 8 0x3120326521655341524042a7a263a48150415490a695a1956195)) = box35051_9_gram56_run0 := by decide +kernel

private def box35051_9_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram56_run0.bind (run row35051Orientation.signs 5 0x31203265216553415240))).map Grid.toRows)
private def box35051_9_gram56_run8 : Option (Grid 11) := box35051_9_gram56_run8Rows.map Grid.ofRows
private theorem box35051_9_gram56_run8_eq : (box35051_9_gram56_run0.bind (run row35051Orientation.signs 5 0x31203265216553415240)) = box35051_9_gram56_run8 := by decide +kernel

private theorem box35051_9_gram56_run : box35051_9_gram55_left.bind (run row35051Orientation.signs 13 0x3120326521655341524042a7a263a48150415490a695a1956195) = box35051_9_gram56_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x3120326521655341524042a7a263a48150415490a695a1956195 box35051_9_gram56_run0_eq (box35051_9_gram56_run8_eq)

def box35051_9_gram56 : Tree 11 := .close 13 0x3120326521655341524042a7a263a48150415490a695a1956195
private theorem box35051_9_gram56_checked : box35051_9_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram56_run (by decide +kernel)

private def box35051_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram55_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a4815341549032505210a195a6539053509153415490))).map Grid.toRows)
private def box35051_9_gram57_run0 : Option (Grid 11) := box35051_9_gram57_run0Rows.map Grid.ofRows
private theorem box35051_9_gram57_run0_eq : (box35051_9_gram55_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a4815341549032505210a195a6539053509153415490)) = box35051_9_gram57_run0 := by decide +kernel

private def box35051_9_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram57_run0.bind (run row35051Orientation.signs 7 0x542042a7a2635263a48153415490))).map Grid.toRows)
private def box35051_9_gram57_run8 : Option (Grid 11) := box35051_9_gram57_run8Rows.map Grid.ofRows
private theorem box35051_9_gram57_run8_eq : (box35051_9_gram57_run0.bind (run row35051Orientation.signs 7 0x542042a7a2635263a48153415490)) = box35051_9_gram57_run8 := by decide +kernel

private theorem box35051_9_gram57_run : box35051_9_gram55_right.bind (run row35051Orientation.signs 15 0x542042a7a2635263a4815341549032505210a195a6539053509153415490) = box35051_9_gram57_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x542042a7a2635263a4815341549032505210a195a6539053509153415490 box35051_9_gram57_run0_eq (box35051_9_gram57_run8_eq)

def box35051_9_gram57 : Tree 11 := .close 15 0x542042a7a2635263a4815341549032505210a195a6539053509153415490
private theorem box35051_9_gram57_checked : box35051_9_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram57_run (by decide +kernel)

def box35051_9_gram55 : Tree 11 := .split 16 0x61a9a398a695a981a195a190a095a9858541903154908193a083439180915091 5 9 (-75978345855916) box35051_9_gram56 box35051_9_gram57
private theorem box35051_9_gram55_checked : box35051_9_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram55_run box35051_9_gram55_left_eq box35051_9_gram55_right_eq box35051_9_gram56_checked box35051_9_gram57_checked

private def box35051_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram54_right.bind (run row35051Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box35051_9_gram58_run0 : Option (Grid 11) := box35051_9_gram58_run0Rows.map Grid.ofRows
private theorem box35051_9_gram58_run0_eq : (box35051_9_gram54_right.bind (run row35051Orientation.signs 3 0x403143919031)) = box35051_9_gram58_run0 := by decide +kernel

private theorem box35051_9_gram58_run : box35051_9_gram54_right.bind (run row35051Orientation.signs 3 0x403143919031) = box35051_9_gram58_run0 :=
  box35051_9_gram58_run0_eq

private def box35051_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram58_run0 0 0 5 9 (-75978345855916) false).map Grid.toRows)
private def box35051_9_gram58_left : Option (Grid 11) := box35051_9_gram58_leftRows.map Grid.ofRows
private theorem box35051_9_gram58_left_eq : splitChild? row35051Orientation.signs box35051_9_gram58_run0 0 0 5 9 (-75978345855916) false = box35051_9_gram58_left := by decide +kernel

private def box35051_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram58_run0 0 0 5 9 (-75978345855916) true).map Grid.toRows)
private def box35051_9_gram58_right : Option (Grid 11) := box35051_9_gram58_rightRows.map Grid.ofRows
private theorem box35051_9_gram58_right_eq : splitChild? row35051Orientation.signs box35051_9_gram58_run0 0 0 5 9 (-75978345855916) true = box35051_9_gram58_right := by decide +kernel

private theorem box35051_9_gram59_run : box35051_9_gram58_left.bind (run row35051Orientation.signs 0 0x0) = box35051_9_gram58_left :=
  run_from_zero row35051Orientation.signs 0 box35051_9_gram58_left

private def box35051_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram58_left 0 0 1 9 (93582369651076) false).map Grid.toRows)
private def box35051_9_gram59_left : Option (Grid 11) := box35051_9_gram59_leftRows.map Grid.ofRows
private theorem box35051_9_gram59_left_eq : splitChild? row35051Orientation.signs box35051_9_gram58_left 0 0 1 9 (93582369651076) false = box35051_9_gram59_left := by decide +kernel

private def box35051_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram58_left 0 0 1 9 (93582369651076) true).map Grid.toRows)
private def box35051_9_gram59_right : Option (Grid 11) := box35051_9_gram59_rightRows.map Grid.ofRows
private theorem box35051_9_gram59_right_eq : splitChild? row35051Orientation.signs box35051_9_gram58_left 0 0 1 9 (93582369651076) true = box35051_9_gram59_right := by decide +kernel

private def box35051_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram59_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a49042503250a398a095a985526385415341403154908193a0834391809150919031))).map Grid.toRows)
private def box35051_9_gram60_run0 : Option (Grid 11) := box35051_9_gram60_run0Rows.map Grid.ofRows
private theorem box35051_9_gram60_run0_eq : (box35051_9_gram59_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a49042503250a398a095a985526385415341403154908193a0834391809150919031)) = box35051_9_gram60_run0 := by decide +kernel

private def box35051_9_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram60_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a49042503250a398a095a985526385415341))).map Grid.toRows)
private def box35051_9_gram60_run8 : Option (Grid 11) := box35051_9_gram60_run8Rows.map Grid.ofRows
private theorem box35051_9_gram60_run8_eq : (box35051_9_gram60_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a49042503250a398a095a985526385415341)) = box35051_9_gram60_run8 := by decide +kernel

private def box35051_9_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram60_run8.bind (run row35051Orientation.signs 4 0x42a7a263a653a490))).map Grid.toRows)
private def box35051_9_gram60_run16 : Option (Grid 11) := box35051_9_gram60_run16Rows.map Grid.ofRows
private theorem box35051_9_gram60_run16_eq : (box35051_9_gram60_run8.bind (run row35051Orientation.signs 4 0x42a7a263a653a490)) = box35051_9_gram60_run16 := by decide +kernel

private theorem box35051_9_gram60_run : box35051_9_gram59_left.bind (run row35051Orientation.signs 20 0x42a7a263a653a49042503250a398a095a985526385415341403154908193a0834391809150919031) = box35051_9_gram60_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x42a7a263a653a49042503250a398a095a985526385415341403154908193a0834391809150919031 box35051_9_gram60_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x42a7a263a653a49042503250a398a095a985526385415341 box35051_9_gram60_run8_eq (box35051_9_gram60_run16_eq))

def box35051_9_gram60 : Tree 11 := .close 20 0x42a7a263a653a49042503250a398a095a985526385415341403154908193a0834391809150919031
private theorem box35051_9_gram60_checked : box35051_9_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram60_run (by decide +kernel)

private def box35051_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram59_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031))).map Grid.toRows)
private def box35051_9_gram61_run0 : Option (Grid 11) := box35051_9_gram61_run0Rows.map Grid.ofRows
private theorem box35051_9_gram61_run0_eq : (box35051_9_gram59_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031)) = box35051_9_gram61_run0 := by decide +kernel

private theorem box35051_9_gram61_run : box35051_9_gram59_right.bind (run row35051Orientation.signs 8 0x8490809140318193a083439180919031) = box35051_9_gram61_run0 :=
  box35051_9_gram61_run0_eq

private def box35051_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram61_run0 0 0 5 9 (-88232149729355) false).map Grid.toRows)
private def box35051_9_gram61_left : Option (Grid 11) := box35051_9_gram61_leftRows.map Grid.ofRows
private theorem box35051_9_gram61_left_eq : splitChild? row35051Orientation.signs box35051_9_gram61_run0 0 0 5 9 (-88232149729355) false = box35051_9_gram61_left := by decide +kernel

private def box35051_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram61_run0 0 0 5 9 (-88232149729355) true).map Grid.toRows)
private def box35051_9_gram61_right : Option (Grid 11) := box35051_9_gram61_rightRows.map Grid.ofRows
private theorem box35051_9_gram61_right_eq : splitChild? row35051Orientation.signs box35051_9_gram61_run0 0 0 5 9 (-88232149729355) true = box35051_9_gram61_right := by decide +kernel

private def box35051_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram61_left.bind (run row35051Orientation.signs 8 0xa3987062a980a695609452636481a480529686956195a095a98585935091))).map Grid.toRows)
private def box35051_9_gram62_run0 : Option (Grid 11) := box35051_9_gram62_run0Rows.map Grid.ofRows
private theorem box35051_9_gram62_run0_eq : (box35051_9_gram61_left.bind (run row35051Orientation.signs 8 0xa3987062a980a695609452636481a480529686956195a095a98585935091)) = box35051_9_gram62_run0 := by decide +kernel

private def box35051_9_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram62_run0.bind (run row35051Orientation.signs 7 0xa3987062a980a695609452636481))).map Grid.toRows)
private def box35051_9_gram62_run8 : Option (Grid 11) := box35051_9_gram62_run8Rows.map Grid.ofRows
private theorem box35051_9_gram62_run8_eq : (box35051_9_gram62_run0.bind (run row35051Orientation.signs 7 0xa3987062a980a695609452636481)) = box35051_9_gram62_run8 := by decide +kernel

private theorem box35051_9_gram62_run : box35051_9_gram61_left.bind (run row35051Orientation.signs 15 0xa3987062a980a695609452636481a480529686956195a095a98585935091) = box35051_9_gram62_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0xa3987062a980a695609452636481a480529686956195a095a98585935091 box35051_9_gram62_run0_eq (box35051_9_gram62_run8_eq)

private def box35051_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram62_run8 0 0 1 9 (104075771144999) false).map Grid.toRows)
private def box35051_9_gram62_left : Option (Grid 11) := box35051_9_gram62_leftRows.map Grid.ofRows
private theorem box35051_9_gram62_left_eq : splitChild? row35051Orientation.signs box35051_9_gram62_run8 0 0 1 9 (104075771144999) false = box35051_9_gram62_left := by decide +kernel

private def box35051_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram62_run8 0 0 1 9 (104075771144999) true).map Grid.toRows)
private def box35051_9_gram62_right : Option (Grid 11) := box35051_9_gram62_rightRows.map Grid.ofRows
private theorem box35051_9_gram62_right_eq : splitChild? row35051Orientation.signs box35051_9_gram62_run8 0 0 1 9 (104075771144999) true = box35051_9_gram62_right := by decide +kernel

private def box35051_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram62_left.bind (run row35051Orientation.signs 8 0x5240542042a7a2635263a25342535491539150919031))).map Grid.toRows)
private def box35051_9_gram63_run0 : Option (Grid 11) := box35051_9_gram63_run0Rows.map Grid.ofRows
private theorem box35051_9_gram63_run0_eq : (box35051_9_gram62_left.bind (run row35051Orientation.signs 8 0x5240542042a7a2635263a25342535491539150919031)) = box35051_9_gram63_run0 := by decide +kernel

private def box35051_9_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram63_run0.bind (run row35051Orientation.signs 3 0x5240542042a7))).map Grid.toRows)
private def box35051_9_gram63_run8 : Option (Grid 11) := box35051_9_gram63_run8Rows.map Grid.ofRows
private theorem box35051_9_gram63_run8_eq : (box35051_9_gram63_run0.bind (run row35051Orientation.signs 3 0x5240542042a7)) = box35051_9_gram63_run8 := by decide +kernel

private theorem box35051_9_gram63_run : box35051_9_gram62_left.bind (run row35051Orientation.signs 11 0x5240542042a7a2635263a25342535491539150919031) = box35051_9_gram63_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x5240542042a7a2635263a25342535491539150919031 box35051_9_gram63_run0_eq (box35051_9_gram63_run8_eq)

def box35051_9_gram63 : Tree 11 := .close 11 0x5240542042a7a2635263a25342535491539150919031
private theorem box35051_9_gram63_checked : box35051_9_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram63_run (by decide +kernel)

private def box35051_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram62_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195a0958493819354914391809150919031))).map Grid.toRows)
private def box35051_9_gram64_run0 : Option (Grid 11) := box35051_9_gram64_run0Rows.map Grid.ofRows
private theorem box35051_9_gram64_run0_eq : (box35051_9_gram62_right.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195a0958493819354914391809150919031)) = box35051_9_gram64_run0 := by decide +kernel

private def box35051_9_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram64_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195))).map Grid.toRows)
private def box35051_9_gram64_run8 : Option (Grid 11) := box35051_9_gram64_run8Rows.map Grid.ofRows
private theorem box35051_9_gram64_run8_eq : (box35051_9_gram64_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195)) = box35051_9_gram64_run8 := by decide +kernel

private def box35051_9_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram64_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253))).map Grid.toRows)
private def box35051_9_gram64_run16 : Option (Grid 11) := box35051_9_gram64_run16Rows.map Grid.ofRows
private theorem box35051_9_gram64_run16_eq : (box35051_9_gram64_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253)) = box35051_9_gram64_run16 := by decide +kernel

private def box35051_9_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram64_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a7))).map Grid.toRows)
private def box35051_9_gram64_run24 : Option (Grid 11) := box35051_9_gram64_run24Rows.map Grid.ofRows
private theorem box35051_9_gram64_run24_eq : (box35051_9_gram64_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a48042802160a39882a7)) = box35051_9_gram64_run24 := by decide +kernel

private def box35051_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram64_run24.bind (run row35051Orientation.signs 3 0x4320321042a7))).map Grid.toRows)
private def box35051_9_gram64_run32 : Option (Grid 11) := box35051_9_gram64_run32Rows.map Grid.ofRows
private theorem box35051_9_gram64_run32_eq : (box35051_9_gram64_run24.bind (run row35051Orientation.signs 3 0x4320321042a7)) = box35051_9_gram64_run32 := by decide +kernel

private theorem box35051_9_gram64_run : box35051_9_gram62_right.bind (run row35051Orientation.signs 35 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195a0958493819354914391809150919031) = box35051_9_gram64_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195a0958493819354914391809150919031 box35051_9_gram64_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195 box35051_9_gram64_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253 box35051_9_gram64_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x4320321042a732a6a274a263a48042802160a39882a7 box35051_9_gram64_run24_eq (box35051_9_gram64_run32_eq))))

def box35051_9_gram64 : Tree 11 := .close 35 0x4320321042a732a6a274a263a48042802160a39882a742a7a6956395a0956094a27464534253809153414031a980a480874082306195a0958493819354914391809150919031
private theorem box35051_9_gram64_checked : box35051_9_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram64_run (by decide +kernel)

def box35051_9_gram62 : Tree 11 := .split 15 0xa3987062a980a695609452636481a480529686956195a095a98585935091 1 9 (104075771144999) box35051_9_gram63 box35051_9_gram64
private theorem box35051_9_gram62_checked : box35051_9_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram62_run box35051_9_gram62_left_eq box35051_9_gram62_right_eq box35051_9_gram63_checked box35051_9_gram64_checked

private def box35051_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram61_right.bind (run row35051Orientation.signs 8 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398a6958695a095a9858591509185415490))).map Grid.toRows)
private def box35051_9_gram65_run0 : Option (Grid 11) := box35051_9_gram65_run0Rows.map Grid.ofRows
private theorem box35051_9_gram65_run0_eq : (box35051_9_gram61_right.bind (run row35051Orientation.signs 8 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398a6958695a095a9858591509185415490)) = box35051_9_gram65_run0 := by decide +kernel

private def box35051_9_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram65_run0.bind (run row35051Orientation.signs 8 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398))).map Grid.toRows)
private def box35051_9_gram65_run8 : Option (Grid 11) := box35051_9_gram65_run8Rows.map Grid.ofRows
private theorem box35051_9_gram65_run8_eq : (box35051_9_gram65_run0.bind (run row35051Orientation.signs 8 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398)) = box35051_9_gram65_run8 := by decide +kernel

private def box35051_9_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram65_run8.bind (run row35051Orientation.signs 8 0x80428291428182618290216092406140642060a9619842a78296))).map Grid.toRows)
private def box35051_9_gram65_run16 : Option (Grid 11) := box35051_9_gram65_run16Rows.map Grid.ofRows
private theorem box35051_9_gram65_run16_eq : (box35051_9_gram65_run8.bind (run row35051Orientation.signs 8 0x80428291428182618290216092406140642060a9619842a78296)) = box35051_9_gram65_run16 := by decide +kernel

private def box35051_9_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram65_run16.bind (run row35051Orientation.signs 5 0x80428291428182618290))).map Grid.toRows)
private def box35051_9_gram65_run24 : Option (Grid 11) := box35051_9_gram65_run24Rows.map Grid.ofRows
private theorem box35051_9_gram65_run24_eq : (box35051_9_gram65_run16.bind (run row35051Orientation.signs 5 0x80428291428182618290)) = box35051_9_gram65_run24 := by decide +kernel

private theorem box35051_9_gram65_run : box35051_9_gram61_right.bind (run row35051Orientation.signs 29 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398a6958695a095a9858591509185415490) = box35051_9_gram65_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398a6958695a095a9858591509185415490 box35051_9_gram65_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398 box35051_9_gram65_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x80428291428182618290216092406140642060a9619842a78296 box35051_9_gram65_run16_eq (box35051_9_gram65_run24_eq)))

def box35051_9_gram65 : Tree 11 := .close 29 0x80428291428182618290216092406140642060a9619842a78296a695a985a26385415490a4809250a398a6958695a095a9858591509185415490
private theorem box35051_9_gram65_checked : box35051_9_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram65_run (by decide +kernel)

def box35051_9_gram61 : Tree 11 := .split 8 0x8490809140318193a083439180919031 5 9 (-88232149729355) box35051_9_gram62 box35051_9_gram65
private theorem box35051_9_gram61_checked : box35051_9_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram59_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram61_run box35051_9_gram61_left_eq box35051_9_gram61_right_eq box35051_9_gram62_checked box35051_9_gram65_checked

def box35051_9_gram59 : Tree 11 := .split 0 0x0 1 9 (93582369651076) box35051_9_gram60 box35051_9_gram61
private theorem box35051_9_gram59_checked : box35051_9_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram59_run box35051_9_gram59_left_eq box35051_9_gram59_right_eq box35051_9_gram60_checked box35051_9_gram61_checked

private def box35051_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram58_right.bind (run row35051Orientation.signs 8 0x524042a7a296a493a9835263a65392533250a398a395a98585935263534154905091))).map Grid.toRows)
private def box35051_9_gram66_run0 : Option (Grid 11) := box35051_9_gram66_run0Rows.map Grid.ofRows
private theorem box35051_9_gram66_run0_eq : (box35051_9_gram58_right.bind (run row35051Orientation.signs 8 0x524042a7a296a493a9835263a65392533250a398a395a98585935263534154905091)) = box35051_9_gram66_run0 := by decide +kernel

private def box35051_9_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram66_run0.bind (run row35051Orientation.signs 8 0x524042a7a296a493a9835263a65392533250))).map Grid.toRows)
private def box35051_9_gram66_run8 : Option (Grid 11) := box35051_9_gram66_run8Rows.map Grid.ofRows
private theorem box35051_9_gram66_run8_eq : (box35051_9_gram66_run0.bind (run row35051Orientation.signs 8 0x524042a7a296a493a9835263a65392533250)) = box35051_9_gram66_run8 := by decide +kernel

private def box35051_9_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram66_run8.bind (run row35051Orientation.signs 1 0x5240))).map Grid.toRows)
private def box35051_9_gram66_run16 : Option (Grid 11) := box35051_9_gram66_run16Rows.map Grid.ofRows
private theorem box35051_9_gram66_run16_eq : (box35051_9_gram66_run8.bind (run row35051Orientation.signs 1 0x5240)) = box35051_9_gram66_run16 := by decide +kernel

private theorem box35051_9_gram66_run : box35051_9_gram58_right.bind (run row35051Orientation.signs 17 0x524042a7a296a493a9835263a65392533250a398a395a98585935263534154905091) = box35051_9_gram66_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x524042a7a296a493a9835263a65392533250a398a395a98585935263534154905091 box35051_9_gram66_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x524042a7a296a493a9835263a65392533250 box35051_9_gram66_run8_eq (box35051_9_gram66_run16_eq))

def box35051_9_gram66 : Tree 11 := .close 17 0x524042a7a296a493a9835263a65392533250a398a395a98585935263534154905091
private theorem box35051_9_gram66_checked : box35051_9_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram66_run (by decide +kernel)

def box35051_9_gram58 : Tree 11 := .split 3 0x403143919031 5 9 (-75978345855916) box35051_9_gram59 box35051_9_gram66
private theorem box35051_9_gram58_checked : box35051_9_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram58_run box35051_9_gram58_left_eq box35051_9_gram58_right_eq box35051_9_gram59_checked box35051_9_gram66_checked

def box35051_9_gram54 : Tree 11 := .split 0 0x0 1 9 (72595566663230) box35051_9_gram55 box35051_9_gram58
private theorem box35051_9_gram54_checked : box35051_9_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram54_run box35051_9_gram54_left_eq box35051_9_gram54_right_eq box35051_9_gram55_checked box35051_9_gram58_checked

private def box35051_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram53_right.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685a365a398a6958695a985859360535091))).map Grid.toRows)
private def box35051_9_gram67_run0 : Option (Grid 11) := box35051_9_gram67_run0Rows.map Grid.ofRows
private theorem box35051_9_gram67_run0_eq : (box35051_9_gram53_right.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685a365a398a6958695a985859360535091)) = box35051_9_gram67_run0 := by decide +kernel

private def box35051_9_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_run0.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685))).map Grid.toRows)
private def box35051_9_gram67_run8 : Option (Grid 11) := box35051_9_gram67_run8Rows.map Grid.ofRows
private theorem box35051_9_gram67_run8_eq : (box35051_9_gram67_run0.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685)) = box35051_9_gram67_run8 := by decide +kernel

private def box35051_9_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_run8.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398))).map Grid.toRows)
private def box35051_9_gram67_run16 : Option (Grid 11) := box35051_9_gram67_run16Rows.map Grid.ofRows
private theorem box35051_9_gram67_run16_eq : (box35051_9_gram67_run8.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398)) = box35051_9_gram67_run16 := by decide +kernel

private def box35051_9_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_run16.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190))).map Grid.toRows)
private def box35051_9_gram67_run24 : Option (Grid 11) := box35051_9_gram67_run24Rows.map Grid.ofRows
private theorem box35051_9_gram67_run24_eq : (box35051_9_gram67_run16.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190)) = box35051_9_gram67_run24 := by decide +kernel

private def box35051_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_run24.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195))).map Grid.toRows)
private def box35051_9_gram67_run32 : Option (Grid 11) := box35051_9_gram67_run32Rows.map Grid.ofRows
private theorem box35051_9_gram67_run32_eq : (box35051_9_gram67_run24.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195)) = box35051_9_gram67_run32 := by decide +kernel

private def box35051_9_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_run32.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398))).map Grid.toRows)
private def box35051_9_gram67_run40 : Option (Grid 11) := box35051_9_gram67_run40Rows.map Grid.ofRows
private theorem box35051_9_gram67_run40_eq : (box35051_9_gram67_run32.bind (run row35051Orientation.signs 8 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398)) = box35051_9_gram67_run40 := by decide +kernel

private def box35051_9_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_run40.bind (run row35051Orientation.signs 7 0x63a953a961a9a39842a7a195a095))).map Grid.toRows)
private def box35051_9_gram67_run48 : Option (Grid 11) := box35051_9_gram67_run48Rows.map Grid.ofRows
private theorem box35051_9_gram67_run48_eq : (box35051_9_gram67_run40.bind (run row35051Orientation.signs 7 0x63a953a961a9a39842a7a195a095)) = box35051_9_gram67_run48 := by decide +kernel

private theorem box35051_9_gram67_run : box35051_9_gram53_right.bind (run row35051Orientation.signs 55 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685a365a398a6958695a985859360535091) = box35051_9_gram67_run48 :=
  run_from_eq row35051Orientation.signs 8 47 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685a365a398a6958695a985859360535091 box35051_9_gram67_run0_eq (run_from_eq row35051Orientation.signs 8 39 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685 box35051_9_gram67_run8_eq (run_from_eq row35051Orientation.signs 8 31 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398 box35051_9_gram67_run16_eq (run_from_eq row35051Orientation.signs 8 23 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190 box35051_9_gram67_run24_eq (run_from_eq row35051Orientation.signs 8 15 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195 box35051_9_gram67_run32_eq (run_from_eq row35051Orientation.signs 8 7 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398 box35051_9_gram67_run40_eq (box35051_9_gram67_run48_eq))))))

private def box35051_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram67_run48 0 0 1 9 (66146910467620) false).map Grid.toRows)
private def box35051_9_gram67_left : Option (Grid 11) := box35051_9_gram67_leftRows.map Grid.ofRows
private theorem box35051_9_gram67_left_eq : splitChild? row35051Orientation.signs box35051_9_gram67_run48 0 0 1 9 (66146910467620) false = box35051_9_gram67_left := by decide +kernel

private def box35051_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram67_run48 0 0 1 9 (66146910467620) true).map Grid.toRows)
private def box35051_9_gram67_right : Option (Grid 11) := box35051_9_gram67_rightRows.map Grid.ofRows
private theorem box35051_9_gram67_right_eq : splitChild? row35051Orientation.signs box35051_9_gram67_run48 0 0 1 9 (66146910467620) true = box35051_9_gram67_right := by decide +kernel

private def box35051_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_left.bind (run row35051Orientation.signs 8 0x42a7a274a493a9834263a4914391645154903250a2305210))).map Grid.toRows)
private def box35051_9_gram68_run0 : Option (Grid 11) := box35051_9_gram68_run0Rows.map Grid.ofRows
private theorem box35051_9_gram68_run0_eq : (box35051_9_gram67_left.bind (run row35051Orientation.signs 8 0x42a7a274a493a9834263a4914391645154903250a2305210)) = box35051_9_gram68_run0 := by decide +kernel

private def box35051_9_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram68_run0.bind (run row35051Orientation.signs 4 0x42a7a274a493a983))).map Grid.toRows)
private def box35051_9_gram68_run8 : Option (Grid 11) := box35051_9_gram68_run8Rows.map Grid.ofRows
private theorem box35051_9_gram68_run8_eq : (box35051_9_gram68_run0.bind (run row35051Orientation.signs 4 0x42a7a274a493a983)) = box35051_9_gram68_run8 := by decide +kernel

private theorem box35051_9_gram68_run : box35051_9_gram67_left.bind (run row35051Orientation.signs 12 0x42a7a274a493a9834263a4914391645154903250a2305210) = box35051_9_gram68_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x42a7a274a493a9834263a4914391645154903250a2305210 box35051_9_gram68_run0_eq (box35051_9_gram68_run8_eq)

def box35051_9_gram68 : Tree 11 := .close 12 0x42a7a274a493a9834263a4914391645154903250a2305210
private theorem box35051_9_gram68_checked : box35051_9_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram68_run (by decide +kernel)

private def box35051_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram67_right.bind (run row35051Orientation.signs 4 0xa19591a3a1939531))).map Grid.toRows)
private def box35051_9_gram69_run0 : Option (Grid 11) := box35051_9_gram69_run0Rows.map Grid.ofRows
private theorem box35051_9_gram69_run0_eq : (box35051_9_gram67_right.bind (run row35051Orientation.signs 4 0xa19591a3a1939531)) = box35051_9_gram69_run0 := by decide +kernel

private theorem box35051_9_gram69_run : box35051_9_gram67_right.bind (run row35051Orientation.signs 4 0xa19591a3a1939531) = box35051_9_gram69_run0 :=
  box35051_9_gram69_run0_eq

def box35051_9_gram69 : Tree 11 := .close 4 0xa19591a3a1939531
private theorem box35051_9_gram69_checked : box35051_9_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram69_run (by decide +kernel)

def box35051_9_gram67 : Tree 11 := .split 55 0x63a953a961a9a39842a7a195a09591a3a983a65390535031a23053a9a398a395a195a095a983a481a398a395a195a983a398a395a983a395a965a653a190a398a095a965a653a398a965a653a398a965a653a398a983a398a065a983a685a365a398a6958695a985859360535091 1 9 (66146910467620) box35051_9_gram68 box35051_9_gram69
private theorem box35051_9_gram67_checked : box35051_9_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram67_run box35051_9_gram67_left_eq box35051_9_gram67_right_eq box35051_9_gram68_checked box35051_9_gram69_checked

def box35051_9_gram53 : Tree 11 := .split 0 0x0 5 9 (-51470738109038) box35051_9_gram54 box35051_9_gram67
private theorem box35051_9_gram53_checked : box35051_9_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram53_run box35051_9_gram53_left_eq box35051_9_gram53_right_eq box35051_9_gram54_checked box35051_9_gram67_checked

private def box35051_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram52_right.bind (run row35051Orientation.signs 1 0x4381))).map Grid.toRows)
private def box35051_9_gram70_run0 : Option (Grid 11) := box35051_9_gram70_run0Rows.map Grid.ofRows
private theorem box35051_9_gram70_run0_eq : (box35051_9_gram52_right.bind (run row35051Orientation.signs 1 0x4381)) = box35051_9_gram70_run0 := by decide +kernel

private theorem box35051_9_gram70_run : box35051_9_gram52_right.bind (run row35051Orientation.signs 1 0x4381) = box35051_9_gram70_run0 :=
  box35051_9_gram70_run0_eq

private def box35051_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram70_run0 0 0 5 9 (-51470738109038) false).map Grid.toRows)
private def box35051_9_gram70_left : Option (Grid 11) := box35051_9_gram70_leftRows.map Grid.ofRows
private theorem box35051_9_gram70_left_eq : splitChild? row35051Orientation.signs box35051_9_gram70_run0 0 0 5 9 (-51470738109038) false = box35051_9_gram70_left := by decide +kernel

private def box35051_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram70_run0 0 0 5 9 (-51470738109038) true).map Grid.toRows)
private def box35051_9_gram70_right : Option (Grid 11) := box35051_9_gram70_rightRows.map Grid.ofRows
private theorem box35051_9_gram70_right_eq : splitChild? row35051Orientation.signs box35051_9_gram70_run0 0 0 5 9 (-51470738109038) true = box35051_9_gram70_right := by decide +kernel

private def box35051_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram70_left.bind (run row35051Orientation.signs 1 0x9153))).map Grid.toRows)
private def box35051_9_gram71_run0 : Option (Grid 11) := box35051_9_gram71_run0Rows.map Grid.ofRows
private theorem box35051_9_gram71_run0_eq : (box35051_9_gram70_left.bind (run row35051Orientation.signs 1 0x9153)) = box35051_9_gram71_run0 := by decide +kernel

private theorem box35051_9_gram71_run : box35051_9_gram70_left.bind (run row35051Orientation.signs 1 0x9153) = box35051_9_gram71_run0 :=
  box35051_9_gram71_run0_eq

private def box35051_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram71_run0 0 0 1 9 (152341934490725) false).map Grid.toRows)
private def box35051_9_gram71_left : Option (Grid 11) := box35051_9_gram71_leftRows.map Grid.ofRows
private theorem box35051_9_gram71_left_eq : splitChild? row35051Orientation.signs box35051_9_gram71_run0 0 0 1 9 (152341934490725) false = box35051_9_gram71_left := by decide +kernel

private def box35051_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram71_run0 0 0 1 9 (152341934490725) true).map Grid.toRows)
private def box35051_9_gram71_right : Option (Grid 11) := box35051_9_gram71_rightRows.map Grid.ofRows
private theorem box35051_9_gram71_right_eq : splitChild? row35051Orientation.signs box35051_9_gram71_run0 0 0 1 9 (152341934490725) true = box35051_9_gram71_right := by decide +kernel

private def box35051_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram71_left.bind (run row35051Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box35051_9_gram72_run0 : Option (Grid 11) := box35051_9_gram72_run0Rows.map Grid.ofRows
private theorem box35051_9_gram72_run0_eq : (box35051_9_gram71_left.bind (run row35051Orientation.signs 4 0x4031438181934391)) = box35051_9_gram72_run0 := by decide +kernel

private theorem box35051_9_gram72_run : box35051_9_gram71_left.bind (run row35051Orientation.signs 4 0x4031438181934391) = box35051_9_gram72_run0 :=
  box35051_9_gram72_run0_eq

private def box35051_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram72_run0 0 0 5 9 (-75978345855916) false).map Grid.toRows)
private def box35051_9_gram72_left : Option (Grid 11) := box35051_9_gram72_leftRows.map Grid.ofRows
private theorem box35051_9_gram72_left_eq : splitChild? row35051Orientation.signs box35051_9_gram72_run0 0 0 5 9 (-75978345855916) false = box35051_9_gram72_left := by decide +kernel

private def box35051_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram72_run0 0 0 5 9 (-75978345855916) true).map Grid.toRows)
private def box35051_9_gram72_right : Option (Grid 11) := box35051_9_gram72_rightRows.map Grid.ofRows
private theorem box35051_9_gram72_right_eq : splitChild? row35051Orientation.signs box35051_9_gram72_run0 0 0 5 9 (-75978345855916) true = box35051_9_gram72_right := by decide +kernel

private def box35051_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram72_left.bind (run row35051Orientation.signs 6 0xa051a193a398a98585935091))).map Grid.toRows)
private def box35051_9_gram73_run0 : Option (Grid 11) := box35051_9_gram73_run0Rows.map Grid.ofRows
private theorem box35051_9_gram73_run0_eq : (box35051_9_gram72_left.bind (run row35051Orientation.signs 6 0xa051a193a398a98585935091)) = box35051_9_gram73_run0 := by decide +kernel

private theorem box35051_9_gram73_run : box35051_9_gram72_left.bind (run row35051Orientation.signs 6 0xa051a193a398a98585935091) = box35051_9_gram73_run0 :=
  box35051_9_gram73_run0_eq

private def box35051_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram73_run0 0 0 1 9 (133455553564823) false).map Grid.toRows)
private def box35051_9_gram73_left : Option (Grid 11) := box35051_9_gram73_leftRows.map Grid.ofRows
private theorem box35051_9_gram73_left_eq : splitChild? row35051Orientation.signs box35051_9_gram73_run0 0 0 1 9 (133455553564823) false = box35051_9_gram73_left := by decide +kernel

private def box35051_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram73_run0 0 0 1 9 (133455553564823) true).map Grid.toRows)
private def box35051_9_gram73_right : Option (Grid 11) := box35051_9_gram73_rightRows.map Grid.ofRows
private theorem box35051_9_gram73_right_eq : splitChild? row35051Orientation.signs box35051_9_gram73_run0 0 0 1 9 (133455553564823) true = box35051_9_gram73_right := by decide +kernel

private def box35051_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram73_left.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a6955490a980a09584938043439150919031))).map Grid.toRows)
private def box35051_9_gram74_run0 : Option (Grid 11) := box35051_9_gram74_run0Rows.map Grid.ofRows
private theorem box35051_9_gram74_run0_eq : (box35051_9_gram73_left.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a6955490a980a09584938043439150919031)) = box35051_9_gram74_run0 := by decide +kernel

private def box35051_9_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram74_run0.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a695))).map Grid.toRows)
private def box35051_9_gram74_run8 : Option (Grid 11) := box35051_9_gram74_run8Rows.map Grid.ofRows
private theorem box35051_9_gram74_run8_eq : (box35051_9_gram74_run0.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a695)) = box35051_9_gram74_run8 := by decide +kernel

private theorem box35051_9_gram74_run : box35051_9_gram73_left.bind (run row35051Orientation.signs 16 0x52635243324042a7a263a480a398a6955490a980a09584938043439150919031) = box35051_9_gram74_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x52635243324042a7a263a480a398a6955490a980a09584938043439150919031 box35051_9_gram74_run0_eq (box35051_9_gram74_run8_eq)

def box35051_9_gram74 : Tree 11 := .close 16 0x52635243324042a7a263a480a398a6955490a980a09584938043439150919031
private theorem box35051_9_gram74_checked : box35051_9_gram74.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram74_run (by decide +kernel)

private def box35051_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram73_right.bind (run row35051Orientation.signs 8 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a095609560948193645380435491439150919031))).map Grid.toRows)
private def box35051_9_gram75_run0 : Option (Grid 11) := box35051_9_gram75_run0Rows.map Grid.ofRows
private theorem box35051_9_gram75_run0_eq : (box35051_9_gram73_right.bind (run row35051Orientation.signs 8 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a095609560948193645380435491439150919031)) = box35051_9_gram75_run0 := by decide +kernel

private def box35051_9_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram75_run0.bind (run row35051Orientation.signs 8 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a0956095))).map Grid.toRows)
private def box35051_9_gram75_run8 : Option (Grid 11) := box35051_9_gram75_run8Rows.map Grid.ofRows
private theorem box35051_9_gram75_run8_eq : (box35051_9_gram75_run0.bind (run row35051Orientation.signs 8 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a0956095)) = box35051_9_gram75_run8 := by decide +kernel

private def box35051_9_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram75_run8.bind (run row35051Orientation.signs 8 0x42505240542042a7a2959265a2745263425340815341))).map Grid.toRows)
private def box35051_9_gram75_run16 : Option (Grid 11) := box35051_9_gram75_run16Rows.map Grid.ofRows
private theorem box35051_9_gram75_run16_eq : (box35051_9_gram75_run8.bind (run row35051Orientation.signs 8 0x42505240542042a7a2959265a2745263425340815341)) = box35051_9_gram75_run16 := by decide +kernel

private def box35051_9_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram75_run16.bind (run row35051Orientation.signs 3 0x425052405420))).map Grid.toRows)
private def box35051_9_gram75_run24 : Option (Grid 11) := box35051_9_gram75_run24Rows.map Grid.ofRows
private theorem box35051_9_gram75_run24_eq : (box35051_9_gram75_run16.bind (run row35051Orientation.signs 3 0x425052405420)) = box35051_9_gram75_run24 := by decide +kernel

private theorem box35051_9_gram75_run : box35051_9_gram73_right.bind (run row35051Orientation.signs 27 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a095609560948193645380435491439150919031) = box35051_9_gram75_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a095609560948193645380435491439150919031 box35051_9_gram75_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a0956095 box35051_9_gram75_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x42505240542042a7a2959265a2745263425340815341 box35051_9_gram75_run16_eq (box35051_9_gram75_run24_eq)))

def box35051_9_gram75 : Tree 11 := .close 27 0x42505240542042a7a2959265a27452634253408153418031a4908490a98052605210a095609560948193645380435491439150919031
private theorem box35051_9_gram75_checked : box35051_9_gram75.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram75_run (by decide +kernel)

def box35051_9_gram73 : Tree 11 := .split 6 0xa051a193a398a98585935091 1 9 (133455553564823) box35051_9_gram74 box35051_9_gram75
private theorem box35051_9_gram73_checked : box35051_9_gram73.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram73_run box35051_9_gram73_left_eq box35051_9_gram73_right_eq box35051_9_gram74_checked box35051_9_gram75_checked

private def box35051_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram72_right.bind (run row35051Orientation.signs 8 0xa193a398a983a398a395a983a083a398a395a9858593))).map Grid.toRows)
private def box35051_9_gram76_run0 : Option (Grid 11) := box35051_9_gram76_run0Rows.map Grid.ofRows
private theorem box35051_9_gram76_run0_eq : (box35051_9_gram72_right.bind (run row35051Orientation.signs 8 0xa193a398a983a398a395a983a083a398a395a9858593)) = box35051_9_gram76_run0 := by decide +kernel

private def box35051_9_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram76_run0.bind (run row35051Orientation.signs 3 0xa193a398a983))).map Grid.toRows)
private def box35051_9_gram76_run8 : Option (Grid 11) := box35051_9_gram76_run8Rows.map Grid.ofRows
private theorem box35051_9_gram76_run8_eq : (box35051_9_gram76_run0.bind (run row35051Orientation.signs 3 0xa193a398a983)) = box35051_9_gram76_run8 := by decide +kernel

private theorem box35051_9_gram76_run : box35051_9_gram72_right.bind (run row35051Orientation.signs 11 0xa193a398a983a398a395a983a083a398a395a9858593) = box35051_9_gram76_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0xa193a398a983a398a395a983a083a398a395a9858593 box35051_9_gram76_run0_eq (box35051_9_gram76_run8_eq)

private def box35051_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram76_run8 0 0 1 9 (133455553564823) false).map Grid.toRows)
private def box35051_9_gram76_left : Option (Grid 11) := box35051_9_gram76_leftRows.map Grid.ofRows
private theorem box35051_9_gram76_left_eq : splitChild? row35051Orientation.signs box35051_9_gram76_run8 0 0 1 9 (133455553564823) false = box35051_9_gram76_left := by decide +kernel

private def box35051_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram76_run8 0 0 1 9 (133455553564823) true).map Grid.toRows)
private def box35051_9_gram76_right : Option (Grid 11) := box35051_9_gram76_rightRows.map Grid.ofRows
private theorem box35051_9_gram76_right_eq : splitChild? row35051Orientation.signs box35051_9_gram76_run8 0 0 1 9 (133455553564823) true = box35051_9_gram76_right := by decide +kernel

private def box35051_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram76_left.bind (run row35051Orientation.signs 8 0x32545263426332406420609842a78695a2636453804354914031a4905490a695a0956493a9834391a09150919031))).map Grid.toRows)
private def box35051_9_gram77_run0 : Option (Grid 11) := box35051_9_gram77_run0Rows.map Grid.ofRows
private theorem box35051_9_gram77_run0_eq : (box35051_9_gram76_left.bind (run row35051Orientation.signs 8 0x32545263426332406420609842a78695a2636453804354914031a4905490a695a0956493a9834391a09150919031)) = box35051_9_gram77_run0 := by decide +kernel

private def box35051_9_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram77_run0.bind (run row35051Orientation.signs 8 0x32545263426332406420609842a78695a2636453804354914031a4905490))).map Grid.toRows)
private def box35051_9_gram77_run8 : Option (Grid 11) := box35051_9_gram77_run8Rows.map Grid.ofRows
private theorem box35051_9_gram77_run8_eq : (box35051_9_gram77_run0.bind (run row35051Orientation.signs 8 0x32545263426332406420609842a78695a2636453804354914031a4905490)) = box35051_9_gram77_run8 := by decide +kernel

private def box35051_9_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram77_run8.bind (run row35051Orientation.signs 7 0x32545263426332406420609842a7))).map Grid.toRows)
private def box35051_9_gram77_run16 : Option (Grid 11) := box35051_9_gram77_run16Rows.map Grid.ofRows
private theorem box35051_9_gram77_run16_eq : (box35051_9_gram77_run8.bind (run row35051Orientation.signs 7 0x32545263426332406420609842a7)) = box35051_9_gram77_run16 := by decide +kernel

private theorem box35051_9_gram77_run : box35051_9_gram76_left.bind (run row35051Orientation.signs 23 0x32545263426332406420609842a78695a2636453804354914031a4905490a695a0956493a9834391a09150919031) = box35051_9_gram77_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x32545263426332406420609842a78695a2636453804354914031a4905490a695a0956493a9834391a09150919031 box35051_9_gram77_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x32545263426332406420609842a78695a2636453804354914031a4905490 box35051_9_gram77_run8_eq (box35051_9_gram77_run16_eq))

def box35051_9_gram77 : Tree 11 := .close 23 0x32545263426332406420609842a78695a2636453804354914031a4905490a695a0956493a9834391a09150919031
private theorem box35051_9_gram77_checked : box35051_9_gram77.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram77_run (by decide +kernel)

private def box35051_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram76_right.bind (run row35051Orientation.signs 8 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a095609560946493819380934391809150919031))).map Grid.toRows)
private def box35051_9_gram78_run0 : Option (Grid 11) := box35051_9_gram78_run0Rows.map Grid.ofRows
private theorem box35051_9_gram78_run0_eq : (box35051_9_gram76_right.bind (run row35051Orientation.signs 8 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a095609560946493819380934391809150919031)) = box35051_9_gram78_run0 := by decide +kernel

private def box35051_9_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram78_run0.bind (run row35051Orientation.signs 8 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a0956095))).map Grid.toRows)
private def box35051_9_gram78_run8 : Option (Grid 11) := box35051_9_gram78_run8Rows.map Grid.ofRows
private theorem box35051_9_gram78_run8_eq : (box35051_9_gram78_run0.bind (run row35051Orientation.signs 8 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a0956095)) = box35051_9_gram78_run8 := by decide +kernel

private def box35051_9_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram78_run8.bind (run row35051Orientation.signs 8 0x728182618621216087408240614082306420609842a78695a2637062))).map Grid.toRows)
private def box35051_9_gram78_run16 : Option (Grid 11) := box35051_9_gram78_run16Rows.map Grid.ofRows
private theorem box35051_9_gram78_run16_eq : (box35051_9_gram78_run8.bind (run row35051Orientation.signs 8 0x728182618621216087408240614082306420609842a78695a2637062)) = box35051_9_gram78_run16 := by decide +kernel

private def box35051_9_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram78_run16.bind (run row35051Orientation.signs 6 0x728182618621216087408240))).map Grid.toRows)
private def box35051_9_gram78_run24 : Option (Grid 11) := box35051_9_gram78_run24Rows.map Grid.ofRows
private theorem box35051_9_gram78_run24_eq : (box35051_9_gram78_run16.bind (run row35051Orientation.signs 6 0x728182618621216087408240)) = box35051_9_gram78_run24 := by decide +kernel

private theorem box35051_9_gram78_run : box35051_9_gram76_right.bind (run row35051Orientation.signs 30 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a095609560946493819380934391809150919031) = box35051_9_gram78_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a095609560946493819380934391809150919031 box35051_9_gram78_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a0956095 box35051_9_gram78_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x728182618621216087408240614082306420609842a78695a2637062 box35051_9_gram78_run16_eq (box35051_9_gram78_run24_eq)))

def box35051_9_gram78 : Tree 11 := .close 30 0x728182618621216087408240614082306420609842a78695a263706240818031a4908490a980a695a095609560946493819380934391809150919031
private theorem box35051_9_gram78_checked : box35051_9_gram78.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram78_run (by decide +kernel)

def box35051_9_gram76 : Tree 11 := .split 11 0xa193a398a983a398a395a983a083a398a395a9858593 1 9 (133455553564823) box35051_9_gram77 box35051_9_gram78
private theorem box35051_9_gram76_checked : box35051_9_gram76.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram76_run box35051_9_gram76_left_eq box35051_9_gram76_right_eq box35051_9_gram77_checked box35051_9_gram78_checked

def box35051_9_gram72 : Tree 11 := .split 4 0x4031438181934391 5 9 (-75978345855916) box35051_9_gram73 box35051_9_gram76
private theorem box35051_9_gram72_checked : box35051_9_gram72.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram72_run box35051_9_gram72_left_eq box35051_9_gram72_right_eq box35051_9_gram73_checked box35051_9_gram76_checked

private def box35051_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram71_right.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031))).map Grid.toRows)
private def box35051_9_gram79_run0 : Option (Grid 11) := box35051_9_gram79_run0Rows.map Grid.ofRows
private theorem box35051_9_gram79_run0_eq : (box35051_9_gram71_right.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031)) = box35051_9_gram79_run0 := by decide +kernel

private def box35051_9_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram79_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a9858593))).map Grid.toRows)
private def box35051_9_gram79_run8 : Option (Grid 11) := box35051_9_gram79_run8Rows.map Grid.ofRows
private theorem box35051_9_gram79_run8_eq : (box35051_9_gram79_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a9858593)) = box35051_9_gram79_run8 := by decide +kernel

private def box35051_9_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram79_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a653706243814081))).map Grid.toRows)
private def box35051_9_gram79_run16 : Option (Grid 11) := box35051_9_gram79_run16Rows.map Grid.ofRows
private theorem box35051_9_gram79_run16_eq : (box35051_9_gram79_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a653706243814081)) = box35051_9_gram79_run16 := by decide +kernel

private def box35051_9_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram79_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341))).map Grid.toRows)
private def box35051_9_gram79_run24 : Option (Grid 11) := box35051_9_gram79_run24Rows.map Grid.ofRows
private theorem box35051_9_gram79_run24_eq : (box35051_9_gram79_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341)) = box35051_9_gram79_run24 := by decide +kernel

private def box35051_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram79_run24.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a480428021808230))).map Grid.toRows)
private def box35051_9_gram79_run32 : Option (Grid 11) := box35051_9_gram79_run32Rows.map Grid.ofRows
private theorem box35051_9_gram79_run32_eq : (box35051_9_gram79_run24.bind (run row35051Orientation.signs 8 0x4320321042a7a2743261a480428021808230)) = box35051_9_gram79_run32 := by decide +kernel

private def box35051_9_gram79_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram79_run32.bind (run row35051Orientation.signs 1 0x4320))).map Grid.toRows)
private def box35051_9_gram79_run40 : Option (Grid 11) := box35051_9_gram79_run40Rows.map Grid.ofRows
private theorem box35051_9_gram79_run40_eq : (box35051_9_gram79_run32.bind (run row35051Orientation.signs 1 0x4320)) = box35051_9_gram79_run40 := by decide +kernel

private theorem box35051_9_gram79_run : box35051_9_gram71_right.bind (run row35051Orientation.signs 41 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031) = box35051_9_gram79_run40 :=
  run_from_eq row35051Orientation.signs 8 33 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031 box35051_9_gram79_run0_eq (run_from_eq row35051Orientation.signs 8 25 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a9858593 box35051_9_gram79_run8_eq (run_from_eq row35051Orientation.signs 8 17 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a653706243814081 box35051_9_gram79_run16_eq (run_from_eq row35051Orientation.signs 8 9 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341 box35051_9_gram79_run24_eq (run_from_eq row35051Orientation.signs 8 1 0x4320321042a7a2743261a480428021808230 box35051_9_gram79_run32_eq (box35051_9_gram79_run40_eq)))))

def box35051_9_gram79 : Tree 11 := .close 41 0x4320321042a7a2743261a48042802180823082a7a095a9858593a051954185415341543184908740a163a6537062438140815341803160318490a3986195a985859381938093804354914391509195319031
private theorem box35051_9_gram79_checked : box35051_9_gram79.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram79_run (by decide +kernel)

def box35051_9_gram71 : Tree 11 := .split 1 0x9153 1 9 (152341934490725) box35051_9_gram72 box35051_9_gram79
private theorem box35051_9_gram71_checked : box35051_9_gram71.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box35051_9_gram71_run box35051_9_gram71_left_eq box35051_9_gram71_right_eq box35051_9_gram72_checked box35051_9_gram79_checked

private def box35051_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram70_right.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398a983a685a365a398a6958695a9858593))).map Grid.toRows)
private def box35051_9_gram80_run0 : Option (Grid 11) := box35051_9_gram80_run0Rows.map Grid.ofRows
private theorem box35051_9_gram80_run0_eq : (box35051_9_gram70_right.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398a983a685a365a398a6958695a9858593)) = box35051_9_gram80_run0 := by decide +kernel

private def box35051_9_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram80_run0.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398))).map Grid.toRows)
private def box35051_9_gram80_run8 : Option (Grid 11) := box35051_9_gram80_run8Rows.map Grid.ofRows
private theorem box35051_9_gram80_run8_eq : (box35051_9_gram80_run0.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398)) = box35051_9_gram80_run8 := by decide +kernel

private def box35051_9_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram80_run8.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398))).map Grid.toRows)
private def box35051_9_gram80_run16 : Option (Grid 11) := box35051_9_gram80_run16Rows.map Grid.ofRows
private theorem box35051_9_gram80_run16_eq : (box35051_9_gram80_run8.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398)) = box35051_9_gram80_run16 := by decide +kernel

private def box35051_9_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram80_run16.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083))).map Grid.toRows)
private def box35051_9_gram80_run24 : Option (Grid 11) := box35051_9_gram80_run24Rows.map Grid.ofRows
private theorem box35051_9_gram80_run24_eq : (box35051_9_gram80_run16.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083)) = box35051_9_gram80_run24 := by decide +kernel

private def box35051_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram80_run24.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395))).map Grid.toRows)
private def box35051_9_gram80_run32 : Option (Grid 11) := box35051_9_gram80_run32Rows.map Grid.ofRows
private theorem box35051_9_gram80_run32_eq : (box35051_9_gram80_run24.bind (run row35051Orientation.signs 8 0x63a9a398a695a39595a3a983a398a395)) = box35051_9_gram80_run32 := by decide +kernel

private theorem box35051_9_gram80_run : box35051_9_gram70_right.bind (run row35051Orientation.signs 40 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398a983a685a365a398a6958695a9858593) = box35051_9_gram80_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398a983a685a365a398a6958695a9858593 box35051_9_gram80_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398 box35051_9_gram80_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398 box35051_9_gram80_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083 box35051_9_gram80_run24_eq (box35051_9_gram80_run32_eq))))

private def box35051_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram80_run32 0 0 1 9 (157044016060045) false).map Grid.toRows)
private def box35051_9_gram80_left : Option (Grid 11) := box35051_9_gram80_leftRows.map Grid.ofRows
private theorem box35051_9_gram80_left_eq : splitChild? row35051Orientation.signs box35051_9_gram80_run32 0 0 1 9 (157044016060045) false = box35051_9_gram80_left := by decide +kernel

private def box35051_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_9_gram80_run32 0 0 1 9 (157044016060045) true).map Grid.toRows)
private def box35051_9_gram80_right : Option (Grid 11) := box35051_9_gram80_rightRows.map Grid.ofRows
private theorem box35051_9_gram80_right_eq : splitChild? row35051Orientation.signs box35051_9_gram80_run32 0 0 1 9 (157044016060045) true = box35051_9_gram80_right := by decide +kernel

private def box35051_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram80_left.bind (run row35051Orientation.signs 8 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a561a5a493a1938193a983a263a6534391))).map Grid.toRows)
private def box35051_9_gram81_run0 : Option (Grid 11) := box35051_9_gram81_run0Rows.map Grid.ofRows
private theorem box35051_9_gram81_run0_eq : (box35051_9_gram80_left.bind (run row35051Orientation.signs 8 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a561a5a493a1938193a983a263a6534391)) = box35051_9_gram81_run0 := by decide +kernel

private def box35051_9_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram81_run0.bind (run row35051Orientation.signs 8 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a5))).map Grid.toRows)
private def box35051_9_gram81_run8 : Option (Grid 11) := box35051_9_gram81_run8Rows.map Grid.ofRows
private theorem box35051_9_gram81_run8_eq : (box35051_9_gram81_run0.bind (run row35051Orientation.signs 8 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a5)) = box35051_9_gram81_run8 := by decide +kernel

private def box35051_9_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram81_run8.bind (run row35051Orientation.signs 8 0x60515031602121306120321053a960a950a961a521848493a1938193))).map Grid.toRows)
private def box35051_9_gram81_run16 : Option (Grid 11) := box35051_9_gram81_run16Rows.map Grid.ofRows
private theorem box35051_9_gram81_run16_eq : (box35051_9_gram81_run8.bind (run row35051Orientation.signs 8 0x60515031602121306120321053a960a950a961a521848493a1938193)) = box35051_9_gram81_run16 := by decide +kernel

private def box35051_9_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram81_run16.bind (run row35051Orientation.signs 6 0x605150316021213061203210))).map Grid.toRows)
private def box35051_9_gram81_run24 : Option (Grid 11) := box35051_9_gram81_run24Rows.map Grid.ofRows
private theorem box35051_9_gram81_run24_eq : (box35051_9_gram81_run16.bind (run row35051Orientation.signs 6 0x605150316021213061203210)) = box35051_9_gram81_run24 := by decide +kernel

private theorem box35051_9_gram81_run : box35051_9_gram80_left.bind (run row35051Orientation.signs 30 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a561a5a493a1938193a983a263a6534391) = box35051_9_gram81_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a561a5a493a1938193a983a263a6534391 box35051_9_gram81_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a5 box35051_9_gram81_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x60515031602121306120321053a960a950a961a521848493a1938193 box35051_9_gram81_run16_eq (box35051_9_gram81_run24_eq)))

def box35051_9_gram81 : Tree 11 := .close 30 0x60515031602121306120321053a960a950a961a521848493a19381934391a09143818261903182a742a791a561a5a493a1938193a983a263a6534391
private theorem box35051_9_gram81_checked : box35051_9_gram81.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram80_left = true :=
  Tree.checkToFrom_close_eq box35051_9_gram81_run (by decide +kernel)

private def box35051_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram80_right.bind (run row35051Orientation.signs 8 0x3254546352636432438184905490324063a942a7a49364938193a983a263a65380434391))).map Grid.toRows)
private def box35051_9_gram82_run0 : Option (Grid 11) := box35051_9_gram82_run0Rows.map Grid.ofRows
private theorem box35051_9_gram82_run0_eq : (box35051_9_gram80_right.bind (run row35051Orientation.signs 8 0x3254546352636432438184905490324063a942a7a49364938193a983a263a65380434391)) = box35051_9_gram82_run0 := by decide +kernel

private def box35051_9_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram82_run0.bind (run row35051Orientation.signs 8 0x3254546352636432438184905490324063a942a7))).map Grid.toRows)
private def box35051_9_gram82_run8 : Option (Grid 11) := box35051_9_gram82_run8Rows.map Grid.ofRows
private theorem box35051_9_gram82_run8_eq : (box35051_9_gram82_run0.bind (run row35051Orientation.signs 8 0x3254546352636432438184905490324063a942a7)) = box35051_9_gram82_run8 := by decide +kernel

private def box35051_9_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_9_gram82_run8.bind (run row35051Orientation.signs 2 0x32545463))).map Grid.toRows)
private def box35051_9_gram82_run16 : Option (Grid 11) := box35051_9_gram82_run16Rows.map Grid.ofRows
private theorem box35051_9_gram82_run16_eq : (box35051_9_gram82_run8.bind (run row35051Orientation.signs 2 0x32545463)) = box35051_9_gram82_run16 := by decide +kernel

private theorem box35051_9_gram82_run : box35051_9_gram80_right.bind (run row35051Orientation.signs 18 0x3254546352636432438184905490324063a942a7a49364938193a983a263a65380434391) = box35051_9_gram82_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x3254546352636432438184905490324063a942a7a49364938193a983a263a65380434391 box35051_9_gram82_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x3254546352636432438184905490324063a942a7 box35051_9_gram82_run8_eq (box35051_9_gram82_run16_eq))

def box35051_9_gram82 : Tree 11 := .close 18 0x3254546352636432438184905490324063a942a7a49364938193a983a263a65380434391
private theorem box35051_9_gram82_checked : box35051_9_gram82.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram80_right = true :=
  Tree.checkToFrom_close_eq box35051_9_gram82_run (by decide +kernel)

def box35051_9_gram80 : Tree 11 := .split 40 0x63a9a398a695a39595a3a983a398a395a983a398a395a983a398a395a983a083a398a395a965a653a398a965a653a398a965a653a398a965a653a398a983a398a983a685a365a398a6958695a9858593 1 9 (157044016060045) box35051_9_gram81 box35051_9_gram82
private theorem box35051_9_gram80_checked : box35051_9_gram80.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram80_run box35051_9_gram80_left_eq box35051_9_gram80_right_eq box35051_9_gram81_checked box35051_9_gram82_checked

def box35051_9_gram70 : Tree 11 := .split 1 0x4381 5 9 (-51470738109038) box35051_9_gram71 box35051_9_gram80
private theorem box35051_9_gram70_checked : box35051_9_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram70_run box35051_9_gram70_left_eq box35051_9_gram70_right_eq box35051_9_gram71_checked box35051_9_gram80_checked

def box35051_9_gram52 : Tree 11 := .split 0 0x0 1 9 (114569172638922) box35051_9_gram53 box35051_9_gram70
private theorem box35051_9_gram52_checked : box35051_9_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_9_gram52_run box35051_9_gram52_left_eq box35051_9_gram52_right_eq box35051_9_gram53_checked box35051_9_gram70_checked

def box35051_9_gram0 : Tree 11 := .split 18 0x32102130321021303210213032102130321021303210213032102130a398918495636153 5 9 (-100485953602794) box35051_9_gram1 box35051_9_gram52
private theorem box35051_9_gram0_checked : box35051_9_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_9_start = true :=
  Tree.checkToFrom_split_eq box35051_9_gram0_run box35051_9_gram0_left_eq box35051_9_gram0_right_eq box35051_9_gram1_checked box35051_9_gram52_checked

def box35051_9 : CoherenceTree 11 := .box box35051_9_gram0

theorem box35051_9_checked : box35051_9.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (198086519524310, 198516384590305)) (t := box35051_9_gram0)
    box35051_9_start_eq box35051_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
