module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
private def box35051_10_start : Option (Grid 11) := box35051_10_startRows.map Grid.ofRows
private theorem box35051_10_start_eq : (some (angleStart row35051Pattern row35051Cuts (198516384590305, 198946249656300))) = box35051_10_start := by decide +kernel

private def box35051_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_start.bind (run row35051Orientation.signs 8 0x3210213032102130321021303210213032102130a398918495636153))).map Grid.toRows)
private def box35051_10_gram0_run0 : Option (Grid 11) := box35051_10_gram0_run0Rows.map Grid.ofRows
private theorem box35051_10_gram0_run0_eq : (box35051_10_start.bind (run row35051Orientation.signs 8 0x3210213032102130321021303210213032102130a398918495636153)) = box35051_10_gram0_run0 := by decide +kernel

private def box35051_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram0_run0.bind (run row35051Orientation.signs 6 0x321021303210213032102130))).map Grid.toRows)
private def box35051_10_gram0_run8 : Option (Grid 11) := box35051_10_gram0_run8Rows.map Grid.ofRows
private theorem box35051_10_gram0_run8_eq : (box35051_10_gram0_run0.bind (run row35051Orientation.signs 6 0x321021303210213032102130)) = box35051_10_gram0_run8 := by decide +kernel

private theorem box35051_10_gram0_run : box35051_10_start.bind (run row35051Orientation.signs 14 0x3210213032102130321021303210213032102130a398918495636153) = box35051_10_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x3210213032102130321021303210213032102130a398918495636153 box35051_10_gram0_run0_eq (box35051_10_gram0_run8_eq)

private def box35051_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram0_run8 0 0 5 9 (-100420698943219) false).map Grid.toRows)
private def box35051_10_gram0_left : Option (Grid 11) := box35051_10_gram0_leftRows.map Grid.ofRows
private theorem box35051_10_gram0_left_eq : splitChild? row35051Orientation.signs box35051_10_gram0_run8 0 0 5 9 (-100420698943219) false = box35051_10_gram0_left := by decide +kernel

private def box35051_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram0_run8 0 0 5 9 (-100420698943219) true).map Grid.toRows)
private def box35051_10_gram0_right : Option (Grid 11) := box35051_10_gram0_rightRows.map Grid.ofRows
private theorem box35051_10_gram0_right_eq : splitChild? row35051Orientation.signs box35051_10_gram0_run8 0 0 5 9 (-100420698943219) true = box35051_10_gram0_right := by decide +kernel

private def box35051_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram0_left.bind (run row35051Orientation.signs 1 0x5296))).map Grid.toRows)
private def box35051_10_gram1_run0 : Option (Grid 11) := box35051_10_gram1_run0Rows.map Grid.ofRows
private theorem box35051_10_gram1_run0_eq : (box35051_10_gram0_left.bind (run row35051Orientation.signs 1 0x5296)) = box35051_10_gram1_run0 := by decide +kernel

private theorem box35051_10_gram1_run : box35051_10_gram0_left.bind (run row35051Orientation.signs 1 0x5296) = box35051_10_gram1_run0 :=
  box35051_10_gram1_run0_eq

private def box35051_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram1_run0 0 0 1 9 (91947470896353) false).map Grid.toRows)
private def box35051_10_gram1_left : Option (Grid 11) := box35051_10_gram1_leftRows.map Grid.ofRows
private theorem box35051_10_gram1_left_eq : splitChild? row35051Orientation.signs box35051_10_gram1_run0 0 0 1 9 (91947470896353) false = box35051_10_gram1_left := by decide +kernel

private def box35051_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram1_run0 0 0 1 9 (91947470896353) true).map Grid.toRows)
private def box35051_10_gram1_right : Option (Grid 11) := box35051_10_gram1_rightRows.map Grid.ofRows
private theorem box35051_10_gram1_right_eq : splitChild? row35051Orientation.signs box35051_10_gram1_run0 0 0 1 9 (91947470896353) true = box35051_10_gram1_right := by decide +kernel

private theorem box35051_10_gram2_run : box35051_10_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram1_left

private def box35051_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram1_left 0 0 5 9 (-149683474299760) false).map Grid.toRows)
private def box35051_10_gram2_left : Option (Grid 11) := box35051_10_gram2_leftRows.map Grid.ofRows
private theorem box35051_10_gram2_left_eq : splitChild? row35051Orientation.signs box35051_10_gram1_left 0 0 5 9 (-149683474299760) false = box35051_10_gram2_left := by decide +kernel

private def box35051_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram1_left 0 0 5 9 (-149683474299760) true).map Grid.toRows)
private def box35051_10_gram2_right : Option (Grid 11) := box35051_10_gram2_rightRows.map Grid.ofRows
private theorem box35051_10_gram2_right_eq : splitChild? row35051Orientation.signs box35051_10_gram1_left 0 0 5 9 (-149683474299760) true = box35051_10_gram2_right := by decide +kernel

private def box35051_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram2_left.bind (run row35051Orientation.signs 2 0xa398a965))).map Grid.toRows)
private def box35051_10_gram3_run0 : Option (Grid 11) := box35051_10_gram3_run0Rows.map Grid.ofRows
private theorem box35051_10_gram3_run0_eq : (box35051_10_gram2_left.bind (run row35051Orientation.signs 2 0xa398a965)) = box35051_10_gram3_run0 := by decide +kernel

private theorem box35051_10_gram3_run : box35051_10_gram2_left.bind (run row35051Orientation.signs 2 0xa398a965) = box35051_10_gram3_run0 :=
  box35051_10_gram3_run0_eq

private def box35051_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram3_run0 0 0 1 9 (61794152170557) false).map Grid.toRows)
private def box35051_10_gram3_left : Option (Grid 11) := box35051_10_gram3_leftRows.map Grid.ofRows
private theorem box35051_10_gram3_left_eq : splitChild? row35051Orientation.signs box35051_10_gram3_run0 0 0 1 9 (61794152170557) false = box35051_10_gram3_left := by decide +kernel

private def box35051_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram3_run0 0 0 1 9 (61794152170557) true).map Grid.toRows)
private def box35051_10_gram3_right : Option (Grid 11) := box35051_10_gram3_rightRows.map Grid.ofRows
private theorem box35051_10_gram3_right_eq : splitChild? row35051Orientation.signs box35051_10_gram3_run0 0 0 1 9 (61794152170557) true = box35051_10_gram3_right := by decide +kernel

private def box35051_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram3_left.bind (run row35051Orientation.signs 8 0x8091918484938193a983439140319510a39891848493a98343919041))).map Grid.toRows)
private def box35051_10_gram4_run0 : Option (Grid 11) := box35051_10_gram4_run0Rows.map Grid.ofRows
private theorem box35051_10_gram4_run0_eq : (box35051_10_gram3_left.bind (run row35051Orientation.signs 8 0x8091918484938193a983439140319510a39891848493a98343919041)) = box35051_10_gram4_run0 := by decide +kernel

private def box35051_10_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram4_run0.bind (run row35051Orientation.signs 6 0x8091918484938193a9834391))).map Grid.toRows)
private def box35051_10_gram4_run8 : Option (Grid 11) := box35051_10_gram4_run8Rows.map Grid.ofRows
private theorem box35051_10_gram4_run8_eq : (box35051_10_gram4_run0.bind (run row35051Orientation.signs 6 0x8091918484938193a9834391)) = box35051_10_gram4_run8 := by decide +kernel

private theorem box35051_10_gram4_run : box35051_10_gram3_left.bind (run row35051Orientation.signs 14 0x8091918484938193a983439140319510a39891848493a98343919041) = box35051_10_gram4_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x8091918484938193a983439140319510a39891848493a98343919041 box35051_10_gram4_run0_eq (box35051_10_gram4_run8_eq)

private def box35051_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram4_run8 0 0 5 9 (-172465885056289) false).map Grid.toRows)
private def box35051_10_gram4_left : Option (Grid 11) := box35051_10_gram4_leftRows.map Grid.ofRows
private theorem box35051_10_gram4_left_eq : splitChild? row35051Orientation.signs box35051_10_gram4_run8 0 0 5 9 (-172465885056289) false = box35051_10_gram4_left := by decide +kernel

private def box35051_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram4_run8 0 0 5 9 (-172465885056289) true).map Grid.toRows)
private def box35051_10_gram4_right : Option (Grid 11) := box35051_10_gram4_rightRows.map Grid.ofRows
private theorem box35051_10_gram4_right_eq : splitChild? row35051Orientation.signs box35051_10_gram4_run8 0 0 5 9 (-172465885056289) true = box35051_10_gram4_right := by decide +kernel

private def box35051_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram4_left.bind (run row35051Orientation.signs 8 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a398539861958594735471548593a953549153915091))).map Grid.toRows)
private def box35051_10_gram5_run0 : Option (Grid 11) := box35051_10_gram5_run0Rows.map Grid.ofRows
private theorem box35051_10_gram5_run0_eq : (box35051_10_gram4_left.bind (run row35051Orientation.signs 8 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a398539861958594735471548593a953549153915091)) = box35051_10_gram5_run0 := by decide +kernel

private def box35051_10_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram5_run0.bind (run row35051Orientation.signs 8 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a39853986195))).map Grid.toRows)
private def box35051_10_gram5_run8 : Option (Grid 11) := box35051_10_gram5_run8Rows.map Grid.ofRows
private theorem box35051_10_gram5_run8_eq : (box35051_10_gram5_run0.bind (run row35051Orientation.signs 8 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a39853986195)) = box35051_10_gram5_run8 := by decide +kernel

private def box35051_10_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram5_run8.bind (run row35051Orientation.signs 8 0x42909280924082408230423042a732a7a386735475a3a263))).map Grid.toRows)
private def box35051_10_gram5_run16 : Option (Grid 11) := box35051_10_gram5_run16Rows.map Grid.ofRows
private theorem box35051_10_gram5_run16_eq : (box35051_10_gram5_run8.bind (run row35051Orientation.signs 8 0x42909280924082408230423042a732a7a386735475a3a263)) = box35051_10_gram5_run16 := by decide +kernel

private def box35051_10_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram5_run16.bind (run row35051Orientation.signs 4 0x4290928092408240))).map Grid.toRows)
private def box35051_10_gram5_run24 : Option (Grid 11) := box35051_10_gram5_run24Rows.map Grid.ofRows
private theorem box35051_10_gram5_run24_eq : (box35051_10_gram5_run16.bind (run row35051Orientation.signs 4 0x4290928092408240)) = box35051_10_gram5_run24 := by decide +kernel

private theorem box35051_10_gram5_run : box35051_10_gram4_left.bind (run row35051Orientation.signs 28 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a398539861958594735471548593a953549153915091) = box35051_10_gram5_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a398539861958594735471548593a953549153915091 box35051_10_gram5_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a39853986195 box35051_10_gram5_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x42909280924082408230423042a732a7a386735475a3a263 box35051_10_gram5_run16_eq (box35051_10_gram5_run24_eq)))

def box35051_10_gram5 : Tree 11 := .close 28 0x42909280924082408230423042a732a7a386735475a3a263a653a453869173417590a398539861958594735471548593a953549153915091
private theorem box35051_10_gram5_checked : box35051_10_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram5_run (by decide +kernel)

private theorem box35051_10_gram6_run : box35051_10_gram4_right.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram4_right :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram4_right

private def box35051_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram4_right 0 0 1 9 (47998775626105) false).map Grid.toRows)
private def box35051_10_gram6_left : Option (Grid 11) := box35051_10_gram6_leftRows.map Grid.ofRows
private theorem box35051_10_gram6_left_eq : splitChild? row35051Orientation.signs box35051_10_gram4_right 0 0 1 9 (47998775626105) false = box35051_10_gram6_left := by decide +kernel

private def box35051_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram4_right 0 0 1 9 (47998775626105) true).map Grid.toRows)
private def box35051_10_gram6_right : Option (Grid 11) := box35051_10_gram6_rightRows.map Grid.ofRows
private theorem box35051_10_gram6_right_eq : splitChild? row35051Orientation.signs box35051_10_gram4_right 0 0 1 9 (47998775626105) true = box35051_10_gram6_right := by decide +kernel

private def box35051_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram6_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a19861958094849381939143869143918091403186956195859481949184849143919041))).map Grid.toRows)
private def box35051_10_gram7_run0 : Option (Grid 11) := box35051_10_gram7_run0Rows.map Grid.ofRows
private theorem box35051_10_gram7_run0_eq : (box35051_10_gram6_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a19861958094849381939143869143918091403186956195859481949184849143919041)) = box35051_10_gram7_run0 := by decide +kernel

private def box35051_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram7_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a198619580948493819391438691439180914031))).map Grid.toRows)
private def box35051_10_gram7_run8 : Option (Grid 11) := box35051_10_gram7_run8Rows.map Grid.ofRows
private theorem box35051_10_gram7_run8_eq : (box35051_10_gram7_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a198619580948493819391438691439180914031)) = box35051_10_gram7_run8 := by decide +kernel

private def box35051_10_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram7_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a1986195))).map Grid.toRows)
private def box35051_10_gram7_run16 : Option (Grid 11) := box35051_10_gram7_run16Rows.map Grid.ofRows
private theorem box35051_10_gram7_run16_eq : (box35051_10_gram7_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a1986195)) = box35051_10_gram7_run16 := by decide +kernel

private def box35051_10_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram7_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691))).map Grid.toRows)
private def box35051_10_gram7_run24 : Option (Grid 11) := box35051_10_gram7_run24Rows.map Grid.ofRows
private theorem box35051_10_gram7_run24_eq : (box35051_10_gram7_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691)) = box35051_10_gram7_run24 := by decide +kernel

private def box35051_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram7_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261))).map Grid.toRows)
private def box35051_10_gram7_run32 : Option (Grid 11) := box35051_10_gram7_run32Rows.map Grid.ofRows
private theorem box35051_10_gram7_run32_eq : (box35051_10_gram7_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429281824042a7a263a6538261)) = box35051_10_gram7_run32 := by decide +kernel

private def box35051_10_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram7_run32.bind (run row35051Orientation.signs 2 0xa0747092))).map Grid.toRows)
private def box35051_10_gram7_run40 : Option (Grid 11) := box35051_10_gram7_run40Rows.map Grid.ofRows
private theorem box35051_10_gram7_run40_eq : (box35051_10_gram7_run32.bind (run row35051Orientation.signs 2 0xa0747092)) = box35051_10_gram7_run40 := by decide +kernel

private theorem box35051_10_gram7_run : box35051_10_gram6_left.bind (run row35051Orientation.signs 42 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a19861958094849381939143869143918091403186956195859481949184849143919041) = box35051_10_gram7_run40 :=
  run_from_eq row35051Orientation.signs 8 34 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a19861958094849381939143869143918091403186956195859481949184849143919041 box35051_10_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 26 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a198619580948493819391438691439180914031 box35051_10_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 18 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a1986195 box35051_10_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 10 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691 box35051_10_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 2 0xa0747092a08297429281824042a7a263a6538261 box35051_10_gram7_run32_eq (box35051_10_gram7_run40_eq)))))

def box35051_10_gram7 : Tree 11 := .close 42 0xa0747092a08297429281824042a7a263a6538261a480428032802180a386a083a6538691a09180918261804121808230a19861958094849381939143869143918091403186956195859481949184849143919041
private theorem box35051_10_gram7_checked : box35051_10_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram7_run (by decide +kernel)

private def box35051_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram6_right.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a653826121807062869184918091826140318230869561958594609481936453549143919031))).map Grid.toRows)
private def box35051_10_gram8_run0 : Option (Grid 11) := box35051_10_gram8_run0Rows.map Grid.ofRows
private theorem box35051_10_gram8_run0_eq : (box35051_10_gram6_right.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a653826121807062869184918091826140318230869561958594609481936453549143919031)) = box35051_10_gram8_run0 := by decide +kernel

private def box35051_10_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram8_run0.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a6538261218070628691849180918261403182308695))).map Grid.toRows)
private def box35051_10_gram8_run8 : Option (Grid 11) := box35051_10_gram8_run8Rows.map Grid.ofRows
private theorem box35051_10_gram8_run8_eq : (box35051_10_gram8_run0.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a6538261218070628691849180918261403182308695)) = box35051_10_gram8_run8 := by decide +kernel

private def box35051_10_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram8_run8.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a65382612180))).map Grid.toRows)
private def box35051_10_gram8_run16 : Option (Grid 11) := box35051_10_gram8_run16Rows.map Grid.ofRows
private theorem box35051_10_gram8_run16_eq : (box35051_10_gram8_run8.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a65382612180)) = box35051_10_gram8_run16 := by decide +kernel

private def box35051_10_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram8_run16.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180))).map Grid.toRows)
private def box35051_10_gram8_run24 : Option (Grid 11) := box35051_10_gram8_run24Rows.map Grid.ofRows
private theorem box35051_10_gram8_run24_eq : (box35051_10_gram8_run16.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180)) = box35051_10_gram8_run24 := by decide +kernel

private def box35051_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram8_run24.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7))).map Grid.toRows)
private def box35051_10_gram8_run32 : Option (Grid 11) := box35051_10_gram8_run32Rows.map Grid.ofRows
private theorem box35051_10_gram8_run32_eq : (box35051_10_gram8_run24.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092974292814281862121909280824042a7)) = box35051_10_gram8_run32 := by decide +kernel

private def box35051_10_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram8_run32.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092))).map Grid.toRows)
private def box35051_10_gram8_run40 : Option (Grid 11) := box35051_10_gram8_run40Rows.map Grid.ofRows
private theorem box35051_10_gram8_run40_eq : (box35051_10_gram8_run32.bind (run row35051Orientation.signs 8 0x705475a370927341719097409240a3867092)) = box35051_10_gram8_run40 := by decide +kernel

private def box35051_10_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram8_run40.bind (run row35051Orientation.signs 1 0x7054))).map Grid.toRows)
private def box35051_10_gram8_run48 : Option (Grid 11) := box35051_10_gram8_run48Rows.map Grid.ofRows
private theorem box35051_10_gram8_run48_eq : (box35051_10_gram8_run40.bind (run row35051Orientation.signs 1 0x7054)) = box35051_10_gram8_run48 := by decide +kernel

private theorem box35051_10_gram8_run : box35051_10_gram6_right.bind (run row35051Orientation.signs 49 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a653826121807062869184918091826140318230869561958594609481936453549143919031) = box35051_10_gram8_run48 :=
  run_from_eq row35051Orientation.signs 8 41 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a653826121807062869184918091826140318230869561958594609481936453549143919031 box35051_10_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 33 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a6538261218070628691849180918261403182308695 box35051_10_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 25 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a65382612180 box35051_10_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 17 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180 box35051_10_gram8_run24_eq (run_from_eq row35051Orientation.signs 8 9 0x705475a370927341719097409240a3867092974292814281862121909280824042a7 box35051_10_gram8_run32_eq (run_from_eq row35051Orientation.signs 8 1 0x705475a370927341719097409240a3867092 box35051_10_gram8_run40_eq (box35051_10_gram8_run48_eq))))))

def box35051_10_gram8 : Tree 11 := .close 49 0x705475a370927341719097409240a3867092974292814281862121909280824042a7a263a653a4533210a386a65382612180a386a65382612180a386a653826121807062869184918091826140318230869561958594609481936453549143919031
private theorem box35051_10_gram8_checked : box35051_10_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram8_run (by decide +kernel)

def box35051_10_gram6 : Tree 11 := .split 0 0x0 1 9 (47998775626105) box35051_10_gram7 box35051_10_gram8
private theorem box35051_10_gram6_checked : box35051_10_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram6_run box35051_10_gram6_left_eq box35051_10_gram6_right_eq box35051_10_gram7_checked box35051_10_gram8_checked

def box35051_10_gram4 : Tree 11 := .split 14 0x8091918484938193a983439140319510a39891848493a98343919041 5 9 (-172465885056289) box35051_10_gram5 box35051_10_gram6
private theorem box35051_10_gram4_checked : box35051_10_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram4_run box35051_10_gram4_left_eq box35051_10_gram4_right_eq box35051_10_gram5_checked box35051_10_gram6_checked

private def box35051_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram3_right.bind (run row35051Orientation.signs 8 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a3988695619571548193a98385915491439190319510))).map Grid.toRows)
private def box35051_10_gram9_run0 : Option (Grid 11) := box35051_10_gram9_run0Rows.map Grid.ofRows
private theorem box35051_10_gram9_run0_eq : (box35051_10_gram3_right.bind (run row35051Orientation.signs 8 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a3988695619571548193a98385915491439190319510)) = box35051_10_gram9_run0 := by decide +kernel

private def box35051_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram9_run0.bind (run row35051Orientation.signs 8 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a39886956195))).map Grid.toRows)
private def box35051_10_gram9_run8 : Option (Grid 11) := box35051_10_gram9_run8Rows.map Grid.ofRows
private theorem box35051_10_gram9_run8_eq : (box35051_10_gram9_run0.bind (run row35051Orientation.signs 8 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a39886956195)) = box35051_10_gram9_run8 := by decide +kernel

private def box35051_10_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram9_run8.bind (run row35051Orientation.signs 8 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195))).map Grid.toRows)
private def box35051_10_gram9_run16 : Option (Grid 11) := box35051_10_gram9_run16Rows.map Grid.ofRows
private theorem box35051_10_gram9_run16_eq : (box35051_10_gram9_run8.bind (run row35051Orientation.signs 8 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195)) = box35051_10_gram9_run16 := by decide +kernel

private def box35051_10_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram9_run16.bind (run row35051Orientation.signs 6 0x3210a386a6538261216082a7))).map Grid.toRows)
private def box35051_10_gram9_run24 : Option (Grid 11) := box35051_10_gram9_run24Rows.map Grid.ofRows
private theorem box35051_10_gram9_run24_eq : (box35051_10_gram9_run16.bind (run row35051Orientation.signs 6 0x3210a386a6538261216082a7)) = box35051_10_gram9_run24 := by decide +kernel

private theorem box35051_10_gram9_run : box35051_10_gram3_right.bind (run row35051Orientation.signs 30 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a3988695619571548193a98385915491439190319510) = box35051_10_gram9_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a3988695619571548193a98385915491439190319510 box35051_10_gram9_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a39886956195 box35051_10_gram9_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195 box35051_10_gram9_run16_eq (box35051_10_gram9_run24_eq)))

private def box35051_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram9_run24 0 0 1 9 (76870811533455) false).map Grid.toRows)
private def box35051_10_gram9_left : Option (Grid 11) := box35051_10_gram9_leftRows.map Grid.ofRows
private theorem box35051_10_gram9_left_eq : splitChild? row35051Orientation.signs box35051_10_gram9_run24 0 0 1 9 (76870811533455) false = box35051_10_gram9_left := by decide +kernel

private def box35051_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram9_run24 0 0 1 9 (76870811533455) true).map Grid.toRows)
private def box35051_10_gram9_right : Option (Grid 11) := box35051_10_gram9_rightRows.map Grid.ofRows
private theorem box35051_10_gram9_right_eq : splitChild? row35051Orientation.signs box35051_10_gram9_run24 0 0 1 9 (76870811533455) true = box35051_10_gram9_right := by decide +kernel

private def box35051_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram9_left.bind (run row35051Orientation.signs 8 0x42a7a453a25342919281219092808240524042a7a386a2635263a653a453869184914391809150919031))).map Grid.toRows)
private def box35051_10_gram10_run0 : Option (Grid 11) := box35051_10_gram10_run0Rows.map Grid.ofRows
private theorem box35051_10_gram10_run0_eq : (box35051_10_gram9_left.bind (run row35051Orientation.signs 8 0x42a7a453a25342919281219092808240524042a7a386a2635263a653a453869184914391809150919031)) = box35051_10_gram10_run0 := by decide +kernel

private def box35051_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram10_run0.bind (run row35051Orientation.signs 8 0x42a7a453a25342919281219092808240524042a7a386a2635263))).map Grid.toRows)
private def box35051_10_gram10_run8 : Option (Grid 11) := box35051_10_gram10_run8Rows.map Grid.ofRows
private theorem box35051_10_gram10_run8_eq : (box35051_10_gram10_run0.bind (run row35051Orientation.signs 8 0x42a7a453a25342919281219092808240524042a7a386a2635263)) = box35051_10_gram10_run8 := by decide +kernel

private def box35051_10_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram10_run8.bind (run row35051Orientation.signs 5 0x42a7a453a25342919281))).map Grid.toRows)
private def box35051_10_gram10_run16 : Option (Grid 11) := box35051_10_gram10_run16Rows.map Grid.ofRows
private theorem box35051_10_gram10_run16_eq : (box35051_10_gram10_run8.bind (run row35051Orientation.signs 5 0x42a7a453a25342919281)) = box35051_10_gram10_run16 := by decide +kernel

private theorem box35051_10_gram10_run : box35051_10_gram9_left.bind (run row35051Orientation.signs 21 0x42a7a453a25342919281219092808240524042a7a386a2635263a653a453869184914391809150919031) = box35051_10_gram10_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x42a7a453a25342919281219092808240524042a7a386a2635263a653a453869184914391809150919031 box35051_10_gram10_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x42a7a453a25342919281219092808240524042a7a386a2635263 box35051_10_gram10_run8_eq (box35051_10_gram10_run16_eq))

def box35051_10_gram10 : Tree 11 := .close 21 0x42a7a453a25342919281219092808240524042a7a386a2635263a653a453869184914391809150919031
private theorem box35051_10_gram10_checked : box35051_10_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram10_run (by decide +kernel)

private def box35051_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram9_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_10_gram11_run0 : Option (Grid 11) := box35051_10_gram11_run0Rows.map Grid.ofRows
private theorem box35051_10_gram11_run0_eq : (box35051_10_gram9_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_10_gram11_run0 := by decide +kernel

private theorem box35051_10_gram11_run : box35051_10_gram9_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_10_gram11_run0 :=
  box35051_10_gram11_run0_eq

def box35051_10_gram11 : Tree 11 := .close 1 0x9051
private theorem box35051_10_gram11_checked : box35051_10_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram11_run (by decide +kernel)

def box35051_10_gram9 : Tree 11 := .split 30 0x3210a386a6538261216082a7a3866094a263a65386916481a3866195a6538691874140319510a3988695619571548193a98385915491439190319510 1 9 (76870811533455) box35051_10_gram10 box35051_10_gram11
private theorem box35051_10_gram9_checked : box35051_10_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram9_run box35051_10_gram9_left_eq box35051_10_gram9_right_eq box35051_10_gram10_checked box35051_10_gram11_checked

def box35051_10_gram3 : Tree 11 := .split 2 0xa398a965 1 9 (61794152170557) box35051_10_gram4 box35051_10_gram9
private theorem box35051_10_gram3_checked : box35051_10_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram3_run box35051_10_gram3_left_eq box35051_10_gram3_right_eq box35051_10_gram4_checked box35051_10_gram9_checked

private theorem box35051_10_gram12_run : box35051_10_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram2_right

private def box35051_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram2_right 0 0 1 9 (61794152170557) false).map Grid.toRows)
private def box35051_10_gram12_left : Option (Grid 11) := box35051_10_gram12_leftRows.map Grid.ofRows
private theorem box35051_10_gram12_left_eq : splitChild? row35051Orientation.signs box35051_10_gram2_right 0 0 1 9 (61794152170557) false = box35051_10_gram12_left := by decide +kernel

private def box35051_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram2_right 0 0 1 9 (61794152170557) true).map Grid.toRows)
private def box35051_10_gram12_right : Option (Grid 11) := box35051_10_gram12_rightRows.map Grid.ofRows
private theorem box35051_10_gram12_right_eq : splitChild? row35051Orientation.signs box35051_10_gram2_right 0 0 1 9 (61794152170557) true = box35051_10_gram12_right := by decide +kernel

private def box35051_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram12_left.bind (run row35051Orientation.signs 8 0x804150414031819391848593a0838491549143918091853191848493819343919041))).map Grid.toRows)
private def box35051_10_gram13_run0 : Option (Grid 11) := box35051_10_gram13_run0Rows.map Grid.ofRows
private theorem box35051_10_gram13_run0_eq : (box35051_10_gram12_left.bind (run row35051Orientation.signs 8 0x804150414031819391848593a0838491549143918091853191848493819343919041)) = box35051_10_gram13_run0 := by decide +kernel

private def box35051_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram13_run0.bind (run row35051Orientation.signs 8 0x804150414031819391848593a08384915491))).map Grid.toRows)
private def box35051_10_gram13_run8 : Option (Grid 11) := box35051_10_gram13_run8Rows.map Grid.ofRows
private theorem box35051_10_gram13_run8_eq : (box35051_10_gram13_run0.bind (run row35051Orientation.signs 8 0x804150414031819391848593a08384915491)) = box35051_10_gram13_run8 := by decide +kernel

private def box35051_10_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram13_run8.bind (run row35051Orientation.signs 1 0x8041))).map Grid.toRows)
private def box35051_10_gram13_run16 : Option (Grid 11) := box35051_10_gram13_run16Rows.map Grid.ofRows
private theorem box35051_10_gram13_run16_eq : (box35051_10_gram13_run8.bind (run row35051Orientation.signs 1 0x8041)) = box35051_10_gram13_run16 := by decide +kernel

private theorem box35051_10_gram13_run : box35051_10_gram12_left.bind (run row35051Orientation.signs 17 0x804150414031819391848593a0838491549143918091853191848493819343919041) = box35051_10_gram13_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x804150414031819391848593a0838491549143918091853191848493819343919041 box35051_10_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x804150414031819391848593a08384915491 box35051_10_gram13_run8_eq (box35051_10_gram13_run16_eq))

private def box35051_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram13_run16 0 0 5 9 (-125052086621490) false).map Grid.toRows)
private def box35051_10_gram13_left : Option (Grid 11) := box35051_10_gram13_leftRows.map Grid.ofRows
private theorem box35051_10_gram13_left_eq : splitChild? row35051Orientation.signs box35051_10_gram13_run16 0 0 5 9 (-125052086621490) false = box35051_10_gram13_left := by decide +kernel

private def box35051_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram13_run16 0 0 5 9 (-125052086621490) true).map Grid.toRows)
private def box35051_10_gram13_right : Option (Grid 11) := box35051_10_gram13_rightRows.map Grid.ofRows
private theorem box35051_10_gram13_right_eq : splitChild? row35051Orientation.signs box35051_10_gram13_run16 0 0 5 9 (-125052086621490) true = box35051_10_gram13_right := by decide +kernel

private theorem box35051_10_gram14_run : box35051_10_gram13_left.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram13_left :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram13_left

private def box35051_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram13_left 0 0 1 9 (47998775626105) false).map Grid.toRows)
private def box35051_10_gram14_left : Option (Grid 11) := box35051_10_gram14_leftRows.map Grid.ofRows
private theorem box35051_10_gram14_left_eq : splitChild? row35051Orientation.signs box35051_10_gram13_left 0 0 1 9 (47998775626105) false = box35051_10_gram14_left := by decide +kernel

private def box35051_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram13_left 0 0 1 9 (47998775626105) true).map Grid.toRows)
private def box35051_10_gram14_right : Option (Grid 11) := box35051_10_gram14_rightRows.map Grid.ofRows
private theorem box35051_10_gram14_right_eq : splitChild? row35051Orientation.signs box35051_10_gram13_left 0 0 1 9 (47998775626105) true = box35051_10_gram14_right := by decide +kernel

private def box35051_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram14_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a386a6958695a095a985859354935263539180915091918484938193914343919041))).map Grid.toRows)
private def box35051_10_gram15_run0 : Option (Grid 11) := box35051_10_gram15_run0Rows.map Grid.ofRows
private theorem box35051_10_gram15_run0_eq : (box35051_10_gram14_left.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a386a6958695a095a985859354935263539180915091918484938193914343919041)) = box35051_10_gram15_run0 := by decide +kernel

private def box35051_10_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram15_run0.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a386a6958695a095a9858593549352635391))).map Grid.toRows)
private def box35051_10_gram15_run8 : Option (Grid 11) := box35051_10_gram15_run8Rows.map Grid.ofRows
private theorem box35051_10_gram15_run8_eq : (box35051_10_gram15_run0.bind (run row35051Orientation.signs 8 0x42a7a263a48042503250a386a6958695a095a9858593549352635391)) = box35051_10_gram15_run8 := by decide +kernel

private def box35051_10_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram15_run8.bind (run row35051Orientation.signs 6 0x42a7a263a48042503250a386))).map Grid.toRows)
private def box35051_10_gram15_run16 : Option (Grid 11) := box35051_10_gram15_run16Rows.map Grid.ofRows
private theorem box35051_10_gram15_run16_eq : (box35051_10_gram15_run8.bind (run row35051Orientation.signs 6 0x42a7a263a48042503250a386)) = box35051_10_gram15_run16 := by decide +kernel

private theorem box35051_10_gram15_run : box35051_10_gram14_left.bind (run row35051Orientation.signs 22 0x42a7a263a48042503250a386a6958695a095a985859354935263539180915091918484938193914343919041) = box35051_10_gram15_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x42a7a263a48042503250a386a6958695a095a985859354935263539180915091918484938193914343919041 box35051_10_gram15_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x42a7a263a48042503250a386a6958695a095a9858593549352635391 box35051_10_gram15_run8_eq (box35051_10_gram15_run16_eq))

def box35051_10_gram15 : Tree 11 := .close 22 0x42a7a263a48042503250a386a6958695a095a985859354935263539180915091918484938193914343919041
private theorem box35051_10_gram15_checked : box35051_10_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram15_run (by decide +kernel)

private def box35051_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram14_right.bind (run row35051Orientation.signs 5 0x80918230819380919031))).map Grid.toRows)
private def box35051_10_gram16_run0 : Option (Grid 11) := box35051_10_gram16_run0Rows.map Grid.ofRows
private theorem box35051_10_gram16_run0_eq : (box35051_10_gram14_right.bind (run row35051Orientation.signs 5 0x80918230819380919031)) = box35051_10_gram16_run0 := by decide +kernel

private theorem box35051_10_gram16_run : box35051_10_gram14_right.bind (run row35051Orientation.signs 5 0x80918230819380919031) = box35051_10_gram16_run0 :=
  box35051_10_gram16_run0_eq

private def box35051_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram16_run0 0 0 5 9 (-137367780460625) false).map Grid.toRows)
private def box35051_10_gram16_left : Option (Grid 11) := box35051_10_gram16_leftRows.map Grid.ofRows
private theorem box35051_10_gram16_left_eq : splitChild? row35051Orientation.signs box35051_10_gram16_run0 0 0 5 9 (-137367780460625) false = box35051_10_gram16_left := by decide +kernel

private def box35051_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram16_run0 0 0 5 9 (-137367780460625) true).map Grid.toRows)
private def box35051_10_gram16_right : Option (Grid 11) := box35051_10_gram16_rightRows.map Grid.ofRows
private theorem box35051_10_gram16_right_eq : splitChild? row35051Orientation.signs box35051_10_gram16_run0 0 0 5 9 (-137367780460625) true = box35051_10_gram16_right := by decide +kernel

private def box35051_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram16_left.bind (run row35051Orientation.signs 8 0x8261218082612180a65382612180a386a653826121808261a386a695869561958593))).map Grid.toRows)
private def box35051_10_gram17_run0 : Option (Grid 11) := box35051_10_gram17_run0Rows.map Grid.ofRows
private theorem box35051_10_gram17_run0_eq : (box35051_10_gram16_left.bind (run row35051Orientation.signs 8 0x8261218082612180a65382612180a386a653826121808261a386a695869561958593)) = box35051_10_gram17_run0 := by decide +kernel

private def box35051_10_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram17_run0.bind (run row35051Orientation.signs 8 0x8261218082612180a65382612180a386a653))).map Grid.toRows)
private def box35051_10_gram17_run8 : Option (Grid 11) := box35051_10_gram17_run8Rows.map Grid.ofRows
private theorem box35051_10_gram17_run8_eq : (box35051_10_gram17_run0.bind (run row35051Orientation.signs 8 0x8261218082612180a65382612180a386a653)) = box35051_10_gram17_run8 := by decide +kernel

private def box35051_10_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram17_run8.bind (run row35051Orientation.signs 1 0x8261))).map Grid.toRows)
private def box35051_10_gram17_run16 : Option (Grid 11) := box35051_10_gram17_run16Rows.map Grid.ofRows
private theorem box35051_10_gram17_run16_eq : (box35051_10_gram17_run8.bind (run row35051Orientation.signs 1 0x8261)) = box35051_10_gram17_run16 := by decide +kernel

private theorem box35051_10_gram17_run : box35051_10_gram16_left.bind (run row35051Orientation.signs 17 0x8261218082612180a65382612180a386a653826121808261a386a695869561958593) = box35051_10_gram17_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x8261218082612180a65382612180a386a653826121808261a386a695869561958593 box35051_10_gram17_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x8261218082612180a65382612180a386a653 box35051_10_gram17_run8_eq (box35051_10_gram17_run16_eq))

private def box35051_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram17_run16 0 0 1 9 (54896463898331) false).map Grid.toRows)
private def box35051_10_gram17_left : Option (Grid 11) := box35051_10_gram17_leftRows.map Grid.ofRows
private theorem box35051_10_gram17_left_eq : splitChild? row35051Orientation.signs box35051_10_gram17_run16 0 0 1 9 (54896463898331) false = box35051_10_gram17_left := by decide +kernel

private def box35051_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram17_run16 0 0 1 9 (54896463898331) true).map Grid.toRows)
private def box35051_10_gram17_right : Option (Grid 11) := box35051_10_gram17_rightRows.map Grid.ofRows
private theorem box35051_10_gram17_right_eq : splitChild? row35051Orientation.signs box35051_10_gram17_run16 0 0 1 9 (54896463898331) true = box35051_10_gram17_right := by decide +kernel

private def box35051_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram17_left.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193a0836083869143918091826190312180))).map Grid.toRows)
private def box35051_10_gram18_run0 : Option (Grid 11) := box35051_10_gram18_run0Rows.map Grid.ofRows
private theorem box35051_10_gram18_run0_eq : (box35051_10_gram17_left.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193a0836083869143918091826190312180)) = box35051_10_gram18_run0 := by decide +kernel

private def box35051_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram18_run0.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193))).map Grid.toRows)
private def box35051_10_gram18_run8 : Option (Grid 11) := box35051_10_gram18_run8Rows.map Grid.ofRows
private theorem box35051_10_gram18_run8_eq : (box35051_10_gram18_run0.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193)) = box35051_10_gram18_run8 := by decide +kernel

private def box35051_10_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram18_run8.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491))).map Grid.toRows)
private def box35051_10_gram18_run16 : Option (Grid 11) := box35051_10_gram18_run16Rows.map Grid.ofRows
private theorem box35051_10_gram18_run16_eq : (box35051_10_gram18_run8.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491)) = box35051_10_gram18_run16 := by decide +kernel

private def box35051_10_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram18_run16.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a653))).map Grid.toRows)
private def box35051_10_gram18_run24 : Option (Grid 11) := box35051_10_gram18_run24Rows.map Grid.ofRows
private theorem box35051_10_gram18_run24_eq : (box35051_10_gram18_run16.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a653)) = box35051_10_gram18_run24 := by decide +kernel

private def box35051_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram18_run24.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621))).map Grid.toRows)
private def box35051_10_gram18_run32 : Option (Grid 11) := box35051_10_gram18_run32Rows.map Grid.ofRows
private theorem box35051_10_gram18_run32_eq : (box35051_10_gram18_run24.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621)) = box35051_10_gram18_run32 := by decide +kernel

private def box35051_10_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram18_run32.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386))).map Grid.toRows)
private def box35051_10_gram18_run40 : Option (Grid 11) := box35051_10_gram18_run40Rows.map Grid.ofRows
private theorem box35051_10_gram18_run40_eq : (box35051_10_gram18_run32.bind (run row35051Orientation.signs 8 0xa673a65376927392734192317190219097409240321042a7a386)) = box35051_10_gram18_run40 := by decide +kernel

private def box35051_10_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram18_run40.bind (run row35051Orientation.signs 5 0xa673a653769273927341))).map Grid.toRows)
private def box35051_10_gram18_run48 : Option (Grid 11) := box35051_10_gram18_run48Rows.map Grid.ofRows
private theorem box35051_10_gram18_run48_eq : (box35051_10_gram18_run40.bind (run row35051Orientation.signs 5 0xa673a653769273927341)) = box35051_10_gram18_run48 := by decide +kernel

private theorem box35051_10_gram18_run : box35051_10_gram17_left.bind (run row35051Orientation.signs 53 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193a0836083869143918091826190312180) = box35051_10_gram18_run48 :=
  run_from_eq row35051Orientation.signs 8 45 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193a0836083869143918091826190312180 box35051_10_gram18_run0_eq (run_from_eq row35051Orientation.signs 8 37 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193 box35051_10_gram18_run8_eq (run_from_eq row35051Orientation.signs 8 29 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491 box35051_10_gram18_run16_eq (run_from_eq row35051Orientation.signs 8 21 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a653 box35051_10_gram18_run24_eq (run_from_eq row35051Orientation.signs 8 13 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621 box35051_10_gram18_run32_eq (run_from_eq row35051Orientation.signs 8 5 0xa673a65376927392734192317190219097409240321042a7a386 box35051_10_gram18_run40_eq (box35051_10_gram18_run48_eq))))))

def box35051_10_gram18 : Tree 11 := .close 53 0xa673a65376927392734192317190219097409240321042a7a386a263a653709270629742928142818621219092808240321042a7a386a263a6538261a480428021803210a386a6538491a0918091826140312180a386a1868193a0836083869143918091826190312180
private theorem box35051_10_gram18_checked : box35051_10_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram18_run (by decide +kernel)

private def box35051_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram17_right.bind (run row35051Orientation.signs 8 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180a18661958193a0834391809150919031))).map Grid.toRows)
private def box35051_10_gram19_run0 : Option (Grid 11) := box35051_10_gram19_run0Rows.map Grid.ofRows
private theorem box35051_10_gram19_run0_eq : (box35051_10_gram17_right.bind (run row35051Orientation.signs 8 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180a18661958193a0834391809150919031)) = box35051_10_gram19_run0 := by decide +kernel

private def box35051_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram19_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180))).map Grid.toRows)
private def box35051_10_gram19_run8 : Option (Grid 11) := box35051_10_gram19_run8Rows.map Grid.ofRows
private theorem box35051_10_gram19_run8_eq : (box35051_10_gram19_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180)) = box35051_10_gram19_run8 := by decide +kernel

private def box35051_10_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram19_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429241429021909280824042a7a263a653a480))).map Grid.toRows)
private def box35051_10_gram19_run16 : Option (Grid 11) := box35051_10_gram19_run16Rows.map Grid.ofRows
private theorem box35051_10_gram19_run16_eq : (box35051_10_gram19_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429241429021909280824042a7a263a653a480)) = box35051_10_gram19_run16 := by decide +kernel

private def box35051_10_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram19_run16.bind (run row35051Orientation.signs 5 0xa0747092a08297429241))).map Grid.toRows)
private def box35051_10_gram19_run24 : Option (Grid 11) := box35051_10_gram19_run24Rows.map Grid.ofRows
private theorem box35051_10_gram19_run24_eq : (box35051_10_gram19_run16.bind (run row35051Orientation.signs 5 0xa0747092a08297429241)) = box35051_10_gram19_run24 := by decide +kernel

private theorem box35051_10_gram19_run : box35051_10_gram17_right.bind (run row35051Orientation.signs 29 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180a18661958193a0834391809150919031) = box35051_10_gram19_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180a18661958193a0834391809150919031 box35051_10_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 13 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180 box35051_10_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 5 0xa0747092a08297429241429021909280824042a7a263a653a480 box35051_10_gram19_run16_eq (box35051_10_gram19_run24_eq)))

def box35051_10_gram19 : Tree 11 := .close 29 0xa0747092a08297429241429021909280824042a7a263a653a4803210a386869180918261a05140312180a18661958193a0834391809150919031
private theorem box35051_10_gram19_checked : box35051_10_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram19_run (by decide +kernel)

def box35051_10_gram17 : Tree 11 := .split 17 0x8261218082612180a65382612180a386a653826121808261a386a695869561958593 1 9 (54896463898331) box35051_10_gram18 box35051_10_gram19
private theorem box35051_10_gram17_checked : box35051_10_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram17_run box35051_10_gram17_left_eq box35051_10_gram17_right_eq box35051_10_gram18_checked box35051_10_gram19_checked

private def box35051_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram16_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391))).map Grid.toRows)
private def box35051_10_gram20_run0 : Option (Grid 11) := box35051_10_gram20_run0Rows.map Grid.ofRows
private theorem box35051_10_gram20_run0_eq : (box35051_10_gram16_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391)) = box35051_10_gram20_run0 := by decide +kernel

private def box35051_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram20_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a45354915091))).map Grid.toRows)
private def box35051_10_gram20_run8 : Option (Grid 11) := box35051_10_gram20_run8Rows.map Grid.ofRows
private theorem box35051_10_gram20_run8_eq : (box35051_10_gram20_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a45354915091)) = box35051_10_gram20_run8 := by decide +kernel

private theorem box35051_10_gram20_run : box35051_10_gram16_right.bind (run row35051Orientation.signs 16 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391) = box35051_10_gram20_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391 box35051_10_gram20_run0_eq (box35051_10_gram20_run8_eq)

def box35051_10_gram20 : Tree 11 := .close 16 0x542042a7a2635263a653a453549150915031a386a69586956395859354935391
private theorem box35051_10_gram20_checked : box35051_10_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram20_run (by decide +kernel)

def box35051_10_gram16 : Tree 11 := .split 5 0x80918230819380919031 5 9 (-137367780460625) box35051_10_gram17 box35051_10_gram20
private theorem box35051_10_gram16_checked : box35051_10_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram16_run box35051_10_gram16_left_eq box35051_10_gram16_right_eq box35051_10_gram17_checked box35051_10_gram20_checked

def box35051_10_gram14 : Tree 11 := .split 0 0x0 1 9 (47998775626105) box35051_10_gram15 box35051_10_gram16
private theorem box35051_10_gram14_checked : box35051_10_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram14_run box35051_10_gram14_left_eq box35051_10_gram14_right_eq box35051_10_gram15_checked box35051_10_gram16_checked

private def box35051_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram13_right.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250a398a695a095a9855263859153915091))).map Grid.toRows)
private def box35051_10_gram21_run0 : Option (Grid 11) := box35051_10_gram21_run0Rows.map Grid.ofRows
private theorem box35051_10_gram21_run0_eq : (box35051_10_gram13_right.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250a398a695a095a9855263859153915091)) = box35051_10_gram21_run0 := by decide +kernel

private def box35051_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram21_run0.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250))).map Grid.toRows)
private def box35051_10_gram21_run8 : Option (Grid 11) := box35051_10_gram21_run8Rows.map Grid.ofRows
private theorem box35051_10_gram21_run8_eq : (box35051_10_gram21_run0.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250)) = box35051_10_gram21_run8 := by decide +kernel

private def box35051_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram21_run8.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263))).map Grid.toRows)
private def box35051_10_gram21_run16 : Option (Grid 11) := box35051_10_gram21_run16Rows.map Grid.ofRows
private theorem box35051_10_gram21_run16_eq : (box35051_10_gram21_run8.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263)) = box35051_10_gram21_run16 := by decide +kernel

private def box35051_10_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram21_run16.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a48153414250))).map Grid.toRows)
private def box35051_10_gram21_run24 : Option (Grid 11) := box35051_10_gram21_run24Rows.map Grid.ofRows
private theorem box35051_10_gram21_run24_eq : (box35051_10_gram21_run16.bind (run row35051Orientation.signs 8 0x92a5a2959265a2745263a472a981a48153414250)) = box35051_10_gram21_run24 := by decide +kernel

private def box35051_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram21_run24.bind (run row35051Orientation.signs 2 0x92a5a295))).map Grid.toRows)
private def box35051_10_gram21_run32 : Option (Grid 11) := box35051_10_gram21_run32Rows.map Grid.ofRows
private theorem box35051_10_gram21_run32_eq : (box35051_10_gram21_run24.bind (run row35051Orientation.signs 2 0x92a5a295)) = box35051_10_gram21_run32 := by decide +kernel

private theorem box35051_10_gram21_run : box35051_10_gram13_right.bind (run row35051Orientation.signs 34 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250a398a695a095a9855263859153915091) = box35051_10_gram21_run32 :=
  run_from_eq row35051Orientation.signs 8 26 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250a398a695a095a9855263859153915091 box35051_10_gram21_run0_eq (run_from_eq row35051Orientation.signs 8 18 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250 box35051_10_gram21_run8_eq (run_from_eq row35051Orientation.signs 8 10 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263 box35051_10_gram21_run16_eq (run_from_eq row35051Orientation.signs 8 2 0x92a5a2959265a2745263a472a981a48153414250 box35051_10_gram21_run24_eq (box35051_10_gram21_run32_eq))))

def box35051_10_gram21 : Tree 11 := .close 34 0x92a5a2959265a2745263a472a981a4815341425032505240542042a75296a195a985a263854150415490a190a480925042503250a398a695a095a9855263859153915091
private theorem box35051_10_gram21_checked : box35051_10_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram21_run (by decide +kernel)

def box35051_10_gram13 : Tree 11 := .split 17 0x804150414031819391848593a0838491549143918091853191848493819343919041 5 9 (-125052086621490) box35051_10_gram14 box35051_10_gram21
private theorem box35051_10_gram13_checked : box35051_10_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram13_run box35051_10_gram13_left_eq box35051_10_gram13_right_eq box35051_10_gram14_checked box35051_10_gram21_checked

private def box35051_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram12_right.bind (run row35051Orientation.signs 2 0x85318193))).map Grid.toRows)
private def box35051_10_gram22_run0 : Option (Grid 11) := box35051_10_gram22_run0Rows.map Grid.ofRows
private theorem box35051_10_gram22_run0_eq : (box35051_10_gram12_right.bind (run row35051Orientation.signs 2 0x85318193)) = box35051_10_gram22_run0 := by decide +kernel

private theorem box35051_10_gram22_run : box35051_10_gram12_right.bind (run row35051Orientation.signs 2 0x85318193) = box35051_10_gram22_run0 :=
  box35051_10_gram22_run0_eq

private def box35051_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram22_run0 0 0 5 9 (-125052086621490) false).map Grid.toRows)
private def box35051_10_gram22_left : Option (Grid 11) := box35051_10_gram22_leftRows.map Grid.ofRows
private theorem box35051_10_gram22_left_eq : splitChild? row35051Orientation.signs box35051_10_gram22_run0 0 0 5 9 (-125052086621490) false = box35051_10_gram22_left := by decide +kernel

private def box35051_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram22_run0 0 0 5 9 (-125052086621490) true).map Grid.toRows)
private def box35051_10_gram22_right : Option (Grid 11) := box35051_10_gram22_rightRows.map Grid.ofRows
private theorem box35051_10_gram22_right_eq : splitChild? row35051Orientation.signs box35051_10_gram22_run0 0 0 5 9 (-125052086621490) true = box35051_10_gram22_right := by decide +kernel

private def box35051_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram22_left.bind (run row35051Orientation.signs 1 0x6195))).map Grid.toRows)
private def box35051_10_gram23_run0 : Option (Grid 11) := box35051_10_gram23_run0Rows.map Grid.ofRows
private theorem box35051_10_gram23_run0_eq : (box35051_10_gram22_left.bind (run row35051Orientation.signs 1 0x6195)) = box35051_10_gram23_run0 := by decide +kernel

private theorem box35051_10_gram23_run : box35051_10_gram22_left.bind (run row35051Orientation.signs 1 0x6195) = box35051_10_gram23_run0 :=
  box35051_10_gram23_run0_eq

private def box35051_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram23_run0 0 0 1 9 (76870811533455) false).map Grid.toRows)
private def box35051_10_gram23_left : Option (Grid 11) := box35051_10_gram23_leftRows.map Grid.ofRows
private theorem box35051_10_gram23_left_eq : splitChild? row35051Orientation.signs box35051_10_gram23_run0 0 0 1 9 (76870811533455) false = box35051_10_gram23_left := by decide +kernel

private def box35051_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram23_run0 0 0 1 9 (76870811533455) true).map Grid.toRows)
private def box35051_10_gram23_right : Option (Grid 11) := box35051_10_gram23_rightRows.map Grid.ofRows
private theorem box35051_10_gram23_right_eq : splitChild? row35051Orientation.signs box35051_10_gram23_run0 0 0 1 9 (76870811533455) true = box35051_10_gram23_right := by decide +kernel

private def box35051_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram23_left.bind (run row35051Orientation.signs 8 0x869184918091403182308193439180919031))).map Grid.toRows)
private def box35051_10_gram24_run0 : Option (Grid 11) := box35051_10_gram24_run0Rows.map Grid.ofRows
private theorem box35051_10_gram24_run0_eq : (box35051_10_gram23_left.bind (run row35051Orientation.signs 8 0x869184918091403182308193439180919031)) = box35051_10_gram24_run0 := by decide +kernel

private def box35051_10_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram24_run0.bind (run row35051Orientation.signs 1 0x8691))).map Grid.toRows)
private def box35051_10_gram24_run8 : Option (Grid 11) := box35051_10_gram24_run8Rows.map Grid.ofRows
private theorem box35051_10_gram24_run8_eq : (box35051_10_gram24_run0.bind (run row35051Orientation.signs 1 0x8691)) = box35051_10_gram24_run8 := by decide +kernel

private theorem box35051_10_gram24_run : box35051_10_gram23_left.bind (run row35051Orientation.signs 9 0x869184918091403182308193439180919031) = box35051_10_gram24_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x869184918091403182308193439180919031 box35051_10_gram24_run0_eq (box35051_10_gram24_run8_eq)

private def box35051_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram24_run8 0 0 5 9 (-137367780460625) false).map Grid.toRows)
private def box35051_10_gram24_left : Option (Grid 11) := box35051_10_gram24_leftRows.map Grid.ofRows
private theorem box35051_10_gram24_left_eq : splitChild? row35051Orientation.signs box35051_10_gram24_run8 0 0 5 9 (-137367780460625) false = box35051_10_gram24_left := by decide +kernel

private def box35051_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram24_run8 0 0 5 9 (-137367780460625) true).map Grid.toRows)
private def box35051_10_gram24_right : Option (Grid 11) := box35051_10_gram24_rightRows.map Grid.ofRows
private theorem box35051_10_gram24_right_eq : splitChild? row35051Orientation.signs box35051_10_gram24_run8 0 0 5 9 (-137367780460625) true = box35051_10_gram24_right := by decide +kernel

private def box35051_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram24_left.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a98386918261a386a6958695619585935491))).map Grid.toRows)
private def box35051_10_gram25_run0 : Option (Grid 11) := box35051_10_gram25_run0Rows.map Grid.ofRows
private theorem box35051_10_gram25_run0_eq : (box35051_10_gram24_left.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a98386918261a386a6958695619585935491)) = box35051_10_gram25_run0 := by decide +kernel

private def box35051_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram25_run0.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a983))).map Grid.toRows)
private def box35051_10_gram25_run8 : Option (Grid 11) := box35051_10_gram25_run8Rows.map Grid.ofRows
private theorem box35051_10_gram25_run8_eq : (box35051_10_gram25_run0.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a983)) = box35051_10_gram25_run8 := by decide +kernel

private def box35051_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram25_run8.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a45382612180))).map Grid.toRows)
private def box35051_10_gram25_run16 : Option (Grid 11) := box35051_10_gram25_run16Rows.map Grid.ofRows
private theorem box35051_10_gram25_run16_eq : (box35051_10_gram25_run8.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a45382612180)) = box35051_10_gram25_run16 := by decide +kernel

private def box35051_10_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram25_run16.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280))).map Grid.toRows)
private def box35051_10_gram25_run24 : Option (Grid 11) := box35051_10_gram25_run24Rows.map Grid.ofRows
private theorem box35051_10_gram25_run24_eq : (box35051_10_gram25_run16.bind (run row35051Orientation.signs 8 0x432121909240321042a7a263a4539231423121903210928121909280)) = box35051_10_gram25_run24 := by decide +kernel

private def box35051_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram25_run24.bind (run row35051Orientation.signs 6 0x432121909240321042a7a263))).map Grid.toRows)
private def box35051_10_gram25_run32 : Option (Grid 11) := box35051_10_gram25_run32Rows.map Grid.ofRows
private theorem box35051_10_gram25_run32_eq : (box35051_10_gram25_run24.bind (run row35051Orientation.signs 6 0x432121909240321042a7a263)) = box35051_10_gram25_run32 := by decide +kernel

private theorem box35051_10_gram25_run : box35051_10_gram24_left.bind (run row35051Orientation.signs 38 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a98386918261a386a6958695619585935491) = box35051_10_gram25_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a98386918261a386a6958695619585935491 box35051_10_gram25_run0_eq (run_from_eq row35051Orientation.signs 8 22 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a983 box35051_10_gram25_run8_eq (run_from_eq row35051Orientation.signs 8 14 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a45382612180 box35051_10_gram25_run16_eq (run_from_eq row35051Orientation.signs 8 6 0x432121909240321042a7a263a4539231423121903210928121909280 box35051_10_gram25_run24_eq (box35051_10_gram25_run32_eq))))

def box35051_10_gram25 : Tree 11 := .close 38 0x432121909240321042a7a263a4539231423121903210928121909280824042a7a386a263a653a453826121803210a386a65382612180a386a695a98386918261a386a6958695619585935491
private theorem box35051_10_gram25_checked : box35051_10_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram25_run (by decide +kernel)

private def box35051_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram24_right.bind (run row35051Orientation.signs 6 0xa983a386a6958695a9858593))).map Grid.toRows)
private def box35051_10_gram26_run0 : Option (Grid 11) := box35051_10_gram26_run0Rows.map Grid.ofRows
private theorem box35051_10_gram26_run0_eq : (box35051_10_gram24_right.bind (run row35051Orientation.signs 6 0xa983a386a6958695a9858593)) = box35051_10_gram26_run0 := by decide +kernel

private theorem box35051_10_gram26_run : box35051_10_gram24_right.bind (run row35051Orientation.signs 6 0xa983a386a6958695a9858593) = box35051_10_gram26_run0 :=
  box35051_10_gram26_run0_eq

private def box35051_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram26_run0 0 0 1 9 (69332481852006) false).map Grid.toRows)
private def box35051_10_gram26_left : Option (Grid 11) := box35051_10_gram26_leftRows.map Grid.ofRows
private theorem box35051_10_gram26_left_eq : splitChild? row35051Orientation.signs box35051_10_gram26_run0 0 0 1 9 (69332481852006) false = box35051_10_gram26_left := by decide +kernel

private def box35051_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram26_run0 0 0 1 9 (69332481852006) true).map Grid.toRows)
private def box35051_10_gram26_right : Option (Grid 11) := box35051_10_gram26_rightRows.map Grid.ofRows
private theorem box35051_10_gram26_right_eq : splitChild? row35051Orientation.signs box35051_10_gram26_run0 0 0 1 9 (69332481852006) true = box35051_10_gram26_right := by decide +kernel

private def box35051_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram26_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a4535491509150314031a386639553914391))).map Grid.toRows)
private def box35051_10_gram27_run0 : Option (Grid 11) := box35051_10_gram27_run0Rows.map Grid.ofRows
private theorem box35051_10_gram27_run0_eq : (box35051_10_gram26_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a4535491509150314031a386639553914391)) = box35051_10_gram27_run0 := by decide +kernel

private def box35051_10_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram27_run0.bind (run row35051Orientation.signs 6 0x542042a7a2635263a653a453))).map Grid.toRows)
private def box35051_10_gram27_run8 : Option (Grid 11) := box35051_10_gram27_run8Rows.map Grid.ofRows
private theorem box35051_10_gram27_run8_eq : (box35051_10_gram27_run0.bind (run row35051Orientation.signs 6 0x542042a7a2635263a653a453)) = box35051_10_gram27_run8 := by decide +kernel

private theorem box35051_10_gram27_run : box35051_10_gram26_left.bind (run row35051Orientation.signs 14 0x542042a7a2635263a653a4535491509150314031a386639553914391) = box35051_10_gram27_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x542042a7a2635263a653a4535491509150314031a386639553914391 box35051_10_gram27_run0_eq (box35051_10_gram27_run8_eq)

def box35051_10_gram27 : Tree 11 := .close 14 0x542042a7a2635263a653a4535491509150314031a386639553914391
private theorem box35051_10_gram27_checked : box35051_10_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram27_run (by decide +kernel)

private def box35051_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram26_right.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031))).map Grid.toRows)
private def box35051_10_gram28_run0 : Option (Grid 11) := box35051_10_gram28_run0Rows.map Grid.ofRows
private theorem box35051_10_gram28_run0_eq : (box35051_10_gram26_right.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031)) = box35051_10_gram28_run0 := by decide +kernel

private def box35051_10_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram28_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a186))).map Grid.toRows)
private def box35051_10_gram28_run8 : Option (Grid 11) := box35051_10_gram28_run8Rows.map Grid.ofRows
private theorem box35051_10_gram28_run8_eq : (box35051_10_gram28_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a186)) = box35051_10_gram28_run8 := by decide +kernel

private def box35051_10_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram28_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a69586918491))).map Grid.toRows)
private def box35051_10_gram28_run16 : Option (Grid 11) := box35051_10_gram28_run16Rows.map Grid.ofRows
private theorem box35051_10_gram28_run16_eq : (box35051_10_gram28_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a69586918491)) = box35051_10_gram28_run16 := by decide +kernel

private def box35051_10_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram28_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980))).map Grid.toRows)
private def box35051_10_gram28_run24 : Option (Grid 11) := box35051_10_gram28_run24Rows.map Grid.ofRows
private theorem box35051_10_gram28_run24_eq : (box35051_10_gram28_run16.bind (run row35051Orientation.signs 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980)) = box35051_10_gram28_run24 := by decide +kernel

private def box35051_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram28_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812180))).map Grid.toRows)
private def box35051_10_gram28_run32 : Option (Grid 11) := box35051_10_gram28_run32Rows.map Grid.ofRows
private theorem box35051_10_gram28_run32_eq : (box35051_10_gram28_run24.bind (run row35051Orientation.signs 8 0x32404230321042a7a263329192812180)) = box35051_10_gram28_run32 := by decide +kernel

private theorem box35051_10_gram28_run : box35051_10_gram26_right.bind (run row35051Orientation.signs 40 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031) = box35051_10_gram28_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031 box35051_10_gram28_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a186 box35051_10_gram28_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a69586918491 box35051_10_gram28_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980 box35051_10_gram28_run24_eq (box35051_10_gram28_run32_eq))))

def box35051_10_gram28 : Tree 11 := .close 40 0x32404230321042a7a26332919281218082408230321042a7a695a2638261a980a480428021803210a386a6958691849180918261a0514031a98021808230a1866195a0958193a0834391809150919031
private theorem box35051_10_gram28_checked : box35051_10_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram28_run (by decide +kernel)

def box35051_10_gram26 : Tree 11 := .split 6 0xa983a386a6958695a9858593 1 9 (69332481852006) box35051_10_gram27 box35051_10_gram28
private theorem box35051_10_gram26_checked : box35051_10_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram26_run box35051_10_gram26_left_eq box35051_10_gram26_right_eq box35051_10_gram27_checked box35051_10_gram28_checked

def box35051_10_gram24 : Tree 11 := .split 9 0x869184918091403182308193439180919031 5 9 (-137367780460625) box35051_10_gram25 box35051_10_gram26
private theorem box35051_10_gram24_checked : box35051_10_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram24_run box35051_10_gram24_left_eq box35051_10_gram24_right_eq box35051_10_gram25_checked box35051_10_gram26_checked

private def box35051_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram23_right.bind (run row35051Orientation.signs 8 0x5431403184908230849381934391809140919031))).map Grid.toRows)
private def box35051_10_gram29_run0 : Option (Grid 11) := box35051_10_gram29_run0Rows.map Grid.ofRows
private theorem box35051_10_gram29_run0_eq : (box35051_10_gram23_right.bind (run row35051Orientation.signs 8 0x5431403184908230849381934391809140919031)) = box35051_10_gram29_run0 := by decide +kernel

private def box35051_10_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram29_run0.bind (run row35051Orientation.signs 2 0x54314031))).map Grid.toRows)
private def box35051_10_gram29_run8 : Option (Grid 11) := box35051_10_gram29_run8Rows.map Grid.ofRows
private theorem box35051_10_gram29_run8_eq : (box35051_10_gram29_run0.bind (run row35051Orientation.signs 2 0x54314031)) = box35051_10_gram29_run8 := by decide +kernel

private theorem box35051_10_gram29_run : box35051_10_gram23_right.bind (run row35051Orientation.signs 10 0x5431403184908230849381934391809140919031) = box35051_10_gram29_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x5431403184908230849381934391809140919031 box35051_10_gram29_run0_eq (box35051_10_gram29_run8_eq)

private def box35051_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram29_run8 0 0 5 9 (-137367780460625) false).map Grid.toRows)
private def box35051_10_gram29_left : Option (Grid 11) := box35051_10_gram29_leftRows.map Grid.ofRows
private theorem box35051_10_gram29_left_eq : splitChild? row35051Orientation.signs box35051_10_gram29_run8 0 0 5 9 (-137367780460625) false = box35051_10_gram29_left := by decide +kernel

private def box35051_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram29_run8 0 0 5 9 (-137367780460625) true).map Grid.toRows)
private def box35051_10_gram29_right : Option (Grid 11) := box35051_10_gram29_rightRows.map Grid.ofRows
private theorem box35051_10_gram29_right_eq : splitChild? row35051Orientation.signs box35051_10_gram29_run8 0 0 5 9 (-137367780460625) true = box35051_10_gram29_right := by decide +kernel

private def box35051_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram29_left.bind (run row35051Orientation.signs 8 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a69586956195a985609471546453859154915091))).map Grid.toRows)
private def box35051_10_gram30_run0 : Option (Grid 11) := box35051_10_gram30_run0Rows.map Grid.ofRows
private theorem box35051_10_gram30_run0_eq : (box35051_10_gram29_left.bind (run row35051Orientation.signs 8 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a69586956195a985609471546453859154915091)) = box35051_10_gram30_run0 := by decide +kernel

private def box35051_10_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram30_run0.bind (run row35051Orientation.signs 8 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a6958695))).map Grid.toRows)
private def box35051_10_gram30_run8 : Option (Grid 11) := box35051_10_gram30_run8Rows.map Grid.ofRows
private theorem box35051_10_gram30_run8_eq : (box35051_10_gram30_run0.bind (run row35051Orientation.signs 8 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a6958695)) = box35051_10_gram30_run8 := by decide +kernel

private def box35051_10_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram30_run8.bind (run row35051Orientation.signs 8 0x321032a7a386a274735475a3a263a653a453869163917341))).map Grid.toRows)
private def box35051_10_gram30_run16 : Option (Grid 11) := box35051_10_gram30_run16Rows.map Grid.ofRows
private theorem box35051_10_gram30_run16_eq : (box35051_10_gram30_run8.bind (run row35051Orientation.signs 8 0x321032a7a386a274735475a3a263a653a453869163917341)) = box35051_10_gram30_run16 := by decide +kernel

private def box35051_10_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram30_run16.bind (run row35051Orientation.signs 4 0x321032a7a386a274))).map Grid.toRows)
private def box35051_10_gram30_run24 : Option (Grid 11) := box35051_10_gram30_run24Rows.map Grid.ofRows
private theorem box35051_10_gram30_run24_eq : (box35051_10_gram30_run16.bind (run row35051Orientation.signs 4 0x321032a7a386a274)) = box35051_10_gram30_run24 := by decide +kernel

private theorem box35051_10_gram30_run : box35051_10_gram29_left.bind (run row35051Orientation.signs 28 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a69586956195a985609471546453859154915091) = box35051_10_gram30_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a69586956195a985609471546453859154915091 box35051_10_gram30_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a6958695 box35051_10_gram30_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x321032a7a386a274735475a3a263a653a453869163917341 box35051_10_gram30_run16_eq (box35051_10_gram30_run24_eq)))

def box35051_10_gram30 : Tree 11 := .close 28 0x321032a7a386a274735475a3a263a653a45386916391734175902160425053105210a386a69586956195a985609471546453859154915091
private theorem box35051_10_gram30_checked : box35051_10_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram30_run (by decide +kernel)

private def box35051_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram29_right.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386a69560948691648186956195a9858593))).map Grid.toRows)
private def box35051_10_gram31_run0 : Option (Grid 11) := box35051_10_gram31_run0Rows.map Grid.ofRows
private theorem box35051_10_gram31_run0_eq : (box35051_10_gram29_right.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386a69560948691648186956195a9858593)) = box35051_10_gram31_run0 := by decide +kernel

private def box35051_10_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram31_run0.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386))).map Grid.toRows)
private def box35051_10_gram31_run8 : Option (Grid 11) := box35051_10_gram31_run8Rows.map Grid.ofRows
private theorem box35051_10_gram31_run8_eq : (box35051_10_gram31_run0.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386)) = box35051_10_gram31_run8 := by decide +kernel

private def box35051_10_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram31_run8.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a98392818261))).map Grid.toRows)
private def box35051_10_gram31_run16 : Option (Grid 11) := box35051_10_gram31_run16Rows.map Grid.ofRows
private theorem box35051_10_gram31_run16_eq : (box35051_10_gram31_run8.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a98392818261)) = box35051_10_gram31_run16 := by decide +kernel

private def box35051_10_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram31_run16.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983))).map Grid.toRows)
private def box35051_10_gram31_run24 : Option (Grid 11) := box35051_10_gram31_run24Rows.map Grid.ofRows
private theorem box35051_10_gram31_run24_eq : (box35051_10_gram31_run16.bind (run row35051Orientation.signs 8 0xa2633210928182612190928182612190928182612190a386a695a983)) = box35051_10_gram31_run24 := by decide +kernel

private def box35051_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram31_run24.bind (run row35051Orientation.signs 6 0xa26332109281826121909281))).map Grid.toRows)
private def box35051_10_gram31_run32 : Option (Grid 11) := box35051_10_gram31_run32Rows.map Grid.ofRows
private theorem box35051_10_gram31_run32_eq : (box35051_10_gram31_run24.bind (run row35051Orientation.signs 6 0xa26332109281826121909281)) = box35051_10_gram31_run32 := by decide +kernel

private theorem box35051_10_gram31_run : box35051_10_gram29_right.bind (run row35051Orientation.signs 38 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386a69560948691648186956195a9858593) = box35051_10_gram31_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386a69560948691648186956195a9858593 box35051_10_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 22 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386 box35051_10_gram31_run8_eq (run_from_eq row35051Orientation.signs 8 14 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a98392818261 box35051_10_gram31_run16_eq (run_from_eq row35051Orientation.signs 8 6 0xa2633210928182612190928182612190928182612190a386a695a983 box35051_10_gram31_run24_eq (box35051_10_gram31_run32_eq))))

private def box35051_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram31_run32 0 0 1 9 (84409141214904) false).map Grid.toRows)
private def box35051_10_gram31_left : Option (Grid 11) := box35051_10_gram31_leftRows.map Grid.ofRows
private theorem box35051_10_gram31_left_eq : splitChild? row35051Orientation.signs box35051_10_gram31_run32 0 0 1 9 (84409141214904) false = box35051_10_gram31_left := by decide +kernel

private def box35051_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram31_run32 0 0 1 9 (84409141214904) true).map Grid.toRows)
private def box35051_10_gram31_right : Option (Grid 11) := box35051_10_gram31_rightRows.map Grid.ofRows
private theorem box35051_10_gram31_right_eq : splitChild? row35051Orientation.signs box35051_10_gram31_run32 0 0 1 9 (84409141214904) true = box35051_10_gram31_right := by decide +kernel

private def box35051_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram31_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a45354314231219092808240321042a7a3868493a4538691549143918091409190312190))).map Grid.toRows)
private def box35051_10_gram32_run0 : Option (Grid 11) := box35051_10_gram32_run0Rows.map Grid.ofRows
private theorem box35051_10_gram32_run0_eq : (box35051_10_gram31_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a45354314231219092808240321042a7a3868493a4538691549143918091409190312190)) = box35051_10_gram32_run0 := by decide +kernel

private def box35051_10_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram32_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a45354314231219092808240321042a7a3868493))).map Grid.toRows)
private def box35051_10_gram32_run8 : Option (Grid 11) := box35051_10_gram32_run8Rows.map Grid.ofRows
private theorem box35051_10_gram32_run8_eq : (box35051_10_gram32_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a45354314231219092808240321042a7a3868493)) = box35051_10_gram32_run8 := by decide +kernel

private def box35051_10_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram32_run8.bind (run row35051Orientation.signs 5 0x42a7a263a653a4535431))).map Grid.toRows)
private def box35051_10_gram32_run16 : Option (Grid 11) := box35051_10_gram32_run16Rows.map Grid.ofRows
private theorem box35051_10_gram32_run16_eq : (box35051_10_gram32_run8.bind (run row35051Orientation.signs 5 0x42a7a263a653a4535431)) = box35051_10_gram32_run16 := by decide +kernel

private theorem box35051_10_gram32_run : box35051_10_gram31_left.bind (run row35051Orientation.signs 21 0x42a7a263a653a45354314231219092808240321042a7a3868493a4538691549143918091409190312190) = box35051_10_gram32_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x42a7a263a653a45354314231219092808240321042a7a3868493a4538691549143918091409190312190 box35051_10_gram32_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x42a7a263a653a45354314231219092808240321042a7a3868493 box35051_10_gram32_run8_eq (box35051_10_gram32_run16_eq))

def box35051_10_gram32 : Tree 11 := .close 21 0x42a7a263a653a45354314231219092808240321042a7a3868493a4538691549143918091409190312190
private theorem box35051_10_gram32_checked : box35051_10_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram32_run (by decide +kernel)

private def box35051_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram31_right.bind (run row35051Orientation.signs 8 0xa074a0547092a47297429281a051543192314231403121909280824042a7a186a453849154914391809150919031))).map Grid.toRows)
private def box35051_10_gram33_run0 : Option (Grid 11) := box35051_10_gram33_run0Rows.map Grid.ofRows
private theorem box35051_10_gram33_run0_eq : (box35051_10_gram31_right.bind (run row35051Orientation.signs 8 0xa074a0547092a47297429281a051543192314231403121909280824042a7a186a453849154914391809150919031)) = box35051_10_gram33_run0 := by decide +kernel

private def box35051_10_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram33_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a47297429281a051543192314231403121909280824042a7))).map Grid.toRows)
private def box35051_10_gram33_run8 : Option (Grid 11) := box35051_10_gram33_run8Rows.map Grid.ofRows
private theorem box35051_10_gram33_run8_eq : (box35051_10_gram33_run0.bind (run row35051Orientation.signs 8 0xa074a0547092a47297429281a051543192314231403121909280824042a7)) = box35051_10_gram33_run8 := by decide +kernel

private def box35051_10_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram33_run8.bind (run row35051Orientation.signs 7 0xa074a0547092a47297429281a051))).map Grid.toRows)
private def box35051_10_gram33_run16 : Option (Grid 11) := box35051_10_gram33_run16Rows.map Grid.ofRows
private theorem box35051_10_gram33_run16_eq : (box35051_10_gram33_run8.bind (run row35051Orientation.signs 7 0xa074a0547092a47297429281a051)) = box35051_10_gram33_run16 := by decide +kernel

private theorem box35051_10_gram33_run : box35051_10_gram31_right.bind (run row35051Orientation.signs 23 0xa074a0547092a47297429281a051543192314231403121909280824042a7a186a453849154914391809150919031) = box35051_10_gram33_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0xa074a0547092a47297429281a051543192314231403121909280824042a7a186a453849154914391809150919031 box35051_10_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 7 0xa074a0547092a47297429281a051543192314231403121909280824042a7 box35051_10_gram33_run8_eq (box35051_10_gram33_run16_eq))

def box35051_10_gram33 : Tree 11 := .close 23 0xa074a0547092a47297429281a051543192314231403121909280824042a7a186a453849154914391809150919031
private theorem box35051_10_gram33_checked : box35051_10_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram33_run (by decide +kernel)

def box35051_10_gram31 : Tree 11 := .split 38 0xa2633210928182612190928182612190928182612190a386a695a983928182612190a386a695a983928182612190928182612180826121606120a386a69560948691648186956195a9858593 1 9 (84409141214904) box35051_10_gram32 box35051_10_gram33
private theorem box35051_10_gram31_checked : box35051_10_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram31_run box35051_10_gram31_left_eq box35051_10_gram31_right_eq box35051_10_gram32_checked box35051_10_gram33_checked

def box35051_10_gram29 : Tree 11 := .split 10 0x5431403184908230849381934391809140919031 5 9 (-137367780460625) box35051_10_gram30 box35051_10_gram31
private theorem box35051_10_gram29_checked : box35051_10_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram29_run box35051_10_gram29_left_eq box35051_10_gram29_right_eq box35051_10_gram30_checked box35051_10_gram31_checked

def box35051_10_gram23 : Tree 11 := .split 1 0x6195 1 9 (76870811533455) box35051_10_gram24 box35051_10_gram29
private theorem box35051_10_gram23_checked : box35051_10_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram23_run box35051_10_gram23_left_eq box35051_10_gram23_right_eq box35051_10_gram24_checked box35051_10_gram29_checked

private def box35051_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram22_right.bind (run row35051Orientation.signs 1 0x8593))).map Grid.toRows)
private def box35051_10_gram34_run0 : Option (Grid 11) := box35051_10_gram34_run0Rows.map Grid.ofRows
private theorem box35051_10_gram34_run0_eq : (box35051_10_gram22_right.bind (run row35051Orientation.signs 1 0x8593)) = box35051_10_gram34_run0 := by decide +kernel

private theorem box35051_10_gram34_run : box35051_10_gram22_right.bind (run row35051Orientation.signs 1 0x8593) = box35051_10_gram34_run0 :=
  box35051_10_gram34_run0_eq

private def box35051_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram34_run0 0 0 1 9 (76870811533455) false).map Grid.toRows)
private def box35051_10_gram34_left : Option (Grid 11) := box35051_10_gram34_leftRows.map Grid.ofRows
private theorem box35051_10_gram34_left_eq : splitChild? row35051Orientation.signs box35051_10_gram34_run0 0 0 1 9 (76870811533455) false = box35051_10_gram34_left := by decide +kernel

private def box35051_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram34_run0 0 0 1 9 (76870811533455) true).map Grid.toRows)
private def box35051_10_gram34_right : Option (Grid 11) := box35051_10_gram34_rightRows.map Grid.ofRows
private theorem box35051_10_gram34_right_eq : splitChild? row35051Orientation.signs box35051_10_gram34_run0 0 0 1 9 (76870811533455) true = box35051_10_gram34_right := by decide +kernel

private def box35051_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram34_left.bind (run row35051Orientation.signs 8 0x542042a75296a2635490a48092503250a398a695a095a985a08352638591809150919031))).map Grid.toRows)
private def box35051_10_gram35_run0 : Option (Grid 11) := box35051_10_gram35_run0Rows.map Grid.ofRows
private theorem box35051_10_gram35_run0_eq : (box35051_10_gram34_left.bind (run row35051Orientation.signs 8 0x542042a75296a2635490a48092503250a398a695a095a985a08352638591809150919031)) = box35051_10_gram35_run0 := by decide +kernel

private def box35051_10_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram35_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635490a48092503250a398a695))).map Grid.toRows)
private def box35051_10_gram35_run8 : Option (Grid 11) := box35051_10_gram35_run8Rows.map Grid.ofRows
private theorem box35051_10_gram35_run8_eq : (box35051_10_gram35_run0.bind (run row35051Orientation.signs 8 0x542042a75296a2635490a48092503250a398a695)) = box35051_10_gram35_run8 := by decide +kernel

private def box35051_10_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram35_run8.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_10_gram35_run16 : Option (Grid 11) := box35051_10_gram35_run16Rows.map Grid.ofRows
private theorem box35051_10_gram35_run16_eq : (box35051_10_gram35_run8.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_10_gram35_run16 := by decide +kernel

private theorem box35051_10_gram35_run : box35051_10_gram34_left.bind (run row35051Orientation.signs 18 0x542042a75296a2635490a48092503250a398a695a095a985a08352638591809150919031) = box35051_10_gram35_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x542042a75296a2635490a48092503250a398a695a095a985a08352638591809150919031 box35051_10_gram35_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x542042a75296a2635490a48092503250a398a695 box35051_10_gram35_run8_eq (box35051_10_gram35_run16_eq))

def box35051_10_gram35 : Tree 11 := .close 18 0x542042a75296a2635490a48092503250a398a695a095a985a08352638591809150919031
private theorem box35051_10_gram35_checked : box35051_10_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram35_run (by decide +kernel)

private def box35051_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram34_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031))).map Grid.toRows)
private def box35051_10_gram36_run0 : Option (Grid 11) := box35051_10_gram36_run0Rows.map Grid.ofRows
private theorem box35051_10_gram36_run0_eq : (box35051_10_gram34_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031)) = box35051_10_gram36_run0 := by decide +kernel

private theorem box35051_10_gram36_run : box35051_10_gram34_right.bind (run row35051Orientation.signs 6 0x40318193a083439180919031) = box35051_10_gram36_run0 :=
  box35051_10_gram36_run0_eq

private def box35051_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram36_run0 0 0 5 9 (-112736392782355) false).map Grid.toRows)
private def box35051_10_gram36_left : Option (Grid 11) := box35051_10_gram36_leftRows.map Grid.ofRows
private theorem box35051_10_gram36_left_eq : splitChild? row35051Orientation.signs box35051_10_gram36_run0 0 0 5 9 (-112736392782355) false = box35051_10_gram36_left := by decide +kernel

private def box35051_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram36_run0 0 0 5 9 (-112736392782355) true).map Grid.toRows)
private def box35051_10_gram36_right : Option (Grid 11) := box35051_10_gram36_rightRows.map Grid.ofRows
private theorem box35051_10_gram36_right_eq : splitChild? row35051Orientation.signs box35051_10_gram36_run0 0 0 5 9 (-112736392782355) true = box35051_10_gram36_right := by decide +kernel

private def box35051_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram36_left.bind (run row35051Orientation.signs 2 0x8695a985))).map Grid.toRows)
private def box35051_10_gram37_run0 : Option (Grid 11) := box35051_10_gram37_run0Rows.map Grid.ofRows
private theorem box35051_10_gram37_run0_eq : (box35051_10_gram36_left.bind (run row35051Orientation.signs 2 0x8695a985)) = box35051_10_gram37_run0 := by decide +kernel

private theorem box35051_10_gram37_run : box35051_10_gram36_left.bind (run row35051Orientation.signs 2 0x8695a985) = box35051_10_gram37_run0 :=
  box35051_10_gram37_run0_eq

private def box35051_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram37_run0 0 0 1 9 (84409141214904) false).map Grid.toRows)
private def box35051_10_gram37_left : Option (Grid 11) := box35051_10_gram37_leftRows.map Grid.ofRows
private theorem box35051_10_gram37_left_eq : splitChild? row35051Orientation.signs box35051_10_gram37_run0 0 0 1 9 (84409141214904) false = box35051_10_gram37_left := by decide +kernel

private def box35051_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram37_run0 0 0 1 9 (84409141214904) true).map Grid.toRows)
private def box35051_10_gram37_right : Option (Grid 11) := box35051_10_gram37_rightRows.map Grid.ofRows
private theorem box35051_10_gram37_right_eq : splitChild? row35051Orientation.signs box35051_10_gram37_run0 0 0 1 9 (84409141214904) true = box35051_10_gram37_right := by decide +kernel

private def box35051_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram37_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a0955491809150919031))).map Grid.toRows)
private def box35051_10_gram38_run0 : Option (Grid 11) := box35051_10_gram38_run0Rows.map Grid.ofRows
private theorem box35051_10_gram38_run0_eq : (box35051_10_gram37_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a0955491809150919031)) = box35051_10_gram38_run0 := by decide +kernel

private def box35051_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram38_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a274a980))).map Grid.toRows)
private def box35051_10_gram38_run8 : Option (Grid 11) := box35051_10_gram38_run8Rows.map Grid.ofRows
private theorem box35051_10_gram38_run8_eq : (box35051_10_gram38_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a274a980)) = box35051_10_gram38_run8 := by decide +kernel

private theorem box35051_10_gram38_run : box35051_10_gram37_left.bind (run row35051Orientation.signs 13 0x42a7a296a695a274a980a48092504250a0955491809150919031) = box35051_10_gram38_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x42a7a296a695a274a980a48092504250a0955491809150919031 box35051_10_gram38_run0_eq (box35051_10_gram38_run8_eq)

def box35051_10_gram38 : Tree 11 := .close 13 0x42a7a296a695a274a980a48092504250a0955491809150919031
private theorem box35051_10_gram38_checked : box35051_10_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram38_run (by decide +kernel)

private def box35051_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram37_right.bind (run row35051Orientation.signs 8 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a095609484938193645354914391809150919031))).map Grid.toRows)
private def box35051_10_gram39_run0 : Option (Grid 11) := box35051_10_gram39_run0Rows.map Grid.ofRows
private theorem box35051_10_gram39_run0_eq : (box35051_10_gram37_right.bind (run row35051Orientation.signs 8 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a095609484938193645354914391809150919031)) = box35051_10_gram39_run0 := by decide +kernel

private def box35051_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram39_run0.bind (run row35051Orientation.signs 8 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a0956094))).map Grid.toRows)
private def box35051_10_gram39_run8 : Option (Grid 11) := box35051_10_gram39_run8Rows.map Grid.ofRows
private theorem box35051_10_gram39_run8_eq : (box35051_10_gram39_run0.bind (run row35051Orientation.signs 8 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a0956094)) = box35051_10_gram39_run8 := by decide +kernel

private def box35051_10_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram39_run8.bind (run row35051Orientation.signs 8 0x842042a7a26382618490a48082303210a386a695a095))).map Grid.toRows)
private def box35051_10_gram39_run16 : Option (Grid 11) := box35051_10_gram39_run16Rows.map Grid.ofRows
private theorem box35051_10_gram39_run16_eq : (box35051_10_gram39_run8.bind (run row35051Orientation.signs 8 0x842042a7a26382618490a48082303210a386a695a095)) = box35051_10_gram39_run16 := by decide +kernel

private def box35051_10_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram39_run16.bind (run row35051Orientation.signs 3 0x842042a7a263))).map Grid.toRows)
private def box35051_10_gram39_run24 : Option (Grid 11) := box35051_10_gram39_run24Rows.map Grid.ofRows
private theorem box35051_10_gram39_run24_eq : (box35051_10_gram39_run16.bind (run row35051Orientation.signs 3 0x842042a7a263)) = box35051_10_gram39_run24 := by decide +kernel

private theorem box35051_10_gram39_run : box35051_10_gram37_right.bind (run row35051Orientation.signs 27 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a095609484938193645354914391809150919031) = box35051_10_gram39_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a095609484938193645354914391809150919031 box35051_10_gram39_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a0956094 box35051_10_gram39_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x842042a7a26382618490a48082303210a386a695a095 box35051_10_gram39_run16_eq (box35051_10_gram39_run24_eq)))

def box35051_10_gram39 : Tree 11 := .close 27 0x842042a7a26382618490a48082303210a386a695a09580914031a980216061206195a095609484938193645354914391809150919031
private theorem box35051_10_gram39_checked : box35051_10_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram39_run (by decide +kernel)

def box35051_10_gram37 : Tree 11 := .split 2 0x8695a985 1 9 (84409141214904) box35051_10_gram38 box35051_10_gram39
private theorem box35051_10_gram37_checked : box35051_10_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram37_run box35051_10_gram37_left_eq box35051_10_gram37_right_eq box35051_10_gram38_checked box35051_10_gram39_checked

private def box35051_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram36_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a9855263859150915490))).map Grid.toRows)
private def box35051_10_gram40_run0 : Option (Grid 11) := box35051_10_gram40_run0Rows.map Grid.ofRows
private theorem box35051_10_gram40_run0_eq : (box35051_10_gram36_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a9855263859150915490)) = box35051_10_gram40_run0 := by decide +kernel

private def box35051_10_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram40_run0.bind (run row35051Orientation.signs 6 0x42a7a296a695a274a980a480))).map Grid.toRows)
private def box35051_10_gram40_run8 : Option (Grid 11) := box35051_10_gram40_run8Rows.map Grid.ofRows
private theorem box35051_10_gram40_run8_eq : (box35051_10_gram40_run0.bind (run row35051Orientation.signs 6 0x42a7a296a695a274a980a480)) = box35051_10_gram40_run8 := by decide +kernel

private theorem box35051_10_gram40_run : box35051_10_gram36_right.bind (run row35051Orientation.signs 14 0x42a7a296a695a274a980a48092504250a095a9855263859150915490) = box35051_10_gram40_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x42a7a296a695a274a980a48092504250a095a9855263859150915490 box35051_10_gram40_run0_eq (box35051_10_gram40_run8_eq)

def box35051_10_gram40 : Tree 11 := .close 14 0x42a7a296a695a274a980a48092504250a095a9855263859150915490
private theorem box35051_10_gram40_checked : box35051_10_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram40_run (by decide +kernel)

def box35051_10_gram36 : Tree 11 := .split 6 0x40318193a083439180919031 5 9 (-112736392782355) box35051_10_gram37 box35051_10_gram40
private theorem box35051_10_gram36_checked : box35051_10_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram36_run box35051_10_gram36_left_eq box35051_10_gram36_right_eq box35051_10_gram37_checked box35051_10_gram40_checked

def box35051_10_gram34 : Tree 11 := .split 1 0x8593 1 9 (76870811533455) box35051_10_gram35 box35051_10_gram36
private theorem box35051_10_gram34_checked : box35051_10_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram34_run box35051_10_gram34_left_eq box35051_10_gram34_right_eq box35051_10_gram35_checked box35051_10_gram36_checked

def box35051_10_gram22 : Tree 11 := .split 2 0x85318193 5 9 (-125052086621490) box35051_10_gram23 box35051_10_gram34
private theorem box35051_10_gram22_checked : box35051_10_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram22_run box35051_10_gram22_left_eq box35051_10_gram22_right_eq box35051_10_gram23_checked box35051_10_gram34_checked

def box35051_10_gram12 : Tree 11 := .split 0 0x0 1 9 (61794152170557) box35051_10_gram13 box35051_10_gram22
private theorem box35051_10_gram12_checked : box35051_10_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram12_run box35051_10_gram12_left_eq box35051_10_gram12_right_eq box35051_10_gram13_checked box35051_10_gram22_checked

def box35051_10_gram2 : Tree 11 := .split 0 0x0 5 9 (-149683474299760) box35051_10_gram3 box35051_10_gram12
private theorem box35051_10_gram2_checked : box35051_10_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram2_run box35051_10_gram2_left_eq box35051_10_gram2_right_eq box35051_10_gram3_checked box35051_10_gram12_checked

private theorem box35051_10_gram41_run : box35051_10_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram1_right

private def box35051_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram1_right 0 0 5 9 (-132333955768466) false).map Grid.toRows)
private def box35051_10_gram41_left : Option (Grid 11) := box35051_10_gram41_leftRows.map Grid.ofRows
private theorem box35051_10_gram41_left_eq : splitChild? row35051Orientation.signs box35051_10_gram1_right 0 0 5 9 (-132333955768466) false = box35051_10_gram41_left := by decide +kernel

private def box35051_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram1_right 0 0 5 9 (-132333955768466) true).map Grid.toRows)
private def box35051_10_gram41_right : Option (Grid 11) := box35051_10_gram41_rightRows.map Grid.ofRows
private theorem box35051_10_gram41_right_eq : splitChild? row35051Orientation.signs box35051_10_gram1_right 0 0 5 9 (-132333955768466) true = box35051_10_gram41_right := by decide +kernel

private def box35051_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram41_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_10_gram42_run0 : Option (Grid 11) := box35051_10_gram42_run0Rows.map Grid.ofRows
private theorem box35051_10_gram42_run0_eq : (box35051_10_gram41_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_10_gram42_run0 := by decide +kernel

private theorem box35051_10_gram42_run : box35051_10_gram41_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_10_gram42_run0 :=
  box35051_10_gram42_run0_eq

def box35051_10_gram42 : Tree 11 := .close 1 0x9051
private theorem box35051_10_gram42_checked : box35051_10_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram42_run (by decide +kernel)

private theorem box35051_10_gram43_run : box35051_10_gram41_right.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram41_right :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram41_right

private def box35051_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram41_right 0 0 1 9 (122100789622149) false).map Grid.toRows)
private def box35051_10_gram43_left : Option (Grid 11) := box35051_10_gram43_leftRows.map Grid.ofRows
private theorem box35051_10_gram43_left_eq : splitChild? row35051Orientation.signs box35051_10_gram41_right 0 0 1 9 (122100789622149) false = box35051_10_gram43_left := by decide +kernel

private def box35051_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram41_right 0 0 1 9 (122100789622149) true).map Grid.toRows)
private def box35051_10_gram43_right : Option (Grid 11) := box35051_10_gram43_rightRows.map Grid.ofRows
private theorem box35051_10_gram43_right_eq : splitChild? row35051Orientation.signs box35051_10_gram41_right 0 0 1 9 (122100789622149) true = box35051_10_gram43_right := by decide +kernel

private def box35051_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram43_left.bind (run row35051Orientation.signs 4 0x4031819343915091))).map Grid.toRows)
private def box35051_10_gram44_run0 : Option (Grid 11) := box35051_10_gram44_run0Rows.map Grid.ofRows
private theorem box35051_10_gram44_run0_eq : (box35051_10_gram43_left.bind (run row35051Orientation.signs 4 0x4031819343915091)) = box35051_10_gram44_run0 := by decide +kernel

private theorem box35051_10_gram44_run : box35051_10_gram43_left.bind (run row35051Orientation.signs 4 0x4031819343915091) = box35051_10_gram44_run0 :=
  box35051_10_gram44_run0_eq

private def box35051_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram44_run0 0 0 5 9 (-116377327355843) false).map Grid.toRows)
private def box35051_10_gram44_left : Option (Grid 11) := box35051_10_gram44_leftRows.map Grid.ofRows
private theorem box35051_10_gram44_left_eq : splitChild? row35051Orientation.signs box35051_10_gram44_run0 0 0 5 9 (-116377327355843) false = box35051_10_gram44_left := by decide +kernel

private def box35051_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram44_run0 0 0 5 9 (-116377327355843) true).map Grid.toRows)
private def box35051_10_gram44_right : Option (Grid 11) := box35051_10_gram44_rightRows.map Grid.ofRows
private theorem box35051_10_gram44_right_eq : splitChild? row35051Orientation.signs box35051_10_gram44_run0 0 0 5 9 (-116377327355843) true = box35051_10_gram44_right := by decide +kernel

private def box35051_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram44_left.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593))).map Grid.toRows)
private def box35051_10_gram45_run0 : Option (Grid 11) := box35051_10_gram45_run0Rows.map Grid.ofRows
private theorem box35051_10_gram45_run0_eq : (box35051_10_gram44_left.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593)) = box35051_10_gram45_run0 := by decide +kernel

private theorem box35051_10_gram45_run : box35051_10_gram44_left.bind (run row35051Orientation.signs 6 0xa398a69586956195a9858593) = box35051_10_gram45_run0 :=
  box35051_10_gram45_run0_eq

private def box35051_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram45_run0 0 0 1 9 (107024130259251) false).map Grid.toRows)
private def box35051_10_gram45_left : Option (Grid 11) := box35051_10_gram45_leftRows.map Grid.ofRows
private theorem box35051_10_gram45_left_eq : splitChild? row35051Orientation.signs box35051_10_gram45_run0 0 0 1 9 (107024130259251) false = box35051_10_gram45_left := by decide +kernel

private def box35051_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram45_run0 0 0 1 9 (107024130259251) true).map Grid.toRows)
private def box35051_10_gram45_right : Option (Grid 11) := box35051_10_gram45_rightRows.map Grid.ofRows
private theorem box35051_10_gram45_right_eq : splitChild? row35051Orientation.signs box35051_10_gram45_run0 0 0 1 9 (107024130259251) true = box35051_10_gram45_right := by decide +kernel

private def box35051_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram45_left.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481a0514031a18684938193439150919031))).map Grid.toRows)
private def box35051_10_gram46_run0 : Option (Grid 11) := box35051_10_gram46_run0Rows.map Grid.ofRows
private theorem box35051_10_gram46_run0_eq : (box35051_10_gram45_left.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481a0514031a18684938193439150919031)) = box35051_10_gram46_run0 := by decide +kernel

private def box35051_10_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram46_run0.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481))).map Grid.toRows)
private def box35051_10_gram46_run8 : Option (Grid 11) := box35051_10_gram46_run8Rows.map Grid.ofRows
private theorem box35051_10_gram46_run8_eq : (box35051_10_gram46_run0.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481)) = box35051_10_gram46_run8 := by decide +kernel

private def box35051_10_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram46_run8.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261a490823061203210a386a695))).map Grid.toRows)
private def box35051_10_gram46_run16 : Option (Grid 11) := box35051_10_gram46_run16Rows.map Grid.ofRows
private theorem box35051_10_gram46_run16_eq : (box35051_10_gram46_run8.bind (run row35051Orientation.signs 8 0x32808240324042a7a2638261a490823061203210a386a695)) = box35051_10_gram46_run16 := by decide +kernel

private def box35051_10_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram46_run16.bind (run row35051Orientation.signs 4 0x32808240324042a7))).map Grid.toRows)
private def box35051_10_gram46_run24 : Option (Grid 11) := box35051_10_gram46_run24Rows.map Grid.ofRows
private theorem box35051_10_gram46_run24_eq : (box35051_10_gram46_run16.bind (run row35051Orientation.signs 4 0x32808240324042a7)) = box35051_10_gram46_run24 := by decide +kernel

private theorem box35051_10_gram46_run : box35051_10_gram45_left.bind (run row35051Orientation.signs 28 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481a0514031a18684938193439150919031) = box35051_10_gram46_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481a0514031a18684938193439150919031 box35051_10_gram46_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481 box35051_10_gram46_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x32808240324042a7a2638261a490823061203210a386a695 box35051_10_gram46_run16_eq (box35051_10_gram46_run24_eq)))

def box35051_10_gram46 : Tree 11 := .close 28 0x32808240324042a7a2638261a490823061203210a386a69560946431a98021606120609480916481a0514031a18684938193439150919031
private theorem box35051_10_gram46_checked : box35051_10_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram46_run (by decide +kernel)

private def box35051_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram45_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_10_gram47_run0 : Option (Grid 11) := box35051_10_gram47_run0Rows.map Grid.ofRows
private theorem box35051_10_gram47_run0_eq : (box35051_10_gram45_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_10_gram47_run0 := by decide +kernel

private theorem box35051_10_gram47_run : box35051_10_gram45_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_10_gram47_run0 :=
  box35051_10_gram47_run0_eq

def box35051_10_gram47 : Tree 11 := .close 1 0x9051
private theorem box35051_10_gram47_checked : box35051_10_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram47_run (by decide +kernel)

def box35051_10_gram45 : Tree 11 := .split 6 0xa398a69586956195a9858593 1 9 (107024130259251) box35051_10_gram46 box35051_10_gram47
private theorem box35051_10_gram45_checked : box35051_10_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram45_run box35051_10_gram45_left_eq box35051_10_gram45_right_eq box35051_10_gram46_checked box35051_10_gram47_checked

private def box35051_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram44_right.bind (run row35051Orientation.signs 7 0xa051a186a69586956195a9858593))).map Grid.toRows)
private def box35051_10_gram48_run0 : Option (Grid 11) := box35051_10_gram48_run0Rows.map Grid.ofRows
private theorem box35051_10_gram48_run0_eq : (box35051_10_gram44_right.bind (run row35051Orientation.signs 7 0xa051a186a69586956195a9858593)) = box35051_10_gram48_run0 := by decide +kernel

private theorem box35051_10_gram48_run : box35051_10_gram44_right.bind (run row35051Orientation.signs 7 0xa051a186a69586956195a9858593) = box35051_10_gram48_run0 :=
  box35051_10_gram48_run0_eq

private def box35051_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram48_run0 0 0 1 9 (107024130259251) false).map Grid.toRows)
private def box35051_10_gram48_left : Option (Grid 11) := box35051_10_gram48_leftRows.map Grid.ofRows
private theorem box35051_10_gram48_left_eq : splitChild? row35051Orientation.signs box35051_10_gram48_run0 0 0 1 9 (107024130259251) false = box35051_10_gram48_left := by decide +kernel

private def box35051_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram48_run0 0 0 1 9 (107024130259251) true).map Grid.toRows)
private def box35051_10_gram48_right : Option (Grid 11) := box35051_10_gram48_rightRows.map Grid.ofRows
private theorem box35051_10_gram48_right_eq : splitChild? row35051Orientation.signs box35051_10_gram48_run0 0 0 1 9 (107024130259251) true = box35051_10_gram48_right := by decide +kernel

private def box35051_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram48_left.bind (run row35051Orientation.signs 8 0xa398a9808740706280914031a0956094819364535491439150919031))).map Grid.toRows)
private def box35051_10_gram49_run0 : Option (Grid 11) := box35051_10_gram49_run0Rows.map Grid.ofRows
private theorem box35051_10_gram49_run0_eq : (box35051_10_gram48_left.bind (run row35051Orientation.signs 8 0xa398a9808740706280914031a0956094819364535491439150919031)) = box35051_10_gram49_run0 := by decide +kernel

private def box35051_10_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram49_run0.bind (run row35051Orientation.signs 6 0xa398a9808740706280914031))).map Grid.toRows)
private def box35051_10_gram49_run8 : Option (Grid 11) := box35051_10_gram49_run8Rows.map Grid.ofRows
private theorem box35051_10_gram49_run8_eq : (box35051_10_gram49_run0.bind (run row35051Orientation.signs 6 0xa398a9808740706280914031)) = box35051_10_gram49_run8 := by decide +kernel

private theorem box35051_10_gram49_run : box35051_10_gram48_left.bind (run row35051Orientation.signs 14 0xa398a9808740706280914031a0956094819364535491439150919031) = box35051_10_gram49_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa398a9808740706280914031a0956094819364535491439150919031 box35051_10_gram49_run0_eq (box35051_10_gram49_run8_eq)

private def box35051_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram49_run8 0 0 5 9 (-108399013149531) false).map Grid.toRows)
private def box35051_10_gram49_left : Option (Grid 11) := box35051_10_gram49_leftRows.map Grid.ofRows
private theorem box35051_10_gram49_left_eq : splitChild? row35051Orientation.signs box35051_10_gram49_run8 0 0 5 9 (-108399013149531) false = box35051_10_gram49_left := by decide +kernel

private def box35051_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram49_run8 0 0 5 9 (-108399013149531) true).map Grid.toRows)
private def box35051_10_gram49_right : Option (Grid 11) := box35051_10_gram49_rightRows.map Grid.ofRows
private theorem box35051_10_gram49_right_eq : splitChild? row35051Orientation.signs box35051_10_gram49_run8 0 0 5 9 (-108399013149531) true = box35051_10_gram49_right := by decide +kernel

private def box35051_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram49_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a6956395))).map Grid.toRows)
private def box35051_10_gram50_run0 : Option (Grid 11) := box35051_10_gram50_run0Rows.map Grid.ofRows
private theorem box35051_10_gram50_run0_eq : (box35051_10_gram49_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a6956395)) = box35051_10_gram50_run0 := by decide +kernel

private def box35051_10_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram50_run0.bind (run row35051Orientation.signs 1 0x3280))).map Grid.toRows)
private def box35051_10_gram50_run8 : Option (Grid 11) := box35051_10_gram50_run8Rows.map Grid.ofRows
private theorem box35051_10_gram50_run8_eq : (box35051_10_gram50_run0.bind (run row35051Orientation.signs 1 0x3280)) = box35051_10_gram50_run8 := by decide +kernel

private theorem box35051_10_gram50_run : box35051_10_gram49_left.bind (run row35051Orientation.signs 9 0x32808240324082a742a7a263a490a6956395) = box35051_10_gram50_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0x32808240324082a742a7a263a490a6956395 box35051_10_gram50_run0_eq (box35051_10_gram50_run8_eq)

def box35051_10_gram50 : Tree 11 := .close 9 0x32808240324082a742a7a263a490a6956395
private theorem box35051_10_gram50_checked : box35051_10_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram50_run (by decide +kernel)

private def box35051_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram49_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a480a6956395a095))).map Grid.toRows)
private def box35051_10_gram51_run0 : Option (Grid 11) := box35051_10_gram51_run0Rows.map Grid.ofRows
private theorem box35051_10_gram51_run0_eq : (box35051_10_gram49_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a480a6956395a095)) = box35051_10_gram51_run0 := by decide +kernel

private def box35051_10_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram51_run0.bind (run row35051Orientation.signs 2 0x32808240))).map Grid.toRows)
private def box35051_10_gram51_run8 : Option (Grid 11) := box35051_10_gram51_run8Rows.map Grid.ofRows
private theorem box35051_10_gram51_run8_eq : (box35051_10_gram51_run0.bind (run row35051Orientation.signs 2 0x32808240)) = box35051_10_gram51_run8 := by decide +kernel

private theorem box35051_10_gram51_run : box35051_10_gram49_right.bind (run row35051Orientation.signs 10 0x32808240324082a742a7a263a480a6956395a095) = box35051_10_gram51_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x32808240324082a742a7a263a480a6956395a095 box35051_10_gram51_run0_eq (box35051_10_gram51_run8_eq)

def box35051_10_gram51 : Tree 11 := .close 10 0x32808240324082a742a7a263a480a6956395a095
private theorem box35051_10_gram51_checked : box35051_10_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram51_run (by decide +kernel)

def box35051_10_gram49 : Tree 11 := .split 14 0xa398a9808740706280914031a0956094819364535491439150919031 5 9 (-108399013149531) box35051_10_gram50 box35051_10_gram51
private theorem box35051_10_gram49_checked : box35051_10_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram49_run box35051_10_gram49_left_eq box35051_10_gram49_right_eq box35051_10_gram50_checked box35051_10_gram51_checked

private def box35051_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram48_right.bind (run row35051Orientation.signs 8 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a09560948193645354914391809150919031))).map Grid.toRows)
private def box35051_10_gram52_run0 : Option (Grid 11) := box35051_10_gram52_run0Rows.map Grid.ofRows
private theorem box35051_10_gram52_run0_eq : (box35051_10_gram48_right.bind (run row35051Orientation.signs 8 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a09560948193645354914391809150919031)) = box35051_10_gram52_run0 := by decide +kernel

private def box35051_10_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram52_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a095))).map Grid.toRows)
private def box35051_10_gram52_run8 : Option (Grid 11) := box35051_10_gram52_run8Rows.map Grid.ofRows
private theorem box35051_10_gram52_run8_eq : (box35051_10_gram52_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a095)) = box35051_10_gram52_run8 := by decide +kernel

private def box35051_10_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram52_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a263a4908490a980874082303210a398a6956395))).map Grid.toRows)
private def box35051_10_gram52_run16 : Option (Grid 11) := box35051_10_gram52_run16Rows.map Grid.ofRows
private theorem box35051_10_gram52_run16_eq : (box35051_10_gram52_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a263a4908490a980874082303210a398a6956395)) = box35051_10_gram52_run16 := by decide +kernel

private def box35051_10_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram52_run16.bind (run row35051Orientation.signs 5 0x842082a742a7a263a490))).map Grid.toRows)
private def box35051_10_gram52_run24 : Option (Grid 11) := box35051_10_gram52_run24Rows.map Grid.ofRows
private theorem box35051_10_gram52_run24_eq : (box35051_10_gram52_run16.bind (run row35051Orientation.signs 5 0x842082a742a7a263a490)) = box35051_10_gram52_run24 := by decide +kernel

private theorem box35051_10_gram52_run : box35051_10_gram48_right.bind (run row35051Orientation.signs 29 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a09560948193645354914391809150919031) = box35051_10_gram52_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a09560948193645354914391809150919031 box35051_10_gram52_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a095 box35051_10_gram52_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x842082a742a7a263a4908490a980874082303210a398a6956395 box35051_10_gram52_run16_eq (box35051_10_gram52_run24_eq)))

def box35051_10_gram52 : Tree 11 := .close 29 0x842082a742a7a263a4908490a980874082303210a398a69563957062809153414031a98021606195a09560948193645354914391809150919031
private theorem box35051_10_gram52_checked : box35051_10_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram52_run (by decide +kernel)

def box35051_10_gram48 : Tree 11 := .split 7 0xa051a186a69586956195a9858593 1 9 (107024130259251) box35051_10_gram49 box35051_10_gram52
private theorem box35051_10_gram48_checked : box35051_10_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram48_run box35051_10_gram48_left_eq box35051_10_gram48_right_eq box35051_10_gram49_checked box35051_10_gram52_checked

def box35051_10_gram44 : Tree 11 := .split 4 0x4031819343915091 5 9 (-116377327355843) box35051_10_gram45 box35051_10_gram48
private theorem box35051_10_gram44_checked : box35051_10_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram44_run box35051_10_gram44_left_eq box35051_10_gram44_right_eq box35051_10_gram45_checked box35051_10_gram48_checked

private def box35051_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram43_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_10_gram53_run0 : Option (Grid 11) := box35051_10_gram53_run0Rows.map Grid.ofRows
private theorem box35051_10_gram53_run0_eq : (box35051_10_gram43_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_10_gram53_run0 := by decide +kernel

private theorem box35051_10_gram53_run : box35051_10_gram43_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_10_gram53_run0 :=
  box35051_10_gram53_run0_eq

def box35051_10_gram53 : Tree 11 := .close 1 0x9051
private theorem box35051_10_gram53_checked : box35051_10_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram53_run (by decide +kernel)

def box35051_10_gram43 : Tree 11 := .split 0 0x0 1 9 (122100789622149) box35051_10_gram44 box35051_10_gram53
private theorem box35051_10_gram43_checked : box35051_10_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram43_run box35051_10_gram43_left_eq box35051_10_gram43_right_eq box35051_10_gram44_checked box35051_10_gram53_checked

def box35051_10_gram41 : Tree 11 := .split 0 0x0 5 9 (-132333955768466) box35051_10_gram42 box35051_10_gram43
private theorem box35051_10_gram41_checked : box35051_10_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram41_run box35051_10_gram41_left_eq box35051_10_gram41_right_eq box35051_10_gram42_checked box35051_10_gram43_checked

def box35051_10_gram1 : Tree 11 := .split 1 0x5296 1 9 (91947470896353) box35051_10_gram2 box35051_10_gram41
private theorem box35051_10_gram1_checked : box35051_10_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram1_run box35051_10_gram1_left_eq box35051_10_gram1_right_eq box35051_10_gram2_checked box35051_10_gram41_checked

private theorem box35051_10_gram54_run : box35051_10_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram0_right

private def box35051_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram0_right 0 0 1 9 (115293541550531) false).map Grid.toRows)
private def box35051_10_gram54_left : Option (Grid 11) := box35051_10_gram54_leftRows.map Grid.ofRows
private theorem box35051_10_gram54_left_eq : splitChild? row35051Orientation.signs box35051_10_gram0_right 0 0 1 9 (115293541550531) false = box35051_10_gram54_left := by decide +kernel

private def box35051_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram0_right 0 0 1 9 (115293541550531) true).map Grid.toRows)
private def box35051_10_gram54_right : Option (Grid 11) := box35051_10_gram54_rightRows.map Grid.ofRows
private theorem box35051_10_gram54_right_eq : splitChild? row35051Orientation.signs box35051_10_gram0_right 0 0 1 9 (115293541550531) true = box35051_10_gram54_right := by decide +kernel

private theorem box35051_10_gram55_run : box35051_10_gram54_left.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram54_left :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram54_left

private def box35051_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram54_left 0 0 5 9 (-51157923586679) false).map Grid.toRows)
private def box35051_10_gram55_left : Option (Grid 11) := box35051_10_gram55_leftRows.map Grid.ofRows
private theorem box35051_10_gram55_left_eq : splitChild? row35051Orientation.signs box35051_10_gram54_left 0 0 5 9 (-51157923586679) false = box35051_10_gram55_left := by decide +kernel

private def box35051_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram54_left 0 0 5 9 (-51157923586679) true).map Grid.toRows)
private def box35051_10_gram55_right : Option (Grid 11) := box35051_10_gram55_rightRows.map Grid.ofRows
private theorem box35051_10_gram55_right_eq : splitChild? row35051Orientation.signs box35051_10_gram54_left 0 0 5 9 (-51157923586679) true = box35051_10_gram55_right := by decide +kernel

private theorem box35051_10_gram56_run : box35051_10_gram55_left.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram55_left :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram55_left

private def box35051_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram55_left 0 0 1 9 (73467187497646) false).map Grid.toRows)
private def box35051_10_gram56_left : Option (Grid 11) := box35051_10_gram56_leftRows.map Grid.ofRows
private theorem box35051_10_gram56_left_eq : splitChild? row35051Orientation.signs box35051_10_gram55_left 0 0 1 9 (73467187497646) false = box35051_10_gram56_left := by decide +kernel

private def box35051_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram55_left 0 0 1 9 (73467187497646) true).map Grid.toRows)
private def box35051_10_gram56_right : Option (Grid 11) := box35051_10_gram56_rightRows.map Grid.ofRows
private theorem box35051_10_gram56_right_eq : splitChild? row35051Orientation.signs box35051_10_gram55_left 0 0 1 9 (73467187497646) true = box35051_10_gram56_right := by decide +kernel

private def box35051_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram56_left.bind (run row35051Orientation.signs 8 0x90314031a190a095a98591848193849185415490918484938193a083439180915091))).map Grid.toRows)
private def box35051_10_gram57_run0 : Option (Grid 11) := box35051_10_gram57_run0Rows.map Grid.ofRows
private theorem box35051_10_gram57_run0_eq : (box35051_10_gram56_left.bind (run row35051Orientation.signs 8 0x90314031a190a095a98591848193849185415490918484938193a083439180915091)) = box35051_10_gram57_run0 := by decide +kernel

private def box35051_10_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram57_run0.bind (run row35051Orientation.signs 8 0x90314031a190a095a9859184819384918541))).map Grid.toRows)
private def box35051_10_gram57_run8 : Option (Grid 11) := box35051_10_gram57_run8Rows.map Grid.ofRows
private theorem box35051_10_gram57_run8_eq : (box35051_10_gram57_run0.bind (run row35051Orientation.signs 8 0x90314031a190a095a9859184819384918541)) = box35051_10_gram57_run8 := by decide +kernel

private def box35051_10_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram57_run8.bind (run row35051Orientation.signs 1 0x9031))).map Grid.toRows)
private def box35051_10_gram57_run16 : Option (Grid 11) := box35051_10_gram57_run16Rows.map Grid.ofRows
private theorem box35051_10_gram57_run16_eq : (box35051_10_gram57_run8.bind (run row35051Orientation.signs 1 0x9031)) = box35051_10_gram57_run16 := by decide +kernel

private theorem box35051_10_gram57_run : box35051_10_gram56_left.bind (run row35051Orientation.signs 17 0x90314031a190a095a98591848193849185415490918484938193a083439180915091) = box35051_10_gram57_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x90314031a190a095a98591848193849185415490918484938193a083439180915091 box35051_10_gram57_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x90314031a190a095a9859184819384918541 box35051_10_gram57_run8_eq (box35051_10_gram57_run16_eq))

private def box35051_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram57_run16 0 0 5 9 (-75789311264949) false).map Grid.toRows)
private def box35051_10_gram57_left : Option (Grid 11) := box35051_10_gram57_leftRows.map Grid.ofRows
private theorem box35051_10_gram57_left_eq : splitChild? row35051Orientation.signs box35051_10_gram57_run16 0 0 5 9 (-75789311264949) false = box35051_10_gram57_left := by decide +kernel

private def box35051_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram57_run16 0 0 5 9 (-75789311264949) true).map Grid.toRows)
private def box35051_10_gram57_right : Option (Grid 11) := box35051_10_gram57_rightRows.map Grid.ofRows
private theorem box35051_10_gram57_right_eq : splitChild? row35051Orientation.signs box35051_10_gram57_run16 0 0 5 9 (-75789311264949) true = box35051_10_gram57_right := by decide +kernel

private def box35051_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram57_left.bind (run row35051Orientation.signs 8 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195a98161988695a195a985854150415490))).map Grid.toRows)
private def box35051_10_gram58_run0 : Option (Grid 11) := box35051_10_gram58_run0Rows.map Grid.ofRows
private theorem box35051_10_gram58_run0_eq : (box35051_10_gram57_left.bind (run row35051Orientation.signs 8 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195a98161988695a195a985854150415490)) = box35051_10_gram58_run0 := by decide +kernel

private def box35051_10_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram58_run0.bind (run row35051Orientation.signs 8 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195))).map Grid.toRows)
private def box35051_10_gram58_run8 : Option (Grid 11) := box35051_10_gram58_run8Rows.map Grid.ofRows
private theorem box35051_10_gram58_run8_eq : (box35051_10_gram58_run0.bind (run row35051Orientation.signs 8 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195)) = box35051_10_gram58_run8 := by decide +kernel

private def box35051_10_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram58_run8.bind (run row35051Orientation.signs 8 0x542042a7a263526332102165524042a7a695a263a981a481))).map Grid.toRows)
private def box35051_10_gram58_run16 : Option (Grid 11) := box35051_10_gram58_run16Rows.map Grid.ofRows
private theorem box35051_10_gram58_run16_eq : (box35051_10_gram58_run8.bind (run row35051Orientation.signs 8 0x542042a7a263526332102165524042a7a695a263a981a481)) = box35051_10_gram58_run16 := by decide +kernel

private def box35051_10_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram58_run16.bind (run row35051Orientation.signs 4 0x542042a7a2635263))).map Grid.toRows)
private def box35051_10_gram58_run24 : Option (Grid 11) := box35051_10_gram58_run24Rows.map Grid.ofRows
private theorem box35051_10_gram58_run24_eq : (box35051_10_gram58_run16.bind (run row35051Orientation.signs 4 0x542042a7a2635263)) = box35051_10_gram58_run24 := by decide +kernel

private theorem box35051_10_gram58_run : box35051_10_gram57_left.bind (run row35051Orientation.signs 28 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195a98161988695a195a985854150415490) = box35051_10_gram58_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195a98161988695a195a985854150415490 box35051_10_gram58_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195 box35051_10_gram58_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x542042a7a263526332102165524042a7a695a263a981a481 box35051_10_gram58_run16_eq (box35051_10_gram58_run24_eq)))

def box35051_10_gram58 : Tree 11 := .close 28 0x542042a7a263526332102165524042a7a695a263a981a481534150415490a398a695a395a1956195a98161988695a195a985854150415490
private theorem box35051_10_gram58_checked : box35051_10_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram58_run (by decide +kernel)

private def box35051_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram57_right.bind (run row35051Orientation.signs 8 0x642042a7a29552636053a981a48164515341549092503250521061988695a1956095a9855091854153415490))).map Grid.toRows)
private def box35051_10_gram59_run0 : Option (Grid 11) := box35051_10_gram59_run0Rows.map Grid.ofRows
private theorem box35051_10_gram59_run0_eq : (box35051_10_gram57_right.bind (run row35051Orientation.signs 8 0x642042a7a29552636053a981a48164515341549092503250521061988695a1956095a9855091854153415490)) = box35051_10_gram59_run0 := by decide +kernel

private def box35051_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram59_run0.bind (run row35051Orientation.signs 8 0x642042a7a29552636053a981a4816451534154909250325052106198))).map Grid.toRows)
private def box35051_10_gram59_run8 : Option (Grid 11) := box35051_10_gram59_run8Rows.map Grid.ofRows
private theorem box35051_10_gram59_run8_eq : (box35051_10_gram59_run0.bind (run row35051Orientation.signs 8 0x642042a7a29552636053a981a4816451534154909250325052106198)) = box35051_10_gram59_run8 := by decide +kernel

private def box35051_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram59_run8.bind (run row35051Orientation.signs 6 0x642042a7a29552636053a981))).map Grid.toRows)
private def box35051_10_gram59_run16 : Option (Grid 11) := box35051_10_gram59_run16Rows.map Grid.ofRows
private theorem box35051_10_gram59_run16_eq : (box35051_10_gram59_run8.bind (run row35051Orientation.signs 6 0x642042a7a29552636053a981)) = box35051_10_gram59_run16 := by decide +kernel

private theorem box35051_10_gram59_run : box35051_10_gram57_right.bind (run row35051Orientation.signs 22 0x642042a7a29552636053a981a48164515341549092503250521061988695a1956095a9855091854153415490) = box35051_10_gram59_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x642042a7a29552636053a981a48164515341549092503250521061988695a1956095a9855091854153415490 box35051_10_gram59_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x642042a7a29552636053a981a4816451534154909250325052106198 box35051_10_gram59_run8_eq (box35051_10_gram59_run16_eq))

def box35051_10_gram59 : Tree 11 := .close 22 0x642042a7a29552636053a981a48164515341549092503250521061988695a1956095a9855091854153415490
private theorem box35051_10_gram59_checked : box35051_10_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram59_run (by decide +kernel)

def box35051_10_gram57 : Tree 11 := .split 17 0x90314031a190a095a98591848193849185415490918484938193a083439180915091 5 9 (-75789311264949) box35051_10_gram58 box35051_10_gram59
private theorem box35051_10_gram57_checked : box35051_10_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram57_run box35051_10_gram57_left_eq box35051_10_gram57_right_eq box35051_10_gram58_checked box35051_10_gram59_checked

private def box35051_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram56_right.bind (run row35051Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box35051_10_gram60_run0 : Option (Grid 11) := box35051_10_gram60_run0Rows.map Grid.ofRows
private theorem box35051_10_gram60_run0_eq : (box35051_10_gram56_right.bind (run row35051Orientation.signs 3 0x403143919031)) = box35051_10_gram60_run0 := by decide +kernel

private theorem box35051_10_gram60_run : box35051_10_gram56_right.bind (run row35051Orientation.signs 3 0x403143919031) = box35051_10_gram60_run0 :=
  box35051_10_gram60_run0_eq

private def box35051_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram60_run0 0 0 5 9 (-75789311264949) false).map Grid.toRows)
private def box35051_10_gram60_left : Option (Grid 11) := box35051_10_gram60_leftRows.map Grid.ofRows
private theorem box35051_10_gram60_left_eq : splitChild? row35051Orientation.signs box35051_10_gram60_run0 0 0 5 9 (-75789311264949) false = box35051_10_gram60_left := by decide +kernel

private def box35051_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram60_run0 0 0 5 9 (-75789311264949) true).map Grid.toRows)
private def box35051_10_gram60_right : Option (Grid 11) := box35051_10_gram60_rightRows.map Grid.ofRows
private theorem box35051_10_gram60_right_eq : splitChild? row35051Orientation.signs box35051_10_gram60_run0 0 0 5 9 (-75789311264949) true = box35051_10_gram60_right := by decide +kernel

private theorem box35051_10_gram61_run : box35051_10_gram60_left.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram60_left :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram60_left

private def box35051_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram60_left 0 0 1 9 (94380364524088) false).map Grid.toRows)
private def box35051_10_gram61_left : Option (Grid 11) := box35051_10_gram61_leftRows.map Grid.ofRows
private theorem box35051_10_gram61_left_eq : splitChild? row35051Orientation.signs box35051_10_gram60_left 0 0 1 9 (94380364524088) false = box35051_10_gram61_left := by decide +kernel

private def box35051_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram60_left 0 0 1 9 (94380364524088) true).map Grid.toRows)
private def box35051_10_gram61_right : Option (Grid 11) := box35051_10_gram61_rightRows.map Grid.ofRows
private theorem box35051_10_gram61_right_eq : splitChild? row35051Orientation.signs box35051_10_gram60_left 0 0 1 9 (94380364524088) true = box35051_10_gram61_right := by decide +kernel

private def box35051_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram61_left.bind (run row35051Orientation.signs 8 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031549060958193a0834391809150919031))).map Grid.toRows)
private def box35051_10_gram62_run0 : Option (Grid 11) := box35051_10_gram62_run0Rows.map Grid.ofRows
private theorem box35051_10_gram62_run0_eq : (box35051_10_gram61_left.bind (run row35051Orientation.signs 8 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031549060958193a0834391809150919031)) = box35051_10_gram62_run0 := by decide +kernel

private def box35051_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram62_run0.bind (run row35051Orientation.signs 8 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031))).map Grid.toRows)
private def box35051_10_gram62_run8 : Option (Grid 11) := box35051_10_gram62_run8Rows.map Grid.ofRows
private theorem box35051_10_gram62_run8_eq : (box35051_10_gram62_run0.bind (run row35051Orientation.signs 8 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031)) = box35051_10_gram62_run8 := by decide +kernel

private def box35051_10_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram62_run8.bind (run row35051Orientation.signs 8 0x5062604264515240642042a76195a263a653a4905490a398))).map Grid.toRows)
private def box35051_10_gram62_run16 : Option (Grid 11) := box35051_10_gram62_run16Rows.map Grid.ofRows
private theorem box35051_10_gram62_run16_eq : (box35051_10_gram62_run8.bind (run row35051Orientation.signs 8 0x5062604264515240642042a76195a263a653a4905490a398)) = box35051_10_gram62_run16 := by decide +kernel

private def box35051_10_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram62_run16.bind (run row35051Orientation.signs 4 0x5062604264515240))).map Grid.toRows)
private def box35051_10_gram62_run24 : Option (Grid 11) := box35051_10_gram62_run24Rows.map Grid.ofRows
private theorem box35051_10_gram62_run24_eq : (box35051_10_gram62_run16.bind (run row35051Orientation.signs 4 0x5062604264515240)) = box35051_10_gram62_run24 := by decide +kernel

private theorem box35051_10_gram62_run : box35051_10_gram61_left.bind (run row35051Orientation.signs 28 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031549060958193a0834391809150919031) = box35051_10_gram62_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031549060958193a0834391809150919031 box35051_10_gram62_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031 box35051_10_gram62_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x5062604264515240642042a76195a263a653a4905490a398 box35051_10_gram62_run16_eq (box35051_10_gram62_run24_eq)))

def box35051_10_gram62 : Tree 11 := .close 28 0x5062604264515240642042a76195a263a653a4905490a398619886956395a095a985854153414031549060958193a0834391809150919031
private theorem box35051_10_gram62_checked : box35051_10_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram62_run (by decide +kernel)

private def box35051_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram61_right.bind (run row35051Orientation.signs 8 0x8091403181936093a083439180919031))).map Grid.toRows)
private def box35051_10_gram63_run0 : Option (Grid 11) := box35051_10_gram63_run0Rows.map Grid.ofRows
private theorem box35051_10_gram63_run0_eq : (box35051_10_gram61_right.bind (run row35051Orientation.signs 8 0x8091403181936093a083439180919031)) = box35051_10_gram63_run0 := by decide +kernel

private theorem box35051_10_gram63_run : box35051_10_gram61_right.bind (run row35051Orientation.signs 8 0x8091403181936093a083439180919031) = box35051_10_gram63_run0 :=
  box35051_10_gram63_run0_eq

private def box35051_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram63_run0 0 0 5 9 (-88105005104084) false).map Grid.toRows)
private def box35051_10_gram63_left : Option (Grid 11) := box35051_10_gram63_leftRows.map Grid.ofRows
private theorem box35051_10_gram63_left_eq : splitChild? row35051Orientation.signs box35051_10_gram63_run0 0 0 5 9 (-88105005104084) false = box35051_10_gram63_left := by decide +kernel

private def box35051_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram63_run0 0 0 5 9 (-88105005104084) true).map Grid.toRows)
private def box35051_10_gram63_right : Option (Grid 11) := box35051_10_gram63_rightRows.map Grid.ofRows
private theorem box35051_10_gram63_right_eq : splitChild? row35051Orientation.signs box35051_10_gram63_run0 0 0 5 9 (-88105005104084) true = box35051_10_gram63_right := by decide +kernel

private def box35051_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram63_left.bind (run row35051Orientation.signs 3 0x5296a9858593))).map Grid.toRows)
private def box35051_10_gram64_run0 : Option (Grid 11) := box35051_10_gram64_run0Rows.map Grid.ofRows
private theorem box35051_10_gram64_run0_eq : (box35051_10_gram63_left.bind (run row35051Orientation.signs 3 0x5296a9858593)) = box35051_10_gram64_run0 := by decide +kernel

private theorem box35051_10_gram64_run : box35051_10_gram63_left.bind (run row35051Orientation.signs 3 0x5296a9858593) = box35051_10_gram64_run0 :=
  box35051_10_gram64_run0_eq

private def box35051_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram64_run0 0 0 1 9 (104836953037309) false).map Grid.toRows)
private def box35051_10_gram64_left : Option (Grid 11) := box35051_10_gram64_leftRows.map Grid.ofRows
private theorem box35051_10_gram64_left_eq : splitChild? row35051Orientation.signs box35051_10_gram64_run0 0 0 1 9 (104836953037309) false = box35051_10_gram64_left := by decide +kernel

private def box35051_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram64_run0 0 0 1 9 (104836953037309) true).map Grid.toRows)
private def box35051_10_gram64_right : Option (Grid 11) := box35051_10_gram64_rightRows.map Grid.ofRows
private theorem box35051_10_gram64_right_eq : splitChild? row35051Orientation.signs box35051_10_gram64_run0 0 0 1 9 (104836953037309) true = box35051_10_gram64_right := by decide +kernel

private def box35051_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram64_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a09552635491539180915091))).map Grid.toRows)
private def box35051_10_gram65_run0 : Option (Grid 11) := box35051_10_gram65_run0Rows.map Grid.ofRows
private theorem box35051_10_gram65_run0_eq : (box35051_10_gram64_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a09552635491539180915091)) = box35051_10_gram65_run0 := by decide +kernel

private def box35051_10_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram65_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a980a480))).map Grid.toRows)
private def box35051_10_gram65_run8 : Option (Grid 11) := box35051_10_gram65_run8Rows.map Grid.ofRows
private theorem box35051_10_gram65_run8_eq : (box35051_10_gram65_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a980a480)) = box35051_10_gram65_run8 := by decide +kernel

private theorem box35051_10_gram65_run : box35051_10_gram64_left.bind (run row35051Orientation.signs 13 0x42a7a296a695a980a48092504250a09552635491539180915091) = box35051_10_gram65_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x42a7a296a695a980a48092504250a09552635491539180915091 box35051_10_gram65_run0_eq (box35051_10_gram65_run8_eq)

def box35051_10_gram65 : Tree 11 := .close 13 0x42a7a296a695a980a48092504250a09552635491539180915091
private theorem box35051_10_gram65_checked : box35051_10_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram65_run (by decide +kernel)

private def box35051_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram64_right.bind (run row35051Orientation.signs 8 0x842082a742a7a263a490849087408230a398a6957062a980a0956094645384915491809150919031))).map Grid.toRows)
private def box35051_10_gram66_run0 : Option (Grid 11) := box35051_10_gram66_run0Rows.map Grid.ofRows
private theorem box35051_10_gram66_run0_eq : (box35051_10_gram64_right.bind (run row35051Orientation.signs 8 0x842082a742a7a263a490849087408230a398a6957062a980a0956094645384915491809150919031)) = box35051_10_gram66_run0 := by decide +kernel

private def box35051_10_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram66_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a263a490849087408230a398a6957062a980))).map Grid.toRows)
private def box35051_10_gram66_run8 : Option (Grid 11) := box35051_10_gram66_run8Rows.map Grid.ofRows
private theorem box35051_10_gram66_run8_eq : (box35051_10_gram66_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a263a490849087408230a398a6957062a980)) = box35051_10_gram66_run8 := by decide +kernel

private def box35051_10_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram66_run8.bind (run row35051Orientation.signs 4 0x842082a742a7a263))).map Grid.toRows)
private def box35051_10_gram66_run16 : Option (Grid 11) := box35051_10_gram66_run16Rows.map Grid.ofRows
private theorem box35051_10_gram66_run16_eq : (box35051_10_gram66_run8.bind (run row35051Orientation.signs 4 0x842082a742a7a263)) = box35051_10_gram66_run16 := by decide +kernel

private theorem box35051_10_gram66_run : box35051_10_gram64_right.bind (run row35051Orientation.signs 20 0x842082a742a7a263a490849087408230a398a6957062a980a0956094645384915491809150919031) = box35051_10_gram66_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x842082a742a7a263a490849087408230a398a6957062a980a0956094645384915491809150919031 box35051_10_gram66_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x842082a742a7a263a490849087408230a398a6957062a980 box35051_10_gram66_run8_eq (box35051_10_gram66_run16_eq))

def box35051_10_gram66 : Tree 11 := .close 20 0x842082a742a7a263a490849087408230a398a6957062a980a0956094645384915491809150919031
private theorem box35051_10_gram66_checked : box35051_10_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram66_run (by decide +kernel)

def box35051_10_gram64 : Tree 11 := .split 3 0x5296a9858593 1 9 (104836953037309) box35051_10_gram65 box35051_10_gram66
private theorem box35051_10_gram64_checked : box35051_10_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram64_run box35051_10_gram64_left_eq box35051_10_gram64_right_eq box35051_10_gram65_checked box35051_10_gram66_checked

private def box35051_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram63_right.bind (run row35051Orientation.signs 8 0x2094926442509240642042a76495a263526353415490a48052609250a398a695a0956095a9858591509185415490))).map Grid.toRows)
private def box35051_10_gram67_run0 : Option (Grid 11) := box35051_10_gram67_run0Rows.map Grid.ofRows
private theorem box35051_10_gram67_run0_eq : (box35051_10_gram63_right.bind (run row35051Orientation.signs 8 0x2094926442509240642042a76495a263526353415490a48052609250a398a695a0956095a9858591509185415490)) = box35051_10_gram67_run0 := by decide +kernel

private def box35051_10_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram67_run0.bind (run row35051Orientation.signs 8 0x2094926442509240642042a76495a263526353415490a48052609250a398))).map Grid.toRows)
private def box35051_10_gram67_run8 : Option (Grid 11) := box35051_10_gram67_run8Rows.map Grid.ofRows
private theorem box35051_10_gram67_run8_eq : (box35051_10_gram67_run0.bind (run row35051Orientation.signs 8 0x2094926442509240642042a76495a263526353415490a48052609250a398)) = box35051_10_gram67_run8 := by decide +kernel

private def box35051_10_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram67_run8.bind (run row35051Orientation.signs 7 0x2094926442509240642042a76495))).map Grid.toRows)
private def box35051_10_gram67_run16 : Option (Grid 11) := box35051_10_gram67_run16Rows.map Grid.ofRows
private theorem box35051_10_gram67_run16_eq : (box35051_10_gram67_run8.bind (run row35051Orientation.signs 7 0x2094926442509240642042a76495)) = box35051_10_gram67_run16 := by decide +kernel

private theorem box35051_10_gram67_run : box35051_10_gram63_right.bind (run row35051Orientation.signs 23 0x2094926442509240642042a76495a263526353415490a48052609250a398a695a0956095a9858591509185415490) = box35051_10_gram67_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x2094926442509240642042a76495a263526353415490a48052609250a398a695a0956095a9858591509185415490 box35051_10_gram67_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x2094926442509240642042a76495a263526353415490a48052609250a398 box35051_10_gram67_run8_eq (box35051_10_gram67_run16_eq))

def box35051_10_gram67 : Tree 11 := .close 23 0x2094926442509240642042a76495a263526353415490a48052609250a398a695a0956095a9858591509185415490
private theorem box35051_10_gram67_checked : box35051_10_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram67_run (by decide +kernel)

def box35051_10_gram63 : Tree 11 := .split 8 0x8091403181936093a083439180919031 5 9 (-88105005104084) box35051_10_gram64 box35051_10_gram67
private theorem box35051_10_gram63_checked : box35051_10_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram63_run box35051_10_gram63_left_eq box35051_10_gram63_right_eq box35051_10_gram64_checked box35051_10_gram67_checked

def box35051_10_gram61 : Tree 11 := .split 0 0x0 1 9 (94380364524088) box35051_10_gram62 box35051_10_gram63
private theorem box35051_10_gram61_checked : box35051_10_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram61_run box35051_10_gram61_left_eq box35051_10_gram61_right_eq box35051_10_gram62_checked box35051_10_gram63_checked

private def box35051_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram60_right.bind (run row35051Orientation.signs 8 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193a983a398a395a9858593534154905091))).map Grid.toRows)
private def box35051_10_gram68_run0 : Option (Grid 11) := box35051_10_gram68_run0Rows.map Grid.ofRows
private theorem box35051_10_gram68_run0_eq : (box35051_10_gram60_right.bind (run row35051Orientation.signs 8 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193a983a398a395a9858593534154905091)) = box35051_10_gram68_run0 := by decide +kernel

private def box35051_10_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram68_run0.bind (run row35051Orientation.signs 8 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193))).map Grid.toRows)
private def box35051_10_gram68_run8 : Option (Grid 11) := box35051_10_gram68_run8Rows.map Grid.ofRows
private theorem box35051_10_gram68_run8_eq : (box35051_10_gram68_run0.bind (run row35051Orientation.signs 8 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193)) = box35051_10_gram68_run8 := by decide +kernel

private def box35051_10_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram68_run8.bind (run row35051Orientation.signs 8 0x312032a721a7a2967394719497a1924042a77194a263a65397a1))).map Grid.toRows)
private def box35051_10_gram68_run16 : Option (Grid 11) := box35051_10_gram68_run16Rows.map Grid.ofRows
private theorem box35051_10_gram68_run16_eq : (box35051_10_gram68_run8.bind (run row35051Orientation.signs 8 0x312032a721a7a2967394719497a1924042a77194a263a65397a1)) = box35051_10_gram68_run16 := by decide +kernel

private def box35051_10_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram68_run16.bind (run row35051Orientation.signs 5 0x312032a721a7a2967394))).map Grid.toRows)
private def box35051_10_gram68_run24 : Option (Grid 11) := box35051_10_gram68_run24Rows.map Grid.ofRows
private theorem box35051_10_gram68_run24_eq : (box35051_10_gram68_run16.bind (run row35051Orientation.signs 5 0x312032a721a7a2967394)) = box35051_10_gram68_run24 := by decide +kernel

private theorem box35051_10_gram68_run : box35051_10_gram60_right.bind (run row35051Orientation.signs 29 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193a983a398a395a9858593534154905091) = box35051_10_gram68_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193a983a398a395a9858593534154905091 box35051_10_gram68_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193 box35051_10_gram68_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x312032a721a7a2967394719497a1924042a77194a263a65397a1 box35051_10_gram68_run16_eq (box35051_10_gram68_run24_eq)))

def box35051_10_gram68 : Tree 11 := .close 29 0x312032a721a7a2967394719497a1924042a77194a263a65397a1a39871a4a493a193a983a398a195a193a983a398a395a9858593534154905091
private theorem box35051_10_gram68_checked : box35051_10_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram68_run (by decide +kernel)

def box35051_10_gram60 : Tree 11 := .split 3 0x403143919031 5 9 (-75789311264949) box35051_10_gram61 box35051_10_gram68
private theorem box35051_10_gram60_checked : box35051_10_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram60_run box35051_10_gram60_left_eq box35051_10_gram60_right_eq box35051_10_gram61_checked box35051_10_gram68_checked

def box35051_10_gram56 : Tree 11 := .split 0 0x0 1 9 (73467187497646) box35051_10_gram57 box35051_10_gram60
private theorem box35051_10_gram56_checked : box35051_10_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram56_run box35051_10_gram56_left_eq box35051_10_gram56_right_eq box35051_10_gram57_checked box35051_10_gram60_checked

private def box35051_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram55_right.bind (run row35051Orientation.signs 8 0xa983a398a065a983a398a983a685a365a6958695859360535091))).map Grid.toRows)
private def box35051_10_gram69_run0 : Option (Grid 11) := box35051_10_gram69_run0Rows.map Grid.ofRows
private theorem box35051_10_gram69_run0_eq : (box35051_10_gram55_right.bind (run row35051Orientation.signs 8 0xa983a398a065a983a398a983a685a365a6958695859360535091)) = box35051_10_gram69_run0 := by decide +kernel

private def box35051_10_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram69_run0.bind (run row35051Orientation.signs 5 0xa983a398a065a983a398))).map Grid.toRows)
private def box35051_10_gram69_run8 : Option (Grid 11) := box35051_10_gram69_run8Rows.map Grid.ofRows
private theorem box35051_10_gram69_run8_eq : (box35051_10_gram69_run0.bind (run row35051Orientation.signs 5 0xa983a398a065a983a398)) = box35051_10_gram69_run8 := by decide +kernel

private theorem box35051_10_gram69_run : box35051_10_gram55_right.bind (run row35051Orientation.signs 13 0xa983a398a065a983a398a983a685a365a6958695859360535091) = box35051_10_gram69_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0xa983a398a065a983a398a983a685a365a6958695859360535091 box35051_10_gram69_run0_eq (box35051_10_gram69_run8_eq)

private def box35051_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram69_run8 0 0 1 9 (73467187497646) false).map Grid.toRows)
private def box35051_10_gram69_left : Option (Grid 11) := box35051_10_gram69_leftRows.map Grid.ofRows
private theorem box35051_10_gram69_left_eq : splitChild? row35051Orientation.signs box35051_10_gram69_run8 0 0 1 9 (73467187497646) false = box35051_10_gram69_left := by decide +kernel

private def box35051_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram69_run8 0 0 1 9 (73467187497646) true).map Grid.toRows)
private def box35051_10_gram69_right : Option (Grid 11) := box35051_10_gram69_rightRows.map Grid.ofRows
private theorem box35051_10_gram69_right_eq : splitChild? row35051Orientation.signs box35051_10_gram69_run8 0 0 1 9 (73467187497646) true = box35051_10_gram69_right := by decide +kernel

private def box35051_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram69_left.bind (run row35051Orientation.signs 8 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190325052106198a0958193905343915091))).map Grid.toRows)
private def box35051_10_gram70_run0 : Option (Grid 11) := box35051_10_gram70_run0Rows.map Grid.ofRows
private theorem box35051_10_gram70_run0_eq : (box35051_10_gram69_left.bind (run row35051Orientation.signs 8 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190325052106198a0958193905343915091)) = box35051_10_gram70_run0 := by decide +kernel

private def box35051_10_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram70_run0.bind (run row35051Orientation.signs 8 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190))).map Grid.toRows)
private def box35051_10_gram70_run8 : Option (Grid 11) := box35051_10_gram70_run8Rows.map Grid.ofRows
private theorem box35051_10_gram70_run8_eq : (box35051_10_gram70_run0.bind (run row35051Orientation.signs 8 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190)) = box35051_10_gram70_run8 := by decide +kernel

private def box35051_10_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram70_run8.bind (run row35051Orientation.signs 8 0x32a7a295736452637632a981325073a8a398))).map Grid.toRows)
private def box35051_10_gram70_run16 : Option (Grid 11) := box35051_10_gram70_run16Rows.map Grid.ofRows
private theorem box35051_10_gram70_run16_eq : (box35051_10_gram70_run8.bind (run row35051Orientation.signs 8 0x32a7a295736452637632a981325073a8a398)) = box35051_10_gram70_run16 := by decide +kernel

private def box35051_10_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram70_run16.bind (run row35051Orientation.signs 1 0x32a7))).map Grid.toRows)
private def box35051_10_gram70_run24 : Option (Grid 11) := box35051_10_gram70_run24Rows.map Grid.ofRows
private theorem box35051_10_gram70_run24_eq : (box35051_10_gram70_run16.bind (run row35051Orientation.signs 1 0x32a7)) = box35051_10_gram70_run24 := by decide +kernel

private theorem box35051_10_gram70_run : box35051_10_gram69_left.bind (run row35051Orientation.signs 25 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190325052106198a0958193905343915091) = box35051_10_gram70_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190325052106198a0958193905343915091 box35051_10_gram70_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190 box35051_10_gram70_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x32a7a295736452637632a981325073a8a398 box35051_10_gram70_run16_eq (box35051_10_gram70_run24_eq)))

def box35051_10_gram70 : Tree 11 := .close 25 0x32a7a295736452637632a981325073a8a398a395a19573645263a98164515490a190325052106198a0958193905343915091
private theorem box35051_10_gram70_checked : box35051_10_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram70_run (by decide +kernel)

private def box35051_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram69_right.bind (run row35051Orientation.signs 8 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398a395a9659563a65353415490a3984391))).map Grid.toRows)
private def box35051_10_gram71_run0 : Option (Grid 11) := box35051_10_gram71_run0Rows.map Grid.ofRows
private theorem box35051_10_gram71_run0_eq : (box35051_10_gram69_right.bind (run row35051Orientation.signs 8 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398a395a9659563a65353415490a3984391)) = box35051_10_gram71_run0 := by decide +kernel

private def box35051_10_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram71_run0.bind (run row35051Orientation.signs 8 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398))).map Grid.toRows)
private def box35051_10_gram71_run8 : Option (Grid 11) := box35051_10_gram71_run8Rows.map Grid.ofRows
private theorem box35051_10_gram71_run8_eq : (box35051_10_gram71_run0.bind (run row35051Orientation.signs 8 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398)) = box35051_10_gram71_run8 := by decide +kernel

private def box35051_10_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram71_run8.bind (run row35051Orientation.signs 5 0x81a5a195a19381939153))).map Grid.toRows)
private def box35051_10_gram71_run16 : Option (Grid 11) := box35051_10_gram71_run16Rows.map Grid.ofRows
private theorem box35051_10_gram71_run16_eq : (box35051_10_gram71_run8.bind (run row35051Orientation.signs 5 0x81a5a195a19381939153)) = box35051_10_gram71_run16 := by decide +kernel

private theorem box35051_10_gram71_run : box35051_10_gram69_right.bind (run row35051Orientation.signs 21 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398a395a9659563a65353415490a3984391) = box35051_10_gram71_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398a395a9659563a65353415490a3984391 box35051_10_gram71_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398 box35051_10_gram71_run8_eq (box35051_10_gram71_run16_eq))

def box35051_10_gram71 : Tree 11 := .close 21 0x81a5a195a1938193915385a953a9a398a983a398a395a983a398a395a9659563a65353415490a3984391
private theorem box35051_10_gram71_checked : box35051_10_gram71.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram71_run (by decide +kernel)

def box35051_10_gram69 : Tree 11 := .split 13 0xa983a398a065a983a398a983a685a365a6958695859360535091 1 9 (73467187497646) box35051_10_gram70 box35051_10_gram71
private theorem box35051_10_gram69_checked : box35051_10_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram69_run box35051_10_gram69_left_eq box35051_10_gram69_right_eq box35051_10_gram70_checked box35051_10_gram71_checked

def box35051_10_gram55 : Tree 11 := .split 0 0x0 5 9 (-51157923586679) box35051_10_gram56 box35051_10_gram69
private theorem box35051_10_gram55_checked : box35051_10_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram55_run box35051_10_gram55_left_eq box35051_10_gram55_right_eq box35051_10_gram56_checked box35051_10_gram69_checked

private theorem box35051_10_gram72_run : box35051_10_gram54_right.bind (run row35051Orientation.signs 0 0x0) = box35051_10_gram54_right :=
  run_from_zero row35051Orientation.signs 0 box35051_10_gram54_right

private def box35051_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram54_right 0 0 5 9 (-51157923586679) false).map Grid.toRows)
private def box35051_10_gram72_left : Option (Grid 11) := box35051_10_gram72_leftRows.map Grid.ofRows
private theorem box35051_10_gram72_left_eq : splitChild? row35051Orientation.signs box35051_10_gram54_right 0 0 5 9 (-51157923586679) false = box35051_10_gram72_left := by decide +kernel

private def box35051_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram54_right 0 0 5 9 (-51157923586679) true).map Grid.toRows)
private def box35051_10_gram72_right : Option (Grid 11) := box35051_10_gram72_rightRows.map Grid.ofRows
private theorem box35051_10_gram72_right_eq : splitChild? row35051Orientation.signs box35051_10_gram54_right 0 0 5 9 (-51157923586679) true = box35051_10_gram72_right := by decide +kernel

private def box35051_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram72_left.bind (run row35051Orientation.signs 4 0xa695a98585939153))).map Grid.toRows)
private def box35051_10_gram73_run0 : Option (Grid 11) := box35051_10_gram73_run0Rows.map Grid.ofRows
private theorem box35051_10_gram73_run0_eq : (box35051_10_gram72_left.bind (run row35051Orientation.signs 4 0xa695a98585939153)) = box35051_10_gram73_run0 := by decide +kernel

private theorem box35051_10_gram73_run : box35051_10_gram72_left.bind (run row35051Orientation.signs 4 0xa695a98585939153) = box35051_10_gram73_run0 :=
  box35051_10_gram73_run0_eq

private def box35051_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram73_run0 0 0 1 9 (152760100385838) false).map Grid.toRows)
private def box35051_10_gram73_left : Option (Grid 11) := box35051_10_gram73_leftRows.map Grid.ofRows
private theorem box35051_10_gram73_left_eq : splitChild? row35051Orientation.signs box35051_10_gram73_run0 0 0 1 9 (152760100385838) false = box35051_10_gram73_left := by decide +kernel

private def box35051_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram73_run0 0 0 1 9 (152760100385838) true).map Grid.toRows)
private def box35051_10_gram73_right : Option (Grid 11) := box35051_10_gram73_rightRows.map Grid.ofRows
private theorem box35051_10_gram73_right_eq : splitChild? row35051Orientation.signs box35051_10_gram73_run0 0 0 1 9 (152760100385838) true = box35051_10_gram73_right := by decide +kernel

private def box35051_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram73_left.bind (run row35051Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box35051_10_gram74_run0 : Option (Grid 11) := box35051_10_gram74_run0Rows.map Grid.ofRows
private theorem box35051_10_gram74_run0_eq : (box35051_10_gram73_left.bind (run row35051Orientation.signs 4 0x4031438181934391)) = box35051_10_gram74_run0 := by decide +kernel

private theorem box35051_10_gram74_run : box35051_10_gram73_left.bind (run row35051Orientation.signs 4 0x4031438181934391) = box35051_10_gram74_run0 :=
  box35051_10_gram74_run0_eq

private def box35051_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram74_run0 0 0 5 9 (-75789311264949) false).map Grid.toRows)
private def box35051_10_gram74_left : Option (Grid 11) := box35051_10_gram74_leftRows.map Grid.ofRows
private theorem box35051_10_gram74_left_eq : splitChild? row35051Orientation.signs box35051_10_gram74_run0 0 0 5 9 (-75789311264949) false = box35051_10_gram74_left := by decide +kernel

private def box35051_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram74_run0 0 0 5 9 (-75789311264949) true).map Grid.toRows)
private def box35051_10_gram74_right : Option (Grid 11) := box35051_10_gram74_rightRows.map Grid.ofRows
private theorem box35051_10_gram74_right_eq : splitChild? row35051Orientation.signs box35051_10_gram74_run0 0 0 5 9 (-75789311264949) true = box35051_10_gram74_right := by decide +kernel

private def box35051_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram74_left.bind (run row35051Orientation.signs 7 0xa051a165a6956195a98585935091))).map Grid.toRows)
private def box35051_10_gram75_run0 : Option (Grid 11) := box35051_10_gram75_run0Rows.map Grid.ofRows
private theorem box35051_10_gram75_run0_eq : (box35051_10_gram74_left.bind (run row35051Orientation.signs 7 0xa051a165a6956195a98585935091)) = box35051_10_gram75_run0 := by decide +kernel

private theorem box35051_10_gram75_run : box35051_10_gram74_left.bind (run row35051Orientation.signs 7 0xa051a165a6956195a98585935091) = box35051_10_gram75_run0 :=
  box35051_10_gram75_run0_eq

private def box35051_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram75_run0 0 0 1 9 (134026820968184) false).map Grid.toRows)
private def box35051_10_gram75_left : Option (Grid 11) := box35051_10_gram75_leftRows.map Grid.ofRows
private theorem box35051_10_gram75_left_eq : splitChild? row35051Orientation.signs box35051_10_gram75_run0 0 0 1 9 (134026820968184) false = box35051_10_gram75_left := by decide +kernel

private def box35051_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram75_run0 0 0 1 9 (134026820968184) true).map Grid.toRows)
private def box35051_10_gram75_right : Option (Grid 11) := box35051_10_gram75_rightRows.map Grid.ofRows
private theorem box35051_10_gram75_right_eq : splitChild? row35051Orientation.signs box35051_10_gram75_run0 0 0 1 9 (134026820968184) true = box35051_10_gram75_right := by decide +kernel

private def box35051_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram75_left.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a6958490a980a09580435490a980a0954391809150919031))).map Grid.toRows)
private def box35051_10_gram76_run0 : Option (Grid 11) := box35051_10_gram76_run0Rows.map Grid.ofRows
private theorem box35051_10_gram76_run0_eq : (box35051_10_gram75_left.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a6958490a980a09580435490a980a0954391809150919031)) = box35051_10_gram76_run0 := by decide +kernel

private def box35051_10_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram76_run0.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a6958490a980a095))).map Grid.toRows)
private def box35051_10_gram76_run8 : Option (Grid 11) := box35051_10_gram76_run8Rows.map Grid.ofRows
private theorem box35051_10_gram76_run8_eq : (box35051_10_gram76_run0.bind (run row35051Orientation.signs 8 0x52635243324042a7a263a480a398a6958490a980a095)) = box35051_10_gram76_run8 := by decide +kernel

private def box35051_10_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram76_run8.bind (run row35051Orientation.signs 3 0x526352433240))).map Grid.toRows)
private def box35051_10_gram76_run16 : Option (Grid 11) := box35051_10_gram76_run16Rows.map Grid.ofRows
private theorem box35051_10_gram76_run16_eq : (box35051_10_gram76_run8.bind (run row35051Orientation.signs 3 0x526352433240)) = box35051_10_gram76_run16 := by decide +kernel

private theorem box35051_10_gram76_run : box35051_10_gram75_left.bind (run row35051Orientation.signs 19 0x52635243324042a7a263a480a398a6958490a980a09580435490a980a0954391809150919031) = box35051_10_gram76_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x52635243324042a7a263a480a398a6958490a980a09580435490a980a0954391809150919031 box35051_10_gram76_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x52635243324042a7a263a480a398a6958490a980a095 box35051_10_gram76_run8_eq (box35051_10_gram76_run16_eq))

def box35051_10_gram76 : Tree 11 := .close 19 0x52635243324042a7a263a480a398a6958490a980a09580435490a980a0954391809150919031
private theorem box35051_10_gram76_checked : box35051_10_gram76.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram76_run (by decide +kernel)

private def box35051_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram75_right.bind (run row35051Orientation.signs 8 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a09560948193645380435491439150919031))).map Grid.toRows)
private def box35051_10_gram77_run0 : Option (Grid 11) := box35051_10_gram77_run0Rows.map Grid.ofRows
private theorem box35051_10_gram77_run0_eq : (box35051_10_gram75_right.bind (run row35051Orientation.signs 8 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a09560948193645380435491439150919031)) = box35051_10_gram77_run0 := by decide +kernel

private def box35051_10_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram77_run0.bind (run row35051Orientation.signs 8 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a095))).map Grid.toRows)
private def box35051_10_gram77_run8 : Option (Grid 11) := box35051_10_gram77_run8Rows.map Grid.ofRows
private theorem box35051_10_gram77_run8_eq : (box35051_10_gram77_run0.bind (run row35051Orientation.signs 8 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a095)) = box35051_10_gram77_run8 := by decide +kernel

private def box35051_10_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram77_run8.bind (run row35051Orientation.signs 8 0x8250824052408230851042a7a29592655263))).map Grid.toRows)
private def box35051_10_gram77_run16 : Option (Grid 11) := box35051_10_gram77_run16Rows.map Grid.ofRows
private theorem box35051_10_gram77_run16_eq : (box35051_10_gram77_run8.bind (run row35051Orientation.signs 8 0x8250824052408230851042a7a29592655263)) = box35051_10_gram77_run16 := by decide +kernel

private def box35051_10_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram77_run16.bind (run row35051Orientation.signs 1 0x8250))).map Grid.toRows)
private def box35051_10_gram77_run24 : Option (Grid 11) := box35051_10_gram77_run24Rows.map Grid.ofRows
private theorem box35051_10_gram77_run24_eq : (box35051_10_gram77_run16.bind (run row35051Orientation.signs 1 0x8250)) = box35051_10_gram77_run24 := by decide +kernel

private theorem box35051_10_gram77_run : box35051_10_gram75_right.bind (run row35051Orientation.signs 25 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a09560948193645380435491439150919031) = box35051_10_gram77_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a09560948193645380435491439150919031 box35051_10_gram77_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a095 box35051_10_gram77_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x8250824052408230851042a7a29592655263 box35051_10_gram77_run16_eq (box35051_10_gram77_run24_eq)))

def box35051_10_gram77 : Tree 11 := .close 25 0x8250824052408230851042a7a2959265526340818031a4908490a98052605210a09560948193645380435491439150919031
private theorem box35051_10_gram77_checked : box35051_10_gram77.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram77_run (by decide +kernel)

def box35051_10_gram75 : Tree 11 := .split 7 0xa051a165a6956195a98585935091 1 9 (134026820968184) box35051_10_gram76 box35051_10_gram77
private theorem box35051_10_gram75_checked : box35051_10_gram75.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram74_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram75_run box35051_10_gram75_left_eq box35051_10_gram75_right_eq box35051_10_gram76_checked box35051_10_gram77_checked

private def box35051_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram74_right.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a398a983a398a983a395a983a083a398a3956195a9858593))).map Grid.toRows)
private def box35051_10_gram78_run0 : Option (Grid 11) := box35051_10_gram78_run0Rows.map Grid.ofRows
private theorem box35051_10_gram78_run0_eq : (box35051_10_gram74_right.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a398a983a398a983a395a983a083a398a3956195a9858593)) = box35051_10_gram78_run0 := by decide +kernel

private def box35051_10_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram78_run0.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a398a983a398a983))).map Grid.toRows)
private def box35051_10_gram78_run8 : Option (Grid 11) := box35051_10_gram78_run8Rows.map Grid.ofRows
private theorem box35051_10_gram78_run8_eq : (box35051_10_gram78_run0.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a398a983a398a983)) = box35051_10_gram78_run8 := by decide +kernel

private def box35051_10_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram78_run8.bind (run row35051Orientation.signs 2 0xa398a983))).map Grid.toRows)
private def box35051_10_gram78_run16 : Option (Grid 11) := box35051_10_gram78_run16Rows.map Grid.ofRows
private theorem box35051_10_gram78_run16_eq : (box35051_10_gram78_run8.bind (run row35051Orientation.signs 2 0xa398a983)) = box35051_10_gram78_run16 := by decide +kernel

private theorem box35051_10_gram78_run : box35051_10_gram74_right.bind (run row35051Orientation.signs 18 0xa398a983a398a983a398a983a398a983a398a983a395a983a083a398a3956195a9858593) = box35051_10_gram78_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0xa398a983a398a983a398a983a398a983a398a983a395a983a083a398a3956195a9858593 box35051_10_gram78_run0_eq (run_from_eq row35051Orientation.signs 8 2 0xa398a983a398a983a398a983a398a983a398a983 box35051_10_gram78_run8_eq (box35051_10_gram78_run16_eq))

private def box35051_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram78_run16 0 0 1 9 (134026820968184) false).map Grid.toRows)
private def box35051_10_gram78_left : Option (Grid 11) := box35051_10_gram78_leftRows.map Grid.ofRows
private theorem box35051_10_gram78_left_eq : splitChild? row35051Orientation.signs box35051_10_gram78_run16 0 0 1 9 (134026820968184) false = box35051_10_gram78_left := by decide +kernel

private def box35051_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram78_run16 0 0 1 9 (134026820968184) true).map Grid.toRows)
private def box35051_10_gram78_right : Option (Grid 11) := box35051_10_gram78_rightRows.map Grid.ofRows
private theorem box35051_10_gram78_right_eq : splitChild? row35051Orientation.signs box35051_10_gram78_run16 0 0 1 9 (134026820968184) true = box35051_10_gram78_right := by decide +kernel

private def box35051_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram78_left.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a0914381803140315490a095a1938193439150919031))).map Grid.toRows)
private def box35051_10_gram79_run0 : Option (Grid 11) := box35051_10_gram79_run0Rows.map Grid.ofRows
private theorem box35051_10_gram79_run0_eq : (box35051_10_gram78_left.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a0914381803140315490a095a1938193439150919031)) = box35051_10_gram79_run0 := by decide +kernel

private def box35051_10_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram79_run0.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a09143818031))).map Grid.toRows)
private def box35051_10_gram79_run8 : Option (Grid 11) := box35051_10_gram79_run8Rows.map Grid.ofRows
private theorem box35051_10_gram79_run8_eq : (box35051_10_gram79_run0.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a09143818031)) = box35051_10_gram79_run8 := by decide +kernel

private def box35051_10_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram79_run8.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490))).map Grid.toRows)
private def box35051_10_gram79_run16 : Option (Grid 11) := box35051_10_gram79_run16Rows.map Grid.ofRows
private theorem box35051_10_gram79_run16_eq : (box35051_10_gram79_run8.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490)) = box35051_10_gram79_run16 := by decide +kernel

private def box35051_10_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram79_run16.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263))).map Grid.toRows)
private def box35051_10_gram79_run24 : Option (Grid 11) := box35051_10_gram79_run24Rows.map Grid.ofRows
private theorem box35051_10_gram79_run24_eq : (box35051_10_gram79_run16.bind (run row35051Orientation.signs 8 0x842042a782969265a263526332403210218442a7a263)) = box35051_10_gram79_run24 := by decide +kernel

private def box35051_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram79_run24.bind (run row35051Orientation.signs 3 0x842042a78296))).map Grid.toRows)
private def box35051_10_gram79_run32 : Option (Grid 11) := box35051_10_gram79_run32Rows.map Grid.ofRows
private theorem box35051_10_gram79_run32_eq : (box35051_10_gram79_run24.bind (run row35051Orientation.signs 3 0x842042a78296)) = box35051_10_gram79_run32 := by decide +kernel

private theorem box35051_10_gram79_run : box35051_10_gram78_left.bind (run row35051Orientation.signs 35 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a0914381803140315490a095a1938193439150919031) = box35051_10_gram79_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a0914381803140315490a095a1938193439150919031 box35051_10_gram79_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a09143818031 box35051_10_gram79_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490 box35051_10_gram79_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x842042a782969265a263526332403210218442a7a263 box35051_10_gram79_run24_eq (box35051_10_gram79_run32_eq))))

def box35051_10_gram79 : Tree 11 := .close 35 0x842042a782969265a263526332403210218442a7a263a480a695a09182618695a19385418490a398a980823080435491a0914381803140315490a095a1938193439150919031
private theorem box35051_10_gram79_checked : box35051_10_gram79.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram79_run (by decide +kernel)

private def box35051_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram78_right.bind (run row35051Orientation.signs 8 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a6956195a0958193a9838043439150919031))).map Grid.toRows)
private def box35051_10_gram80_run0 : Option (Grid 11) := box35051_10_gram80_run0Rows.map Grid.ofRows
private theorem box35051_10_gram80_run0_eq : (box35051_10_gram78_right.bind (run row35051Orientation.signs 8 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a6956195a0958193a9838043439150919031)) = box35051_10_gram80_run0 := by decide +kernel

private def box35051_10_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram80_run0.bind (run row35051Orientation.signs 8 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a695))).map Grid.toRows)
private def box35051_10_gram80_run8 : Option (Grid 11) := box35051_10_gram80_run8Rows.map Grid.ofRows
private theorem box35051_10_gram80_run8_eq : (box35051_10_gram80_run0.bind (run row35051Orientation.signs 8 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a695)) = box35051_10_gram80_run8 := by decide +kernel

private def box35051_10_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram80_run8.bind (run row35051Orientation.signs 8 0x42a74296a2959265526332406420609842a78695))).map Grid.toRows)
private def box35051_10_gram80_run16 : Option (Grid 11) := box35051_10_gram80_run16Rows.map Grid.ofRows
private theorem box35051_10_gram80_run16_eq : (box35051_10_gram80_run8.bind (run row35051Orientation.signs 8 0x42a74296a2959265526332406420609842a78695)) = box35051_10_gram80_run16 := by decide +kernel

private def box35051_10_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram80_run16.bind (run row35051Orientation.signs 2 0x42a74296))).map Grid.toRows)
private def box35051_10_gram80_run24 : Option (Grid 11) := box35051_10_gram80_run24Rows.map Grid.ofRows
private theorem box35051_10_gram80_run24_eq : (box35051_10_gram80_run16.bind (run row35051Orientation.signs 2 0x42a74296)) = box35051_10_gram80_run24 := by decide +kernel

private theorem box35051_10_gram80_run : box35051_10_gram78_right.bind (run row35051Orientation.signs 26 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a6956195a0958193a9838043439150919031) = box35051_10_gram80_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a6956195a0958193a9838043439150919031 box35051_10_gram80_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a695 box35051_10_gram80_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x42a74296a2959265526332406420609842a78695 box35051_10_gram80_run16_eq (box35051_10_gram80_run24_eq)))

def box35051_10_gram80 : Tree 11 := .close 26 0x42a74296a2959265526332406420609842a78695a263648140818031a4908490a980a6956195a0958193a9838043439150919031
private theorem box35051_10_gram80_checked : box35051_10_gram80.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram80_run (by decide +kernel)

def box35051_10_gram78 : Tree 11 := .split 18 0xa398a983a398a983a398a983a398a983a398a983a395a983a083a398a3956195a9858593 1 9 (134026820968184) box35051_10_gram79 box35051_10_gram80
private theorem box35051_10_gram78_checked : box35051_10_gram78.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram78_run box35051_10_gram78_left_eq box35051_10_gram78_right_eq box35051_10_gram79_checked box35051_10_gram80_checked

def box35051_10_gram74 : Tree 11 := .split 4 0x4031438181934391 5 9 (-75789311264949) box35051_10_gram75 box35051_10_gram78
private theorem box35051_10_gram74_checked : box35051_10_gram74.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram74_run box35051_10_gram74_left_eq box35051_10_gram74_right_eq box35051_10_gram75_checked box35051_10_gram78_checked

private def box35051_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram73_right.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a98585938193804354914391509195319031))).map Grid.toRows)
private def box35051_10_gram81_run0 : Option (Grid 11) := box35051_10_gram81_run0Rows.map Grid.ofRows
private theorem box35051_10_gram81_run0_eq : (box35051_10_gram73_right.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a98585938193804354914391509195319031)) = box35051_10_gram81_run0 := by decide +kernel

private def box35051_10_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram81_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a985))).map Grid.toRows)
private def box35051_10_gram81_run8 : Option (Grid 11) := box35051_10_gram81_run8Rows.map Grid.ofRows
private theorem box35051_10_gram81_run8_eq : (box35051_10_gram81_run0.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a985)) = box35051_10_gram81_run8 := by decide +kernel

private def box35051_10_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram81_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a65391537062))).map Grid.toRows)
private def box35051_10_gram81_run16 : Option (Grid 11) := box35051_10_gram81_run16Rows.map Grid.ofRows
private theorem box35051_10_gram81_run16_eq : (box35051_10_gram81_run8.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a65391537062)) = box35051_10_gram81_run16 := by decide +kernel

private def box35051_10_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram81_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a051854195318031))).map Grid.toRows)
private def box35051_10_gram81_run24 : Option (Grid 11) := box35051_10_gram81_run24Rows.map Grid.ofRows
private theorem box35051_10_gram81_run24_eq : (box35051_10_gram81_run16.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a051854195318031)) = box35051_10_gram81_run24 := by decide +kernel

private def box35051_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram81_run24.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a480428021808230))).map Grid.toRows)
private def box35051_10_gram81_run32 : Option (Grid 11) := box35051_10_gram81_run32Rows.map Grid.ofRows
private theorem box35051_10_gram81_run32_eq : (box35051_10_gram81_run24.bind (run row35051Orientation.signs 8 0x4320321042a7a2744381408132618490a480428021808230)) = box35051_10_gram81_run32 := by decide +kernel

private def box35051_10_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram81_run32.bind (run row35051Orientation.signs 4 0x4320321042a7a274))).map Grid.toRows)
private def box35051_10_gram81_run40 : Option (Grid 11) := box35051_10_gram81_run40Rows.map Grid.ofRows
private theorem box35051_10_gram81_run40_eq : (box35051_10_gram81_run32.bind (run row35051Orientation.signs 4 0x4320321042a7a274)) = box35051_10_gram81_run40 := by decide +kernel

private theorem box35051_10_gram81_run : box35051_10_gram73_right.bind (run row35051Orientation.signs 44 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a98585938193804354914391509195319031) = box35051_10_gram81_run40 :=
  run_from_eq row35051Orientation.signs 8 36 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a98585938193804354914391509195319031 box35051_10_gram81_run0_eq (run_from_eq row35051Orientation.signs 8 28 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a985 box35051_10_gram81_run8_eq (run_from_eq row35051Orientation.signs 8 20 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a65391537062 box35051_10_gram81_run16_eq (run_from_eq row35051Orientation.signs 8 12 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a051854195318031 box35051_10_gram81_run24_eq (run_from_eq row35051Orientation.signs 8 4 0x4320321042a7a2744381408132618490a480428021808230 box35051_10_gram81_run32_eq (box35051_10_gram81_run40_eq)))))

def box35051_10_gram81 : Tree 11 := .close 44 0x4320321042a7a2744381408132618490a48042802180823082a76195a095a985a05185419531803184908740a16585938193a6539153706240815341803160318490a3986195a98585938193804354914391509195319031
private theorem box35051_10_gram81_checked : box35051_10_gram81.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram81_run (by decide +kernel)

def box35051_10_gram73 : Tree 11 := .split 4 0xa695a98585939153 1 9 (152760100385838) box35051_10_gram74 box35051_10_gram81
private theorem box35051_10_gram73_checked : box35051_10_gram73.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram73_run box35051_10_gram73_left_eq box35051_10_gram73_right_eq box35051_10_gram74_checked box35051_10_gram81_checked

private def box35051_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram72_right.bind (run row35051Orientation.signs 8 0xa983a685a365a398a6958695a9858593))).map Grid.toRows)
private def box35051_10_gram82_run0 : Option (Grid 11) := box35051_10_gram82_run0Rows.map Grid.ofRows
private theorem box35051_10_gram82_run0_eq : (box35051_10_gram72_right.bind (run row35051Orientation.signs 8 0xa983a685a365a398a6958695a9858593)) = box35051_10_gram82_run0 := by decide +kernel

private theorem box35051_10_gram82_run : box35051_10_gram72_right.bind (run row35051Orientation.signs 8 0xa983a685a365a398a6958695a9858593) = box35051_10_gram82_run0 :=
  box35051_10_gram82_run0_eq

private def box35051_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram82_run0 0 0 1 9 (157119895603415) false).map Grid.toRows)
private def box35051_10_gram82_left : Option (Grid 11) := box35051_10_gram82_leftRows.map Grid.ofRows
private theorem box35051_10_gram82_left_eq : splitChild? row35051Orientation.signs box35051_10_gram82_run0 0 0 1 9 (157119895603415) false = box35051_10_gram82_left := by decide +kernel

private def box35051_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram82_run0 0 0 1 9 (157119895603415) true).map Grid.toRows)
private def box35051_10_gram82_right : Option (Grid 11) := box35051_10_gram82_rightRows.map Grid.ofRows
private theorem box35051_10_gram82_right_eq : splitChild? row35051Orientation.signs box35051_10_gram82_run0 0 0 1 9 (157119895603415) true = box35051_10_gram82_right := by decide +kernel

private def box35051_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram82_left.bind (run row35051Orientation.signs 5 0x40314381819343919031))).map Grid.toRows)
private def box35051_10_gram83_run0 : Option (Grid 11) := box35051_10_gram83_run0Rows.map Grid.ofRows
private theorem box35051_10_gram83_run0_eq : (box35051_10_gram82_left.bind (run row35051Orientation.signs 5 0x40314381819343919031)) = box35051_10_gram83_run0 := by decide +kernel

private theorem box35051_10_gram83_run : box35051_10_gram82_left.bind (run row35051Orientation.signs 5 0x40314381819343919031) = box35051_10_gram83_run0 :=
  box35051_10_gram83_run0_eq

private def box35051_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram83_run0 0 0 5 9 (-26526535908409) false).map Grid.toRows)
private def box35051_10_gram83_left : Option (Grid 11) := box35051_10_gram83_leftRows.map Grid.ofRows
private theorem box35051_10_gram83_left_eq : splitChild? row35051Orientation.signs box35051_10_gram83_run0 0 0 5 9 (-26526535908409) false = box35051_10_gram83_left := by decide +kernel

private def box35051_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_10_gram83_run0 0 0 5 9 (-26526535908409) true).map Grid.toRows)
private def box35051_10_gram83_right : Option (Grid 11) := box35051_10_gram83_rightRows.map Grid.ofRows
private theorem box35051_10_gram83_right_eq : splitChild? row35051Orientation.signs box35051_10_gram83_run0 0 0 5 9 (-26526535908409) true = box35051_10_gram83_right := by decide +kernel

private def box35051_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram83_left.bind (run row35051Orientation.signs 8 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398a395a983a398a395a983a398a395a985))).map Grid.toRows)
private def box35051_10_gram84_run0 : Option (Grid 11) := box35051_10_gram84_run0Rows.map Grid.ofRows
private theorem box35051_10_gram84_run0_eq : (box35051_10_gram83_left.bind (run row35051Orientation.signs 8 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398a395a983a398a395a983a398a395a985)) = box35051_10_gram84_run0 := by decide +kernel

private def box35051_10_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram84_run0.bind (run row35051Orientation.signs 8 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398))).map Grid.toRows)
private def box35051_10_gram84_run8 : Option (Grid 11) := box35051_10_gram84_run8Rows.map Grid.ofRows
private theorem box35051_10_gram84_run8_eq : (box35051_10_gram84_run0.bind (run row35051Orientation.signs 8 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398)) = box35051_10_gram84_run8 := by decide +kernel

private def box35051_10_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram84_run8.bind (run row35051Orientation.signs 8 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263))).map Grid.toRows)
private def box35051_10_gram84_run16 : Option (Grid 11) := box35051_10_gram84_run16Rows.map Grid.ofRows
private theorem box35051_10_gram84_run16_eq : (box35051_10_gram84_run8.bind (run row35051Orientation.signs 8 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263)) = box35051_10_gram84_run16 := by decide +kernel

private def box35051_10_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram84_run16.bind (run row35051Orientation.signs 6 0x5263524343915431324053a9))).map Grid.toRows)
private def box35051_10_gram84_run24 : Option (Grid 11) := box35051_10_gram84_run24Rows.map Grid.ofRows
private theorem box35051_10_gram84_run24_eq : (box35051_10_gram84_run16.bind (run row35051Orientation.signs 6 0x5263524343915431324053a9)) = box35051_10_gram84_run24 := by decide +kernel

private theorem box35051_10_gram84_run : box35051_10_gram83_left.bind (run row35051Orientation.signs 30 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398a395a983a398a395a983a398a395a985) = box35051_10_gram84_run24 :=
  run_from_eq row35051Orientation.signs 8 22 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398a395a983a398a395a983a398a395a985 box35051_10_gram84_run0_eq (run_from_eq row35051Orientation.signs 8 14 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398 box35051_10_gram84_run8_eq (run_from_eq row35051Orientation.signs 8 6 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263 box35051_10_gram84_run16_eq (box35051_10_gram84_run24_eq)))

def box35051_10_gram84 : Tree 11 := .close 30 0x5263524343915431324053a9a39842a791a5a4935493a193a983a263a653439153a9a39891a5a193a983a398a395a983a398a395a983a398a395a985
private theorem box35051_10_gram84_checked : box35051_10_gram84.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram83_left = true :=
  Tree.checkToFrom_close_eq box35051_10_gram84_run (by decide +kernel)

private def box35051_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram83_right.bind (run row35051Orientation.signs 4 0x5431549053965091))).map Grid.toRows)
private def box35051_10_gram85_run0 : Option (Grid 11) := box35051_10_gram85_run0Rows.map Grid.ofRows
private theorem box35051_10_gram85_run0_eq : (box35051_10_gram83_right.bind (run row35051Orientation.signs 4 0x5431549053965091)) = box35051_10_gram85_run0 := by decide +kernel

private theorem box35051_10_gram85_run : box35051_10_gram83_right.bind (run row35051Orientation.signs 4 0x5431549053965091) = box35051_10_gram85_run0 :=
  box35051_10_gram85_run0_eq

def box35051_10_gram85 : Tree 11 := .close 4 0x5431549053965091
private theorem box35051_10_gram85_checked : box35051_10_gram85.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram85_run (by decide +kernel)

def box35051_10_gram83 : Tree 11 := .split 5 0x40314381819343919031 5 9 (-26526535908409) box35051_10_gram84 box35051_10_gram85
private theorem box35051_10_gram83_checked : box35051_10_gram83.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box35051_10_gram83_run box35051_10_gram83_left_eq box35051_10_gram83_right_eq box35051_10_gram84_checked box35051_10_gram85_checked

private def box35051_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram82_right.bind (run row35051Orientation.signs 8 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a39860984081803181936193809150919031))).map Grid.toRows)
private def box35051_10_gram86_run0 : Option (Grid 11) := box35051_10_gram86_run0Rows.map Grid.ofRows
private theorem box35051_10_gram86_run0_eq : (box35051_10_gram82_right.bind (run row35051Orientation.signs 8 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a39860984081803181936193809150919031)) = box35051_10_gram86_run0 := by decide +kernel

private def box35051_10_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram86_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a398))).map Grid.toRows)
private def box35051_10_gram86_run8 : Option (Grid 11) := box35051_10_gram86_run8Rows.map Grid.ofRows
private theorem box35051_10_gram86_run8_eq : (box35051_10_gram86_run0.bind (run row35051Orientation.signs 8 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a398)) = box35051_10_gram86_run8 := by decide +kernel

private def box35051_10_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram86_run8.bind (run row35051Orientation.signs 8 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a980))).map Grid.toRows)
private def box35051_10_gram86_run16 : Option (Grid 11) := box35051_10_gram86_run16Rows.map Grid.ofRows
private theorem box35051_10_gram86_run16_eq : (box35051_10_gram86_run8.bind (run row35051Orientation.signs 8 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a980)) = box35051_10_gram86_run16 := by decide +kernel

private def box35051_10_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_10_gram86_run16.bind (run row35051Orientation.signs 7 0x42a7a263a653a480428082303210))).map Grid.toRows)
private def box35051_10_gram86_run24 : Option (Grid 11) := box35051_10_gram86_run24Rows.map Grid.ofRows
private theorem box35051_10_gram86_run24_eq : (box35051_10_gram86_run16.bind (run row35051Orientation.signs 7 0x42a7a263a653a480428082303210)) = box35051_10_gram86_run24 := by decide +kernel

private theorem box35051_10_gram86_run : box35051_10_gram82_right.bind (run row35051Orientation.signs 31 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a39860984081803181936193809150919031) = box35051_10_gram86_run24 :=
  run_from_eq row35051Orientation.signs 8 23 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a39860984081803181936193809150919031 box35051_10_gram86_run0_eq (run_from_eq row35051Orientation.signs 8 15 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a398 box35051_10_gram86_run8_eq (run_from_eq row35051Orientation.signs 8 7 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a980 box35051_10_gram86_run16_eq (box35051_10_gram86_run24_eq)))

def box35051_10_gram86 : Tree 11 := .close 31 0x42a7a263a653a480428082303210a398a983a0838261218082a7a395a9808740a065a083a653706284908230a39860984081803181936193809150919031
private theorem box35051_10_gram86_checked : box35051_10_gram86.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box35051_10_gram86_run (by decide +kernel)

def box35051_10_gram82 : Tree 11 := .split 8 0xa983a685a365a398a6958695a9858593 1 9 (157119895603415) box35051_10_gram83 box35051_10_gram86
private theorem box35051_10_gram82_checked : box35051_10_gram82.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram82_run box35051_10_gram82_left_eq box35051_10_gram82_right_eq box35051_10_gram83_checked box35051_10_gram86_checked

def box35051_10_gram72 : Tree 11 := .split 0 0x0 5 9 (-51157923586679) box35051_10_gram73 box35051_10_gram82
private theorem box35051_10_gram72_checked : box35051_10_gram72.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram72_run box35051_10_gram72_left_eq box35051_10_gram72_right_eq box35051_10_gram73_checked box35051_10_gram82_checked

def box35051_10_gram54 : Tree 11 := .split 0 0x0 1 9 (115293541550531) box35051_10_gram55 box35051_10_gram72
private theorem box35051_10_gram54_checked : box35051_10_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_10_gram54_run box35051_10_gram54_left_eq box35051_10_gram54_right_eq box35051_10_gram55_checked box35051_10_gram72_checked

def box35051_10_gram0 : Tree 11 := .split 14 0x3210213032102130321021303210213032102130a398918495636153 5 9 (-100420698943219) box35051_10_gram1 box35051_10_gram54
private theorem box35051_10_gram0_checked : box35051_10_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_10_start = true :=
  Tree.checkToFrom_split_eq box35051_10_gram0_run box35051_10_gram0_left_eq box35051_10_gram0_right_eq box35051_10_gram1_checked box35051_10_gram54_checked

def box35051_10 : CoherenceTree 11 := .box box35051_10_gram0

theorem box35051_10_checked : box35051_10.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box35051_10_gram0)
    box35051_10_start_eq box35051_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
