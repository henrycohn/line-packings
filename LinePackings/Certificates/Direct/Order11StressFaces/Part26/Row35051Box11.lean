module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
private def box35051_11_start : Option (Grid 11) := box35051_11_startRows.map Grid.ofRows
private theorem box35051_11_start_eq : (some (angleStart row35051Pattern row35051Cuts (198946249656300, 199376114722296))) = box35051_11_start := by decide +kernel

private def box35051_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_start.bind (run row35051Orientation.signs 8 0x3210213032102130321021303210213061539140))).map Grid.toRows)
private def box35051_11_gram0_run0 : Option (Grid 11) := box35051_11_gram0_run0Rows.map Grid.ofRows
private theorem box35051_11_gram0_run0_eq : (box35051_11_start.bind (run row35051Orientation.signs 8 0x3210213032102130321021303210213061539140)) = box35051_11_gram0_run0 := by decide +kernel

private def box35051_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram0_run0.bind (run row35051Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box35051_11_gram0_run8 : Option (Grid 11) := box35051_11_gram0_run8Rows.map Grid.ofRows
private theorem box35051_11_gram0_run8_eq : (box35051_11_gram0_run0.bind (run row35051Orientation.signs 2 0x32102130)) = box35051_11_gram0_run8 := by decide +kernel

private theorem box35051_11_gram0_run : box35051_11_start.bind (run row35051Orientation.signs 10 0x3210213032102130321021303210213061539140) = box35051_11_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x3210213032102130321021303210213061539140 box35051_11_gram0_run0_eq (box35051_11_gram0_run8_eq)

private def box35051_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram0_run8 0 0 5 9 (-100353115613926) false).map Grid.toRows)
private def box35051_11_gram0_left : Option (Grid 11) := box35051_11_gram0_leftRows.map Grid.ofRows
private theorem box35051_11_gram0_left_eq : splitChild? row35051Orientation.signs box35051_11_gram0_run8 0 0 5 9 (-100353115613926) false = box35051_11_gram0_left := by decide +kernel

private def box35051_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram0_run8 0 0 5 9 (-100353115613926) true).map Grid.toRows)
private def box35051_11_gram0_right : Option (Grid 11) := box35051_11_gram0_rightRows.map Grid.ofRows
private theorem box35051_11_gram0_right_eq : splitChild? row35051Orientation.signs box35051_11_gram0_run8 0 0 5 9 (-100353115613926) true = box35051_11_gram0_right := by decide +kernel

private def box35051_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram0_left.bind (run row35051Orientation.signs 1 0x5296))).map Grid.toRows)
private def box35051_11_gram1_run0 : Option (Grid 11) := box35051_11_gram1_run0Rows.map Grid.ofRows
private theorem box35051_11_gram1_run0_eq : (box35051_11_gram0_left.bind (run row35051Orientation.signs 1 0x5296)) = box35051_11_gram1_run0 := by decide +kernel

private theorem box35051_11_gram1_run : box35051_11_gram0_left.bind (run row35051Orientation.signs 1 0x5296) = box35051_11_gram1_run0 :=
  box35051_11_gram1_run0_eq

private def box35051_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram1_run0 0 0 1 9 (92378636064320) false).map Grid.toRows)
private def box35051_11_gram1_left : Option (Grid 11) := box35051_11_gram1_leftRows.map Grid.ofRows
private theorem box35051_11_gram1_left_eq : splitChild? row35051Orientation.signs box35051_11_gram1_run0 0 0 1 9 (92378636064320) false = box35051_11_gram1_left := by decide +kernel

private def box35051_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram1_run0 0 0 1 9 (92378636064320) true).map Grid.toRows)
private def box35051_11_gram1_right : Option (Grid 11) := box35051_11_gram1_rightRows.map Grid.ofRows
private theorem box35051_11_gram1_right_eq : splitChild? row35051Orientation.signs box35051_11_gram1_run0 0 0 1 9 (92378636064320) true = box35051_11_gram1_right := by decide +kernel

private theorem box35051_11_gram2_run : box35051_11_gram1_left.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram1_left :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram1_left

private def box35051_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram1_left 0 0 5 9 (-149864615168111) false).map Grid.toRows)
private def box35051_11_gram2_left : Option (Grid 11) := box35051_11_gram2_leftRows.map Grid.ofRows
private theorem box35051_11_gram2_left_eq : splitChild? row35051Orientation.signs box35051_11_gram1_left 0 0 5 9 (-149864615168111) false = box35051_11_gram2_left := by decide +kernel

private def box35051_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram1_left 0 0 5 9 (-149864615168111) true).map Grid.toRows)
private def box35051_11_gram2_right : Option (Grid 11) := box35051_11_gram2_rightRows.map Grid.ofRows
private theorem box35051_11_gram2_right_eq : splitChild? row35051Orientation.signs box35051_11_gram1_left 0 0 5 9 (-149864615168111) true = box35051_11_gram2_right := by decide +kernel

private def box35051_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram2_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a953a398a953))).map Grid.toRows)
private def box35051_11_gram3_run0 : Option (Grid 11) := box35051_11_gram3_run0Rows.map Grid.ofRows
private theorem box35051_11_gram3_run0_eq : (box35051_11_gram2_left.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a953a398a953)) = box35051_11_gram3_run0 := by decide +kernel

private def box35051_11_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram3_run0.bind (run row35051Orientation.signs 1 0xa398))).map Grid.toRows)
private def box35051_11_gram3_run8 : Option (Grid 11) := box35051_11_gram3_run8Rows.map Grid.ofRows
private theorem box35051_11_gram3_run8_eq : (box35051_11_gram3_run0.bind (run row35051Orientation.signs 1 0xa398)) = box35051_11_gram3_run8 := by decide +kernel

private theorem box35051_11_gram3_run : box35051_11_gram2_left.bind (run row35051Orientation.signs 9 0xa398a983a398a983a398a983a953a398a953) = box35051_11_gram3_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa398a983a398a983a398a983a953a398a953 box35051_11_gram3_run0_eq (box35051_11_gram3_run8_eq)

private def box35051_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram3_run8 0 0 1 9 (62517035790479) false).map Grid.toRows)
private def box35051_11_gram3_left : Option (Grid 11) := box35051_11_gram3_leftRows.map Grid.ofRows
private theorem box35051_11_gram3_left_eq : splitChild? row35051Orientation.signs box35051_11_gram3_run8 0 0 1 9 (62517035790479) false = box35051_11_gram3_left := by decide +kernel

private def box35051_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram3_run8 0 0 1 9 (62517035790479) true).map Grid.toRows)
private def box35051_11_gram3_right : Option (Grid 11) := box35051_11_gram3_rightRows.map Grid.ofRows
private theorem box35051_11_gram3_right_eq : splitChild? row35051Orientation.signs box35051_11_gram3_run8 0 0 1 9 (62517035790479) true = box35051_11_gram3_right := by decide +kernel

private def box35051_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram3_left.bind (run row35051Orientation.signs 8 0x908380419510819390838041403191848193849143918091))).map Grid.toRows)
private def box35051_11_gram4_run0 : Option (Grid 11) := box35051_11_gram4_run0Rows.map Grid.ofRows
private theorem box35051_11_gram4_run0_eq : (box35051_11_gram3_left.bind (run row35051Orientation.signs 8 0x908380419510819390838041403191848193849143918091)) = box35051_11_gram4_run0 := by decide +kernel

private def box35051_11_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram4_run0.bind (run row35051Orientation.signs 4 0x9083804195108193))).map Grid.toRows)
private def box35051_11_gram4_run8 : Option (Grid 11) := box35051_11_gram4_run8Rows.map Grid.ofRows
private theorem box35051_11_gram4_run8_eq : (box35051_11_gram4_run0.bind (run row35051Orientation.signs 4 0x9083804195108193)) = box35051_11_gram4_run8 := by decide +kernel

private theorem box35051_11_gram4_run : box35051_11_gram3_left.bind (run row35051Orientation.signs 12 0x908380419510819390838041403191848193849143918091) = box35051_11_gram4_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x908380419510819390838041403191848193849143918091 box35051_11_gram4_run0_eq (box35051_11_gram4_run8_eq)

private def box35051_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram4_run8 0 0 5 9 (-171764736837709) false).map Grid.toRows)
private def box35051_11_gram4_left : Option (Grid 11) := box35051_11_gram4_leftRows.map Grid.ofRows
private theorem box35051_11_gram4_left_eq : splitChild? row35051Orientation.signs box35051_11_gram4_run8 0 0 5 9 (-171764736837709) false = box35051_11_gram4_left := by decide +kernel

private def box35051_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram4_run8 0 0 5 9 (-171764736837709) true).map Grid.toRows)
private def box35051_11_gram4_right : Option (Grid 11) := box35051_11_gram4_rightRows.map Grid.ofRows
private theorem box35051_11_gram4_right_eq : splitChild? row35051Orientation.signs box35051_11_gram4_run8 0 0 5 9 (-171764736837709) true = box35051_11_gram4_right := by decide +kernel

private def box35051_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram4_left.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a398539843956195859460947354715485935263a953645354915391))).map Grid.toRows)
private def box35051_11_gram5_run0 : Option (Grid 11) := box35051_11_gram5_run0Rows.map Grid.ofRows
private theorem box35051_11_gram5_run0_eq : (box35051_11_gram4_left.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a398539843956195859460947354715485935263a953645354915391)) = box35051_11_gram5_run0 := by decide +kernel

private def box35051_11_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram5_run0.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a39853984395619585946094))).map Grid.toRows)
private def box35051_11_gram5_run8 : Option (Grid 11) := box35051_11_gram5_run8Rows.map Grid.ofRows
private theorem box35051_11_gram5_run8_eq : (box35051_11_gram5_run0.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a39853984395619585946094)) = box35051_11_gram5_run8 := by decide +kernel

private def box35051_11_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram5_run8.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3a263a653a45342538691734150415031))).map Grid.toRows)
private def box35051_11_gram5_run16 : Option (Grid 11) := box35051_11_gram5_run16Rows.map Grid.ofRows
private theorem box35051_11_gram5_run16_eq : (box35051_11_gram5_run8.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3a263a653a45342538691734150415031)) = box35051_11_gram5_run16 := by decide +kernel

private def box35051_11_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram5_run16.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3))).map Grid.toRows)
private def box35051_11_gram5_run24 : Option (Grid 11) := box35051_11_gram5_run24Rows.map Grid.ofRows
private theorem box35051_11_gram5_run24_eq : (box35051_11_gram5_run16.bind (run row35051Orientation.signs 8 0x42909250924052404230321042a732a7a386735475a3)) = box35051_11_gram5_run24 := by decide +kernel

private def box35051_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram5_run24.bind (run row35051Orientation.signs 3 0x429092509240))).map Grid.toRows)
private def box35051_11_gram5_run32 : Option (Grid 11) := box35051_11_gram5_run32Rows.map Grid.ofRows
private theorem box35051_11_gram5_run32_eq : (box35051_11_gram5_run24.bind (run row35051Orientation.signs 3 0x429092509240)) = box35051_11_gram5_run32 := by decide +kernel

private theorem box35051_11_gram5_run : box35051_11_gram4_left.bind (run row35051Orientation.signs 35 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a398539843956195859460947354715485935263a953645354915391) = box35051_11_gram5_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a398539843956195859460947354715485935263a953645354915391 box35051_11_gram5_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a39853984395619585946094 box35051_11_gram5_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x42909250924052404230321042a732a7a386735475a3a263a653a45342538691734150415031 box35051_11_gram5_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x42909250924052404230321042a732a7a386735475a3 box35051_11_gram5_run24_eq (box35051_11_gram5_run32_eq))))

def box35051_11_gram5 : Tree 11 := .close 35 0x42909250924052404230321042a732a7a386735475a3a263a653a4534253869173415041503140312160a398539843956195859460947354715485935263a953645354915391
private theorem box35051_11_gram5_checked : box35051_11_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram5_run (by decide +kernel)

private theorem box35051_11_gram6_run : box35051_11_gram4_right.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram4_right :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram4_right

private def box35051_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram4_right 0 0 1 9 (48937847661982) false).map Grid.toRows)
private def box35051_11_gram6_left : Option (Grid 11) := box35051_11_gram6_leftRows.map Grid.ofRows
private theorem box35051_11_gram6_left_eq : splitChild? row35051Orientation.signs box35051_11_gram4_right 0 0 1 9 (48937847661982) false = box35051_11_gram6_left := by decide +kernel

private def box35051_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram4_right 0 0 1 9 (48937847661982) true).map Grid.toRows)
private def box35051_11_gram6_right : Option (Grid 11) := box35051_11_gram6_rightRows.map Grid.ofRows
private theorem box35051_11_gram6_right_eq : splitChild? row35051Orientation.signs box35051_11_gram4_right 0 0 1 9 (48937847661982) true = box35051_11_gram6_right := by decide +kernel

private def box35051_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram6_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a0839143869154914391809182308695619581949143439180919041))).map Grid.toRows)
private def box35051_11_gram7_run0 : Option (Grid 11) := box35051_11_gram7_run0Rows.map Grid.ofRows
private theorem box35051_11_gram7_run0_eq : (box35051_11_gram6_left.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a0839143869154914391809182308695619581949143439180919041)) = box35051_11_gram7_run0 := by decide +kernel

private def box35051_11_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram7_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a08391438691549143918091))).map Grid.toRows)
private def box35051_11_gram7_run8 : Option (Grid 11) := box35051_11_gram7_run8Rows.map Grid.ofRows
private theorem box35051_11_gram7_run8_eq : (box35051_11_gram7_run0.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a08391438691549143918091)) = box35051_11_gram7_run8 := by decide +kernel

private def box35051_11_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram7_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a695))).map Grid.toRows)
private def box35051_11_gram7_run16 : Option (Grid 11) := box35051_11_gram7_run16Rows.map Grid.ofRows
private theorem box35051_11_gram7_run16_eq : (box35051_11_gram7_run8.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a695)) = box35051_11_gram7_run16 := by decide +kernel

private def box35051_11_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram7_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a65386918091))).map Grid.toRows)
private def box35051_11_gram7_run24 : Option (Grid 11) := box35051_11_gram7_run24Rows.map Grid.ofRows
private theorem box35051_11_gram7_run24_eq : (box35051_11_gram7_run16.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a65386918091)) = box35051_11_gram7_run24 := by decide +kernel

private def box35051_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram7_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261))).map Grid.toRows)
private def box35051_11_gram7_run32 : Option (Grid 11) := box35051_11_gram7_run32Rows.map Grid.ofRows
private theorem box35051_11_gram7_run32_eq : (box35051_11_gram7_run24.bind (run row35051Orientation.signs 8 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261)) = box35051_11_gram7_run32 := by decide +kernel

private def box35051_11_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram7_run32.bind (run row35051Orientation.signs 7 0xa0747092a08297429281a4802180))).map Grid.toRows)
private def box35051_11_gram7_run40 : Option (Grid 11) := box35051_11_gram7_run40Rows.map Grid.ofRows
private theorem box35051_11_gram7_run40_eq : (box35051_11_gram7_run32.bind (run row35051Orientation.signs 7 0xa0747092a08297429281a4802180)) = box35051_11_gram7_run40 := by decide +kernel

private theorem box35051_11_gram7_run : box35051_11_gram6_left.bind (run row35051Orientation.signs 47 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a0839143869154914391809182308695619581949143439180919041) = box35051_11_gram7_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a0839143869154914391809182308695619581949143439180919041 box35051_11_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 31 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a08391438691549143918091 box35051_11_gram7_run8_eq (run_from_eq row35051Orientation.signs 8 23 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a695 box35051_11_gram7_run16_eq (run_from_eq row35051Orientation.signs 8 15 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a65386918091 box35051_11_gram7_run24_eq (run_from_eq row35051Orientation.signs 8 7 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261 box35051_11_gram7_run32_eq (box35051_11_gram7_run40_eq)))))

def box35051_11_gram7 : Tree 11 := .close 47 0xa0747092a08297429281a48021808240a09842a7a983a083a263a6538261a480428021803210a386a653869180918261a051504140312180a386a186a69561958193a0839143869154914391809182308695619581949143439180919041
private theorem box35051_11_gram7_checked : box35051_11_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram7_run (by decide +kernel)

private def box35051_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram6_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695619585948193a0835491439150919031))).map Grid.toRows)
private def box35051_11_gram8_run0 : Option (Grid 11) := box35051_11_gram8_run0Rows.map Grid.ofRows
private theorem box35051_11_gram8_run0_eq : (box35051_11_gram6_right.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695619585948193a0835491439150919031)) = box35051_11_gram8_run0 := by decide +kernel

private def box35051_11_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram8_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695))).map Grid.toRows)
private def box35051_11_gram8_run8 : Option (Grid 11) := box35051_11_gram8_run8Rows.map Grid.ofRows
private theorem box35051_11_gram8_run8_eq : (box35051_11_gram8_run0.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695)) = box35051_11_gram8_run8 := by decide +kernel

private def box35051_11_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram8_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a6538261))).map Grid.toRows)
private def box35051_11_gram8_run16 : Option (Grid 11) := box35051_11_gram8_run16Rows.map Grid.ofRows
private theorem box35051_11_gram8_run16_eq : (box35051_11_gram8_run8.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a6538261)) = box35051_11_gram8_run16 := by decide +kernel

private def box35051_11_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram8_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386))).map Grid.toRows)
private def box35051_11_gram8_run24 : Option (Grid 11) := box35051_11_gram8_run24Rows.map Grid.ofRows
private theorem box35051_11_gram8_run24_eq : (box35051_11_gram8_run16.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386)) = box35051_11_gram8_run24 := by decide +kernel

private def box35051_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram8_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7))).map Grid.toRows)
private def box35051_11_gram8_run32 : Option (Grid 11) := box35051_11_gram8_run32Rows.map Grid.ofRows
private theorem box35051_11_gram8_run32_eq : (box35051_11_gram8_run24.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7)) = box35051_11_gram8_run32 := by decide +kernel

private def box35051_11_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram8_run32.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453))).map Grid.toRows)
private def box35051_11_gram8_run40 : Option (Grid 11) := box35051_11_gram8_run40Rows.map Grid.ofRows
private theorem box35051_11_gram8_run40_eq : (box35051_11_gram8_run32.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453)) = box35051_11_gram8_run40 := by decide +kernel

private def box35051_11_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram8_run40.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a2902190))).map Grid.toRows)
private def box35051_11_gram8_run48 : Option (Grid 11) := box35051_11_gram8_run48Rows.map Grid.ofRows
private theorem box35051_11_gram8_run48_eq : (box35051_11_gram8_run40.bind (run row35051Orientation.signs 8 0xa074a054a4537092a47297424231a2902190)) = box35051_11_gram8_run48 := by decide +kernel

private def box35051_11_gram8_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram8_run48.bind (run row35051Orientation.signs 1 0xa074))).map Grid.toRows)
private def box35051_11_gram8_run56 : Option (Grid 11) := box35051_11_gram8_run56Rows.map Grid.ofRows
private theorem box35051_11_gram8_run56_eq : (box35051_11_gram8_run48.bind (run row35051Orientation.signs 1 0xa074)) = box35051_11_gram8_run56 := by decide +kernel

private theorem box35051_11_gram8_run : box35051_11_gram6_right.bind (run row35051Orientation.signs 57 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695619585948193a0835491439150919031) = box35051_11_gram8_run56 :=
  run_from_eq row35051Orientation.signs 8 49 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695619585948193a0835491439150919031 box35051_11_gram8_run0_eq (run_from_eq row35051Orientation.signs 8 41 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695 box35051_11_gram8_run8_eq (run_from_eq row35051Orientation.signs 8 33 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a6538261 box35051_11_gram8_run16_eq (run_from_eq row35051Orientation.signs 8 25 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386 box35051_11_gram8_run24_eq (run_from_eq row35051Orientation.signs 8 17 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7 box35051_11_gram8_run32_eq (run_from_eq row35051Orientation.signs 8 9 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453 box35051_11_gram8_run40_eq (run_from_eq row35051Orientation.signs 8 1 0xa074a054a4537092a47297424231a2902190 box35051_11_gram8_run48_eq (box35051_11_gram8_run56_eq)))))))

def box35051_11_gram8 : Tree 11 := .close 57 0xa074a054a4537092a47297424231a29021909240321042a7a386a983a263a653a453928186214290219092808240321042a7a386a263a653a453826121803210a386a6538261a0512180a386a186a653826121808691849180918261403182308695619585948193a0835491439150919031
private theorem box35051_11_gram8_checked : box35051_11_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram8_run (by decide +kernel)

def box35051_11_gram6 : Tree 11 := .split 0 0x0 1 9 (48937847661982) box35051_11_gram7 box35051_11_gram8
private theorem box35051_11_gram6_checked : box35051_11_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram6_run box35051_11_gram6_left_eq box35051_11_gram6_right_eq box35051_11_gram7_checked box35051_11_gram8_checked

def box35051_11_gram4 : Tree 11 := .split 12 0x908380419510819390838041403191848193849143918091 5 9 (-171764736837709) box35051_11_gram5 box35051_11_gram6
private theorem box35051_11_gram4_checked : box35051_11_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram4_run box35051_11_gram4_left_eq box35051_11_gram4_right_eq box35051_11_gram5_checked box35051_11_gram6_checked

private def box35051_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram3_right.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193a9835263549153914391509190319510))).map Grid.toRows)
private def box35051_11_gram9_run0 : Option (Grid 11) := box35051_11_gram9_run0Rows.map Grid.ofRows
private theorem box35051_11_gram9_run0_eq : (box35051_11_gram3_right.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193a9835263549153914391509190319510)) = box35051_11_gram9_run0 := by decide +kernel

private def box35051_11_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram9_run0.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193))).map Grid.toRows)
private def box35051_11_gram9_run8 : Option (Grid 11) := box35051_11_gram9_run8Rows.map Grid.ofRows
private theorem box35051_11_gram9_run8_eq : (box35051_11_gram9_run0.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193)) = box35051_11_gram9_run8 := by decide +kernel

private def box35051_11_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram9_run8.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a653869185918741734140317590))).map Grid.toRows)
private def box35051_11_gram9_run16 : Option (Grid 11) := box35051_11_gram9_run16Rows.map Grid.ofRows
private theorem box35051_11_gram9_run16_eq : (box35051_11_gram9_run8.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a653869185918741734140317590)) = box35051_11_gram9_run16 := by decide +kernel

private def box35051_11_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram9_run16.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a38661959265))).map Grid.toRows)
private def box35051_11_gram9_run24 : Option (Grid 11) := box35051_11_gram9_run24Rows.map Grid.ofRows
private theorem box35051_11_gram9_run24_eq : (box35051_11_gram9_run16.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a38661959265)) = box35051_11_gram9_run24 := by decide +kernel

private def box35051_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram9_run24.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453))).map Grid.toRows)
private def box35051_11_gram9_run32 : Option (Grid 11) := box35051_11_gram9_run32Rows.map Grid.ofRows
private theorem box35051_11_gram9_run32_eq : (box35051_11_gram9_run24.bind (run row35051Orientation.signs 8 0x527475a34290524042a7a386735475a3a263a653a453)) = box35051_11_gram9_run32 := by decide +kernel

private def box35051_11_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram9_run32.bind (run row35051Orientation.signs 3 0x527475a34290))).map Grid.toRows)
private def box35051_11_gram9_run40 : Option (Grid 11) := box35051_11_gram9_run40Rows.map Grid.ofRows
private theorem box35051_11_gram9_run40_eq : (box35051_11_gram9_run32.bind (run row35051Orientation.signs 3 0x527475a34290)) = box35051_11_gram9_run40 := by decide +kernel

private theorem box35051_11_gram9_run : box35051_11_gram3_right.bind (run row35051Orientation.signs 43 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193a9835263549153914391509190319510) = box35051_11_gram9_run40 :=
  run_from_eq row35051Orientation.signs 8 35 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193a9835263549153914391509190319510 box35051_11_gram9_run0_eq (run_from_eq row35051Orientation.signs 8 27 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193 box35051_11_gram9_run8_eq (run_from_eq row35051Orientation.signs 8 19 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a653869185918741734140317590 box35051_11_gram9_run16_eq (run_from_eq row35051Orientation.signs 8 11 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a38661959265 box35051_11_gram9_run24_eq (run_from_eq row35051Orientation.signs 8 3 0x527475a34290524042a7a386735475a3a263a653a453 box35051_11_gram9_run32_eq (box35051_11_gram9_run40_eq)))))

def box35051_11_gram9 : Tree 11 := .close 43 0x527475a34290524042a7a386735475a3a263a653a453869192612190321075a8a386619592657354a6538691859187417341403175902150951053105210a398619571548193a9835263549153914391509190319510
private theorem box35051_11_gram9_checked : box35051_11_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram9_run (by decide +kernel)

def box35051_11_gram3 : Tree 11 := .split 9 0xa398a983a398a983a398a983a953a398a953 1 9 (62517035790479) box35051_11_gram4 box35051_11_gram9
private theorem box35051_11_gram3_checked : box35051_11_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram3_run box35051_11_gram3_left_eq box35051_11_gram3_right_eq box35051_11_gram4_checked box35051_11_gram9_checked

private theorem box35051_11_gram10_run : box35051_11_gram2_right.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram2_right :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram2_right

private def box35051_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram2_right 0 0 1 9 (62517035790479) false).map Grid.toRows)
private def box35051_11_gram10_left : Option (Grid 11) := box35051_11_gram10_leftRows.map Grid.ofRows
private theorem box35051_11_gram10_left_eq : splitChild? row35051Orientation.signs box35051_11_gram2_right 0 0 1 9 (62517035790479) false = box35051_11_gram10_left := by decide +kernel

private def box35051_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram2_right 0 0 1 9 (62517035790479) true).map Grid.toRows)
private def box35051_11_gram10_right : Option (Grid 11) := box35051_11_gram10_rightRows.map Grid.ofRows
private theorem box35051_11_gram10_right_eq : splitChild? row35051Orientation.signs box35051_11_gram2_right 0 0 1 9 (62517035790479) true = box35051_11_gram10_right := by decide +kernel

private def box35051_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram10_left.bind (run row35051Orientation.signs 8 0x809180415041403191848193a08384915491918485938493819343918531918484938193439180919041))).map Grid.toRows)
private def box35051_11_gram11_run0 : Option (Grid 11) := box35051_11_gram11_run0Rows.map Grid.ofRows
private theorem box35051_11_gram11_run0_eq : (box35051_11_gram10_left.bind (run row35051Orientation.signs 8 0x809180415041403191848193a08384915491918485938493819343918531918484938193439180919041)) = box35051_11_gram11_run0 := by decide +kernel

private def box35051_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram11_run0.bind (run row35051Orientation.signs 8 0x809180415041403191848193a083849154919184859384938193))).map Grid.toRows)
private def box35051_11_gram11_run8 : Option (Grid 11) := box35051_11_gram11_run8Rows.map Grid.ofRows
private theorem box35051_11_gram11_run8_eq : (box35051_11_gram11_run0.bind (run row35051Orientation.signs 8 0x809180415041403191848193a083849154919184859384938193)) = box35051_11_gram11_run8 := by decide +kernel

private def box35051_11_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram11_run8.bind (run row35051Orientation.signs 5 0x80918041504140319184))).map Grid.toRows)
private def box35051_11_gram11_run16 : Option (Grid 11) := box35051_11_gram11_run16Rows.map Grid.ofRows
private theorem box35051_11_gram11_run16_eq : (box35051_11_gram11_run8.bind (run row35051Orientation.signs 5 0x80918041504140319184)) = box35051_11_gram11_run16 := by decide +kernel

private theorem box35051_11_gram11_run : box35051_11_gram10_left.bind (run row35051Orientation.signs 21 0x809180415041403191848193a08384915491918485938493819343918531918484938193439180919041) = box35051_11_gram11_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x809180415041403191848193a08384915491918485938493819343918531918484938193439180919041 box35051_11_gram11_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x809180415041403191848193a083849154919184859384938193 box35051_11_gram11_run8_eq (box35051_11_gram11_run16_eq))

private def box35051_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram11_run16 0 0 5 9 (-125108865391019) false).map Grid.toRows)
private def box35051_11_gram11_left : Option (Grid 11) := box35051_11_gram11_leftRows.map Grid.ofRows
private theorem box35051_11_gram11_left_eq : splitChild? row35051Orientation.signs box35051_11_gram11_run16 0 0 5 9 (-125108865391019) false = box35051_11_gram11_left := by decide +kernel

private def box35051_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram11_run16 0 0 5 9 (-125108865391019) true).map Grid.toRows)
private def box35051_11_gram11_right : Option (Grid 11) := box35051_11_gram11_rightRows.map Grid.ofRows
private theorem box35051_11_gram11_right_eq : splitChild? row35051Orientation.signs box35051_11_gram11_run16 0 0 5 9 (-125108865391019) true = box35051_11_gram11_right := by decide +kernel

private theorem box35051_11_gram12_run : box35051_11_gram11_left.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram11_left :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram11_left

private def box35051_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram11_left 0 0 1 9 (48937847661982) false).map Grid.toRows)
private def box35051_11_gram12_left : Option (Grid 11) := box35051_11_gram12_leftRows.map Grid.ofRows
private theorem box35051_11_gram12_left_eq : splitChild? row35051Orientation.signs box35051_11_gram11_left 0 0 1 9 (48937847661982) false = box35051_11_gram12_left := by decide +kernel

private def box35051_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram11_left 0 0 1 9 (48937847661982) true).map Grid.toRows)
private def box35051_11_gram12_right : Option (Grid 11) := box35051_11_gram12_rightRows.map Grid.ofRows
private theorem box35051_11_gram12_right_eq : splitChild? row35051Orientation.signs box35051_11_gram11_left 0 0 1 9 (48937847661982) true = box35051_11_gram12_right := by decide +kernel

private def box35051_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram12_left.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480819480935093a0839143439180919041))).map Grid.toRows)
private def box35051_11_gram13_run0 : Option (Grid 11) := box35051_11_gram13_run0Rows.map Grid.ofRows
private theorem box35051_11_gram13_run0_eq : (box35051_11_gram12_left.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480819480935093a0839143439180919041)) = box35051_11_gram13_run0 := by decide +kernel

private def box35051_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram13_run0.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480))).map Grid.toRows)
private def box35051_11_gram13_run8 : Option (Grid 11) := box35051_11_gram13_run8Rows.map Grid.ofRows
private theorem box35051_11_gram13_run8_eq : (box35051_11_gram13_run0.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480)) = box35051_11_gram13_run8 := by decide +kernel

private def box35051_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram13_run8.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180))).map Grid.toRows)
private def box35051_11_gram13_run16 : Option (Grid 11) := box35051_11_gram13_run16Rows.map Grid.ofRows
private theorem box35051_11_gram13_run16_eq : (box35051_11_gram13_run8.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180)) = box35051_11_gram13_run16 := by decide +kernel

private def box35051_11_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram13_run16.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a0835263))).map Grid.toRows)
private def box35051_11_gram13_run24 : Option (Grid 11) := box35051_11_gram13_run24Rows.map Grid.ofRows
private theorem box35051_11_gram13_run24_eq : (box35051_11_gram13_run16.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a0835263)) = box35051_11_gram13_run24 := by decide +kernel

private def box35051_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram13_run24.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480))).map Grid.toRows)
private def box35051_11_gram13_run32 : Option (Grid 11) := box35051_11_gram13_run32Rows.map Grid.ofRows
private theorem box35051_11_gram13_run32_eq : (box35051_11_gram13_run24.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480)) = box35051_11_gram13_run32 := by decide +kernel

private def box35051_11_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram13_run32.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a253))).map Grid.toRows)
private def box35051_11_gram13_run40 : Option (Grid 11) := box35051_11_gram13_run40Rows.map Grid.ofRows
private theorem box35051_11_gram13_run40_eq : (box35051_11_gram13_run32.bind (run row35051Orientation.signs 8 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a253)) = box35051_11_gram13_run40 := by decide +kernel

private def box35051_11_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram13_run40.bind (run row35051Orientation.signs 7 0x32a632a5a2745263a653a4804250))).map Grid.toRows)
private def box35051_11_gram13_run48 : Option (Grid 11) := box35051_11_gram13_run48Rows.map Grid.ofRows
private theorem box35051_11_gram13_run48_eq : (box35051_11_gram13_run40.bind (run row35051Orientation.signs 7 0x32a632a5a2745263a653a4804250)) = box35051_11_gram13_run48 := by decide +kernel

private theorem box35051_11_gram13_run : box35051_11_gram12_left.bind (run row35051Orientation.signs 55 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480819480935093a0839143439180919041) = box35051_11_gram13_run48 :=
  run_from_eq row35051Orientation.signs 8 47 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480819480935093a0839143439180919041 box35051_11_gram13_run0_eq (run_from_eq row35051Orientation.signs 8 39 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480 box35051_11_gram13_run8_eq (run_from_eq row35051Orientation.signs 8 31 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180 box35051_11_gram13_run16_eq (run_from_eq row35051Orientation.signs 8 23 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a0835263 box35051_11_gram13_run24_eq (run_from_eq row35051Orientation.signs 8 15 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480 box35051_11_gram13_run32_eq (run_from_eq row35051Orientation.signs 8 7 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a253 box35051_11_gram13_run40_eq (box35051_11_gram13_run48_eq))))))

def box35051_11_gram13 : Tree 11 := .close 55 0x32a632a5a2745263a653a4804250325042a7a3868695a095a985a653a2538591549180915091504150314031a480a386a6958695a985a0548593a083526353913210a39891435491439180912180a940823081939143439180914031a480819480935093a0839143439180919041
private theorem box35051_11_gram13_checked : box35051_11_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram13_run (by decide +kernel)

private def box35051_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram12_right.bind (run row35051Orientation.signs 4 0x8230819380919031))).map Grid.toRows)
private def box35051_11_gram14_run0 : Option (Grid 11) := box35051_11_gram14_run0Rows.map Grid.ofRows
private theorem box35051_11_gram14_run0_eq : (box35051_11_gram12_right.bind (run row35051Orientation.signs 4 0x8230819380919031)) = box35051_11_gram14_run0 := by decide +kernel

private theorem box35051_11_gram14_run : box35051_11_gram12_right.bind (run row35051Orientation.signs 4 0x8230819380919031) = box35051_11_gram14_run0 :=
  box35051_11_gram14_run0_eq

private def box35051_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram14_run0 0 0 5 9 (-137486740279565) false).map Grid.toRows)
private def box35051_11_gram14_left : Option (Grid 11) := box35051_11_gram14_leftRows.map Grid.ofRows
private theorem box35051_11_gram14_left_eq : splitChild? row35051Orientation.signs box35051_11_gram14_run0 0 0 5 9 (-137486740279565) false = box35051_11_gram14_left := by decide +kernel

private def box35051_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram14_run0 0 0 5 9 (-137486740279565) true).map Grid.toRows)
private def box35051_11_gram14_right : Option (Grid 11) := box35051_11_gram14_rightRows.map Grid.ofRows
private theorem box35051_11_gram14_right_eq : splitChild? row35051Orientation.signs box35051_11_gram14_run0 0 0 5 9 (-137486740279565) true = box35051_11_gram14_right := by decide +kernel

private def box35051_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram14_left.bind (run row35051Orientation.signs 8 0xa983a386a695a983a386a3818261a186a695869561958593))).map Grid.toRows)
private def box35051_11_gram15_run0 : Option (Grid 11) := box35051_11_gram15_run0Rows.map Grid.ofRows
private theorem box35051_11_gram15_run0_eq : (box35051_11_gram14_left.bind (run row35051Orientation.signs 8 0xa983a386a695a983a386a3818261a186a695869561958593)) = box35051_11_gram15_run0 := by decide +kernel

private def box35051_11_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram15_run0.bind (run row35051Orientation.signs 4 0xa983a386a695a983))).map Grid.toRows)
private def box35051_11_gram15_run8 : Option (Grid 11) := box35051_11_gram15_run8Rows.map Grid.ofRows
private theorem box35051_11_gram15_run8_eq : (box35051_11_gram15_run0.bind (run row35051Orientation.signs 4 0xa983a386a695a983)) = box35051_11_gram15_run8 := by decide +kernel

private theorem box35051_11_gram15_run : box35051_11_gram14_left.bind (run row35051Orientation.signs 12 0xa983a386a695a983a386a3818261a186a695869561958593) = box35051_11_gram15_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0xa983a386a695a983a386a3818261a186a695869561958593 box35051_11_gram15_run0_eq (box35051_11_gram15_run8_eq)

private def box35051_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram15_run8 0 0 1 9 (55727441726230) false).map Grid.toRows)
private def box35051_11_gram15_left : Option (Grid 11) := box35051_11_gram15_leftRows.map Grid.ofRows
private theorem box35051_11_gram15_left_eq : splitChild? row35051Orientation.signs box35051_11_gram15_run8 0 0 1 9 (55727441726230) false = box35051_11_gram15_left := by decide +kernel

private def box35051_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram15_run8 0 0 1 9 (55727441726230) true).map Grid.toRows)
private def box35051_11_gram15_right : Option (Grid 11) := box35051_11_gram15_rightRows.map Grid.ofRows
private theorem box35051_11_gram15_right_eq : splitChild? row35051Orientation.signs box35051_11_gram15_run8 0 0 1 9 (55727441726230) true = box35051_11_gram15_right := by decide +kernel

private def box35051_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram15_left.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a1868193a083608386915491439180919031))).map Grid.toRows)
private def box35051_11_gram16_run0 : Option (Grid 11) := box35051_11_gram16_run0Rows.map Grid.ofRows
private theorem box35051_11_gram16_run0_eq : (box35051_11_gram15_left.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a1868193a083608386915491439180919031)) = box35051_11_gram16_run0 := by decide +kernel

private def box35051_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram16_run0.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a186))).map Grid.toRows)
private def box35051_11_gram16_run8 : Option (Grid 11) := box35051_11_gram16_run8Rows.map Grid.ofRows
private theorem box35051_11_gram16_run8_eq : (box35051_11_gram16_run0.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a186)) = box35051_11_gram16_run8 := by decide +kernel

private def box35051_11_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram16_run8.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a6537062))).map Grid.toRows)
private def box35051_11_gram16_run16 : Option (Grid 11) := box35051_11_gram16_run16Rows.map Grid.ofRows
private theorem box35051_11_gram16_run16_eq : (box35051_11_gram16_run8.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a6537062)) = box35051_11_gram16_run16 := by decide +kernel

private def box35051_11_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram16_run16.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a6533210))).map Grid.toRows)
private def box35051_11_gram16_run24 : Option (Grid 11) := box35051_11_gram16_run24Rows.map Grid.ofRows
private theorem box35051_11_gram16_run24_eq : (box35051_11_gram16_run16.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a6533210)) = box35051_11_gram16_run24 := by decide +kernel

private def box35051_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram16_run24.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621))).map Grid.toRows)
private def box35051_11_gram16_run32 : Option (Grid 11) := box35051_11_gram16_run32Rows.map Grid.ofRows
private theorem box35051_11_gram16_run32_eq : (box35051_11_gram16_run24.bind (run row35051Orientation.signs 8 0x705475a354a370927390a47097409240a3867092a082a472974292818621)) = box35051_11_gram16_run32 := by decide +kernel

private def box35051_11_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram16_run32.bind (run row35051Orientation.signs 7 0x705475a354a370927390a4709740))).map Grid.toRows)
private def box35051_11_gram16_run40 : Option (Grid 11) := box35051_11_gram16_run40Rows.map Grid.ofRows
private theorem box35051_11_gram16_run40_eq : (box35051_11_gram16_run32.bind (run row35051Orientation.signs 7 0x705475a354a370927390a4709740)) = box35051_11_gram16_run40 := by decide +kernel

private theorem box35051_11_gram16_run : box35051_11_gram15_left.bind (run row35051Orientation.signs 47 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a1868193a083608386915491439180919031) = box35051_11_gram16_run40 :=
  run_from_eq row35051Orientation.signs 8 39 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a1868193a083608386915491439180919031 box35051_11_gram16_run0_eq (run_from_eq row35051Orientation.signs 8 31 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a186 box35051_11_gram16_run8_eq (run_from_eq row35051Orientation.signs 8 23 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a6537062 box35051_11_gram16_run16_eq (run_from_eq row35051Orientation.signs 8 15 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a6533210 box35051_11_gram16_run24_eq (run_from_eq row35051Orientation.signs 8 7 0x705475a354a370927390a47097409240a3867092a082a472974292818621 box35051_11_gram16_run32_eq (box35051_11_gram16_run40_eq)))))

def box35051_11_gram16 : Tree 11 := .close 47 0x705475a354a370927390a47097409240a3867092a082a472974292818621429021909280824042a7a263a65332102180a3868261a48042802180a65370628491a0918091826140312180a386a1868193a083608386915491439180919031
private theorem box35051_11_gram16_checked : box35051_11_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram16_run (by decide +kernel)

private def box35051_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram15_right.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195a0548193a08354914391809150919031))).map Grid.toRows)
private def box35051_11_gram17_run0 : Option (Grid 11) := box35051_11_gram17_run0Rows.map Grid.ofRows
private theorem box35051_11_gram17_run0_eq : (box35051_11_gram15_right.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195a0548193a08354914391809150919031)) = box35051_11_gram17_run0 := by decide +kernel

private def box35051_11_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram17_run0.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195))).map Grid.toRows)
private def box35051_11_gram17_run8 : Option (Grid 11) := box35051_11_gram17_run8Rows.map Grid.ofRows
private theorem box35051_11_gram17_run8_eq : (box35051_11_gram17_run0.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195)) = box35051_11_gram17_run8 := by decide +kernel

private def box35051_11_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram17_run8.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386))).map Grid.toRows)
private def box35051_11_gram17_run16 : Option (Grid 11) := box35051_11_gram17_run16Rows.map Grid.ofRows
private theorem box35051_11_gram17_run16_eq : (box35051_11_gram17_run8.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386)) = box35051_11_gram17_run16 := by decide +kernel

private def box35051_11_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram17_run16.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386))).map Grid.toRows)
private def box35051_11_gram17_run24 : Option (Grid 11) := box35051_11_gram17_run24Rows.map Grid.ofRows
private theorem box35051_11_gram17_run24_eq : (box35051_11_gram17_run16.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386)) = box35051_11_gram17_run24 := by decide +kernel

private def box35051_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram17_run24.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263))).map Grid.toRows)
private def box35051_11_gram17_run32 : Option (Grid 11) := box35051_11_gram17_run32Rows.map Grid.ofRows
private theorem box35051_11_gram17_run32_eq : (box35051_11_gram17_run24.bind (run row35051Orientation.signs 8 0x40323291423121909240321042a7a263)) = box35051_11_gram17_run32 := by decide +kernel

private theorem box35051_11_gram17_run : box35051_11_gram15_right.bind (run row35051Orientation.signs 40 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195a0548193a08354914391809150919031) = box35051_11_gram17_run32 :=
  run_from_eq row35051Orientation.signs 8 32 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195a0548193a08354914391809150919031 box35051_11_gram17_run0_eq (run_from_eq row35051Orientation.signs 8 24 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195 box35051_11_gram17_run8_eq (run_from_eq row35051Orientation.signs 8 16 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386 box35051_11_gram17_run16_eq (run_from_eq row35051Orientation.signs 8 8 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386 box35051_11_gram17_run24_eq (box35051_11_gram17_run32_eq))))

def box35051_11_gram17 : Tree 11 := .close 40 0x40323291423121909240321042a7a263a653a453219092808240321042a7a386a263a653a4538261428021803210a386a6958691809182614031a98021806195a0548193a08354914391809150919031
private theorem box35051_11_gram17_checked : box35051_11_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram17_run (by decide +kernel)

def box35051_11_gram15 : Tree 11 := .split 12 0xa983a386a695a983a386a3818261a186a695869561958593 1 9 (55727441726230) box35051_11_gram16 box35051_11_gram17
private theorem box35051_11_gram15_checked : box35051_11_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram15_run box35051_11_gram15_left_eq box35051_11_gram15_right_eq box35051_11_gram16_checked box35051_11_gram17_checked

private def box35051_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram14_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386a6958695a3956395a985859354935391))).map Grid.toRows)
private def box35051_11_gram18_run0 : Option (Grid 11) := box35051_11_gram18_run0Rows.map Grid.ofRows
private theorem box35051_11_gram18_run0_eq : (box35051_11_gram14_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386a6958695a3956395a985859354935391)) = box35051_11_gram18_run0 := by decide +kernel

private def box35051_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram18_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386))).map Grid.toRows)
private def box35051_11_gram18_run8 : Option (Grid 11) := box35051_11_gram18_run8Rows.map Grid.ofRows
private theorem box35051_11_gram18_run8_eq : (box35051_11_gram18_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653a453549150915031a386)) = box35051_11_gram18_run8 := by decide +kernel

private def box35051_11_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram18_run8.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_11_gram18_run16 : Option (Grid 11) := box35051_11_gram18_run16Rows.map Grid.ofRows
private theorem box35051_11_gram18_run16_eq : (box35051_11_gram18_run8.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_11_gram18_run16 := by decide +kernel

private theorem box35051_11_gram18_run : box35051_11_gram14_right.bind (run row35051Orientation.signs 18 0x542042a7a2635263a653a453549150915031a386a6958695a3956395a985859354935391) = box35051_11_gram18_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x542042a7a2635263a653a453549150915031a386a6958695a3956395a985859354935391 box35051_11_gram18_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x542042a7a2635263a653a453549150915031a386 box35051_11_gram18_run8_eq (box35051_11_gram18_run16_eq))

def box35051_11_gram18 : Tree 11 := .close 18 0x542042a7a2635263a653a453549150915031a386a6958695a3956395a985859354935391
private theorem box35051_11_gram18_checked : box35051_11_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram18_run (by decide +kernel)

def box35051_11_gram14 : Tree 11 := .split 4 0x8230819380919031 5 9 (-137486740279565) box35051_11_gram15 box35051_11_gram18
private theorem box35051_11_gram14_checked : box35051_11_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram14_run box35051_11_gram14_left_eq box35051_11_gram14_right_eq box35051_11_gram15_checked box35051_11_gram18_checked

def box35051_11_gram12 : Tree 11 := .split 0 0x0 1 9 (48937847661982) box35051_11_gram13 box35051_11_gram14
private theorem box35051_11_gram12_checked : box35051_11_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram12_run box35051_11_gram12_left_eq box35051_11_gram12_right_eq box35051_11_gram13_checked box35051_11_gram14_checked

private def box35051_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram11_right.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a4809250a695a095a9855263859153915091))).map Grid.toRows)
private def box35051_11_gram19_run0 : Option (Grid 11) := box35051_11_gram19_run0Rows.map Grid.ofRows
private theorem box35051_11_gram19_run0_eq : (box35051_11_gram11_right.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a4809250a695a095a9855263859153915091)) = box35051_11_gram19_run0 := by decide +kernel

private def box35051_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram19_run0.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a480))).map Grid.toRows)
private def box35051_11_gram19_run8 : Option (Grid 11) := box35051_11_gram19_run8Rows.map Grid.ofRows
private theorem box35051_11_gram19_run8_eq : (box35051_11_gram19_run0.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a480)) = box35051_11_gram19_run8 := by decide +kernel

private def box35051_11_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram19_run8.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a2639253854153415041))).map Grid.toRows)
private def box35051_11_gram19_run16 : Option (Grid 11) := box35051_11_gram19_run16Rows.map Grid.ofRows
private theorem box35051_11_gram19_run16_eq : (box35051_11_gram19_run8.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a2639253854153415041)) = box35051_11_gram19_run16 := by decide +kernel

private def box35051_11_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram19_run16.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a398))).map Grid.toRows)
private def box35051_11_gram19_run24 : Option (Grid 11) := box35051_11_gram19_run24Rows.map Grid.ofRows
private theorem box35051_11_gram19_run24_eq : (box35051_11_gram19_run16.bind (run row35051Orientation.signs 8 0x5096605250425240542042a75296a274a2539253a4724250a398)) = box35051_11_gram19_run24 := by decide +kernel

private def box35051_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram19_run24.bind (run row35051Orientation.signs 5 0x50966052504252405420))).map Grid.toRows)
private def box35051_11_gram19_run32 : Option (Grid 11) := box35051_11_gram19_run32Rows.map Grid.ofRows
private theorem box35051_11_gram19_run32_eq : (box35051_11_gram19_run24.bind (run row35051Orientation.signs 5 0x50966052504252405420)) = box35051_11_gram19_run32 := by decide +kernel

private theorem box35051_11_gram19_run : box35051_11_gram11_right.bind (run row35051Orientation.signs 37 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a4809250a695a095a9855263859153915091) = box35051_11_gram19_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a4809250a695a095a9855263859153915091 box35051_11_gram19_run0_eq (run_from_eq row35051Orientation.signs 8 21 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a480 box35051_11_gram19_run8_eq (run_from_eq row35051Orientation.signs 8 13 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a2639253854153415041 box35051_11_gram19_run16_eq (run_from_eq row35051Orientation.signs 8 5 0x5096605250425240542042a75296a274a2539253a4724250a398 box35051_11_gram19_run24_eq (box35051_11_gram19_run32_eq))))

def box35051_11_gram19 : Tree 11 := .close 37 0x5096605250425240542042a75296a274a2539253a4724250a39842a75296a985a263925385415341504154903250a3985296549150415490a4809250a695a095a9855263859153915091
private theorem box35051_11_gram19_checked : box35051_11_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram19_run (by decide +kernel)

def box35051_11_gram11 : Tree 11 := .split 21 0x809180415041403191848193a08384915491918485938493819343918531918484938193439180919041 5 9 (-125108865391019) box35051_11_gram12 box35051_11_gram19
private theorem box35051_11_gram11_checked : box35051_11_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram11_run box35051_11_gram11_left_eq box35051_11_gram11_right_eq box35051_11_gram12_checked box35051_11_gram19_checked

private def box35051_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram10_right.bind (run row35051Orientation.signs 1 0x8193))).map Grid.toRows)
private def box35051_11_gram20_run0 : Option (Grid 11) := box35051_11_gram20_run0Rows.map Grid.ofRows
private theorem box35051_11_gram20_run0_eq : (box35051_11_gram10_right.bind (run row35051Orientation.signs 1 0x8193)) = box35051_11_gram20_run0 := by decide +kernel

private theorem box35051_11_gram20_run : box35051_11_gram10_right.bind (run row35051Orientation.signs 1 0x8193) = box35051_11_gram20_run0 :=
  box35051_11_gram20_run0_eq

private def box35051_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram20_run0 0 0 5 9 (-125108865391019) false).map Grid.toRows)
private def box35051_11_gram20_left : Option (Grid 11) := box35051_11_gram20_leftRows.map Grid.ofRows
private theorem box35051_11_gram20_left_eq : splitChild? row35051Orientation.signs box35051_11_gram20_run0 0 0 5 9 (-125108865391019) false = box35051_11_gram20_left := by decide +kernel

private def box35051_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram20_run0 0 0 5 9 (-125108865391019) true).map Grid.toRows)
private def box35051_11_gram20_right : Option (Grid 11) := box35051_11_gram20_rightRows.map Grid.ofRows
private theorem box35051_11_gram20_right_eq : splitChild? row35051Orientation.signs box35051_11_gram20_run0 0 0 5 9 (-125108865391019) true = box35051_11_gram20_right := by decide +kernel

private theorem box35051_11_gram21_run : box35051_11_gram20_left.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram20_left :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram20_left

private def box35051_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram20_left 0 0 1 9 (77447835927399) false).map Grid.toRows)
private def box35051_11_gram21_left : Option (Grid 11) := box35051_11_gram21_leftRows.map Grid.ofRows
private theorem box35051_11_gram21_left_eq : splitChild? row35051Orientation.signs box35051_11_gram20_left 0 0 1 9 (77447835927399) false = box35051_11_gram21_left := by decide +kernel

private def box35051_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram20_left 0 0 1 9 (77447835927399) true).map Grid.toRows)
private def box35051_11_gram21_right : Option (Grid 11) := box35051_11_gram21_rightRows.map Grid.ofRows
private theorem box35051_11_gram21_right_eq : splitChild? row35051Orientation.signs box35051_11_gram20_left 0 0 1 9 (77447835927399) true = box35051_11_gram21_right := by decide +kernel

private def box35051_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram21_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031))).map Grid.toRows)
private def box35051_11_gram22_run0 : Option (Grid 11) := box35051_11_gram22_run0Rows.map Grid.ofRows
private theorem box35051_11_gram22_run0_eq : (box35051_11_gram21_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031)) = box35051_11_gram22_run0 := by decide +kernel

private theorem box35051_11_gram22_run : box35051_11_gram21_left.bind (run row35051Orientation.signs 7 0x8091403182308193439180919031) = box35051_11_gram22_run0 :=
  box35051_11_gram22_run0_eq

private def box35051_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram22_run0 0 0 5 9 (-137486740279565) false).map Grid.toRows)
private def box35051_11_gram22_left : Option (Grid 11) := box35051_11_gram22_leftRows.map Grid.ofRows
private theorem box35051_11_gram22_left_eq : splitChild? row35051Orientation.signs box35051_11_gram22_run0 0 0 5 9 (-137486740279565) false = box35051_11_gram22_left := by decide +kernel

private def box35051_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram22_run0 0 0 5 9 (-137486740279565) true).map Grid.toRows)
private def box35051_11_gram22_right : Option (Grid 11) := box35051_11_gram22_rightRows.map Grid.ofRows
private theorem box35051_11_gram22_right_eq : splitChild? row35051Orientation.signs box35051_11_gram22_run0 0 0 5 9 (-137486740279565) true = box35051_11_gram22_right := by decide +kernel

private def box35051_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram22_left.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a3818261a186a69586956195859154915091))).map Grid.toRows)
private def box35051_11_gram23_run0 : Option (Grid 11) := box35051_11_gram23_run0Rows.map Grid.ofRows
private theorem box35051_11_gram23_run0_eq : (box35051_11_gram22_left.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a3818261a186a69586956195859154915091)) = box35051_11_gram23_run0 := by decide +kernel

private def box35051_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram23_run0.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a381))).map Grid.toRows)
private def box35051_11_gram23_run8 : Option (Grid 11) := box35051_11_gram23_run8Rows.map Grid.ofRows
private theorem box35051_11_gram23_run8_eq : (box35051_11_gram23_run0.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a381)) = box35051_11_gram23_run8 := by decide +kernel

private def box35051_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram23_run8.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a051))).map Grid.toRows)
private def box35051_11_gram23_run16 : Option (Grid 11) := box35051_11_gram23_run16Rows.map Grid.ofRows
private theorem box35051_11_gram23_run16_eq : (box35051_11_gram23_run8.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a051)) = box35051_11_gram23_run16 := by decide +kernel

private def box35051_11_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram23_run16.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653))).map Grid.toRows)
private def box35051_11_gram23_run24 : Option (Grid 11) := box35051_11_gram23_run24Rows.map Grid.ofRows
private theorem box35051_11_gram23_run24_eq : (box35051_11_gram23_run16.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653)) = box35051_11_gram23_run24 := by decide +kernel

private def box35051_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram23_run24.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231))).map Grid.toRows)
private def box35051_11_gram23_run32 : Option (Grid 11) := box35051_11_gram23_run32Rows.map Grid.ofRows
private theorem box35051_11_gram23_run32_eq : (box35051_11_gram23_run24.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231)) = box35051_11_gram23_run32 := by decide +kernel

private def box35051_11_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram23_run32.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a47297428291329192314231))).map Grid.toRows)
private def box35051_11_gram23_run40 : Option (Grid 11) := box35051_11_gram23_run40Rows.map Grid.ofRows
private theorem box35051_11_gram23_run40_eq : (box35051_11_gram23_run32.bind (run row35051Orientation.signs 8 0x3240321042a740a5a074a2637092a082a47297428291329192314231)) = box35051_11_gram23_run40 := by decide +kernel

private def box35051_11_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram23_run40.bind (run row35051Orientation.signs 6 0x3240321042a740a5a074a263))).map Grid.toRows)
private def box35051_11_gram23_run48 : Option (Grid 11) := box35051_11_gram23_run48Rows.map Grid.ofRows
private theorem box35051_11_gram23_run48_eq : (box35051_11_gram23_run40.bind (run row35051Orientation.signs 6 0x3240321042a740a5a074a263)) = box35051_11_gram23_run48 := by decide +kernel

private theorem box35051_11_gram23_run : box35051_11_gram22_left.bind (run row35051Orientation.signs 54 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a3818261a186a69586956195859154915091) = box35051_11_gram23_run48 :=
  run_from_eq row35051Orientation.signs 8 46 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a3818261a186a69586956195859154915091 box35051_11_gram23_run0_eq (run_from_eq row35051Orientation.signs 8 38 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a381 box35051_11_gram23_run8_eq (run_from_eq row35051Orientation.signs 8 30 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a051 box35051_11_gram23_run16_eq (run_from_eq row35051Orientation.signs 8 22 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653 box35051_11_gram23_run24_eq (run_from_eq row35051Orientation.signs 8 14 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231 box35051_11_gram23_run32_eq (run_from_eq row35051Orientation.signs 8 6 0x3240321042a740a5a074a2637092a082a47297428291329192314231 box35051_11_gram23_run40_eq (box35051_11_gram23_run48_eq))))))

def box35051_11_gram23 : Tree 11 := .close 54 0x3240321042a740a5a074a2637092a082a4729742829132919231423121909240321042a7a263a65392814231219092808240321042a7a386a263a653a45321903210a386a65392818261a0512180a386a65382612180a3868691a3818261a186a69586956195859154915091
private theorem box35051_11_gram23_checked : box35051_11_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram23_run (by decide +kernel)

private def box35051_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram22_right.bind (run row35051Orientation.signs 8 0xa695a983a386a381a186a69586956195a9858593))).map Grid.toRows)
private def box35051_11_gram24_run0 : Option (Grid 11) := box35051_11_gram24_run0Rows.map Grid.ofRows
private theorem box35051_11_gram24_run0_eq : (box35051_11_gram22_right.bind (run row35051Orientation.signs 8 0xa695a983a386a381a186a69586956195a9858593)) = box35051_11_gram24_run0 := by decide +kernel

private def box35051_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram24_run0.bind (run row35051Orientation.signs 2 0xa695a983))).map Grid.toRows)
private def box35051_11_gram24_run8 : Option (Grid 11) := box35051_11_gram24_run8Rows.map Grid.ofRows
private theorem box35051_11_gram24_run8_eq : (box35051_11_gram24_run0.bind (run row35051Orientation.signs 2 0xa695a983)) = box35051_11_gram24_run8 := by decide +kernel

private theorem box35051_11_gram24_run : box35051_11_gram22_right.bind (run row35051Orientation.signs 10 0xa695a983a386a381a186a69586956195a9858593) = box35051_11_gram24_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0xa695a983a386a381a186a69586956195a9858593 box35051_11_gram24_run0_eq (box35051_11_gram24_run8_eq)

private def box35051_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram24_run8 0 0 1 9 (69982435858939) false).map Grid.toRows)
private def box35051_11_gram24_left : Option (Grid 11) := box35051_11_gram24_leftRows.map Grid.ofRows
private theorem box35051_11_gram24_left_eq : splitChild? row35051Orientation.signs box35051_11_gram24_run8 0 0 1 9 (69982435858939) false = box35051_11_gram24_left := by decide +kernel

private def box35051_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram24_run8 0 0 1 9 (69982435858939) true).map Grid.toRows)
private def box35051_11_gram24_right : Option (Grid 11) := box35051_11_gram24_rightRows.map Grid.ofRows
private theorem box35051_11_gram24_right_eq : splitChild? row35051Orientation.signs box35051_11_gram24_run8 0 0 1 9 (69982435858939) true = box35051_11_gram24_right := by decide +kernel

private def box35051_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram24_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653509150314031a4906395a095a9858593a0835491539143915091))).map Grid.toRows)
private def box35051_11_gram25_run0 : Option (Grid 11) := box35051_11_gram25_run0Rows.map Grid.ofRows
private theorem box35051_11_gram25_run0_eq : (box35051_11_gram24_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653509150314031a4906395a095a9858593a0835491539143915091)) = box35051_11_gram25_run0 := by decide +kernel

private def box35051_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram25_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653509150314031a4906395))).map Grid.toRows)
private def box35051_11_gram25_run8 : Option (Grid 11) := box35051_11_gram25_run8Rows.map Grid.ofRows
private theorem box35051_11_gram25_run8_eq : (box35051_11_gram25_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a653509150314031a4906395)) = box35051_11_gram25_run8 := by decide +kernel

private def box35051_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram25_run8.bind (run row35051Orientation.signs 2 0x542042a7))).map Grid.toRows)
private def box35051_11_gram25_run16 : Option (Grid 11) := box35051_11_gram25_run16Rows.map Grid.ofRows
private theorem box35051_11_gram25_run16_eq : (box35051_11_gram25_run8.bind (run row35051Orientation.signs 2 0x542042a7)) = box35051_11_gram25_run16 := by decide +kernel

private theorem box35051_11_gram25_run : box35051_11_gram24_left.bind (run row35051Orientation.signs 18 0x542042a7a2635263a653509150314031a4906395a095a9858593a0835491539143915091) = box35051_11_gram25_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x542042a7a2635263a653509150314031a4906395a095a9858593a0835491539143915091 box35051_11_gram25_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x542042a7a2635263a653509150314031a4906395 box35051_11_gram25_run8_eq (box35051_11_gram25_run16_eq))

def box35051_11_gram25 : Tree 11 := .close 18 0x542042a7a2635263a653509150314031a4906395a095a9858593a0835491539143915091
private theorem box35051_11_gram25_checked : box35051_11_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram25_run (by decide +kernel)

private def box35051_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram24_right.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a18661958193a08354914391809150919031))).map Grid.toRows)
private def box35051_11_gram26_run0 : Option (Grid 11) := box35051_11_gram26_run0Rows.map Grid.ofRows
private theorem box35051_11_gram26_run0_eq : (box35051_11_gram24_right.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a18661958193a08354914391809150919031)) = box35051_11_gram26_run0 := by decide +kernel

private def box35051_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram26_run0.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a186))).map Grid.toRows)
private def box35051_11_gram26_run8 : Option (Grid 11) := box35051_11_gram26_run8Rows.map Grid.ofRows
private theorem box35051_11_gram26_run8_eq : (box35051_11_gram26_run0.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a186)) = box35051_11_gram26_run8 := by decide +kernel

private def box35051_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram26_run8.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691))).map Grid.toRows)
private def box35051_11_gram26_run16 : Option (Grid 11) := box35051_11_gram26_run16Rows.map Grid.ofRows
private theorem box35051_11_gram26_run16_eq : (box35051_11_gram26_run8.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691)) = box35051_11_gram26_run16 := by decide +kernel

private def box35051_11_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram26_run16.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210))).map Grid.toRows)
private def box35051_11_gram26_run24 : Option (Grid 11) := box35051_11_gram26_run24Rows.map Grid.ofRows
private theorem box35051_11_gram26_run24_eq : (box35051_11_gram26_run16.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210)) = box35051_11_gram26_run24 := by decide +kernel

private def box35051_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram26_run24.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240))).map Grid.toRows)
private def box35051_11_gram26_run32 : Option (Grid 11) := box35051_11_gram26_run32Rows.map Grid.ofRows
private theorem box35051_11_gram26_run32_eq : (box35051_11_gram26_run24.bind (run row35051Orientation.signs 8 0x705475a373927092974273429241324192314231542150212190928082405240)) = box35051_11_gram26_run32 := by decide +kernel

private def box35051_11_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram26_run32.bind (run row35051Orientation.signs 8 0x705475a3739270929742734292413241))).map Grid.toRows)
private def box35051_11_gram26_run40 : Option (Grid 11) := box35051_11_gram26_run40Rows.map Grid.ofRows
private theorem box35051_11_gram26_run40_eq : (box35051_11_gram26_run32.bind (run row35051Orientation.signs 8 0x705475a3739270929742734292413241)) = box35051_11_gram26_run40 := by decide +kernel

private theorem box35051_11_gram26_run : box35051_11_gram24_right.bind (run row35051Orientation.signs 48 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a18661958193a08354914391809150919031) = box35051_11_gram26_run40 :=
  run_from_eq row35051Orientation.signs 8 40 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a18661958193a08354914391809150919031 box35051_11_gram26_run0_eq (run_from_eq row35051Orientation.signs 8 32 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a186 box35051_11_gram26_run8_eq (run_from_eq row35051Orientation.signs 8 24 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691 box35051_11_gram26_run16_eq (run_from_eq row35051Orientation.signs 8 16 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210 box35051_11_gram26_run24_eq (run_from_eq row35051Orientation.signs 8 8 0x705475a373927092974273429241324192314231542150212190928082405240 box35051_11_gram26_run32_eq (box35051_11_gram26_run40_eq)))))

def box35051_11_gram26 : Tree 11 := .close 48 0x705475a373927092974273429241324192314231542150212190928082405240321042a7a2635263a480218082303210a386a6958261a051a9802180a1868691849180918261a051403121808230a18661958193a08354914391809150919031
private theorem box35051_11_gram26_checked : box35051_11_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram26_run (by decide +kernel)

def box35051_11_gram24 : Tree 11 := .split 10 0xa695a983a386a381a186a69586956195a9858593 1 9 (69982435858939) box35051_11_gram25 box35051_11_gram26
private theorem box35051_11_gram24_checked : box35051_11_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram24_run box35051_11_gram24_left_eq box35051_11_gram24_right_eq box35051_11_gram25_checked box35051_11_gram26_checked

def box35051_11_gram22 : Tree 11 := .split 7 0x8091403182308193439180919031 5 9 (-137486740279565) box35051_11_gram23 box35051_11_gram24
private theorem box35051_11_gram22_checked : box35051_11_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram22_run box35051_11_gram22_left_eq box35051_11_gram22_right_eq box35051_11_gram23_checked box35051_11_gram24_checked

private def box35051_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram21_right.bind (run row35051Orientation.signs 8 0xa381a186a695869584904031823085106195849381934391809150919031))).map Grid.toRows)
private def box35051_11_gram27_run0 : Option (Grid 11) := box35051_11_gram27_run0Rows.map Grid.ofRows
private theorem box35051_11_gram27_run0_eq : (box35051_11_gram21_right.bind (run row35051Orientation.signs 8 0xa381a186a695869584904031823085106195849381934391809150919031)) = box35051_11_gram27_run0 := by decide +kernel

private def box35051_11_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram27_run0.bind (run row35051Orientation.signs 7 0xa381a186a6958695849040318230))).map Grid.toRows)
private def box35051_11_gram27_run8 : Option (Grid 11) := box35051_11_gram27_run8Rows.map Grid.ofRows
private theorem box35051_11_gram27_run8_eq : (box35051_11_gram27_run0.bind (run row35051Orientation.signs 7 0xa381a186a6958695849040318230)) = box35051_11_gram27_run8 := by decide +kernel

private theorem box35051_11_gram27_run : box35051_11_gram21_right.bind (run row35051Orientation.signs 15 0xa381a186a695869584904031823085106195849381934391809150919031) = box35051_11_gram27_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0xa381a186a695869584904031823085106195849381934391809150919031 box35051_11_gram27_run0_eq (box35051_11_gram27_run8_eq)

private def box35051_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram27_run8 0 0 5 9 (-137486740279565) false).map Grid.toRows)
private def box35051_11_gram27_left : Option (Grid 11) := box35051_11_gram27_leftRows.map Grid.ofRows
private theorem box35051_11_gram27_left_eq : splitChild? row35051Orientation.signs box35051_11_gram27_run8 0 0 5 9 (-137486740279565) false = box35051_11_gram27_left := by decide +kernel

private def box35051_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram27_run8 0 0 5 9 (-137486740279565) true).map Grid.toRows)
private def box35051_11_gram27_right : Option (Grid 11) := box35051_11_gram27_rightRows.map Grid.ofRows
private theorem box35051_11_gram27_right_eq : splitChild? row35051Orientation.signs box35051_11_gram27_run8 0 0 5 9 (-137486740279565) true = box35051_11_gram27_right := by decide +kernel

private def box35051_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram27_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_11_gram28_run0 : Option (Grid 11) := box35051_11_gram28_run0Rows.map Grid.ofRows
private theorem box35051_11_gram28_run0_eq : (box35051_11_gram27_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_11_gram28_run0 := by decide +kernel

private theorem box35051_11_gram28_run : box35051_11_gram27_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_11_gram28_run0 :=
  box35051_11_gram28_run0_eq

def box35051_11_gram28 : Tree 11 := .close 1 0x9051
private theorem box35051_11_gram28_checked : box35051_11_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram28_run (by decide +kernel)

private def box35051_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram27_right.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612180a695a9838261a386869121606120a6956094a9836481869561958593))).map Grid.toRows)
private def box35051_11_gram29_run0 : Option (Grid 11) := box35051_11_gram29_run0Rows.map Grid.ofRows
private theorem box35051_11_gram29_run0_eq : (box35051_11_gram27_right.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612180a695a9838261a386869121606120a6956094a9836481869561958593)) = box35051_11_gram29_run0 := by decide +kernel

private def box35051_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram29_run0.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612180a695a9838261a38686912160))).map Grid.toRows)
private def box35051_11_gram29_run8 : Option (Grid 11) := box35051_11_gram29_run8Rows.map Grid.ofRows
private theorem box35051_11_gram29_run8_eq : (box35051_11_gram29_run0.bind (run row35051Orientation.signs 8 0x928182612190928182612190928182612180a695a9838261a38686912160)) = box35051_11_gram29_run8 := by decide +kernel

private def box35051_11_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram29_run8.bind (run row35051Orientation.signs 7 0x9281826121909281826121909281))).map Grid.toRows)
private def box35051_11_gram29_run16 : Option (Grid 11) := box35051_11_gram29_run16Rows.map Grid.ofRows
private theorem box35051_11_gram29_run16_eq : (box35051_11_gram29_run8.bind (run row35051Orientation.signs 7 0x9281826121909281826121909281)) = box35051_11_gram29_run16 := by decide +kernel

private theorem box35051_11_gram29_run : box35051_11_gram27_right.bind (run row35051Orientation.signs 23 0x928182612190928182612190928182612180a695a9838261a386869121606120a6956094a9836481869561958593) = box35051_11_gram29_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x928182612190928182612190928182612180a695a9838261a386869121606120a6956094a9836481869561958593 box35051_11_gram29_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x928182612190928182612190928182612180a695a9838261a38686912160 box35051_11_gram29_run8_eq (box35051_11_gram29_run16_eq))

private def box35051_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram29_run16 0 0 1 9 (84913235995859) false).map Grid.toRows)
private def box35051_11_gram29_left : Option (Grid 11) := box35051_11_gram29_leftRows.map Grid.ofRows
private theorem box35051_11_gram29_left_eq : splitChild? row35051Orientation.signs box35051_11_gram29_run16 0 0 1 9 (84913235995859) false = box35051_11_gram29_left := by decide +kernel

private def box35051_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram29_run16 0 0 1 9 (84913235995859) true).map Grid.toRows)
private def box35051_11_gram29_right : Option (Grid 11) := box35051_11_gram29_rightRows.map Grid.ofRows
private theorem box35051_11_gram29_right_eq : splitChild? row35051Orientation.signs box35051_11_gram29_run16 0 0 1 9 (84913235995859) true = box35051_11_gram29_right := by decide +kernel

private def box35051_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram29_left.bind (run row35051Orientation.signs 8 0x924042a7a263a653a4539281826154314031428082303210a386869154914391809190312190))).map Grid.toRows)
private def box35051_11_gram30_run0 : Option (Grid 11) := box35051_11_gram30_run0Rows.map Grid.ofRows
private theorem box35051_11_gram30_run0_eq : (box35051_11_gram29_left.bind (run row35051Orientation.signs 8 0x924042a7a263a653a4539281826154314031428082303210a386869154914391809190312190)) = box35051_11_gram30_run0 := by decide +kernel

private def box35051_11_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram30_run0.bind (run row35051Orientation.signs 8 0x924042a7a263a653a453928182615431403142808230))).map Grid.toRows)
private def box35051_11_gram30_run8 : Option (Grid 11) := box35051_11_gram30_run8Rows.map Grid.ofRows
private theorem box35051_11_gram30_run8_eq : (box35051_11_gram30_run0.bind (run row35051Orientation.signs 8 0x924042a7a263a653a453928182615431403142808230)) = box35051_11_gram30_run8 := by decide +kernel

private def box35051_11_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram30_run8.bind (run row35051Orientation.signs 3 0x924042a7a263))).map Grid.toRows)
private def box35051_11_gram30_run16 : Option (Grid 11) := box35051_11_gram30_run16Rows.map Grid.ofRows
private theorem box35051_11_gram30_run16_eq : (box35051_11_gram30_run8.bind (run row35051Orientation.signs 3 0x924042a7a263)) = box35051_11_gram30_run16 := by decide +kernel

private theorem box35051_11_gram30_run : box35051_11_gram29_left.bind (run row35051Orientation.signs 19 0x924042a7a263a653a4539281826154314031428082303210a386869154914391809190312190) = box35051_11_gram30_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x924042a7a263a653a4539281826154314031428082303210a386869154914391809190312190 box35051_11_gram30_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x924042a7a263a653a453928182615431403142808230 box35051_11_gram30_run8_eq (box35051_11_gram30_run16_eq))

def box35051_11_gram30 : Tree 11 := .close 19 0x924042a7a263a653a4539281826154314031428082303210a386869154914391809190312190
private theorem box35051_11_gram30_checked : box35051_11_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram30_run (by decide +kernel)

private def box35051_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram29_right.bind (run row35051Orientation.signs 8 0x32404230321042a7a263a653a4533291926140314280218082303210a3868695619585915491439180919281826190312190))).map Grid.toRows)
private def box35051_11_gram31_run0 : Option (Grid 11) := box35051_11_gram31_run0Rows.map Grid.ofRows
private theorem box35051_11_gram31_run0_eq : (box35051_11_gram29_right.bind (run row35051Orientation.signs 8 0x32404230321042a7a263a653a4533291926140314280218082303210a3868695619585915491439180919281826190312190)) = box35051_11_gram31_run0 := by decide +kernel

private def box35051_11_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram31_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a263a653a4533291926140314280218082303210a38686956195))).map Grid.toRows)
private def box35051_11_gram31_run8 : Option (Grid 11) := box35051_11_gram31_run8Rows.map Grid.ofRows
private theorem box35051_11_gram31_run8_eq : (box35051_11_gram31_run0.bind (run row35051Orientation.signs 8 0x32404230321042a7a263a653a4533291926140314280218082303210a38686956195)) = box35051_11_gram31_run8 := by decide +kernel

private def box35051_11_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram31_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a263a653a45332919261))).map Grid.toRows)
private def box35051_11_gram31_run16 : Option (Grid 11) := box35051_11_gram31_run16Rows.map Grid.ofRows
private theorem box35051_11_gram31_run16_eq : (box35051_11_gram31_run8.bind (run row35051Orientation.signs 8 0x32404230321042a7a263a653a45332919261)) = box35051_11_gram31_run16 := by decide +kernel

private def box35051_11_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram31_run16.bind (run row35051Orientation.signs 1 0x3240))).map Grid.toRows)
private def box35051_11_gram31_run24 : Option (Grid 11) := box35051_11_gram31_run24Rows.map Grid.ofRows
private theorem box35051_11_gram31_run24_eq : (box35051_11_gram31_run16.bind (run row35051Orientation.signs 1 0x3240)) = box35051_11_gram31_run24 := by decide +kernel

private theorem box35051_11_gram31_run : box35051_11_gram29_right.bind (run row35051Orientation.signs 25 0x32404230321042a7a263a653a4533291926140314280218082303210a3868695619585915491439180919281826190312190) = box35051_11_gram31_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x32404230321042a7a263a653a4533291926140314280218082303210a3868695619585915491439180919281826190312190 box35051_11_gram31_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x32404230321042a7a263a653a4533291926140314280218082303210a38686956195 box35051_11_gram31_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x32404230321042a7a263a653a45332919261 box35051_11_gram31_run16_eq (box35051_11_gram31_run24_eq)))

def box35051_11_gram31 : Tree 11 := .close 25 0x32404230321042a7a263a653a4533291926140314280218082303210a3868695619585915491439180919281826190312190
private theorem box35051_11_gram31_checked : box35051_11_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram31_run (by decide +kernel)

def box35051_11_gram29 : Tree 11 := .split 23 0x928182612190928182612190928182612180a695a9838261a386869121606120a6956094a9836481869561958593 1 9 (84913235995859) box35051_11_gram30 box35051_11_gram31
private theorem box35051_11_gram29_checked : box35051_11_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram29_run box35051_11_gram29_left_eq box35051_11_gram29_right_eq box35051_11_gram30_checked box35051_11_gram31_checked

def box35051_11_gram27 : Tree 11 := .split 15 0xa381a186a695869584904031823085106195849381934391809150919031 5 9 (-137486740279565) box35051_11_gram28 box35051_11_gram29
private theorem box35051_11_gram27_checked : box35051_11_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram27_run box35051_11_gram27_left_eq box35051_11_gram27_right_eq box35051_11_gram28_checked box35051_11_gram29_checked

def box35051_11_gram21 : Tree 11 := .split 0 0x0 1 9 (77447835927399) box35051_11_gram22 box35051_11_gram27
private theorem box35051_11_gram21_checked : box35051_11_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram21_run box35051_11_gram21_left_eq box35051_11_gram21_right_eq box35051_11_gram22_checked box35051_11_gram27_checked

private def box35051_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram20_right.bind (run row35051Orientation.signs 3 0xa398a9858593))).map Grid.toRows)
private def box35051_11_gram32_run0 : Option (Grid 11) := box35051_11_gram32_run0Rows.map Grid.ofRows
private theorem box35051_11_gram32_run0_eq : (box35051_11_gram20_right.bind (run row35051Orientation.signs 3 0xa398a9858593)) = box35051_11_gram32_run0 := by decide +kernel

private theorem box35051_11_gram32_run : box35051_11_gram20_right.bind (run row35051Orientation.signs 3 0xa398a9858593) = box35051_11_gram32_run0 :=
  box35051_11_gram32_run0_eq

private def box35051_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram32_run0 0 0 1 9 (77447835927399) false).map Grid.toRows)
private def box35051_11_gram32_left : Option (Grid 11) := box35051_11_gram32_leftRows.map Grid.ofRows
private theorem box35051_11_gram32_left_eq : splitChild? row35051Orientation.signs box35051_11_gram32_run0 0 0 1 9 (77447835927399) false = box35051_11_gram32_left := by decide +kernel

private def box35051_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram32_run0 0 0 1 9 (77447835927399) true).map Grid.toRows)
private def box35051_11_gram32_right : Option (Grid 11) := box35051_11_gram32_rightRows.map Grid.ofRows
private theorem box35051_11_gram32_right_eq : splitChild? row35051Orientation.signs box35051_11_gram32_run0 0 0 1 9 (77447835927399) true = box35051_11_gram32_right := by decide +kernel

private def box35051_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram32_left.bind (run row35051Orientation.signs 8 0x542042a75296a263a48092503250a398a695a095a985a08352638591549153918091509140919031))).map Grid.toRows)
private def box35051_11_gram33_run0 : Option (Grid 11) := box35051_11_gram33_run0Rows.map Grid.ofRows
private theorem box35051_11_gram33_run0_eq : (box35051_11_gram32_left.bind (run row35051Orientation.signs 8 0x542042a75296a263a48092503250a398a695a095a985a08352638591549153918091509140919031)) = box35051_11_gram33_run0 := by decide +kernel

private def box35051_11_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram33_run0.bind (run row35051Orientation.signs 8 0x542042a75296a263a48092503250a398a695a095a985a083))).map Grid.toRows)
private def box35051_11_gram33_run8 : Option (Grid 11) := box35051_11_gram33_run8Rows.map Grid.ofRows
private theorem box35051_11_gram33_run8_eq : (box35051_11_gram33_run0.bind (run row35051Orientation.signs 8 0x542042a75296a263a48092503250a398a695a095a985a083)) = box35051_11_gram33_run8 := by decide +kernel

private def box35051_11_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram33_run8.bind (run row35051Orientation.signs 4 0x542042a75296a263))).map Grid.toRows)
private def box35051_11_gram33_run16 : Option (Grid 11) := box35051_11_gram33_run16Rows.map Grid.ofRows
private theorem box35051_11_gram33_run16_eq : (box35051_11_gram33_run8.bind (run row35051Orientation.signs 4 0x542042a75296a263)) = box35051_11_gram33_run16 := by decide +kernel

private theorem box35051_11_gram33_run : box35051_11_gram32_left.bind (run row35051Orientation.signs 20 0x542042a75296a263a48092503250a398a695a095a985a08352638591549153918091509140919031) = box35051_11_gram33_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x542042a75296a263a48092503250a398a695a095a985a08352638591549153918091509140919031 box35051_11_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x542042a75296a263a48092503250a398a695a095a985a083 box35051_11_gram33_run8_eq (box35051_11_gram33_run16_eq))

def box35051_11_gram33 : Tree 11 := .close 20 0x542042a75296a263a48092503250a398a695a095a985a08352638591549153918091509140919031
private theorem box35051_11_gram33_checked : box35051_11_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram33_run (by decide +kernel)

private def box35051_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram32_right.bind (run row35051Orientation.signs 7 0x40318193a0835491439180919031))).map Grid.toRows)
private def box35051_11_gram34_run0 : Option (Grid 11) := box35051_11_gram34_run0Rows.map Grid.ofRows
private theorem box35051_11_gram34_run0_eq : (box35051_11_gram32_right.bind (run row35051Orientation.signs 7 0x40318193a0835491439180919031)) = box35051_11_gram34_run0 := by decide +kernel

private theorem box35051_11_gram34_run : box35051_11_gram32_right.bind (run row35051Orientation.signs 7 0x40318193a0835491439180919031) = box35051_11_gram34_run0 :=
  box35051_11_gram34_run0_eq

private def box35051_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram34_run0 0 0 5 9 (-112730990502473) false).map Grid.toRows)
private def box35051_11_gram34_left : Option (Grid 11) := box35051_11_gram34_leftRows.map Grid.ofRows
private theorem box35051_11_gram34_left_eq : splitChild? row35051Orientation.signs box35051_11_gram34_run0 0 0 5 9 (-112730990502473) false = box35051_11_gram34_left := by decide +kernel

private def box35051_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram34_run0 0 0 5 9 (-112730990502473) true).map Grid.toRows)
private def box35051_11_gram34_right : Option (Grid 11) := box35051_11_gram34_rightRows.map Grid.ofRows
private theorem box35051_11_gram34_right_eq : splitChild? row35051Orientation.signs box35051_11_gram34_run0 0 0 5 9 (-112730990502473) true = box35051_11_gram34_right := by decide +kernel

private def box35051_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram34_left.bind (run row35051Orientation.signs 1 0x8695))).map Grid.toRows)
private def box35051_11_gram35_run0 : Option (Grid 11) := box35051_11_gram35_run0Rows.map Grid.ofRows
private theorem box35051_11_gram35_run0_eq : (box35051_11_gram34_left.bind (run row35051Orientation.signs 1 0x8695)) = box35051_11_gram35_run0 := by decide +kernel

private theorem box35051_11_gram35_run : box35051_11_gram34_left.bind (run row35051Orientation.signs 1 0x8695) = box35051_11_gram35_run0 :=
  box35051_11_gram35_run0_eq

private def box35051_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram35_run0 0 0 1 9 (84913235995859) false).map Grid.toRows)
private def box35051_11_gram35_left : Option (Grid 11) := box35051_11_gram35_leftRows.map Grid.ofRows
private theorem box35051_11_gram35_left_eq : splitChild? row35051Orientation.signs box35051_11_gram35_run0 0 0 1 9 (84913235995859) false = box35051_11_gram35_left := by decide +kernel

private def box35051_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram35_run0 0 0 1 9 (84913235995859) true).map Grid.toRows)
private def box35051_11_gram35_right : Option (Grid 11) := box35051_11_gram35_rightRows.map Grid.ofRows
private theorem box35051_11_gram35_right_eq : splitChild? row35051Orientation.signs box35051_11_gram35_run0 0 0 1 9 (84913235995859) true = box35051_11_gram35_right := by decide +kernel

private def box35051_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram35_left.bind (run row35051Orientation.signs 8 0x542042a7a263526350915031a490a386a6956395a095a9858593549153915091))).map Grid.toRows)
private def box35051_11_gram36_run0 : Option (Grid 11) := box35051_11_gram36_run0Rows.map Grid.ofRows
private theorem box35051_11_gram36_run0_eq : (box35051_11_gram35_left.bind (run row35051Orientation.signs 8 0x542042a7a263526350915031a490a386a6956395a095a9858593549153915091)) = box35051_11_gram36_run0 := by decide +kernel

private def box35051_11_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram36_run0.bind (run row35051Orientation.signs 8 0x542042a7a263526350915031a490a386))).map Grid.toRows)
private def box35051_11_gram36_run8 : Option (Grid 11) := box35051_11_gram36_run8Rows.map Grid.ofRows
private theorem box35051_11_gram36_run8_eq : (box35051_11_gram36_run0.bind (run row35051Orientation.signs 8 0x542042a7a263526350915031a490a386)) = box35051_11_gram36_run8 := by decide +kernel

private theorem box35051_11_gram36_run : box35051_11_gram35_left.bind (run row35051Orientation.signs 16 0x542042a7a263526350915031a490a386a6956395a095a9858593549153915091) = box35051_11_gram36_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a7a263526350915031a490a386a6956395a095a9858593549153915091 box35051_11_gram36_run0_eq (box35051_11_gram36_run8_eq)

def box35051_11_gram36 : Tree 11 := .close 16 0x542042a7a263526350915031a490a386a6956395a095a9858593549153915091
private theorem box35051_11_gram36_checked : box35051_11_gram36.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram36_run (by decide +kernel)

private def box35051_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram35_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a095609484936453549143918091509140919031))).map Grid.toRows)
private def box35051_11_gram37_run0 : Option (Grid 11) := box35051_11_gram37_run0Rows.map Grid.ofRows
private theorem box35051_11_gram37_run0_eq : (box35051_11_gram35_right.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a095609484936453549143918091509140919031)) = box35051_11_gram37_run0 := by decide +kernel

private def box35051_11_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram37_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a0956094))).map Grid.toRows)
private def box35051_11_gram37_run8 : Option (Grid 11) := box35051_11_gram37_run8Rows.map Grid.ofRows
private theorem box35051_11_gram37_run8_eq : (box35051_11_gram37_run0.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a0956094)) = box35051_11_gram37_run8 := by decide +kernel

private def box35051_11_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram37_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a480216061203210a386a695a095609486916481))).map Grid.toRows)
private def box35051_11_gram37_run16 : Option (Grid 11) := box35051_11_gram37_run16Rows.map Grid.ofRows
private theorem box35051_11_gram37_run16_eq : (box35051_11_gram37_run8.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a480216061203210a386a695a095609486916481)) = box35051_11_gram37_run16 := by decide +kernel

private def box35051_11_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram37_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160))).map Grid.toRows)
private def box35051_11_gram37_run24 : Option (Grid 11) := box35051_11_gram37_run24Rows.map Grid.ofRows
private theorem box35051_11_gram37_run24_eq : (box35051_11_gram37_run16.bind (run row35051Orientation.signs 8 0x328082403240321042a7a2638261a4802160)) = box35051_11_gram37_run24 := by decide +kernel

private def box35051_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram37_run24.bind (run row35051Orientation.signs 1 0x3280))).map Grid.toRows)
private def box35051_11_gram37_run32 : Option (Grid 11) := box35051_11_gram37_run32Rows.map Grid.ofRows
private theorem box35051_11_gram37_run32_eq : (box35051_11_gram37_run24.bind (run row35051Orientation.signs 1 0x3280)) = box35051_11_gram37_run32 := by decide +kernel

private theorem box35051_11_gram37_run : box35051_11_gram35_right.bind (run row35051Orientation.signs 33 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a095609484936453549143918091509140919031) = box35051_11_gram37_run32 :=
  run_from_eq row35051Orientation.signs 8 25 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a095609484936453549143918091509140919031 box35051_11_gram37_run0_eq (run_from_eq row35051Orientation.signs 8 17 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a0956094 box35051_11_gram37_run8_eq (run_from_eq row35051Orientation.signs 8 9 0x328082403240321042a7a2638261a480216061203210a386a695a095609486916481 box35051_11_gram37_run16_eq (run_from_eq row35051Orientation.signs 8 1 0x328082403240321042a7a2638261a4802160 box35051_11_gram37_run24_eq (box35051_11_gram37_run32_eq))))

def box35051_11_gram37 : Tree 11 := .close 33 0x328082403240321042a7a2638261a480216061203210a386a695a0956094869164814031a9802160823061206195a095609484936453549143918091509140919031
private theorem box35051_11_gram37_checked : box35051_11_gram37.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram37_run (by decide +kernel)

def box35051_11_gram35 : Tree 11 := .split 1 0x8695 1 9 (84913235995859) box35051_11_gram36 box35051_11_gram37
private theorem box35051_11_gram35_checked : box35051_11_gram35.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram35_run box35051_11_gram35_left_eq box35051_11_gram35_right_eq box35051_11_gram36_checked box35051_11_gram37_checked

private def box35051_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram34_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a095a9855263859153915091))).map Grid.toRows)
private def box35051_11_gram38_run0 : Option (Grid 11) := box35051_11_gram38_run0Rows.map Grid.ofRows
private theorem box35051_11_gram38_run0_eq : (box35051_11_gram34_right.bind (run row35051Orientation.signs 8 0x42a7a296a695a980a48092504250a095a9855263859153915091)) = box35051_11_gram38_run0 := by decide +kernel

private def box35051_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram38_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a980a480))).map Grid.toRows)
private def box35051_11_gram38_run8 : Option (Grid 11) := box35051_11_gram38_run8Rows.map Grid.ofRows
private theorem box35051_11_gram38_run8_eq : (box35051_11_gram38_run0.bind (run row35051Orientation.signs 5 0x42a7a296a695a980a480)) = box35051_11_gram38_run8 := by decide +kernel

private theorem box35051_11_gram38_run : box35051_11_gram34_right.bind (run row35051Orientation.signs 13 0x42a7a296a695a980a48092504250a095a9855263859153915091) = box35051_11_gram38_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x42a7a296a695a980a48092504250a095a9855263859153915091 box35051_11_gram38_run0_eq (box35051_11_gram38_run8_eq)

def box35051_11_gram38 : Tree 11 := .close 13 0x42a7a296a695a980a48092504250a095a9855263859153915091
private theorem box35051_11_gram38_checked : box35051_11_gram38.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram38_run (by decide +kernel)

def box35051_11_gram34 : Tree 11 := .split 7 0x40318193a0835491439180919031 5 9 (-112730990502473) box35051_11_gram35 box35051_11_gram38
private theorem box35051_11_gram34_checked : box35051_11_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram34_run box35051_11_gram34_left_eq box35051_11_gram34_right_eq box35051_11_gram35_checked box35051_11_gram38_checked

def box35051_11_gram32 : Tree 11 := .split 3 0xa398a9858593 1 9 (77447835927399) box35051_11_gram33 box35051_11_gram34
private theorem box35051_11_gram32_checked : box35051_11_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram32_run box35051_11_gram32_left_eq box35051_11_gram32_right_eq box35051_11_gram33_checked box35051_11_gram34_checked

def box35051_11_gram20 : Tree 11 := .split 1 0x8193 5 9 (-125108865391019) box35051_11_gram21 box35051_11_gram32
private theorem box35051_11_gram20_checked : box35051_11_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram20_run box35051_11_gram20_left_eq box35051_11_gram20_right_eq box35051_11_gram21_checked box35051_11_gram32_checked

def box35051_11_gram10 : Tree 11 := .split 0 0x0 1 9 (62517035790479) box35051_11_gram11 box35051_11_gram20
private theorem box35051_11_gram10_checked : box35051_11_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram10_run box35051_11_gram10_left_eq box35051_11_gram10_right_eq box35051_11_gram11_checked box35051_11_gram20_checked

def box35051_11_gram2 : Tree 11 := .split 0 0x0 5 9 (-149864615168111) box35051_11_gram3 box35051_11_gram10
private theorem box35051_11_gram2_checked : box35051_11_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram2_run box35051_11_gram2_left_eq box35051_11_gram2_right_eq box35051_11_gram3_checked box35051_11_gram10_checked

private theorem box35051_11_gram39_run : box35051_11_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram1_right

private def box35051_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram1_right 0 0 5 9 (-131676411473919) false).map Grid.toRows)
private def box35051_11_gram39_left : Option (Grid 11) := box35051_11_gram39_leftRows.map Grid.ofRows
private theorem box35051_11_gram39_left_eq : splitChild? row35051Orientation.signs box35051_11_gram1_right 0 0 5 9 (-131676411473919) false = box35051_11_gram39_left := by decide +kernel

private def box35051_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram1_right 0 0 5 9 (-131676411473919) true).map Grid.toRows)
private def box35051_11_gram39_right : Option (Grid 11) := box35051_11_gram39_rightRows.map Grid.ofRows
private theorem box35051_11_gram39_right_eq : splitChild? row35051Orientation.signs box35051_11_gram1_right 0 0 5 9 (-131676411473919) true = box35051_11_gram39_right := by decide +kernel

private def box35051_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram39_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_11_gram40_run0 : Option (Grid 11) := box35051_11_gram40_run0Rows.map Grid.ofRows
private theorem box35051_11_gram40_run0_eq : (box35051_11_gram39_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_11_gram40_run0 := by decide +kernel

private theorem box35051_11_gram40_run : box35051_11_gram39_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_11_gram40_run0 :=
  box35051_11_gram40_run0_eq

def box35051_11_gram40 : Tree 11 := .close 1 0x9051
private theorem box35051_11_gram40_checked : box35051_11_gram40.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram40_run (by decide +kernel)

private theorem box35051_11_gram41_run : box35051_11_gram39_right.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram39_right :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram39_right

private def box35051_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram39_right 0 0 1 9 (122240236338161) false).map Grid.toRows)
private def box35051_11_gram41_left : Option (Grid 11) := box35051_11_gram41_leftRows.map Grid.ofRows
private theorem box35051_11_gram41_left_eq : splitChild? row35051Orientation.signs box35051_11_gram39_right 0 0 1 9 (122240236338161) false = box35051_11_gram41_left := by decide +kernel

private def box35051_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram39_right 0 0 1 9 (122240236338161) true).map Grid.toRows)
private def box35051_11_gram41_right : Option (Grid 11) := box35051_11_gram41_rightRows.map Grid.ofRows
private theorem box35051_11_gram41_right_eq : splitChild? row35051Orientation.signs box35051_11_gram39_right 0 0 1 9 (122240236338161) true = box35051_11_gram41_right := by decide +kernel

private def box35051_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram41_left.bind (run row35051Orientation.signs 3 0x8193a0838091))).map Grid.toRows)
private def box35051_11_gram42_run0 : Option (Grid 11) := box35051_11_gram42_run0Rows.map Grid.ofRows
private theorem box35051_11_gram42_run0_eq : (box35051_11_gram41_left.bind (run row35051Orientation.signs 3 0x8193a0838091)) = box35051_11_gram42_run0 := by decide +kernel

private theorem box35051_11_gram42_run : box35051_11_gram41_left.bind (run row35051Orientation.signs 3 0x8193a0838091) = box35051_11_gram42_run0 :=
  box35051_11_gram42_run0_eq

private def box35051_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram42_run0 0 0 5 9 (-116014763543923) false).map Grid.toRows)
private def box35051_11_gram42_left : Option (Grid 11) := box35051_11_gram42_leftRows.map Grid.ofRows
private theorem box35051_11_gram42_left_eq : splitChild? row35051Orientation.signs box35051_11_gram42_run0 0 0 5 9 (-116014763543923) false = box35051_11_gram42_left := by decide +kernel

private def box35051_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram42_run0 0 0 5 9 (-116014763543923) true).map Grid.toRows)
private def box35051_11_gram42_right : Option (Grid 11) := box35051_11_gram42_rightRows.map Grid.ofRows
private theorem box35051_11_gram42_right_eq : splitChild? row35051Orientation.signs box35051_11_gram42_run0 0 0 5 9 (-116014763543923) true = box35051_11_gram42_right := by decide +kernel

private def box35051_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram42_left.bind (run row35051Orientation.signs 8 0xa381a051a186a69586956195a98585935091))).map Grid.toRows)
private def box35051_11_gram43_run0 : Option (Grid 11) := box35051_11_gram43_run0Rows.map Grid.ofRows
private theorem box35051_11_gram43_run0_eq : (box35051_11_gram42_left.bind (run row35051Orientation.signs 8 0xa381a051a186a69586956195a98585935091)) = box35051_11_gram43_run0 := by decide +kernel

private def box35051_11_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram43_run0.bind (run row35051Orientation.signs 1 0xa381))).map Grid.toRows)
private def box35051_11_gram43_run8 : Option (Grid 11) := box35051_11_gram43_run8Rows.map Grid.ofRows
private theorem box35051_11_gram43_run8_eq : (box35051_11_gram43_run0.bind (run row35051Orientation.signs 1 0xa381)) = box35051_11_gram43_run8 := by decide +kernel

private theorem box35051_11_gram43_run : box35051_11_gram42_left.bind (run row35051Orientation.signs 9 0xa381a051a186a69586956195a98585935091) = box35051_11_gram43_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa381a051a186a69586956195a98585935091 box35051_11_gram43_run0_eq (box35051_11_gram43_run8_eq)

private def box35051_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram43_run8 0 0 1 9 (107309436201240) false).map Grid.toRows)
private def box35051_11_gram43_left : Option (Grid 11) := box35051_11_gram43_leftRows.map Grid.ofRows
private theorem box35051_11_gram43_left_eq : splitChild? row35051Orientation.signs box35051_11_gram43_run8 0 0 1 9 (107309436201240) false = box35051_11_gram43_left := by decide +kernel

private def box35051_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram43_run8 0 0 1 9 (107309436201240) true).map Grid.toRows)
private def box35051_11_gram43_right : Option (Grid 11) := box35051_11_gram43_rightRows.map Grid.ofRows
private theorem box35051_11_gram43_right_eq : splitChild? row35051Orientation.signs box35051_11_gram43_run8 0 0 1 9 (107309436201240) true = box35051_11_gram43_right := by decide +kernel

private def box35051_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram43_left.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186a0958493819354914391809150919031))).map Grid.toRows)
private def box35051_11_gram44_run0 : Option (Grid 11) := box35051_11_gram44_run0Rows.map Grid.ofRows
private theorem box35051_11_gram44_run0_eq : (box35051_11_gram43_left.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186a0958493819354914391809150919031)) = box35051_11_gram44_run0 := by decide +kernel

private def box35051_11_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram44_run0.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186))).map Grid.toRows)
private def box35051_11_gram44_run8 : Option (Grid 11) := box35051_11_gram44_run8Rows.map Grid.ofRows
private theorem box35051_11_gram44_run8_eq : (box35051_11_gram44_run0.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186)) = box35051_11_gram44_run8 := by decide +kernel

private def box35051_11_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram44_run8.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a985609485938691))).map Grid.toRows)
private def box35051_11_gram44_run16 : Option (Grid 11) := box35051_11_gram44_run16Rows.map Grid.ofRows
private theorem box35051_11_gram44_run16_eq : (box35051_11_gram44_run8.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a985609485938691)) = box35051_11_gram44_run16 := by decide +kernel

private def box35051_11_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram44_run16.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261))).map Grid.toRows)
private def box35051_11_gram44_run24 : Option (Grid 11) := box35051_11_gram44_run24Rows.map Grid.ofRows
private theorem box35051_11_gram44_run24_eq : (box35051_11_gram44_run16.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261)) = box35051_11_gram44_run24 := by decide +kernel

private def box35051_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram44_run24.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180))).map Grid.toRows)
private def box35051_11_gram44_run32 : Option (Grid 11) := box35051_11_gram44_run32Rows.map Grid.ofRows
private theorem box35051_11_gram44_run32_eq : (box35051_11_gram44_run24.bind (run row35051Orientation.signs 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180)) = box35051_11_gram44_run32 := by decide +kernel

private def box35051_11_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram44_run32.bind (run row35051Orientation.signs 8 0x324042a7a26332919281423121808240))).map Grid.toRows)
private def box35051_11_gram44_run40 : Option (Grid 11) := box35051_11_gram44_run40Rows.map Grid.ofRows
private theorem box35051_11_gram44_run40_eq : (box35051_11_gram44_run32.bind (run row35051Orientation.signs 8 0x324042a7a26332919281423121808240)) = box35051_11_gram44_run40 := by decide +kernel

private theorem box35051_11_gram44_run : box35051_11_gram43_left.bind (run row35051Orientation.signs 48 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186a0958493819354914391809150919031) = box35051_11_gram44_run40 :=
  run_from_eq row35051Orientation.signs 8 40 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186a0958493819354914391809150919031 box35051_11_gram44_run0_eq (run_from_eq row35051Orientation.signs 8 32 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186 box35051_11_gram44_run8_eq (run_from_eq row35051Orientation.signs 8 24 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a985609485938691 box35051_11_gram44_run16_eq (run_from_eq row35051Orientation.signs 8 16 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261 box35051_11_gram44_run24_eq (run_from_eq row35051Orientation.signs 8 8 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180 box35051_11_gram44_run32_eq (box35051_11_gram44_run40_eq)))))

def box35051_11_gram44 : Tree 11 := .close 48 0x324042a7a263329192814231218082408230321042a7a695a263a490a9802180a94082303210a3862190a48092818261849021606120a695a98560948593869180916481a0515341543140318230a186a0958493819354914391809150919031
private theorem box35051_11_gram44_checked : box35051_11_gram44.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram44_run (by decide +kernel)

private def box35051_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram43_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_11_gram45_run0 : Option (Grid 11) := box35051_11_gram45_run0Rows.map Grid.ofRows
private theorem box35051_11_gram45_run0_eq : (box35051_11_gram43_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_11_gram45_run0 := by decide +kernel

private theorem box35051_11_gram45_run : box35051_11_gram43_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_11_gram45_run0 :=
  box35051_11_gram45_run0_eq

def box35051_11_gram45 : Tree 11 := .close 1 0x9051
private theorem box35051_11_gram45_checked : box35051_11_gram45.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram45_run (by decide +kernel)

def box35051_11_gram43 : Tree 11 := .split 9 0xa381a051a186a69586956195a98585935091 1 9 (107309436201240) box35051_11_gram44 box35051_11_gram45
private theorem box35051_11_gram43_checked : box35051_11_gram43.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram43_run box35051_11_gram43_left_eq box35051_11_gram43_right_eq box35051_11_gram44_checked box35051_11_gram45_checked

private def box35051_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram42_right.bind (run row35051Orientation.signs 2 0xa9858593))).map Grid.toRows)
private def box35051_11_gram46_run0 : Option (Grid 11) := box35051_11_gram46_run0Rows.map Grid.ofRows
private theorem box35051_11_gram46_run0_eq : (box35051_11_gram42_right.bind (run row35051Orientation.signs 2 0xa9858593)) = box35051_11_gram46_run0 := by decide +kernel

private theorem box35051_11_gram46_run : box35051_11_gram42_right.bind (run row35051Orientation.signs 2 0xa9858593) = box35051_11_gram46_run0 :=
  box35051_11_gram46_run0_eq

private def box35051_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram46_run0 0 0 1 9 (107309436201240) false).map Grid.toRows)
private def box35051_11_gram46_left : Option (Grid 11) := box35051_11_gram46_leftRows.map Grid.ofRows
private theorem box35051_11_gram46_left_eq : splitChild? row35051Orientation.signs box35051_11_gram46_run0 0 0 1 9 (107309436201240) false = box35051_11_gram46_left := by decide +kernel

private def box35051_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram46_run0 0 0 1 9 (107309436201240) true).map Grid.toRows)
private def box35051_11_gram46_right : Option (Grid 11) := box35051_11_gram46_rightRows.map Grid.ofRows
private theorem box35051_11_gram46_right_eq : splitChild? row35051Orientation.signs box35051_11_gram46_run0 0 0 1 9 (107309436201240) true = box35051_11_gram46_right := by decide +kernel

private def box35051_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram46_left.bind (run row35051Orientation.signs 8 0xa9808740a398a09570626094809140318193a083645354914391809150919031))).map Grid.toRows)
private def box35051_11_gram47_run0 : Option (Grid 11) := box35051_11_gram47_run0Rows.map Grid.ofRows
private theorem box35051_11_gram47_run0_eq : (box35051_11_gram46_left.bind (run row35051Orientation.signs 8 0xa9808740a398a09570626094809140318193a083645354914391809150919031)) = box35051_11_gram47_run0 := by decide +kernel

private def box35051_11_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram47_run0.bind (run row35051Orientation.signs 8 0xa9808740a398a0957062609480914031))).map Grid.toRows)
private def box35051_11_gram47_run8 : Option (Grid 11) := box35051_11_gram47_run8Rows.map Grid.ofRows
private theorem box35051_11_gram47_run8_eq : (box35051_11_gram47_run0.bind (run row35051Orientation.signs 8 0xa9808740a398a0957062609480914031)) = box35051_11_gram47_run8 := by decide +kernel

private theorem box35051_11_gram47_run : box35051_11_gram46_left.bind (run row35051Orientation.signs 16 0xa9808740a398a09570626094809140318193a083645354914391809150919031) = box35051_11_gram47_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0xa9808740a398a09570626094809140318193a083645354914391809150919031 box35051_11_gram47_run0_eq (box35051_11_gram47_run8_eq)

private def box35051_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram47_run8 0 0 5 9 (-108183939578925) false).map Grid.toRows)
private def box35051_11_gram47_left : Option (Grid 11) := box35051_11_gram47_leftRows.map Grid.ofRows
private theorem box35051_11_gram47_left_eq : splitChild? row35051Orientation.signs box35051_11_gram47_run8 0 0 5 9 (-108183939578925) false = box35051_11_gram47_left := by decide +kernel

private def box35051_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram47_run8 0 0 5 9 (-108183939578925) true).map Grid.toRows)
private def box35051_11_gram47_right : Option (Grid 11) := box35051_11_gram47_rightRows.map Grid.ofRows
private theorem box35051_11_gram47_right_eq : splitChild? row35051Orientation.signs box35051_11_gram47_run8 0 0 5 9 (-108183939578925) true = box35051_11_gram47_right := by decide +kernel

private def box35051_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram47_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a386a69586956395a0955091))).map Grid.toRows)
private def box35051_11_gram48_run0 : Option (Grid 11) := box35051_11_gram48_run0Rows.map Grid.ofRows
private theorem box35051_11_gram48_run0_eq : (box35051_11_gram47_left.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a490a386a69586956395a0955091)) = box35051_11_gram48_run0 := by decide +kernel

private def box35051_11_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram48_run0.bind (run row35051Orientation.signs 5 0x32808240324082a742a7))).map Grid.toRows)
private def box35051_11_gram48_run8 : Option (Grid 11) := box35051_11_gram48_run8Rows.map Grid.ofRows
private theorem box35051_11_gram48_run8_eq : (box35051_11_gram48_run0.bind (run row35051Orientation.signs 5 0x32808240324082a742a7)) = box35051_11_gram48_run8 := by decide +kernel

private theorem box35051_11_gram48_run : box35051_11_gram47_left.bind (run row35051Orientation.signs 13 0x32808240324082a742a7a263a490a386a69586956395a0955091) = box35051_11_gram48_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x32808240324082a742a7a263a490a386a69586956395a0955091 box35051_11_gram48_run0_eq (box35051_11_gram48_run8_eq)

def box35051_11_gram48 : Tree 11 := .close 13 0x32808240324082a742a7a263a490a386a69586956395a0955091
private theorem box35051_11_gram48_checked : box35051_11_gram48.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram48_run (by decide +kernel)

private def box35051_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram47_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a398a695a980a4806395a095))).map Grid.toRows)
private def box35051_11_gram49_run0 : Option (Grid 11) := box35051_11_gram49_run0Rows.map Grid.ofRows
private theorem box35051_11_gram49_run0_eq : (box35051_11_gram47_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a398a695a980a4806395a095)) = box35051_11_gram49_run0 := by decide +kernel

private def box35051_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram49_run0.bind (run row35051Orientation.signs 4 0x32808240324082a7))).map Grid.toRows)
private def box35051_11_gram49_run8 : Option (Grid 11) := box35051_11_gram49_run8Rows.map Grid.ofRows
private theorem box35051_11_gram49_run8_eq : (box35051_11_gram49_run0.bind (run row35051Orientation.signs 4 0x32808240324082a7)) = box35051_11_gram49_run8 := by decide +kernel

private theorem box35051_11_gram49_run : box35051_11_gram47_right.bind (run row35051Orientation.signs 12 0x32808240324082a742a7a263a398a695a980a4806395a095) = box35051_11_gram49_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x32808240324082a742a7a263a398a695a980a4806395a095 box35051_11_gram49_run0_eq (box35051_11_gram49_run8_eq)

def box35051_11_gram49 : Tree 11 := .close 12 0x32808240324082a742a7a263a398a695a980a4806395a095
private theorem box35051_11_gram49_checked : box35051_11_gram49.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram49_run (by decide +kernel)

def box35051_11_gram47 : Tree 11 := .split 16 0xa9808740a398a09570626094809140318193a083645354914391809150919031 5 9 (-108183939578925) box35051_11_gram48 box35051_11_gram49
private theorem box35051_11_gram47_checked : box35051_11_gram47.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram47_run box35051_11_gram47_left_eq box35051_11_gram47_right_eq box35051_11_gram48_checked box35051_11_gram49_checked

private def box35051_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram46_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980a0956094645354914391809150919031))).map Grid.toRows)
private def box35051_11_gram50_run0 : Option (Grid 11) := box35051_11_gram50_run0Rows.map Grid.ofRows
private theorem box35051_11_gram50_run0_eq : (box35051_11_gram46_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980a0956094645354914391809150919031)) = box35051_11_gram50_run0 := by decide +kernel

private def box35051_11_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram50_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980))).map Grid.toRows)
private def box35051_11_gram50_run8 : Option (Grid 11) := box35051_11_gram50_run8Rows.map Grid.ofRows
private theorem box35051_11_gram50_run8_eq : (box35051_11_gram50_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980)) = box35051_11_gram50_run8 := by decide +kernel

private def box35051_11_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram50_run8.bind (run row35051Orientation.signs 7 0x32808240324082a742a7a2638740))).map Grid.toRows)
private def box35051_11_gram50_run16 : Option (Grid 11) := box35051_11_gram50_run16Rows.map Grid.ofRows
private theorem box35051_11_gram50_run16_eq : (box35051_11_gram50_run8.bind (run row35051Orientation.signs 7 0x32808240324082a742a7a2638740)) = box35051_11_gram50_run16 := by decide +kernel

private theorem box35051_11_gram50_run : box35051_11_gram46_right.bind (run row35051Orientation.signs 23 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980a0956094645354914391809150919031) = box35051_11_gram50_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980a0956094645354914391809150919031 box35051_11_gram50_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980 box35051_11_gram50_run8_eq (box35051_11_gram50_run16_eq))

def box35051_11_gram50 : Tree 11 := .close 23 0x32808240324082a742a7a2638740a398a6956395706253414031a490a980a0956094645354914391809150919031
private theorem box35051_11_gram50_checked : box35051_11_gram50.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram50_run (by decide +kernel)

def box35051_11_gram46 : Tree 11 := .split 2 0xa9858593 1 9 (107309436201240) box35051_11_gram47 box35051_11_gram50
private theorem box35051_11_gram46_checked : box35051_11_gram46.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram46_run box35051_11_gram46_left_eq box35051_11_gram46_right_eq box35051_11_gram47_checked box35051_11_gram50_checked

def box35051_11_gram42 : Tree 11 := .split 3 0x8193a0838091 5 9 (-116014763543923) box35051_11_gram43 box35051_11_gram46
private theorem box35051_11_gram42_checked : box35051_11_gram42.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram42_run box35051_11_gram42_left_eq box35051_11_gram42_right_eq box35051_11_gram43_checked box35051_11_gram46_checked

private def box35051_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram41_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_11_gram51_run0 : Option (Grid 11) := box35051_11_gram51_run0Rows.map Grid.ofRows
private theorem box35051_11_gram51_run0_eq : (box35051_11_gram41_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_11_gram51_run0 := by decide +kernel

private theorem box35051_11_gram51_run : box35051_11_gram41_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_11_gram51_run0 :=
  box35051_11_gram51_run0_eq

def box35051_11_gram51 : Tree 11 := .close 1 0x9051
private theorem box35051_11_gram51_checked : box35051_11_gram51.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram51_run (by decide +kernel)

def box35051_11_gram41 : Tree 11 := .split 0 0x0 1 9 (122240236338161) box35051_11_gram42 box35051_11_gram51
private theorem box35051_11_gram41_checked : box35051_11_gram41.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram41_run box35051_11_gram41_left_eq box35051_11_gram41_right_eq box35051_11_gram42_checked box35051_11_gram51_checked

def box35051_11_gram39 : Tree 11 := .split 0 0x0 5 9 (-131676411473919) box35051_11_gram40 box35051_11_gram41
private theorem box35051_11_gram39_checked : box35051_11_gram39.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram39_run box35051_11_gram39_left_eq box35051_11_gram39_right_eq box35051_11_gram40_checked box35051_11_gram41_checked

def box35051_11_gram1 : Tree 11 := .split 1 0x5296 1 9 (92378636064320) box35051_11_gram2 box35051_11_gram39
private theorem box35051_11_gram1_checked : box35051_11_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram1_run box35051_11_gram1_left_eq box35051_11_gram1_right_eq box35051_11_gram2_checked box35051_11_gram39_checked

private theorem box35051_11_gram52_run : box35051_11_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram0_right

private def box35051_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram0_right 0 0 1 9 (116015775119467) false).map Grid.toRows)
private def box35051_11_gram52_left : Option (Grid 11) := box35051_11_gram52_leftRows.map Grid.ofRows
private theorem box35051_11_gram52_left_eq : splitChild? row35051Orientation.signs box35051_11_gram0_right 0 0 1 9 (116015775119467) false = box35051_11_gram52_left := by decide +kernel

private def box35051_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram0_right 0 0 1 9 (116015775119467) true).map Grid.toRows)
private def box35051_11_gram52_right : Option (Grid 11) := box35051_11_gram52_rightRows.map Grid.ofRows
private theorem box35051_11_gram52_right_eq : splitChild? row35051Orientation.signs box35051_11_gram0_right 0 0 1 9 (116015775119467) true = box35051_11_gram52_right := by decide +kernel

private theorem box35051_11_gram53_run : box35051_11_gram52_left.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram52_left :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram52_left

private def box35051_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram52_left 0 0 5 9 (-50841616059741) false).map Grid.toRows)
private def box35051_11_gram53_left : Option (Grid 11) := box35051_11_gram53_leftRows.map Grid.ofRows
private theorem box35051_11_gram53_left_eq : splitChild? row35051Orientation.signs box35051_11_gram52_left 0 0 5 9 (-50841616059741) false = box35051_11_gram53_left := by decide +kernel

private def box35051_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram52_left 0 0 5 9 (-50841616059741) true).map Grid.toRows)
private def box35051_11_gram53_right : Option (Grid 11) := box35051_11_gram53_rightRows.map Grid.ofRows
private theorem box35051_11_gram53_right_eq : splitChild? row35051Orientation.signs box35051_11_gram52_left 0 0 5 9 (-50841616059741) true = box35051_11_gram53_right := by decide +kernel

private theorem box35051_11_gram54_run : box35051_11_gram53_left.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram53_left :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram53_left

private def box35051_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram53_left 0 0 1 9 (74335605318053) false).map Grid.toRows)
private def box35051_11_gram54_left : Option (Grid 11) := box35051_11_gram54_leftRows.map Grid.ofRows
private theorem box35051_11_gram54_left_eq : splitChild? row35051Orientation.signs box35051_11_gram53_left 0 0 1 9 (74335605318053) false = box35051_11_gram54_left := by decide +kernel

private def box35051_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram53_left 0 0 1 9 (74335605318053) true).map Grid.toRows)
private def box35051_11_gram54_right : Option (Grid 11) := box35051_11_gram54_rightRows.map Grid.ofRows
private theorem box35051_11_gram54_right_eq : splitChild? row35051Orientation.signs box35051_11_gram53_left 0 0 1 9 (74335605318053) true = box35051_11_gram54_right := by decide +kernel

private def box35051_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram54_left.bind (run row35051Orientation.signs 8 0xa190a095a985a0838541403154908193439180915091))).map Grid.toRows)
private def box35051_11_gram55_run0 : Option (Grid 11) := box35051_11_gram55_run0Rows.map Grid.ofRows
private theorem box35051_11_gram55_run0_eq : (box35051_11_gram54_left.bind (run row35051Orientation.signs 8 0xa190a095a985a0838541403154908193439180915091)) = box35051_11_gram55_run0 := by decide +kernel

private def box35051_11_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram55_run0.bind (run row35051Orientation.signs 3 0xa190a095a985))).map Grid.toRows)
private def box35051_11_gram55_run8 : Option (Grid 11) := box35051_11_gram55_run8Rows.map Grid.ofRows
private theorem box35051_11_gram55_run8_eq : (box35051_11_gram55_run0.bind (run row35051Orientation.signs 3 0xa190a095a985)) = box35051_11_gram55_run8 := by decide +kernel

private theorem box35051_11_gram55_run : box35051_11_gram54_left.bind (run row35051Orientation.signs 11 0xa190a095a985a0838541403154908193439180915091) = box35051_11_gram55_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0xa190a095a985a0838541403154908193439180915091 box35051_11_gram55_run0_eq (box35051_11_gram55_run8_eq)

private def box35051_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram55_run8 0 0 5 9 (-75597365836834) false).map Grid.toRows)
private def box35051_11_gram55_left : Option (Grid 11) := box35051_11_gram55_leftRows.map Grid.ofRows
private theorem box35051_11_gram55_left_eq : splitChild? row35051Orientation.signs box35051_11_gram55_run8 0 0 5 9 (-75597365836834) false = box35051_11_gram55_left := by decide +kernel

private def box35051_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram55_run8 0 0 5 9 (-75597365836834) true).map Grid.toRows)
private def box35051_11_gram55_right : Option (Grid 11) := box35051_11_gram55_rightRows.map Grid.ofRows
private theorem box35051_11_gram55_right_eq : splitChild? row35051Orientation.signs box35051_11_gram55_run8 0 0 5 9 (-75597365836834) true = box35051_11_gram55_right := by decide +kernel

private def box35051_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram55_left.bind (run row35051Orientation.signs 7 0x61988695a195a985859353415490))).map Grid.toRows)
private def box35051_11_gram56_run0 : Option (Grid 11) := box35051_11_gram56_run0Rows.map Grid.ofRows
private theorem box35051_11_gram56_run0_eq : (box35051_11_gram55_left.bind (run row35051Orientation.signs 7 0x61988695a195a985859353415490)) = box35051_11_gram56_run0 := by decide +kernel

private theorem box35051_11_gram56_run : box35051_11_gram55_left.bind (run row35051Orientation.signs 7 0x61988695a195a985859353415490) = box35051_11_gram56_run0 :=
  box35051_11_gram56_run0_eq

private def box35051_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram56_run0 0 0 1 9 (53777883374358) false).map Grid.toRows)
private def box35051_11_gram56_left : Option (Grid 11) := box35051_11_gram56_leftRows.map Grid.ofRows
private theorem box35051_11_gram56_left_eq : splitChild? row35051Orientation.signs box35051_11_gram56_run0 0 0 1 9 (53777883374358) false = box35051_11_gram56_left := by decide +kernel

private def box35051_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram56_run0 0 0 1 9 (53777883374358) true).map Grid.toRows)
private def box35051_11_gram56_right : Option (Grid 11) := box35051_11_gram56_rightRows.map Grid.ofRows
private theorem box35051_11_gram56_right_eq : splitChild? row35051Orientation.signs box35051_11_gram56_run0 0 0 1 9 (53777883374358) true = box35051_11_gram56_right := by decide +kernel

private def box35051_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram56_left.bind (run row35051Orientation.signs 8 0x542042a7a296a6955263a981a48192503250521050919041))).map Grid.toRows)
private def box35051_11_gram57_run0 : Option (Grid 11) := box35051_11_gram57_run0Rows.map Grid.ofRows
private theorem box35051_11_gram57_run0_eq : (box35051_11_gram56_left.bind (run row35051Orientation.signs 8 0x542042a7a296a6955263a981a48192503250521050919041)) = box35051_11_gram57_run0 := by decide +kernel

private def box35051_11_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram57_run0.bind (run row35051Orientation.signs 4 0x542042a7a296a695))).map Grid.toRows)
private def box35051_11_gram57_run8 : Option (Grid 11) := box35051_11_gram57_run8Rows.map Grid.ofRows
private theorem box35051_11_gram57_run8_eq : (box35051_11_gram57_run0.bind (run row35051Orientation.signs 4 0x542042a7a296a695)) = box35051_11_gram57_run8 := by decide +kernel

private theorem box35051_11_gram57_run : box35051_11_gram56_left.bind (run row35051Orientation.signs 12 0x542042a7a296a6955263a981a48192503250521050919041) = box35051_11_gram57_run8 :=
  run_from_eq row35051Orientation.signs 8 4 0x542042a7a296a6955263a981a48192503250521050919041 box35051_11_gram57_run0_eq (box35051_11_gram57_run8_eq)

def box35051_11_gram57 : Tree 11 := .close 12 0x542042a7a296a6955263a981a48192503250521050919041
private theorem box35051_11_gram57_checked : box35051_11_gram57.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram57_run (by decide +kernel)

private def box35051_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram56_right.bind (run row35051Orientation.signs 8 0x42a7a274a26342633250524042a7a2635263a481526164515490a3986198a695a195619581935091a9819031))).map Grid.toRows)
private def box35051_11_gram58_run0 : Option (Grid 11) := box35051_11_gram58_run0Rows.map Grid.ofRows
private theorem box35051_11_gram58_run0_eq : (box35051_11_gram56_right.bind (run row35051Orientation.signs 8 0x42a7a274a26342633250524042a7a2635263a481526164515490a3986198a695a195619581935091a9819031)) = box35051_11_gram58_run0 := by decide +kernel

private def box35051_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram58_run0.bind (run row35051Orientation.signs 8 0x42a7a274a26342633250524042a7a2635263a481526164515490a398))).map Grid.toRows)
private def box35051_11_gram58_run8 : Option (Grid 11) := box35051_11_gram58_run8Rows.map Grid.ofRows
private theorem box35051_11_gram58_run8_eq : (box35051_11_gram58_run0.bind (run row35051Orientation.signs 8 0x42a7a274a26342633250524042a7a2635263a481526164515490a398)) = box35051_11_gram58_run8 := by decide +kernel

private def box35051_11_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram58_run8.bind (run row35051Orientation.signs 6 0x42a7a274a263426332505240))).map Grid.toRows)
private def box35051_11_gram58_run16 : Option (Grid 11) := box35051_11_gram58_run16Rows.map Grid.ofRows
private theorem box35051_11_gram58_run16_eq : (box35051_11_gram58_run8.bind (run row35051Orientation.signs 6 0x42a7a274a263426332505240)) = box35051_11_gram58_run16 := by decide +kernel

private theorem box35051_11_gram58_run : box35051_11_gram56_right.bind (run row35051Orientation.signs 22 0x42a7a274a26342633250524042a7a2635263a481526164515490a3986198a695a195619581935091a9819031) = box35051_11_gram58_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x42a7a274a26342633250524042a7a2635263a481526164515490a3986198a695a195619581935091a9819031 box35051_11_gram58_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x42a7a274a26342633250524042a7a2635263a481526164515490a398 box35051_11_gram58_run8_eq (box35051_11_gram58_run16_eq))

def box35051_11_gram58 : Tree 11 := .close 22 0x42a7a274a26342633250524042a7a2635263a481526164515490a3986198a695a195619581935091a9819031
private theorem box35051_11_gram58_checked : box35051_11_gram58.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram58_run (by decide +kernel)

def box35051_11_gram56 : Tree 11 := .split 7 0x61988695a195a985859353415490 1 9 (53777883374358) box35051_11_gram57 box35051_11_gram58
private theorem box35051_11_gram56_checked : box35051_11_gram56.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram56_run box35051_11_gram56_left_eq box35051_11_gram56_right_eq box35051_11_gram57_checked box35051_11_gram58_checked

private def box35051_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram55_right.bind (run row35051Orientation.signs 8 0x64506420542042a7a295526392536053a981a4815341549032505210a1956095a98585939053509153415490))).map Grid.toRows)
private def box35051_11_gram59_run0 : Option (Grid 11) := box35051_11_gram59_run0Rows.map Grid.ofRows
private theorem box35051_11_gram59_run0_eq : (box35051_11_gram55_right.bind (run row35051Orientation.signs 8 0x64506420542042a7a295526392536053a981a4815341549032505210a1956095a98585939053509153415490)) = box35051_11_gram59_run0 := by decide +kernel

private def box35051_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram59_run0.bind (run row35051Orientation.signs 8 0x64506420542042a7a295526392536053a981a4815341549032505210))).map Grid.toRows)
private def box35051_11_gram59_run8 : Option (Grid 11) := box35051_11_gram59_run8Rows.map Grid.ofRows
private theorem box35051_11_gram59_run8_eq : (box35051_11_gram59_run0.bind (run row35051Orientation.signs 8 0x64506420542042a7a295526392536053a981a4815341549032505210)) = box35051_11_gram59_run8 := by decide +kernel

private def box35051_11_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram59_run8.bind (run row35051Orientation.signs 6 0x64506420542042a7a2955263))).map Grid.toRows)
private def box35051_11_gram59_run16 : Option (Grid 11) := box35051_11_gram59_run16Rows.map Grid.ofRows
private theorem box35051_11_gram59_run16_eq : (box35051_11_gram59_run8.bind (run row35051Orientation.signs 6 0x64506420542042a7a2955263)) = box35051_11_gram59_run16 := by decide +kernel

private theorem box35051_11_gram59_run : box35051_11_gram55_right.bind (run row35051Orientation.signs 22 0x64506420542042a7a295526392536053a981a4815341549032505210a1956095a98585939053509153415490) = box35051_11_gram59_run16 :=
  run_from_eq row35051Orientation.signs 8 14 0x64506420542042a7a295526392536053a981a4815341549032505210a1956095a98585939053509153415490 box35051_11_gram59_run0_eq (run_from_eq row35051Orientation.signs 8 6 0x64506420542042a7a295526392536053a981a4815341549032505210 box35051_11_gram59_run8_eq (box35051_11_gram59_run16_eq))

def box35051_11_gram59 : Tree 11 := .close 22 0x64506420542042a7a295526392536053a981a4815341549032505210a1956095a98585939053509153415490
private theorem box35051_11_gram59_checked : box35051_11_gram59.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram59_run (by decide +kernel)

def box35051_11_gram55 : Tree 11 := .split 11 0xa190a095a985a0838541403154908193439180915091 5 9 (-75597365836834) box35051_11_gram56 box35051_11_gram59
private theorem box35051_11_gram55_checked : box35051_11_gram55.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram55_run box35051_11_gram55_left_eq box35051_11_gram55_right_eq box35051_11_gram56_checked box35051_11_gram59_checked

private def box35051_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram54_right.bind (run row35051Orientation.signs 4 0x4031819343919031))).map Grid.toRows)
private def box35051_11_gram60_run0 : Option (Grid 11) := box35051_11_gram60_run0Rows.map Grid.ofRows
private theorem box35051_11_gram60_run0_eq : (box35051_11_gram54_right.bind (run row35051Orientation.signs 4 0x4031819343919031)) = box35051_11_gram60_run0 := by decide +kernel

private theorem box35051_11_gram60_run : box35051_11_gram54_right.bind (run row35051Orientation.signs 4 0x4031819343919031) = box35051_11_gram60_run0 :=
  box35051_11_gram60_run0_eq

private def box35051_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram60_run0 0 0 5 9 (-75597365836834) false).map Grid.toRows)
private def box35051_11_gram60_left : Option (Grid 11) := box35051_11_gram60_leftRows.map Grid.ofRows
private theorem box35051_11_gram60_left_eq : splitChild? row35051Orientation.signs box35051_11_gram60_run0 0 0 5 9 (-75597365836834) false = box35051_11_gram60_left := by decide +kernel

private def box35051_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram60_run0 0 0 5 9 (-75597365836834) true).map Grid.toRows)
private def box35051_11_gram60_right : Option (Grid 11) := box35051_11_gram60_rightRows.map Grid.ofRows
private theorem box35051_11_gram60_right_eq : splitChild? row35051Orientation.signs box35051_11_gram60_run0 0 0 5 9 (-75597365836834) true = box35051_11_gram60_right := by decide +kernel

private theorem box35051_11_gram61_run : box35051_11_gram60_left.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram60_left :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram60_left

private def box35051_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram60_left 0 0 1 9 (95175690218760) false).map Grid.toRows)
private def box35051_11_gram61_left : Option (Grid 11) := box35051_11_gram61_leftRows.map Grid.ofRows
private theorem box35051_11_gram61_left_eq : splitChild? row35051Orientation.signs box35051_11_gram60_left 0 0 1 9 (95175690218760) false = box35051_11_gram61_left := by decide +kernel

private def box35051_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram60_left 0 0 1 9 (95175690218760) true).map Grid.toRows)
private def box35051_11_gram61_right : Option (Grid 11) := box35051_11_gram61_rightRows.map Grid.ofRows
private theorem box35051_11_gram61_right_eq : splitChild? row35051Orientation.signs box35051_11_gram60_left 0 0 1 9 (95175690218760) true = box35051_11_gram61_right := by decide +kernel

private def box35051_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram61_left.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095a98585938193a0834391809150919031))).map Grid.toRows)
private def box35051_11_gram62_run0 : Option (Grid 11) := box35051_11_gram62_run0Rows.map Grid.ofRows
private theorem box35051_11_gram62_run0_eq : (box35051_11_gram61_left.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095a98585938193a0834391809150919031)) = box35051_11_gram62_run0 := by decide +kernel

private def box35051_11_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram62_run0.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095))).map Grid.toRows)
private def box35051_11_gram62_run8 : Option (Grid 11) := box35051_11_gram62_run8Rows.map Grid.ofRows
private theorem box35051_11_gram62_run8_eq : (box35051_11_gram62_run0.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095)) = box35051_11_gram62_run8 := by decide +kernel

private def box35051_11_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram62_run8.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695))).map Grid.toRows)
private def box35051_11_gram62_run16 : Option (Grid 11) := box35051_11_gram62_run16Rows.map Grid.ofRows
private theorem box35051_11_gram62_run16_eq : (box35051_11_gram62_run8.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695)) = box35051_11_gram62_run16 := by decide +kernel

private def box35051_11_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram62_run16.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a398))).map Grid.toRows)
private def box35051_11_gram62_run24 : Option (Grid 11) := box35051_11_gram62_run24Rows.map Grid.ofRows
private theorem box35051_11_gram62_run24_eq : (box35051_11_gram62_run16.bind (run row35051Orientation.signs 8 0x6052604242505240642042a7a2635263a65352616451a490a398)) = box35051_11_gram62_run24 := by decide +kernel

private def box35051_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram62_run24.bind (run row35051Orientation.signs 5 0x60526042425052406420))).map Grid.toRows)
private def box35051_11_gram62_run32 : Option (Grid 11) := box35051_11_gram62_run32Rows.map Grid.ofRows
private theorem box35051_11_gram62_run32_eq : (box35051_11_gram62_run24.bind (run row35051Orientation.signs 5 0x60526042425052406420)) = box35051_11_gram62_run32 := by decide +kernel

private theorem box35051_11_gram62_run : box35051_11_gram61_left.bind (run row35051Orientation.signs 37 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095a98585938193a0834391809150919031) = box35051_11_gram62_run32 :=
  run_from_eq row35051Orientation.signs 8 29 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095a98585938193a0834391809150919031 box35051_11_gram62_run0_eq (run_from_eq row35051Orientation.signs 8 21 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095 box35051_11_gram62_run8_eq (run_from_eq row35051Orientation.signs 8 13 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695 box35051_11_gram62_run16_eq (run_from_eq row35051Orientation.signs 8 5 0x6052604242505240642042a7a2635263a65352616451a490a398 box35051_11_gram62_run24_eq (box35051_11_gram62_run32_eq))))

def box35051_11_gram62 : Tree 11 := .close 37 0x6052604242505240642042a7a2635263a65352616451a490a39863956195a095a9815341549061988695a195a981854140315490a190a0956095a98585938193a0834391809150919031
private theorem box35051_11_gram62_checked : box35051_11_gram62.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram62_run (by decide +kernel)

private def box35051_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram61_right.bind (run row35051Orientation.signs 8 0x849381936093a0834391809140919031))).map Grid.toRows)
private def box35051_11_gram63_run0 : Option (Grid 11) := box35051_11_gram63_run0Rows.map Grid.ofRows
private theorem box35051_11_gram63_run0_eq : (box35051_11_gram61_right.bind (run row35051Orientation.signs 8 0x849381936093a0834391809140919031)) = box35051_11_gram63_run0 := by decide +kernel

private theorem box35051_11_gram63_run : box35051_11_gram61_right.bind (run row35051Orientation.signs 8 0x849381936093a0834391809140919031) = box35051_11_gram63_run0 :=
  box35051_11_gram63_run0_eq

private def box35051_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram63_run0 0 0 5 9 (-87975240725380) false).map Grid.toRows)
private def box35051_11_gram63_left : Option (Grid 11) := box35051_11_gram63_leftRows.map Grid.ofRows
private theorem box35051_11_gram63_left_eq : splitChild? row35051Orientation.signs box35051_11_gram63_run0 0 0 5 9 (-87975240725380) false = box35051_11_gram63_left := by decide +kernel

private def box35051_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram63_run0 0 0 5 9 (-87975240725380) true).map Grid.toRows)
private def box35051_11_gram63_right : Option (Grid 11) := box35051_11_gram63_rightRows.map Grid.ofRows
private theorem box35051_11_gram63_right_eq : splitChild? row35051Orientation.signs box35051_11_gram63_run0 0 0 5 9 (-87975240725380) true = box35051_11_gram63_right := by decide +kernel

private def box35051_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram63_left.bind (run row35051Orientation.signs 3 0x5296a9858593))).map Grid.toRows)
private def box35051_11_gram64_run0 : Option (Grid 11) := box35051_11_gram64_run0Rows.map Grid.ofRows
private theorem box35051_11_gram64_run0_eq : (box35051_11_gram63_left.bind (run row35051Orientation.signs 3 0x5296a9858593)) = box35051_11_gram64_run0 := by decide +kernel

private theorem box35051_11_gram64_run : box35051_11_gram63_left.bind (run row35051Orientation.signs 3 0x5296a9858593) = box35051_11_gram64_run0 :=
  box35051_11_gram64_run0_eq

private def box35051_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram64_run0 0 0 1 9 (105595732669113) false).map Grid.toRows)
private def box35051_11_gram64_left : Option (Grid 11) := box35051_11_gram64_leftRows.map Grid.ofRows
private theorem box35051_11_gram64_left_eq : splitChild? row35051Orientation.signs box35051_11_gram64_run0 0 0 1 9 (105595732669113) false = box35051_11_gram64_left := by decide +kernel

private def box35051_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram64_run0 0 0 1 9 (105595732669113) true).map Grid.toRows)
private def box35051_11_gram64_right : Option (Grid 11) := box35051_11_gram64_rightRows.map Grid.ofRows
private theorem box35051_11_gram64_right_eq : splitChild? row35051Orientation.signs box35051_11_gram64_run0 0 0 1 9 (105595732669113) true = box35051_11_gram64_right := by decide +kernel

private def box35051_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram64_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a98552638591849154915391809150919031))).map Grid.toRows)
private def box35051_11_gram65_run0 : Option (Grid 11) := box35051_11_gram65_run0Rows.map Grid.ofRows
private theorem box35051_11_gram65_run0_eq : (box35051_11_gram64_left.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a98552638591849154915391809150919031)) = box35051_11_gram65_run0 := by decide +kernel

private def box35051_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram65_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a985))).map Grid.toRows)
private def box35051_11_gram65_run8 : Option (Grid 11) := box35051_11_gram65_run8Rows.map Grid.ofRows
private theorem box35051_11_gram65_run8_eq : (box35051_11_gram65_run0.bind (run row35051Orientation.signs 8 0x42a7a296a695a274a980a48092504250a095a985)) = box35051_11_gram65_run8 := by decide +kernel

private def box35051_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram65_run8.bind (run row35051Orientation.signs 2 0x42a7a296))).map Grid.toRows)
private def box35051_11_gram65_run16 : Option (Grid 11) := box35051_11_gram65_run16Rows.map Grid.ofRows
private theorem box35051_11_gram65_run16_eq : (box35051_11_gram65_run8.bind (run row35051Orientation.signs 2 0x42a7a296)) = box35051_11_gram65_run16 := by decide +kernel

private theorem box35051_11_gram65_run : box35051_11_gram64_left.bind (run row35051Orientation.signs 18 0x42a7a296a695a274a980a48092504250a095a98552638591849154915391809150919031) = box35051_11_gram65_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x42a7a296a695a274a980a48092504250a095a98552638591849154915391809150919031 box35051_11_gram65_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x42a7a296a695a274a980a48092504250a095a985 box35051_11_gram65_run8_eq (box35051_11_gram65_run16_eq))

def box35051_11_gram65 : Tree 11 := .close 18 0x42a7a296a695a274a980a48092504250a095a98552638591849154915391809150919031
private theorem box35051_11_gram65_checked : box35051_11_gram65.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram65_run (by decide +kernel)

private def box35051_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram64_right.bind (run row35051Orientation.signs 8 0x842082a742a7a263a48087408230a398a695706280914031a980a0956095849381934391809150919031))).map Grid.toRows)
private def box35051_11_gram66_run0 : Option (Grid 11) := box35051_11_gram66_run0Rows.map Grid.ofRows
private theorem box35051_11_gram66_run0_eq : (box35051_11_gram64_right.bind (run row35051Orientation.signs 8 0x842082a742a7a263a48087408230a398a695706280914031a980a0956095849381934391809150919031)) = box35051_11_gram66_run0 := by decide +kernel

private def box35051_11_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram66_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a263a48087408230a398a695706280914031a980))).map Grid.toRows)
private def box35051_11_gram66_run8 : Option (Grid 11) := box35051_11_gram66_run8Rows.map Grid.ofRows
private theorem box35051_11_gram66_run8_eq : (box35051_11_gram66_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a263a48087408230a398a695706280914031a980)) = box35051_11_gram66_run8 := by decide +kernel

private def box35051_11_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram66_run8.bind (run row35051Orientation.signs 5 0x842082a742a7a263a480))).map Grid.toRows)
private def box35051_11_gram66_run16 : Option (Grid 11) := box35051_11_gram66_run16Rows.map Grid.ofRows
private theorem box35051_11_gram66_run16_eq : (box35051_11_gram66_run8.bind (run row35051Orientation.signs 5 0x842082a742a7a263a480)) = box35051_11_gram66_run16 := by decide +kernel

private theorem box35051_11_gram66_run : box35051_11_gram64_right.bind (run row35051Orientation.signs 21 0x842082a742a7a263a48087408230a398a695706280914031a980a0956095849381934391809150919031) = box35051_11_gram66_run16 :=
  run_from_eq row35051Orientation.signs 8 13 0x842082a742a7a263a48087408230a398a695706280914031a980a0956095849381934391809150919031 box35051_11_gram66_run0_eq (run_from_eq row35051Orientation.signs 8 5 0x842082a742a7a263a48087408230a398a695706280914031a980 box35051_11_gram66_run8_eq (box35051_11_gram66_run16_eq))

def box35051_11_gram66 : Tree 11 := .close 21 0x842082a742a7a263a48087408230a398a695706280914031a980a0956095849381934391809150919031
private theorem box35051_11_gram66_checked : box35051_11_gram66.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram66_run (by decide +kernel)

def box35051_11_gram64 : Tree 11 := .split 3 0x5296a9858593 1 9 (105595732669113) box35051_11_gram65 box35051_11_gram66
private theorem box35051_11_gram64_checked : box35051_11_gram64.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram64_run box35051_11_gram64_left_eq box35051_11_gram64_right_eq box35051_11_gram65_checked box35051_11_gram66_checked

private def box35051_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram63_right.bind (run row35051Orientation.signs 8 0x842042a7a2968261a4902160925061988296a6958695a095a9855263854152609250619560955491539150915490))).map Grid.toRows)
private def box35051_11_gram67_run0 : Option (Grid 11) := box35051_11_gram67_run0Rows.map Grid.ofRows
private theorem box35051_11_gram67_run0_eq : (box35051_11_gram63_right.bind (run row35051Orientation.signs 8 0x842042a7a2968261a4902160925061988296a6958695a095a9855263854152609250619560955491539150915490)) = box35051_11_gram67_run0 := by decide +kernel

private def box35051_11_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram67_run0.bind (run row35051Orientation.signs 8 0x842042a7a2968261a4902160925061988296a6958695a095a98552638541))).map Grid.toRows)
private def box35051_11_gram67_run8 : Option (Grid 11) := box35051_11_gram67_run8Rows.map Grid.ofRows
private theorem box35051_11_gram67_run8_eq : (box35051_11_gram67_run0.bind (run row35051Orientation.signs 8 0x842042a7a2968261a4902160925061988296a6958695a095a98552638541)) = box35051_11_gram67_run8 := by decide +kernel

private def box35051_11_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram67_run8.bind (run row35051Orientation.signs 7 0x842042a7a2968261a49021609250))).map Grid.toRows)
private def box35051_11_gram67_run16 : Option (Grid 11) := box35051_11_gram67_run16Rows.map Grid.ofRows
private theorem box35051_11_gram67_run16_eq : (box35051_11_gram67_run8.bind (run row35051Orientation.signs 7 0x842042a7a2968261a49021609250)) = box35051_11_gram67_run16 := by decide +kernel

private theorem box35051_11_gram67_run : box35051_11_gram63_right.bind (run row35051Orientation.signs 23 0x842042a7a2968261a4902160925061988296a6958695a095a9855263854152609250619560955491539150915490) = box35051_11_gram67_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x842042a7a2968261a4902160925061988296a6958695a095a9855263854152609250619560955491539150915490 box35051_11_gram67_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x842042a7a2968261a4902160925061988296a6958695a095a98552638541 box35051_11_gram67_run8_eq (box35051_11_gram67_run16_eq))

def box35051_11_gram67 : Tree 11 := .close 23 0x842042a7a2968261a4902160925061988296a6958695a095a9855263854152609250619560955491539150915490
private theorem box35051_11_gram67_checked : box35051_11_gram67.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram67_run (by decide +kernel)

def box35051_11_gram63 : Tree 11 := .split 8 0x849381936093a0834391809140919031 5 9 (-87975240725380) box35051_11_gram64 box35051_11_gram67
private theorem box35051_11_gram63_checked : box35051_11_gram63.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram63_run box35051_11_gram63_left_eq box35051_11_gram63_right_eq box35051_11_gram64_checked box35051_11_gram67_checked

def box35051_11_gram61 : Tree 11 := .split 0 0x0 1 9 (95175690218760) box35051_11_gram62 box35051_11_gram63
private theorem box35051_11_gram61_checked : box35051_11_gram61.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram61_run box35051_11_gram61_left_eq box35051_11_gram61_right_eq box35051_11_gram62_checked box35051_11_gram63_checked

private def box35051_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram60_right.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a3986198a395a985a0518541534154905091))).map Grid.toRows)
private def box35051_11_gram68_run0 : Option (Grid 11) := box35051_11_gram68_run0Rows.map Grid.ofRows
private theorem box35051_11_gram68_run0_eq : (box35051_11_gram60_right.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a3986198a395a985a0518541534154905091)) = box35051_11_gram68_run0 := by decide +kernel

private def box35051_11_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram68_run0.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a398))).map Grid.toRows)
private def box35051_11_gram68_run8 : Option (Grid 11) := box35051_11_gram68_run8Rows.map Grid.ofRows
private theorem box35051_11_gram68_run8_eq : (box35051_11_gram68_run0.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a398)) = box35051_11_gram68_run8 := by decide +kernel

private def box35051_11_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram68_run8.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398))).map Grid.toRows)
private def box35051_11_gram68_run16 : Option (Grid 11) := box35051_11_gram68_run16Rows.map Grid.ofRows
private theorem box35051_11_gram68_run16_eq : (box35051_11_gram68_run8.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398)) = box35051_11_gram68_run16 := by decide +kernel

private def box35051_11_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram68_run16.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a983))).map Grid.toRows)
private def box35051_11_gram68_run24 : Option (Grid 11) := box35051_11_gram68_run24Rows.map Grid.ofRows
private theorem box35051_11_gram68_run24_eq : (box35051_11_gram68_run16.bind (run row35051Orientation.signs 8 0x50636072706276a161a960a971947094a193a65397a1a3987194a983)) = box35051_11_gram68_run24 := by decide +kernel

private def box35051_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram68_run24.bind (run row35051Orientation.signs 6 0x50636072706276a161a960a9))).map Grid.toRows)
private def box35051_11_gram68_run32 : Option (Grid 11) := box35051_11_gram68_run32Rows.map Grid.ofRows
private theorem box35051_11_gram68_run32_eq : (box35051_11_gram68_run24.bind (run row35051Orientation.signs 6 0x50636072706276a161a960a9)) = box35051_11_gram68_run32 := by decide +kernel

private theorem box35051_11_gram68_run : box35051_11_gram60_right.bind (run row35051Orientation.signs 38 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a3986198a395a985a0518541534154905091) = box35051_11_gram68_run32 :=
  run_from_eq row35051Orientation.signs 8 30 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a3986198a395a985a0518541534154905091 box35051_11_gram68_run0_eq (run_from_eq row35051Orientation.signs 8 22 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a398 box35051_11_gram68_run8_eq (run_from_eq row35051Orientation.signs 8 14 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398 box35051_11_gram68_run16_eq (run_from_eq row35051Orientation.signs 8 6 0x50636072706276a161a960a971947094a193a65397a1a3987194a983 box35051_11_gram68_run24_eq (box35051_11_gram68_run32_eq))))

def box35051_11_gram68 : Tree 11 := .close 38 0x50636072706276a161a960a971947094a193a65397a1a3987194a98397a1a091a39871a4a193a983a481a398a193a983a398a695a195a193a983a3986198a395a985a0518541534154905091
private theorem box35051_11_gram68_checked : box35051_11_gram68.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram68_run (by decide +kernel)

def box35051_11_gram60 : Tree 11 := .split 4 0x4031819343919031 5 9 (-75597365836834) box35051_11_gram61 box35051_11_gram68
private theorem box35051_11_gram60_checked : box35051_11_gram60.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram60_run box35051_11_gram60_left_eq box35051_11_gram60_right_eq box35051_11_gram61_checked box35051_11_gram68_checked

def box35051_11_gram54 : Tree 11 := .split 0 0x0 1 9 (74335605318053) box35051_11_gram55 box35051_11_gram60
private theorem box35051_11_gram54_checked : box35051_11_gram54.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram54_run box35051_11_gram54_left_eq box35051_11_gram54_right_eq box35051_11_gram55_checked box35051_11_gram60_checked

private def box35051_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram53_right.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a365a398a695))).map Grid.toRows)
private def box35051_11_gram69_run0 : Option (Grid 11) := box35051_11_gram69_run0Rows.map Grid.ofRows
private theorem box35051_11_gram69_run0_eq : (box35051_11_gram53_right.bind (run row35051Orientation.signs 8 0xa398a983a398a983a398a983a365a398a695)) = box35051_11_gram69_run0 := by decide +kernel

private def box35051_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram69_run0.bind (run row35051Orientation.signs 1 0xa398))).map Grid.toRows)
private def box35051_11_gram69_run8 : Option (Grid 11) := box35051_11_gram69_run8Rows.map Grid.ofRows
private theorem box35051_11_gram69_run8_eq : (box35051_11_gram69_run0.bind (run row35051Orientation.signs 1 0xa398)) = box35051_11_gram69_run8 := by decide +kernel

private theorem box35051_11_gram69_run : box35051_11_gram53_right.bind (run row35051Orientation.signs 9 0xa398a983a398a983a398a983a365a398a695) = box35051_11_gram69_run8 :=
  run_from_eq row35051Orientation.signs 8 1 0xa398a983a398a983a398a983a365a398a695 box35051_11_gram69_run0_eq (box35051_11_gram69_run8_eq)

private def box35051_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram69_run8 0 0 1 9 (74335605318053) false).map Grid.toRows)
private def box35051_11_gram69_left : Option (Grid 11) := box35051_11_gram69_leftRows.map Grid.ofRows
private theorem box35051_11_gram69_left_eq : splitChild? row35051Orientation.signs box35051_11_gram69_run8 0 0 1 9 (74335605318053) false = box35051_11_gram69_left := by decide +kernel

private def box35051_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram69_run8 0 0 1 9 (74335605318053) true).map Grid.toRows)
private def box35051_11_gram69_right : Option (Grid 11) := box35051_11_gram69_rightRows.map Grid.ofRows
private theorem box35051_11_gram69_right_eq : splitChild? row35051Orientation.signs box35051_11_gram69_run8 0 0 1 9 (74335605318053) true = box35051_11_gram69_right := by decide +kernel

private def box35051_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram69_left.bind (run row35051Orientation.signs 8 0x42a7a29552634263a981a4813250a195819352636490a190645032505210a0956095a06591845493905343915091))).map Grid.toRows)
private def box35051_11_gram70_run0 : Option (Grid 11) := box35051_11_gram70_run0Rows.map Grid.ofRows
private theorem box35051_11_gram70_run0_eq : (box35051_11_gram69_left.bind (run row35051Orientation.signs 8 0x42a7a29552634263a981a4813250a195819352636490a190645032505210a0956095a06591845493905343915091)) = box35051_11_gram70_run0 := by decide +kernel

private def box35051_11_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram70_run0.bind (run row35051Orientation.signs 8 0x42a7a29552634263a981a4813250a195819352636490a190645032505210))).map Grid.toRows)
private def box35051_11_gram70_run8 : Option (Grid 11) := box35051_11_gram70_run8Rows.map Grid.ofRows
private theorem box35051_11_gram70_run8_eq : (box35051_11_gram70_run0.bind (run row35051Orientation.signs 8 0x42a7a29552634263a981a4813250a195819352636490a190645032505210)) = box35051_11_gram70_run8 := by decide +kernel

private def box35051_11_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram70_run8.bind (run row35051Orientation.signs 7 0x42a7a29552634263a981a4813250))).map Grid.toRows)
private def box35051_11_gram70_run16 : Option (Grid 11) := box35051_11_gram70_run16Rows.map Grid.ofRows
private theorem box35051_11_gram70_run16_eq : (box35051_11_gram70_run8.bind (run row35051Orientation.signs 7 0x42a7a29552634263a981a4813250)) = box35051_11_gram70_run16 := by decide +kernel

private theorem box35051_11_gram70_run : box35051_11_gram69_left.bind (run row35051Orientation.signs 23 0x42a7a29552634263a981a4813250a195819352636490a190645032505210a0956095a06591845493905343915091) = box35051_11_gram70_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x42a7a29552634263a981a4813250a195819352636490a190645032505210a0956095a06591845493905343915091 box35051_11_gram70_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x42a7a29552634263a981a4813250a195819352636490a190645032505210 box35051_11_gram70_run8_eq (box35051_11_gram70_run16_eq))

def box35051_11_gram70 : Tree 11 := .close 23 0x42a7a29552634263a981a4813250a195819352636490a190645032505210a0956095a06591845493905343915091
private theorem box35051_11_gram70_checked : box35051_11_gram70.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram70_run (by decide +kernel)

private def box35051_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram69_right.bind (run row35051Orientation.signs 8 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a9659563a65353415490a398a98343915091))).map Grid.toRows)
private def box35051_11_gram71_run0 : Option (Grid 11) := box35051_11_gram71_run0Rows.map Grid.ofRows
private theorem box35051_11_gram71_run0_eq : (box35051_11_gram69_right.bind (run row35051Orientation.signs 8 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a9659563a65353415490a398a98343915091)) = box35051_11_gram71_run0 := by decide +kernel

private def box35051_11_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram71_run0.bind (run row35051Orientation.signs 8 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a965))).map Grid.toRows)
private def box35051_11_gram71_run8 : Option (Grid 11) := box35051_11_gram71_run8Rows.map Grid.ofRows
private theorem box35051_11_gram71_run8_eq : (box35051_11_gram71_run0.bind (run row35051Orientation.signs 8 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a965)) = box35051_11_gram71_run8 := by decide +kernel

private def box35051_11_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram71_run8.bind (run row35051Orientation.signs 8 0xa951953153a9a39891a591a3a193a983a398a395))).map Grid.toRows)
private def box35051_11_gram71_run16 : Option (Grid 11) := box35051_11_gram71_run16Rows.map Grid.ofRows
private theorem box35051_11_gram71_run16_eq : (box35051_11_gram71_run8.bind (run row35051Orientation.signs 8 0xa951953153a9a39891a591a3a193a983a398a395)) = box35051_11_gram71_run16 := by decide +kernel

private def box35051_11_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram71_run16.bind (run row35051Orientation.signs 2 0xa9519531))).map Grid.toRows)
private def box35051_11_gram71_run24 : Option (Grid 11) := box35051_11_gram71_run24Rows.map Grid.ofRows
private theorem box35051_11_gram71_run24_eq : (box35051_11_gram71_run16.bind (run row35051Orientation.signs 2 0xa9519531)) = box35051_11_gram71_run24 := by decide +kernel

private theorem box35051_11_gram71_run : box35051_11_gram69_right.bind (run row35051Orientation.signs 26 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a9659563a65353415490a398a98343915091) = box35051_11_gram71_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a9659563a65353415490a398a98343915091 box35051_11_gram71_run0_eq (run_from_eq row35051Orientation.signs 8 10 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a965 box35051_11_gram71_run8_eq (run_from_eq row35051Orientation.signs 8 2 0xa951953153a9a39891a591a3a193a983a398a395 box35051_11_gram71_run16_eq (box35051_11_gram71_run24_eq)))

def box35051_11_gram71 : Tree 11 := .close 26 0xa951953153a9a39891a591a3a193a983a398a395a195a983a398a395a983a398a395a9659563a65353415490a398a98343915091
private theorem box35051_11_gram71_checked : box35051_11_gram71.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram71_run (by decide +kernel)

def box35051_11_gram69 : Tree 11 := .split 9 0xa398a983a398a983a398a983a365a398a695 1 9 (74335605318053) box35051_11_gram70 box35051_11_gram71
private theorem box35051_11_gram69_checked : box35051_11_gram69.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram69_run box35051_11_gram69_left_eq box35051_11_gram69_right_eq box35051_11_gram70_checked box35051_11_gram71_checked

def box35051_11_gram53 : Tree 11 := .split 0 0x0 5 9 (-50841616059741) box35051_11_gram54 box35051_11_gram69
private theorem box35051_11_gram53_checked : box35051_11_gram53.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram53_run box35051_11_gram53_left_eq box35051_11_gram53_right_eq box35051_11_gram54_checked box35051_11_gram69_checked

private theorem box35051_11_gram72_run : box35051_11_gram52_right.bind (run row35051Orientation.signs 0 0x0) = box35051_11_gram52_right :=
  run_from_zero row35051Orientation.signs 0 box35051_11_gram52_right

private def box35051_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram52_right 0 0 5 9 (-50841616059741) false).map Grid.toRows)
private def box35051_11_gram72_left : Option (Grid 11) := box35051_11_gram72_leftRows.map Grid.ofRows
private theorem box35051_11_gram72_left_eq : splitChild? row35051Orientation.signs box35051_11_gram52_right 0 0 5 9 (-50841616059741) false = box35051_11_gram72_left := by decide +kernel

private def box35051_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram52_right 0 0 5 9 (-50841616059741) true).map Grid.toRows)
private def box35051_11_gram72_right : Option (Grid 11) := box35051_11_gram72_rightRows.map Grid.ofRows
private theorem box35051_11_gram72_right_eq : splitChild? row35051Orientation.signs box35051_11_gram52_right 0 0 5 9 (-50841616059741) true = box35051_11_gram72_right := by decide +kernel

private def box35051_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram72_left.bind (run row35051Orientation.signs 1 0x9153))).map Grid.toRows)
private def box35051_11_gram73_run0 : Option (Grid 11) := box35051_11_gram73_run0Rows.map Grid.ofRows
private theorem box35051_11_gram73_run0_eq : (box35051_11_gram72_left.bind (run row35051Orientation.signs 1 0x9153)) = box35051_11_gram73_run0 := by decide +kernel

private theorem box35051_11_gram73_run : box35051_11_gram72_left.bind (run row35051Orientation.signs 1 0x9153) = box35051_11_gram73_run0 :=
  box35051_11_gram73_run0_eq

private def box35051_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram73_run0 0 0 1 9 (153178837413928) false).map Grid.toRows)
private def box35051_11_gram73_left : Option (Grid 11) := box35051_11_gram73_leftRows.map Grid.ofRows
private theorem box35051_11_gram73_left_eq : splitChild? row35051Orientation.signs box35051_11_gram73_run0 0 0 1 9 (153178837413928) false = box35051_11_gram73_left := by decide +kernel

private def box35051_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram73_run0 0 0 1 9 (153178837413928) true).map Grid.toRows)
private def box35051_11_gram73_right : Option (Grid 11) := box35051_11_gram73_rightRows.map Grid.ofRows
private theorem box35051_11_gram73_right_eq : splitChild? row35051Orientation.signs box35051_11_gram73_run0 0 0 1 9 (153178837413928) true = box35051_11_gram73_right := by decide +kernel

private def box35051_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram73_left.bind (run row35051Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box35051_11_gram74_run0 : Option (Grid 11) := box35051_11_gram74_run0Rows.map Grid.ofRows
private theorem box35051_11_gram74_run0_eq : (box35051_11_gram73_left.bind (run row35051Orientation.signs 4 0x4031438181934391)) = box35051_11_gram74_run0 := by decide +kernel

private theorem box35051_11_gram74_run : box35051_11_gram73_left.bind (run row35051Orientation.signs 4 0x4031438181934391) = box35051_11_gram74_run0 :=
  box35051_11_gram74_run0_eq

private def box35051_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram74_run0 0 0 5 9 (-75597365836834) false).map Grid.toRows)
private def box35051_11_gram74_left : Option (Grid 11) := box35051_11_gram74_leftRows.map Grid.ofRows
private theorem box35051_11_gram74_left_eq : splitChild? row35051Orientation.signs box35051_11_gram74_run0 0 0 5 9 (-75597365836834) false = box35051_11_gram74_left := by decide +kernel

private def box35051_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram74_run0 0 0 5 9 (-75597365836834) true).map Grid.toRows)
private def box35051_11_gram74_right : Option (Grid 11) := box35051_11_gram74_rightRows.map Grid.ofRows
private theorem box35051_11_gram74_right_eq : splitChild? row35051Orientation.signs box35051_11_gram74_run0 0 0 5 9 (-75597365836834) true = box35051_11_gram74_right := by decide +kernel

private def box35051_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram74_left.bind (run row35051Orientation.signs 1 0x6195))).map Grid.toRows)
private def box35051_11_gram75_run0 : Option (Grid 11) := box35051_11_gram75_run0Rows.map Grid.ofRows
private theorem box35051_11_gram75_run0_eq : (box35051_11_gram74_left.bind (run row35051Orientation.signs 1 0x6195)) = box35051_11_gram75_run0 := by decide +kernel

private theorem box35051_11_gram75_run : box35051_11_gram74_left.bind (run row35051Orientation.signs 1 0x6195) = box35051_11_gram75_run0 :=
  box35051_11_gram75_run0_eq

private def box35051_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram75_run0 0 0 1 9 (134597306266697) false).map Grid.toRows)
private def box35051_11_gram75_left : Option (Grid 11) := box35051_11_gram75_leftRows.map Grid.ofRows
private theorem box35051_11_gram75_left_eq : splitChild? row35051Orientation.signs box35051_11_gram75_run0 0 0 1 9 (134597306266697) false = box35051_11_gram75_left := by decide +kernel

private def box35051_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram75_run0 0 0 1 9 (134597306266697) true).map Grid.toRows)
private def box35051_11_gram75_right : Option (Grid 11) := box35051_11_gram75_rightRows.map Grid.ofRows
private theorem box35051_11_gram75_right_eq : splitChild? row35051Orientation.signs box35051_11_gram75_run0 0 0 1 9 (134597306266697) true = box35051_11_gram75_right := by decide +kernel

private def box35051_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram75_left.bind (run row35051Orientation.signs 8 0xa0518490a1654031a695a9858593803160948193645380435491439150919031))).map Grid.toRows)
private def box35051_11_gram76_run0 : Option (Grid 11) := box35051_11_gram76_run0Rows.map Grid.ofRows
private theorem box35051_11_gram76_run0_eq : (box35051_11_gram75_left.bind (run row35051Orientation.signs 8 0xa0518490a1654031a695a9858593803160948193645380435491439150919031)) = box35051_11_gram76_run0 := by decide +kernel

private def box35051_11_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram76_run0.bind (run row35051Orientation.signs 8 0xa0518490a1654031a695a98585938031))).map Grid.toRows)
private def box35051_11_gram76_run8 : Option (Grid 11) := box35051_11_gram76_run8Rows.map Grid.ofRows
private theorem box35051_11_gram76_run8_eq : (box35051_11_gram76_run0.bind (run row35051Orientation.signs 8 0xa0518490a1654031a695a98585938031)) = box35051_11_gram76_run8 := by decide +kernel

private theorem box35051_11_gram76_run : box35051_11_gram75_left.bind (run row35051Orientation.signs 16 0xa0518490a1654031a695a9858593803160948193645380435491439150919031) = box35051_11_gram76_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0xa0518490a1654031a695a9858593803160948193645380435491439150919031 box35051_11_gram76_run0_eq (box35051_11_gram76_run8_eq)

private def box35051_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram76_run8 0 0 5 9 (-87975240725380) false).map Grid.toRows)
private def box35051_11_gram76_left : Option (Grid 11) := box35051_11_gram76_leftRows.map Grid.ofRows
private theorem box35051_11_gram76_left_eq : splitChild? row35051Orientation.signs box35051_11_gram76_run8 0 0 5 9 (-87975240725380) false = box35051_11_gram76_left := by decide +kernel

private def box35051_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram76_run8 0 0 5 9 (-87975240725380) true).map Grid.toRows)
private def box35051_11_gram76_right : Option (Grid 11) := box35051_11_gram76_rightRows.map Grid.ofRows
private theorem box35051_11_gram76_right_eq : splitChild? row35051Orientation.signs box35051_11_gram76_run8 0 0 5 9 (-87975240725380) true = box35051_11_gram76_right := by decide +kernel

private def box35051_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram76_left.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490a980526021606195a095609554915091))).map Grid.toRows)
private def box35051_11_gram77_run0 : Option (Grid 11) := box35051_11_gram77_run0Rows.map Grid.ofRows
private theorem box35051_11_gram77_run0_eq : (box35051_11_gram76_left.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490a980526021606195a095609554915091)) = box35051_11_gram77_run0 := by decide +kernel

private def box35051_11_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram77_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490))).map Grid.toRows)
private def box35051_11_gram77_run8 : Option (Grid 11) := box35051_11_gram77_run8Rows.map Grid.ofRows
private theorem box35051_11_gram77_run8_eq : (box35051_11_gram77_run0.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490)) = box35051_11_gram77_run8 := by decide +kernel

private def box35051_11_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram77_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342538261a49087403210a39842a7a695))).map Grid.toRows)
private def box35051_11_gram77_run16 : Option (Grid 11) := box35051_11_gram77_run16Rows.map Grid.ofRows
private theorem box35051_11_gram77_run16_eq : (box35051_11_gram77_run8.bind (run row35051Orientation.signs 8 0x842082a742a7a274a26342538261a49087403210a39842a7a695)) = box35051_11_gram77_run16 := by decide +kernel

private def box35051_11_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram77_run16.bind (run row35051Orientation.signs 5 0x842082a742a7a274a263))).map Grid.toRows)
private def box35051_11_gram77_run24 : Option (Grid 11) := box35051_11_gram77_run24Rows.map Grid.ofRows
private theorem box35051_11_gram77_run24_eq : (box35051_11_gram77_run16.bind (run row35051Orientation.signs 5 0x842082a742a7a274a263)) = box35051_11_gram77_run24 := by decide +kernel

private theorem box35051_11_gram77_run : box35051_11_gram76_left.bind (run row35051Orientation.signs 29 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490a980526021606195a095609554915091) = box35051_11_gram77_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490a980526021606195a095609554915091 box35051_11_gram77_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490 box35051_11_gram77_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x842082a742a7a274a26342538261a49087403210a39842a7a695 box35051_11_gram77_run16_eq (box35051_11_gram77_run24_eq)))

def box35051_11_gram77 : Tree 11 := .close 29 0x842082a742a7a274a26342538261a49087403210a39842a7a69586956395a0958593526370625341a490a980526021606195a095609554915091
private theorem box35051_11_gram77_checked : box35051_11_gram77.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram77_run (by decide +kernel)

private def box35051_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram76_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095))).map Grid.toRows)
private def box35051_11_gram78_run0 : Option (Grid 11) := box35051_11_gram78_run0Rows.map Grid.ofRows
private theorem box35051_11_gram78_run0_eq : (box35051_11_gram76_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095)) = box35051_11_gram78_run0 := by decide +kernel

private def box35051_11_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram78_run0.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263))).map Grid.toRows)
private def box35051_11_gram78_run8 : Option (Grid 11) := box35051_11_gram78_run8Rows.map Grid.ofRows
private theorem box35051_11_gram78_run8_eq : (box35051_11_gram78_run0.bind (run row35051Orientation.signs 6 0x32808240324082a742a7a263)) = box35051_11_gram78_run8 := by decide +kernel

private theorem box35051_11_gram78_run : box35051_11_gram76_right.bind (run row35051Orientation.signs 14 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095) = box35051_11_gram78_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095 box35051_11_gram78_run0_eq (box35051_11_gram78_run8_eq)

def box35051_11_gram78 : Tree 11 := .close 14 0x32808240324082a742a7a263a4808740a398a6957062a980a0956095
private theorem box35051_11_gram78_checked : box35051_11_gram78.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram78_run (by decide +kernel)

def box35051_11_gram76 : Tree 11 := .split 16 0xa0518490a1654031a695a9858593803160948193645380435491439150919031 5 9 (-87975240725380) box35051_11_gram77 box35051_11_gram78
private theorem box35051_11_gram76_checked : box35051_11_gram76.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram75_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram76_run box35051_11_gram76_left_eq box35051_11_gram76_right_eq box35051_11_gram77_checked box35051_11_gram78_checked

private def box35051_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram75_right.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a065609485938193645380435491439150919031))).map Grid.toRows)
private def box35051_11_gram79_run0 : Option (Grid 11) := box35051_11_gram79_run0Rows.map Grid.ofRows
private theorem box35051_11_gram79_run0_eq : (box35051_11_gram75_right.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a065609485938193645380435491439150919031)) = box35051_11_gram79_run0 := by decide +kernel

private def box35051_11_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram79_run0.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a0656094))).map Grid.toRows)
private def box35051_11_gram79_run8 : Option (Grid 11) := box35051_11_gram79_run8Rows.map Grid.ofRows
private theorem box35051_11_gram79_run8_eq : (box35051_11_gram79_run0.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a0656094)) = box35051_11_gram79_run8 := by decide +kernel

private def box35051_11_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram79_run8.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260))).map Grid.toRows)
private def box35051_11_gram79_run16 : Option (Grid 11) := box35051_11_gram79_run16Rows.map Grid.ofRows
private theorem box35051_11_gram79_run16_eq : (box35051_11_gram79_run8.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260)) = box35051_11_gram79_run16 := by decide +kernel

private def box35051_11_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram79_run16.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a274526342534081))).map Grid.toRows)
private def box35051_11_gram79_run24 : Option (Grid 11) := box35051_11_gram79_run24Rows.map Grid.ofRows
private theorem box35051_11_gram79_run24_eq : (box35051_11_gram79_run16.bind (run row35051Orientation.signs 8 0x524042305420321042a7a2959265a274526342534081)) = box35051_11_gram79_run24 := by decide +kernel

private def box35051_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram79_run24.bind (run row35051Orientation.signs 3 0x524042305420))).map Grid.toRows)
private def box35051_11_gram79_run32 : Option (Grid 11) := box35051_11_gram79_run32Rows.map Grid.ofRows
private theorem box35051_11_gram79_run32_eq : (box35051_11_gram79_run24.bind (run row35051Orientation.signs 3 0x524042305420)) = box35051_11_gram79_run32 := by decide +kernel

private theorem box35051_11_gram79_run : box35051_11_gram75_right.bind (run row35051Orientation.signs 35 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a065609485938193645380435491439150919031) = box35051_11_gram79_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a065609485938193645380435491439150919031 box35051_11_gram79_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a0656094 box35051_11_gram79_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260 box35051_11_gram79_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x524042305420321042a7a2959265a274526342534081 box35051_11_gram79_run24_eq (box35051_11_gram79_run32_eq))))

def box35051_11_gram79 : Tree 11 := .close 35 0x524042305420321042a7a2959265a2745263425340813261534154318031a4908490a9805260215052106195a0956095a985a065609485938193645380435491439150919031
private theorem box35051_11_gram79_checked : box35051_11_gram79.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram79_run (by decide +kernel)

def box35051_11_gram75 : Tree 11 := .split 1 0x6195 1 9 (134597306266697) box35051_11_gram76 box35051_11_gram79
private theorem box35051_11_gram75_checked : box35051_11_gram75.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram75_run box35051_11_gram75_left_eq box35051_11_gram75_right_eq box35051_11_gram76_checked box35051_11_gram79_checked

private def box35051_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram74_right.bind (run row35051Orientation.signs 8 0xa398a983a398a395a983a083a3988695a395a9858593))).map Grid.toRows)
private def box35051_11_gram80_run0 : Option (Grid 11) := box35051_11_gram80_run0Rows.map Grid.ofRows
private theorem box35051_11_gram80_run0_eq : (box35051_11_gram74_right.bind (run row35051Orientation.signs 8 0xa398a983a398a395a983a083a3988695a395a9858593)) = box35051_11_gram80_run0 := by decide +kernel

private def box35051_11_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram80_run0.bind (run row35051Orientation.signs 3 0xa398a983a398))).map Grid.toRows)
private def box35051_11_gram80_run8 : Option (Grid 11) := box35051_11_gram80_run8Rows.map Grid.ofRows
private theorem box35051_11_gram80_run8_eq : (box35051_11_gram80_run0.bind (run row35051Orientation.signs 3 0xa398a983a398)) = box35051_11_gram80_run8 := by decide +kernel

private theorem box35051_11_gram80_run : box35051_11_gram74_right.bind (run row35051Orientation.signs 11 0xa398a983a398a395a983a083a3988695a395a9858593) = box35051_11_gram80_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0xa398a983a398a395a983a083a3988695a395a9858593 box35051_11_gram80_run0_eq (box35051_11_gram80_run8_eq)

private def box35051_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram80_run8 0 0 1 9 (134597306266697) false).map Grid.toRows)
private def box35051_11_gram80_left : Option (Grid 11) := box35051_11_gram80_leftRows.map Grid.ofRows
private theorem box35051_11_gram80_left_eq : splitChild? row35051Orientation.signs box35051_11_gram80_run8 0 0 1 9 (134597306266697) false = box35051_11_gram80_left := by decide +kernel

private def box35051_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram80_run8 0 0 1 9 (134597306266697) true).map Grid.toRows)
private def box35051_11_gram80_right : Option (Grid 11) := box35051_11_gram80_rightRows.map Grid.ofRows
private theorem box35051_11_gram80_right_eq : splitChild? row35051Orientation.signs box35051_11_gram80_run8 0 0 1 9 (134597306266697) true = box35051_11_gram80_right := by decide +kernel

private def box35051_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram80_left.bind (run row35051Orientation.signs 8 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a9838043438180314031a398a0958193a983439150919031))).map Grid.toRows)
private def box35051_11_gram81_run0 : Option (Grid 11) := box35051_11_gram81_run0Rows.map Grid.ofRows
private theorem box35051_11_gram81_run0_eq : (box35051_11_gram80_left.bind (run row35051Orientation.signs 8 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a9838043438180314031a398a0958193a983439150919031)) = box35051_11_gram81_run0 := by decide +kernel

private def box35051_11_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram81_run0.bind (run row35051Orientation.signs 8 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a983804343818031))).map Grid.toRows)
private def box35051_11_gram81_run8 : Option (Grid 11) := box35051_11_gram81_run8Rows.map Grid.ofRows
private theorem box35051_11_gram81_run8_eq : (box35051_11_gram81_run0.bind (run row35051Orientation.signs 8 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a983804343818031)) = box35051_11_gram81_run8 := by decide +kernel

private def box35051_11_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram81_run8.bind (run row35051Orientation.signs 8 0xa398a980a091a193a398a980a091a193a398a980a091))).map Grid.toRows)
private def box35051_11_gram81_run16 : Option (Grid 11) := box35051_11_gram81_run16Rows.map Grid.ofRows
private theorem box35051_11_gram81_run16_eq : (box35051_11_gram81_run8.bind (run row35051Orientation.signs 8 0xa398a980a091a193a398a980a091a193a398a980a091)) = box35051_11_gram81_run16 := by decide +kernel

private def box35051_11_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram81_run16.bind (run row35051Orientation.signs 3 0xa398a980a091))).map Grid.toRows)
private def box35051_11_gram81_run24 : Option (Grid 11) := box35051_11_gram81_run24Rows.map Grid.ofRows
private theorem box35051_11_gram81_run24_eq : (box35051_11_gram81_run16.bind (run row35051Orientation.signs 3 0xa398a980a091)) = box35051_11_gram81_run24 := by decide +kernel

private theorem box35051_11_gram81_run : box35051_11_gram80_left.bind (run row35051Orientation.signs 27 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a9838043438180314031a398a0958193a983439150919031) = box35051_11_gram81_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a9838043438180314031a398a0958193a983439150919031 box35051_11_gram81_run0_eq (run_from_eq row35051Orientation.signs 8 11 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a983804343818031 box35051_11_gram81_run8_eq (run_from_eq row35051Orientation.signs 8 3 0xa398a980a091a193a398a980a091a193a398a980a091 box35051_11_gram81_run16_eq (box35051_11_gram81_run24_eq)))

private def box35051_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram81_run24 0 0 5 9 (-63219490948288) false).map Grid.toRows)
private def box35051_11_gram81_left : Option (Grid 11) := box35051_11_gram81_leftRows.map Grid.ofRows
private theorem box35051_11_gram81_left_eq : splitChild? row35051Orientation.signs box35051_11_gram81_run24 0 0 5 9 (-63219490948288) false = box35051_11_gram81_left := by decide +kernel

private def box35051_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram81_run24 0 0 5 9 (-63219490948288) true).map Grid.toRows)
private def box35051_11_gram81_right : Option (Grid 11) := box35051_11_gram81_rightRows.map Grid.ofRows
private theorem box35051_11_gram81_right_eq : splitChild? row35051Orientation.signs box35051_11_gram81_run24 0 0 5 9 (-63219490948288) true = box35051_11_gram81_right := by decide +kernel

private def box35051_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram81_left.bind (run row35051Orientation.signs 8 0x32545263426332406420609842a7a263a480a695a0956453549150915490))).map Grid.toRows)
private def box35051_11_gram82_run0 : Option (Grid 11) := box35051_11_gram82_run0Rows.map Grid.ofRows
private theorem box35051_11_gram82_run0_eq : (box35051_11_gram81_left.bind (run row35051Orientation.signs 8 0x32545263426332406420609842a7a263a480a695a0956453549150915490)) = box35051_11_gram82_run0 := by decide +kernel

private def box35051_11_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram82_run0.bind (run row35051Orientation.signs 7 0x32545263426332406420609842a7))).map Grid.toRows)
private def box35051_11_gram82_run8 : Option (Grid 11) := box35051_11_gram82_run8Rows.map Grid.ofRows
private theorem box35051_11_gram82_run8_eq : (box35051_11_gram82_run0.bind (run row35051Orientation.signs 7 0x32545263426332406420609842a7)) = box35051_11_gram82_run8 := by decide +kernel

private theorem box35051_11_gram82_run : box35051_11_gram81_left.bind (run row35051Orientation.signs 15 0x32545263426332406420609842a7a263a480a695a0956453549150915490) = box35051_11_gram82_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x32545263426332406420609842a7a263a480a695a0956453549150915490 box35051_11_gram82_run0_eq (box35051_11_gram82_run8_eq)

def box35051_11_gram82 : Tree 11 := .close 15 0x32545263426332406420609842a7a263a480a695a0956453549150915490
private theorem box35051_11_gram82_checked : box35051_11_gram82.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram82_run (by decide +kernel)

private def box35051_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram81_right.bind (run row35051Orientation.signs 8 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9a3986195a985a1935491509185415490))).map Grid.toRows)
private def box35051_11_gram83_run0 : Option (Grid 11) := box35051_11_gram83_run0Rows.map Grid.ofRows
private theorem box35051_11_gram83_run0_eq : (box35051_11_gram81_right.bind (run row35051Orientation.signs 8 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9a3986195a985a1935491509185415490)) = box35051_11_gram83_run0 := by decide +kernel

private def box35051_11_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram83_run0.bind (run row35051Orientation.signs 8 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9))).map Grid.toRows)
private def box35051_11_gram83_run8 : Option (Grid 11) := box35051_11_gram83_run8Rows.map Grid.ofRows
private theorem box35051_11_gram83_run8_eq : (box35051_11_gram83_run0.bind (run row35051Orientation.signs 8 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9)) = box35051_11_gram83_run8 := by decide +kernel

private def box35051_11_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram83_run8.bind (run row35051Orientation.signs 8 0x82612160824086a961a960a942a78296a6958695a195a095a985))).map Grid.toRows)
private def box35051_11_gram83_run16 : Option (Grid 11) := box35051_11_gram83_run16Rows.map Grid.ofRows
private theorem box35051_11_gram83_run16_eq : (box35051_11_gram83_run8.bind (run row35051Orientation.signs 8 0x82612160824086a961a960a942a78296a6958695a195a095a985)) = box35051_11_gram83_run16 := by decide +kernel

private def box35051_11_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram83_run16.bind (run row35051Orientation.signs 5 0x82612160824086a961a9))).map Grid.toRows)
private def box35051_11_gram83_run24 : Option (Grid 11) := box35051_11_gram83_run24Rows.map Grid.ofRows
private theorem box35051_11_gram83_run24_eq : (box35051_11_gram83_run16.bind (run row35051Orientation.signs 5 0x82612160824086a961a9)) = box35051_11_gram83_run24 := by decide +kernel

private theorem box35051_11_gram83_run : box35051_11_gram81_right.bind (run row35051Orientation.signs 29 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9a3986195a985a1935491509185415490) = box35051_11_gram83_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9a3986195a985a1935491509185415490 box35051_11_gram83_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9 box35051_11_gram83_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x82612160824086a961a960a942a78296a6958695a195a095a985 box35051_11_gram83_run16_eq (box35051_11_gram83_run24_eq)))

def box35051_11_gram83 : Tree 11 := .close 29 0x82612160824086a961a960a942a78296a6958695a195a095a985a263a653a451854153415490925085a9a3986195a985a1935491509185415490
private theorem box35051_11_gram83_checked : box35051_11_gram83.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram83_run (by decide +kernel)

def box35051_11_gram81 : Tree 11 := .split 27 0xa398a980a091a193a398a980a091a193a398a980a091a19340318490a398a9838043438180314031a398a0958193a983439150919031 5 9 (-63219490948288) box35051_11_gram82 box35051_11_gram83
private theorem box35051_11_gram81_checked : box35051_11_gram81.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram81_run box35051_11_gram81_left_eq box35051_11_gram81_right_eq box35051_11_gram82_checked box35051_11_gram83_checked

private def box35051_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram80_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098a09581938093a9838043439150919031))).map Grid.toRows)
private def box35051_11_gram84_run0 : Option (Grid 11) := box35051_11_gram84_run0Rows.map Grid.ofRows
private theorem box35051_11_gram84_run0_eq : (box35051_11_gram80_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098a09581938093a9838043439150919031)) = box35051_11_gram84_run0 := by decide +kernel

private def box35051_11_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram84_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098))).map Grid.toRows)
private def box35051_11_gram84_run8 : Option (Grid 11) := box35051_11_gram84_run8Rows.map Grid.ofRows
private theorem box35051_11_gram84_run8_eq : (box35051_11_gram84_run0.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098)) = box35051_11_gram84_run8 := by decide +kernel

private def box35051_11_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram84_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26340818490a4808740))).map Grid.toRows)
private def box35051_11_gram84_run16 : Option (Grid 11) := box35051_11_gram84_run16Rows.map Grid.ofRows
private theorem box35051_11_gram84_run16_eq : (box35051_11_gram84_run8.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a26340818490a4808740)) = box35051_11_gram84_run16 := by decide +kernel

private def box35051_11_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram84_run16.bind (run row35051Orientation.signs 2 0x32808240))).map Grid.toRows)
private def box35051_11_gram84_run24 : Option (Grid 11) := box35051_11_gram84_run24Rows.map Grid.ofRows
private theorem box35051_11_gram84_run24_eq : (box35051_11_gram84_run16.bind (run row35051Orientation.signs 2 0x32808240)) = box35051_11_gram84_run24 := by decide +kernel

private theorem box35051_11_gram84_run : box35051_11_gram80_right.bind (run row35051Orientation.signs 26 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098a09581938093a9838043439150919031) = box35051_11_gram84_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098a09581938093a9838043439150919031 box35051_11_gram84_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098 box35051_11_gram84_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x32808240324082a742a7a26340818490a4808740 box35051_11_gram84_run16_eq (box35051_11_gram84_run24_eq)))

def box35051_11_gram84 : Tree 11 := .close 26 0x32808240324082a742a7a26340818490a4808740a398a6957062408180318490a9806098a09581938093a9838043439150919031
private theorem box35051_11_gram84_checked : box35051_11_gram84.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram84_run (by decide +kernel)

def box35051_11_gram80 : Tree 11 := .split 11 0xa398a983a398a395a983a083a3988695a395a9858593 1 9 (134597306266697) box35051_11_gram81 box35051_11_gram84
private theorem box35051_11_gram80_checked : box35051_11_gram80.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram80_run box35051_11_gram80_left_eq box35051_11_gram80_right_eq box35051_11_gram81_checked box35051_11_gram84_checked

def box35051_11_gram74 : Tree 11 := .split 4 0x4031438181934391 5 9 (-75597365836834) box35051_11_gram75 box35051_11_gram80
private theorem box35051_11_gram74_checked : box35051_11_gram74.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram74_run box35051_11_gram74_left_eq box35051_11_gram74_right_eq box35051_11_gram75_checked box35051_11_gram80_checked

private def box35051_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram73_right.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a98585938193804354914391509195319031))).map Grid.toRows)
private def box35051_11_gram85_run0 : Option (Grid 11) := box35051_11_gram85_run0Rows.map Grid.ofRows
private theorem box35051_11_gram85_run0_eq : (box35051_11_gram73_right.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a98585938193804354914391509195319031)) = box35051_11_gram85_run0 := by decide +kernel

private def box35051_11_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram85_run0.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a985))).map Grid.toRows)
private def box35051_11_gram85_run8 : Option (Grid 11) := box35051_11_gram85_run8Rows.map Grid.ofRows
private theorem box35051_11_gram85_run8_eq : (box35051_11_gram85_run0.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a985)) = box35051_11_gram85_run8 := by decide +kernel

private def box35051_11_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram85_run8.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a653706243814081))).map Grid.toRows)
private def box35051_11_gram85_run16 : Option (Grid 11) := box35051_11_gram85_run16Rows.map Grid.ofRows
private theorem box35051_11_gram85_run16_eq : (box35051_11_gram85_run8.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a653706243814081)) = box35051_11_gram85_run16 := by decide +kernel

private def box35051_11_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram85_run16.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531))).map Grid.toRows)
private def box35051_11_gram85_run24 : Option (Grid 11) := box35051_11_gram85_run24Rows.map Grid.ofRows
private theorem box35051_11_gram85_run24_eq : (box35051_11_gram85_run16.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531)) = box35051_11_gram85_run24 := by decide +kernel

private def box35051_11_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram85_run24.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a4804280218087408230))).map Grid.toRows)
private def box35051_11_gram85_run32 : Option (Grid 11) := box35051_11_gram85_run32Rows.map Grid.ofRows
private theorem box35051_11_gram85_run32_eq : (box35051_11_gram85_run24.bind (run row35051Orientation.signs 8 0x8621824082302130321082a742a7a2743261a4804280218087408230)) = box35051_11_gram85_run32 := by decide +kernel

private def box35051_11_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram85_run32.bind (run row35051Orientation.signs 6 0x8621824082302130321082a7))).map Grid.toRows)
private def box35051_11_gram85_run40 : Option (Grid 11) := box35051_11_gram85_run40Rows.map Grid.ofRows
private theorem box35051_11_gram85_run40_eq : (box35051_11_gram85_run32.bind (run row35051Orientation.signs 6 0x8621824082302130321082a7)) = box35051_11_gram85_run40 := by decide +kernel

private theorem box35051_11_gram85_run : box35051_11_gram73_right.bind (run row35051Orientation.signs 46 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a98585938193804354914391509195319031) = box35051_11_gram85_run40 :=
  run_from_eq row35051Orientation.signs 8 38 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a98585938193804354914391509195319031 box35051_11_gram85_run0_eq (run_from_eq row35051Orientation.signs 8 30 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a985 box35051_11_gram85_run8_eq (run_from_eq row35051Orientation.signs 8 22 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a653706243814081 box35051_11_gram85_run16_eq (run_from_eq row35051Orientation.signs 8 14 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531 box35051_11_gram85_run24_eq (run_from_eq row35051Orientation.signs 8 6 0x8621824082302130321082a742a7a2743261a4804280218087408230 box35051_11_gram85_run32_eq (box35051_11_gram85_run40_eq)))))

def box35051_11_gram85 : Tree 11 := .close 46 0x8621824082302130321082a742a7a2743261a480428021808740823082a7a095a9858593a051854153419531543184908740a165a6537062438140815341803160318490a398a6956195a98585938193804354914391509195319031
private theorem box35051_11_gram85_checked : box35051_11_gram85.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram85_run (by decide +kernel)

def box35051_11_gram73 : Tree 11 := .split 1 0x9153 1 9 (153178837413928) box35051_11_gram74 box35051_11_gram85
private theorem box35051_11_gram73_checked : box35051_11_gram73.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram73_run box35051_11_gram73_left_eq box35051_11_gram73_right_eq box35051_11_gram74_checked box35051_11_gram85_checked

private def box35051_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram72_right.bind (run row35051Orientation.signs 6 0xa398a685a365a69586958593))).map Grid.toRows)
private def box35051_11_gram86_run0 : Option (Grid 11) := box35051_11_gram86_run0Rows.map Grid.ofRows
private theorem box35051_11_gram86_run0_eq : (box35051_11_gram72_right.bind (run row35051Orientation.signs 6 0xa398a685a365a69586958593)) = box35051_11_gram86_run0 := by decide +kernel

private theorem box35051_11_gram86_run : box35051_11_gram72_right.bind (run row35051Orientation.signs 6 0xa398a685a365a69586958593) = box35051_11_gram86_run0 :=
  box35051_11_gram86_run0_eq

private def box35051_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram86_run0 0 0 1 9 (157695944920881) false).map Grid.toRows)
private def box35051_11_gram86_left : Option (Grid 11) := box35051_11_gram86_leftRows.map Grid.ofRows
private theorem box35051_11_gram86_left_eq : splitChild? row35051Orientation.signs box35051_11_gram86_run0 0 0 1 9 (157695944920881) false = box35051_11_gram86_left := by decide +kernel

private def box35051_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram86_run0 0 0 1 9 (157695944920881) true).map Grid.toRows)
private def box35051_11_gram86_right : Option (Grid 11) := box35051_11_gram86_rightRows.map Grid.ofRows
private theorem box35051_11_gram86_right_eq : splitChild? row35051Orientation.signs box35051_11_gram86_run0 0 0 1 9 (157695944920881) true = box35051_11_gram86_right := by decide +kernel

private def box35051_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram86_left.bind (run row35051Orientation.signs 4 0x4381819343919031))).map Grid.toRows)
private def box35051_11_gram87_run0 : Option (Grid 11) := box35051_11_gram87_run0Rows.map Grid.ofRows
private theorem box35051_11_gram87_run0_eq : (box35051_11_gram86_left.bind (run row35051Orientation.signs 4 0x4381819343919031)) = box35051_11_gram87_run0 := by decide +kernel

private theorem box35051_11_gram87_run : box35051_11_gram86_left.bind (run row35051Orientation.signs 4 0x4381819343919031) = box35051_11_gram87_run0 :=
  box35051_11_gram87_run0_eq

private def box35051_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram87_run0 0 0 5 9 (-26085866282649) false).map Grid.toRows)
private def box35051_11_gram87_left : Option (Grid 11) := box35051_11_gram87_leftRows.map Grid.ofRows
private theorem box35051_11_gram87_left_eq : splitChild? row35051Orientation.signs box35051_11_gram87_run0 0 0 5 9 (-26085866282649) false = box35051_11_gram87_left := by decide +kernel

private def box35051_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram87_run0 0 0 5 9 (-26085866282649) true).map Grid.toRows)
private def box35051_11_gram87_right : Option (Grid 11) := box35051_11_gram87_rightRows.map Grid.ofRows
private theorem box35051_11_gram87_right_eq : splitChild? row35051Orientation.signs box35051_11_gram87_run0 0 0 5 9 (-26085866282649) true = box35051_11_gram87_right := by decide +kernel

private def box35051_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram87_left.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398a395a983a083a398a3956395a9858593))).map Grid.toRows)
private def box35051_11_gram88_run0 : Option (Grid 11) := box35051_11_gram88_run0Rows.map Grid.ofRows
private theorem box35051_11_gram88_run0_eq : (box35051_11_gram87_left.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398a395a983a083a398a3956395a9858593)) = box35051_11_gram88_run0 := by decide +kernel

private def box35051_11_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram88_run0.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398))).map Grid.toRows)
private def box35051_11_gram88_run8 : Option (Grid 11) := box35051_11_gram88_run8Rows.map Grid.ofRows
private theorem box35051_11_gram88_run8_eq : (box35051_11_gram88_run0.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398)) = box35051_11_gram88_run8 := by decide +kernel

private def box35051_11_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram88_run8.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091))).map Grid.toRows)
private def box35051_11_gram88_run16 : Option (Grid 11) := box35051_11_gram88_run16Rows.map Grid.ofRows
private theorem box35051_11_gram88_run16_eq : (box35051_11_gram88_run8.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091)) = box35051_11_gram88_run16 := by decide +kernel

private def box35051_11_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram88_run16.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031))).map Grid.toRows)
private def box35051_11_gram88_run24 : Option (Grid 11) := box35051_11_gram88_run24Rows.map Grid.ofRows
private theorem box35051_11_gram88_run24_eq : (box35051_11_gram88_run16.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031)) = box35051_11_gram88_run24 := by decide +kernel

private def box35051_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram88_run24.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a398))).map Grid.toRows)
private def box35051_11_gram88_run32 : Option (Grid 11) := box35051_11_gram88_run32Rows.map Grid.ofRows
private theorem box35051_11_gram88_run32_eq : (box35051_11_gram88_run24.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a398)) = box35051_11_gram88_run32 := by decide +kernel

private def box35051_11_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram88_run32.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a0515431))).map Grid.toRows)
private def box35051_11_gram88_run40 : Option (Grid 11) := box35051_11_gram88_run40Rows.map Grid.ofRows
private theorem box35051_11_gram88_run40_eq : (box35051_11_gram88_run32.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a0515431)) = box35051_11_gram88_run40 := by decide +kernel

private def box35051_11_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram88_run40.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a5))).map Grid.toRows)
private def box35051_11_gram88_run48 : Option (Grid 11) := box35051_11_gram88_run48Rows.map Grid.ofRows
private theorem box35051_11_gram88_run48_eq : (box35051_11_gram88_run40.bind (run row35051Orientation.signs 8 0x426342534391548184903240642060a942a791a5)) = box35051_11_gram88_run48 := by decide +kernel

private def box35051_11_gram88_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram88_run48.bind (run row35051Orientation.signs 2 0x42634253))).map Grid.toRows)
private def box35051_11_gram88_run56 : Option (Grid 11) := box35051_11_gram88_run56Rows.map Grid.ofRows
private theorem box35051_11_gram88_run56_eq : (box35051_11_gram88_run48.bind (run row35051Orientation.signs 2 0x42634253)) = box35051_11_gram88_run56 := by decide +kernel

private theorem box35051_11_gram88_run : box35051_11_gram87_left.bind (run row35051Orientation.signs 58 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398a395a983a083a398a3956395a9858593) = box35051_11_gram88_run56 :=
  run_from_eq row35051Orientation.signs 8 50 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398a395a983a083a398a3956395a9858593 box35051_11_gram88_run0_eq (run_from_eq row35051Orientation.signs 8 42 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398 box35051_11_gram88_run8_eq (run_from_eq row35051Orientation.signs 8 34 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091 box35051_11_gram88_run16_eq (run_from_eq row35051Orientation.signs 8 26 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031 box35051_11_gram88_run24_eq (run_from_eq row35051Orientation.signs 8 18 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a398 box35051_11_gram88_run32_eq (run_from_eq row35051Orientation.signs 8 10 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a0515431 box35051_11_gram88_run40_eq (run_from_eq row35051Orientation.signs 8 2 0x426342534391548184903240642060a942a791a5 box35051_11_gram88_run48_eq (box35051_11_gram88_run56_eq)))))))

def box35051_11_gram88 : Tree 11 := .close 58 0x426342534391548184903240642060a942a791a56495a193a263a65364534081a051543180315031a4908490549085a953a9a3988193a983549143915091903180314031a39891a5a1938193a98380434391a091a39891a5a193a983a398a395a983a398a395a983a083a398a3956395a9858593
private theorem box35051_11_gram88_checked : box35051_11_gram88.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram88_run (by decide +kernel)

private def box35051_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram87_right.bind (run row35051Orientation.signs 4 0x5431549053965091))).map Grid.toRows)
private def box35051_11_gram89_run0 : Option (Grid 11) := box35051_11_gram89_run0Rows.map Grid.ofRows
private theorem box35051_11_gram89_run0_eq : (box35051_11_gram87_right.bind (run row35051Orientation.signs 4 0x5431549053965091)) = box35051_11_gram89_run0 := by decide +kernel

private theorem box35051_11_gram89_run : box35051_11_gram87_right.bind (run row35051Orientation.signs 4 0x5431549053965091) = box35051_11_gram89_run0 :=
  box35051_11_gram89_run0_eq

def box35051_11_gram89 : Tree 11 := .close 4 0x5431549053965091
private theorem box35051_11_gram89_checked : box35051_11_gram89.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram89_run (by decide +kernel)

def box35051_11_gram87 : Tree 11 := .split 4 0x4381819343919031 5 9 (-26085866282649) box35051_11_gram88 box35051_11_gram89
private theorem box35051_11_gram87_checked : box35051_11_gram87.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram86_left = true :=
  Tree.checkToFrom_split_eq box35051_11_gram87_run box35051_11_gram87_left_eq box35051_11_gram87_right_eq box35051_11_gram88_checked box35051_11_gram89_checked

private def box35051_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram86_right.bind (run row35051Orientation.signs 8 0xa653a398a9838490a398a98340818031a3988193a983439180919031))).map Grid.toRows)
private def box35051_11_gram90_run0 : Option (Grid 11) := box35051_11_gram90_run0Rows.map Grid.ofRows
private theorem box35051_11_gram90_run0_eq : (box35051_11_gram86_right.bind (run row35051Orientation.signs 8 0xa653a398a9838490a398a98340818031a3988193a983439180919031)) = box35051_11_gram90_run0 := by decide +kernel

private def box35051_11_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram90_run0.bind (run row35051Orientation.signs 6 0xa653a398a9838490a398a983))).map Grid.toRows)
private def box35051_11_gram90_run8 : Option (Grid 11) := box35051_11_gram90_run8Rows.map Grid.ofRows
private theorem box35051_11_gram90_run8_eq : (box35051_11_gram90_run0.bind (run row35051Orientation.signs 6 0xa653a398a9838490a398a983)) = box35051_11_gram90_run8 := by decide +kernel

private theorem box35051_11_gram90_run : box35051_11_gram86_right.bind (run row35051Orientation.signs 14 0xa653a398a9838490a398a98340818031a3988193a983439180919031) = box35051_11_gram90_run8 :=
  run_from_eq row35051Orientation.signs 8 6 0xa653a398a9838490a398a98340818031a3988193a983439180919031 box35051_11_gram90_run0_eq (box35051_11_gram90_run8_eq)

private def box35051_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram90_run8 0 0 5 9 (-26085866282649) false).map Grid.toRows)
private def box35051_11_gram90_left : Option (Grid 11) := box35051_11_gram90_leftRows.map Grid.ofRows
private theorem box35051_11_gram90_left_eq : splitChild? row35051Orientation.signs box35051_11_gram90_run8 0 0 5 9 (-26085866282649) false = box35051_11_gram90_left := by decide +kernel

private def box35051_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_11_gram90_run8 0 0 5 9 (-26085866282649) true).map Grid.toRows)
private def box35051_11_gram90_right : Option (Grid 11) := box35051_11_gram90_rightRows.map Grid.ofRows
private theorem box35051_11_gram90_right_eq : splitChild? row35051Orientation.signs box35051_11_gram90_run8 0 0 5 9 (-26085866282649) true = box35051_11_gram90_right := by decide +kernel

private def box35051_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram90_left.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983a08370626031a39563956195a9858593))).map Grid.toRows)
private def box35051_11_gram91_run0 : Option (Grid 11) := box35051_11_gram91_run0Rows.map Grid.ofRows
private theorem box35051_11_gram91_run0_eq : (box35051_11_gram90_left.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983a08370626031a39563956195a9858593)) = box35051_11_gram91_run0 := by decide +kernel

private def box35051_11_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram91_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983))).map Grid.toRows)
private def box35051_11_gram91_run8 : Option (Grid 11) := box35051_11_gram91_run8Rows.map Grid.ofRows
private theorem box35051_11_gram91_run8_eq : (box35051_11_gram91_run0.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983)) = box35051_11_gram91_run8 := by decide +kernel

private def box35051_11_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram91_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a083))).map Grid.toRows)
private def box35051_11_gram91_run16 : Option (Grid 11) := box35051_11_gram91_run16Rows.map Grid.ofRows
private theorem box35051_11_gram91_run16_eq : (box35051_11_gram91_run8.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a083)) = box35051_11_gram91_run16 := by decide +kernel

private def box35051_11_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram91_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a48042802180))).map Grid.toRows)
private def box35051_11_gram91_run24 : Option (Grid 11) := box35051_11_gram91_run24Rows.map Grid.ofRows
private theorem box35051_11_gram91_run24_eq : (box35051_11_gram91_run16.bind (run row35051Orientation.signs 8 0x4320321042a732a6a274a263a6533261a48042802180)) = box35051_11_gram91_run24 := by decide +kernel

private def box35051_11_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram91_run24.bind (run row35051Orientation.signs 3 0x4320321042a7))).map Grid.toRows)
private def box35051_11_gram91_run32 : Option (Grid 11) := box35051_11_gram91_run32Rows.map Grid.ofRows
private theorem box35051_11_gram91_run32_eq : (box35051_11_gram91_run24.bind (run row35051Orientation.signs 3 0x4320321042a7)) = box35051_11_gram91_run32 := by decide +kernel

private theorem box35051_11_gram91_run : box35051_11_gram90_left.bind (run row35051Orientation.signs 35 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983a08370626031a39563956195a9858593) = box35051_11_gram91_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983a08370626031a39563956195a9858593 box35051_11_gram91_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983 box35051_11_gram91_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a083 box35051_11_gram91_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x4320321042a732a6a274a263a6533261a48042802180 box35051_11_gram91_run24_eq (box35051_11_gram91_run32_eq))))

def box35051_11_gram91 : Tree 11 := .close 35 0x4320321042a732a6a274a263a6533261a480428021803210a39882a742a7a395a095a983a0838261a48021608740a3988695a395a983a08370626031a39563956195a9858593
private theorem box35051_11_gram91_checked : box35051_11_gram91.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box35051_11_gram91_run (by decide +kernel)

private def box35051_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram90_right.bind (run row35051Orientation.signs 8 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098859653968695a39563956195a9658593))).map Grid.toRows)
private def box35051_11_gram92_run0 : Option (Grid 11) := box35051_11_gram92_run0Rows.map Grid.ofRows
private theorem box35051_11_gram92_run0_eq : (box35051_11_gram90_right.bind (run row35051Orientation.signs 8 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098859653968695a39563956195a9658593)) = box35051_11_gram92_run0 := by decide +kernel

private def box35051_11_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram92_run0.bind (run row35051Orientation.signs 8 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098))).map Grid.toRows)
private def box35051_11_gram92_run8 : Option (Grid 11) := box35051_11_gram92_run8Rows.map Grid.ofRows
private theorem box35051_11_gram92_run8_eq : (box35051_11_gram92_run0.bind (run row35051Orientation.signs 8 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098)) = box35051_11_gram92_run8 := by decide +kernel

private def box35051_11_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram92_run8.bind (run row35051Orientation.signs 8 0x8074708240818261803187a0215052108695a09585938193a983))).map Grid.toRows)
private def box35051_11_gram92_run16 : Option (Grid 11) := box35051_11_gram92_run16Rows.map Grid.ofRows
private theorem box35051_11_gram92_run16_eq : (box35051_11_gram92_run8.bind (run row35051Orientation.signs 8 0x8074708240818261803187a0215052108695a09585938193a983)) = box35051_11_gram92_run16 := by decide +kernel

private def box35051_11_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_11_gram92_run16.bind (run row35051Orientation.signs 5 0x80747082408182618031))).map Grid.toRows)
private def box35051_11_gram92_run24 : Option (Grid 11) := box35051_11_gram92_run24Rows.map Grid.ofRows
private theorem box35051_11_gram92_run24_eq : (box35051_11_gram92_run16.bind (run row35051Orientation.signs 5 0x80747082408182618031)) = box35051_11_gram92_run24 := by decide +kernel

private theorem box35051_11_gram92_run : box35051_11_gram90_right.bind (run row35051Orientation.signs 29 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098859653968695a39563956195a9658593) = box35051_11_gram92_run24 :=
  run_from_eq row35051Orientation.signs 8 21 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098859653968695a39563956195a9658593 box35051_11_gram92_run0_eq (run_from_eq row35051Orientation.signs 8 13 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098 box35051_11_gram92_run8_eq (run_from_eq row35051Orientation.signs 8 5 0x8074708240818261803187a0215052108695a09585938193a983 box35051_11_gram92_run16_eq (box35051_11_gram92_run24_eq)))

def box35051_11_gram92 : Tree 11 := .close 29 0x8074708240818261803187a0215052108695a09585938193a98395639153615370625031a39860985098859653968695a39563956195a9658593
private theorem box35051_11_gram92_checked : box35051_11_gram92.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box35051_11_gram92_run (by decide +kernel)

def box35051_11_gram90 : Tree 11 := .split 14 0xa653a398a9838490a398a98340818031a3988193a983439180919031 5 9 (-26085866282649) box35051_11_gram91 box35051_11_gram92
private theorem box35051_11_gram90_checked : box35051_11_gram90.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram86_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram90_run box35051_11_gram90_left_eq box35051_11_gram90_right_eq box35051_11_gram91_checked box35051_11_gram92_checked

def box35051_11_gram86 : Tree 11 := .split 6 0xa398a685a365a69586958593 1 9 (157695944920881) box35051_11_gram87 box35051_11_gram90
private theorem box35051_11_gram86_checked : box35051_11_gram86.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram86_run box35051_11_gram86_left_eq box35051_11_gram86_right_eq box35051_11_gram87_checked box35051_11_gram90_checked

def box35051_11_gram72 : Tree 11 := .split 0 0x0 5 9 (-50841616059741) box35051_11_gram73 box35051_11_gram86
private theorem box35051_11_gram72_checked : box35051_11_gram72.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram72_run box35051_11_gram72_left_eq box35051_11_gram72_right_eq box35051_11_gram73_checked box35051_11_gram86_checked

def box35051_11_gram52 : Tree 11 := .split 0 0x0 1 9 (116015775119467) box35051_11_gram53 box35051_11_gram72
private theorem box35051_11_gram52_checked : box35051_11_gram52.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_11_gram52_run box35051_11_gram52_left_eq box35051_11_gram52_right_eq box35051_11_gram53_checked box35051_11_gram72_checked

def box35051_11_gram0 : Tree 11 := .split 10 0x3210213032102130321021303210213061539140 5 9 (-100353115613926) box35051_11_gram1 box35051_11_gram52
private theorem box35051_11_gram0_checked : box35051_11_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_11_start = true :=
  Tree.checkToFrom_split_eq box35051_11_gram0_run box35051_11_gram0_left_eq box35051_11_gram0_right_eq box35051_11_gram1_checked box35051_11_gram52_checked

def box35051_11 : CoherenceTree 11 := .box box35051_11_gram0

theorem box35051_11_checked : box35051_11.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (198946249656300, 199376114722296)) (t := box35051_11_gram0)
    box35051_11_start_eq box35051_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
