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
private theorem box36647_12_gram435_run : box36647_12_gram434_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram434_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram434_left

private def box36647_12_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram434_left 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram435_left : Option (Grid 11) := box36647_12_gram435_leftRows.map Grid.ofRows
private theorem box36647_12_gram435_left_eq : splitChild? row36647Orientation.signs box36647_12_gram434_left 0 0 4 6 (-187378836967209) false = box36647_12_gram435_left := by decide +kernel

private def box36647_12_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram434_left 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram435_right : Option (Grid 11) := box36647_12_gram435_rightRows.map Grid.ofRows
private theorem box36647_12_gram435_right_eq : splitChild? row36647Orientation.signs box36647_12_gram434_left 0 0 4 6 (-187378836967209) true = box36647_12_gram435_right := by decide +kernel

private def box36647_12_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram435_left.bind (run row36647Orientation.signs 8 0x618481a9a96161846152425181a921a9a9649154a4969276a465986495648654))).map Grid.toRows)
private def box36647_12_gram436_run0 : Option (Grid 11) := box36647_12_gram436_run0Rows.map Grid.ofRows
private theorem box36647_12_gram436_run0_eq : (box36647_12_gram435_left.bind (run row36647Orientation.signs 8 0x618481a9a96161846152425181a921a9a9649154a4969276a465986495648654)) = box36647_12_gram436_run0 := by decide +kernel

private def box36647_12_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram436_run0.bind (run row36647Orientation.signs 8 0x618481a9a96161846152425181a921a9))).map Grid.toRows)
private def box36647_12_gram436_run8 : Option (Grid 11) := box36647_12_gram436_run8Rows.map Grid.ofRows
private theorem box36647_12_gram436_run8_eq : (box36647_12_gram436_run0.bind (run row36647Orientation.signs 8 0x618481a9a96161846152425181a921a9)) = box36647_12_gram436_run8 := by decide +kernel

private theorem box36647_12_gram436_run : box36647_12_gram435_left.bind (run row36647Orientation.signs 16 0x618481a9a96161846152425181a921a9a9649154a4969276a465986495648654) = box36647_12_gram436_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x618481a9a96161846152425181a921a9a9649154a4969276a465986495648654 box36647_12_gram436_run0_eq (box36647_12_gram436_run8_eq)

private def box36647_12_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram436_run8 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram436_left : Option (Grid 11) := box36647_12_gram436_leftRows.map Grid.ofRows
private theorem box36647_12_gram436_left_eq : splitChild? row36647Orientation.signs box36647_12_gram436_run8 0 0 5 6 (112815980040712) false = box36647_12_gram436_left := by decide +kernel

private def box36647_12_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram436_run8 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram436_right : Option (Grid 11) := box36647_12_gram436_rightRows.map Grid.ofRows
private theorem box36647_12_gram436_right_eq : splitChild? row36647Orientation.signs box36647_12_gram436_run8 0 0 5 6 (112815980040712) true = box36647_12_gram436_right := by decide +kernel

private def box36647_12_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram436_left.bind (run row36647Orientation.signs 8 0xa051502185a682a67465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_12_gram437_run0 : Option (Grid 11) := box36647_12_gram437_run0Rows.map Grid.ofRows
private theorem box36647_12_gram437_run0_eq : (box36647_12_gram436_left.bind (run row36647Orientation.signs 8 0xa051502185a682a67465a265a16571652165956461546152)) = box36647_12_gram437_run0 := by decide +kernel

private def box36647_12_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram437_run0.bind (run row36647Orientation.signs 4 0xa051502185a682a6))).map Grid.toRows)
private def box36647_12_gram437_run8 : Option (Grid 11) := box36647_12_gram437_run8Rows.map Grid.ofRows
private theorem box36647_12_gram437_run8_eq : (box36647_12_gram437_run0.bind (run row36647Orientation.signs 4 0xa051502185a682a6)) = box36647_12_gram437_run8 := by decide +kernel

private theorem box36647_12_gram437_run : box36647_12_gram436_left.bind (run row36647Orientation.signs 12 0xa051502185a682a67465a265a16571652165956461546152) = box36647_12_gram437_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa051502185a682a67465a265a16571652165956461546152 box36647_12_gram437_run0_eq (box36647_12_gram437_run8_eq)

private def box36647_12_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram437_run8 0 0 4 5 (81748122988006) false).map Grid.toRows)
private def box36647_12_gram437_left : Option (Grid 11) := box36647_12_gram437_leftRows.map Grid.ofRows
private theorem box36647_12_gram437_left_eq : splitChild? row36647Orientation.signs box36647_12_gram437_run8 0 0 4 5 (81748122988006) false = box36647_12_gram437_left := by decide +kernel

private def box36647_12_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram437_run8 0 0 4 5 (81748122988006) true).map Grid.toRows)
private def box36647_12_gram437_right : Option (Grid 11) := box36647_12_gram437_rightRows.map Grid.ofRows
private theorem box36647_12_gram437_right_eq : splitChild? row36647Orientation.signs box36647_12_gram437_run8 0 0 4 5 (81748122988006) true = box36647_12_gram437_right := by decide +kernel

private def box36647_12_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram437_left.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195a465a165216595648254915461544251))).map Grid.toRows)
private def box36647_12_gram438_run0 : Option (Grid 11) := box36647_12_gram438_run0Rows.map Grid.ofRows
private theorem box36647_12_gram438_run0_eq : (box36647_12_gram437_left.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195a465a165216595648254915461544251)) = box36647_12_gram438_run0 := by decide +kernel

private def box36647_12_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram438_run0.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195))).map Grid.toRows)
private def box36647_12_gram438_run8 : Option (Grid 11) := box36647_12_gram438_run8Rows.map Grid.ofRows
private theorem box36647_12_gram438_run8_eq : (box36647_12_gram438_run0.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195)) = box36647_12_gram438_run8 := by decide +kernel

private def box36647_12_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram438_run8.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052))).map Grid.toRows)
private def box36647_12_gram438_run16 : Option (Grid 11) := box36647_12_gram438_run16Rows.map Grid.ofRows
private theorem box36647_12_gram438_run16_eq : (box36647_12_gram438_run8.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052)) = box36647_12_gram438_run16 := by decide +kernel

private def box36647_12_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram438_run16.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051))).map Grid.toRows)
private def box36647_12_gram438_run24 : Option (Grid 11) := box36647_12_gram438_run24Rows.map Grid.ofRows
private theorem box36647_12_gram438_run24_eq : (box36647_12_gram438_run16.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051)) = box36647_12_gram438_run24 := by decide +kernel

private def box36647_12_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram438_run24.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a765))).map Grid.toRows)
private def box36647_12_gram438_run32 : Option (Grid 11) := box36647_12_gram438_run32Rows.map Grid.ofRows
private theorem box36647_12_gram438_run32_eq : (box36647_12_gram438_run24.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a765)) = box36647_12_gram438_run32 := by decide +kernel

private def box36647_12_gram438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram438_run32.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a76598547154708374928742))).map Grid.toRows)
private def box36647_12_gram438_run40 : Option (Grid 11) := box36647_12_gram438_run40Rows.map Grid.ofRows
private theorem box36647_12_gram438_run40_eq : (box36647_12_gram438_run32.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a76598547154708374928742)) = box36647_12_gram438_run40 := by decide +kernel

private def box36647_12_gram438_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram438_run40.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9))).map Grid.toRows)
private def box36647_12_gram438_run48 : Option (Grid 11) := box36647_12_gram438_run48Rows.map Grid.ofRows
private theorem box36647_12_gram438_run48_eq : (box36647_12_gram438_run40.bind (run row36647Orientation.signs 8 0x721072a5a765715470838073749280728742769170617451712082a9)) = box36647_12_gram438_run48 := by decide +kernel

private def box36647_12_gram438_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram438_run48.bind (run row36647Orientation.signs 6 0x721072a5a765715470838073))).map Grid.toRows)
private def box36647_12_gram438_run56 : Option (Grid 11) := box36647_12_gram438_run56Rows.map Grid.ofRows
private theorem box36647_12_gram438_run56_eq : (box36647_12_gram438_run48.bind (run row36647Orientation.signs 6 0x721072a5a765715470838073)) = box36647_12_gram438_run56 := by decide +kernel

private theorem box36647_12_gram438_run : box36647_12_gram437_left.bind (run row36647Orientation.signs 62 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195a465a165216595648254915461544251) = box36647_12_gram438_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195a465a165216595648254915461544251 box36647_12_gram438_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195 box36647_12_gram438_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052 box36647_12_gram438_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051 box36647_12_gram438_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a765 box36647_12_gram438_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a76598547154708374928742 box36647_12_gram438_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x721072a5a765715470838073749280728742769170617451712082a9 box36647_12_gram438_run48_eq (box36647_12_gram438_run56_eq)))))))

def box36647_12_gram438 : Tree 11 := .close 62 0x721072a5a765715470838073749280728742769170617451712082a9927672a5a7659854715470837492874276917061804185a981a9927672a5a76598547154749260527691a96150614051502185a9927672a59154715421546052a7917691a9617651502142a674957195a465a165216595648254915461544251
private theorem box36647_12_gram438_checked : box36647_12_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram437_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram438_run (by decide +kernel)

private def box36647_12_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram437_right.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495a4657465a16521659564635461544251))).map Grid.toRows)
private def box36647_12_gram439_run0 : Option (Grid 11) := box36647_12_gram439_run0Rows.map Grid.ofRows
private theorem box36647_12_gram439_run0_eq : (box36647_12_gram437_right.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495a4657465a16521659564635461544251)) = box36647_12_gram439_run0 := by decide +kernel

private def box36647_12_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram439_run0.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495))).map Grid.toRows)
private def box36647_12_gram439_run8 : Option (Grid 11) := box36647_12_gram439_run8Rows.map Grid.ofRows
private theorem box36647_12_gram439_run8_eq : (box36647_12_gram439_run0.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495)) = box36647_12_gram439_run8 := by decide +kernel

private def box36647_12_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram439_run8.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a96150617654))).map Grid.toRows)
private def box36647_12_gram439_run16 : Option (Grid 11) := box36647_12_gram439_run16Rows.map Grid.ofRows
private theorem box36647_12_gram439_run16_eq : (box36647_12_gram439_run8.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a96150617654)) = box36647_12_gram439_run16 := by decide +kernel

private def box36647_12_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram439_run16.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496))).map Grid.toRows)
private def box36647_12_gram439_run24 : Option (Grid 11) := box36647_12_gram439_run24Rows.map Grid.ofRows
private theorem box36647_12_gram439_run24_eq : (box36647_12_gram439_run16.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496)) = box36647_12_gram439_run24 := by decide +kernel

private def box36647_12_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram439_run24.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372))).map Grid.toRows)
private def box36647_12_gram439_run32 : Option (Grid 11) := box36647_12_gram439_run32Rows.map Grid.ofRows
private theorem box36647_12_gram439_run32_eq : (box36647_12_gram439_run24.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372)) = box36647_12_gram439_run32 := by decide +kernel

private def box36647_12_gram439_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram439_run32.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342))).map Grid.toRows)
private def box36647_12_gram439_run40 : Option (Grid 11) := box36647_12_gram439_run40Rows.map Grid.ofRows
private theorem box36647_12_gram439_run40_eq : (box36647_12_gram439_run32.bind (run row36647Orientation.signs 8 0xa120a0838073a34270618041324043a8875471547492a342)) = box36647_12_gram439_run40 := by decide +kernel

private def box36647_12_gram439_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram439_run40.bind (run row36647Orientation.signs 4 0xa120a0838073a342))).map Grid.toRows)
private def box36647_12_gram439_run48 : Option (Grid 11) := box36647_12_gram439_run48Rows.map Grid.ofRows
private theorem box36647_12_gram439_run48_eq : (box36647_12_gram439_run40.bind (run row36647Orientation.signs 4 0xa120a0838073a342)) = box36647_12_gram439_run48 := by decide +kernel

private theorem box36647_12_gram439_run : box36647_12_gram437_right.bind (run row36647Orientation.signs 52 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495a4657465a16521659564635461544251) = box36647_12_gram439_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495a4657465a16521659564635461544251 box36647_12_gram439_run0_eq (run_from_eq row36647Orientation.signs 8 36 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495 box36647_12_gram439_run8_eq (run_from_eq row36647Orientation.signs 8 28 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a96150617654 box36647_12_gram439_run16_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496 box36647_12_gram439_run24_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372 box36647_12_gram439_run32_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a0838073a34270618041324043a8875471547492a342 box36647_12_gram439_run40_eq (box36647_12_gram439_run48_eq))))))

def box36647_12_gram439 : Tree 11 := .close 52 0xa120a0838073a34270618041324043a8875471547492a342a36185a981a943a872a5a76598546372769171547492a3614051312085a97496927672a56052a7917691a9615061765491547154a4526052a021502142a67495a4657465a16521659564635461544251
private theorem box36647_12_gram439_checked : box36647_12_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram437_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram439_run (by decide +kernel)

def box36647_12_gram437 : Tree 11 := .split 12 0xa051502185a682a67465a265a16571652165956461546152 4 5 (81748122988006) box36647_12_gram438 box36647_12_gram439
private theorem box36647_12_gram437_checked : box36647_12_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram436_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram437_run box36647_12_gram437_left_eq box36647_12_gram437_right_eq box36647_12_gram438_checked box36647_12_gram439_checked

private def box36647_12_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram436_right.bind (run row36647Orientation.signs 8 0x215442969276769492a1a961437261522154429692a1a9619154956292a185a682a67465a2659564))).map Grid.toRows)
private def box36647_12_gram440_run0 : Option (Grid 11) := box36647_12_gram440_run0Rows.map Grid.ofRows
private theorem box36647_12_gram440_run0_eq : (box36647_12_gram436_right.bind (run row36647Orientation.signs 8 0x215442969276769492a1a961437261522154429692a1a9619154956292a185a682a67465a2659564)) = box36647_12_gram440_run0 := by decide +kernel

private def box36647_12_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram440_run0.bind (run row36647Orientation.signs 8 0x215442969276769492a1a961437261522154429692a1a961))).map Grid.toRows)
private def box36647_12_gram440_run8 : Option (Grid 11) := box36647_12_gram440_run8Rows.map Grid.ofRows
private theorem box36647_12_gram440_run8_eq : (box36647_12_gram440_run0.bind (run row36647Orientation.signs 8 0x215442969276769492a1a961437261522154429692a1a961)) = box36647_12_gram440_run8 := by decide +kernel

private def box36647_12_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram440_run8.bind (run row36647Orientation.signs 4 0x2154429692767694))).map Grid.toRows)
private def box36647_12_gram440_run16 : Option (Grid 11) := box36647_12_gram440_run16Rows.map Grid.ofRows
private theorem box36647_12_gram440_run16_eq : (box36647_12_gram440_run8.bind (run row36647Orientation.signs 4 0x2154429692767694)) = box36647_12_gram440_run16 := by decide +kernel

private theorem box36647_12_gram440_run : box36647_12_gram436_right.bind (run row36647Orientation.signs 20 0x215442969276769492a1a961437261522154429692a1a9619154956292a185a682a67465a2659564) = box36647_12_gram440_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x215442969276769492a1a961437261522154429692a1a9619154956292a185a682a67465a2659564 box36647_12_gram440_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x215442969276769492a1a961437261522154429692a1a961 box36647_12_gram440_run8_eq (box36647_12_gram440_run16_eq))

private def box36647_12_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram440_run16 0 0 5 6 (119029551451253) false).map Grid.toRows)
private def box36647_12_gram440_left : Option (Grid 11) := box36647_12_gram440_leftRows.map Grid.ofRows
private theorem box36647_12_gram440_left_eq : splitChild? row36647Orientation.signs box36647_12_gram440_run16 0 0 5 6 (119029551451253) false = box36647_12_gram440_left := by decide +kernel

private def box36647_12_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram440_run16 0 0 5 6 (119029551451253) true).map Grid.toRows)
private def box36647_12_gram440_right : Option (Grid 11) := box36647_12_gram440_rightRows.map Grid.ofRows
private theorem box36647_12_gram440_right_eq : splitChild? row36647Orientation.signs box36647_12_gram440_run16 0 0 5 6 (119029551451253) true = box36647_12_gram440_right := by decide +kernel

private def box36647_12_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram440_left.bind (run row36647Orientation.signs 8 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a84296a34292a1a961a465a265a1656152))).map Grid.toRows)
private def box36647_12_gram441_run0 : Option (Grid 11) := box36647_12_gram441_run0Rows.map Grid.ofRows
private theorem box36647_12_gram441_run0_eq : (box36647_12_gram440_left.bind (run row36647Orientation.signs 8 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a84296a34292a1a961a465a265a1656152)) = box36647_12_gram441_run0 := by decide +kernel

private def box36647_12_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram441_run0.bind (run row36647Orientation.signs 8 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a8))).map Grid.toRows)
private def box36647_12_gram441_run8 : Option (Grid 11) := box36647_12_gram441_run8Rows.map Grid.ofRows
private theorem box36647_12_gram441_run8_eq : (box36647_12_gram441_run0.bind (run row36647Orientation.signs 8 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a8)) = box36647_12_gram441_run8 := by decide +kernel

private def box36647_12_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram441_run8.bind (run row36647Orientation.signs 8 0x312032103254315443a85397a3423120))).map Grid.toRows)
private def box36647_12_gram441_run16 : Option (Grid 11) := box36647_12_gram441_run16Rows.map Grid.ofRows
private theorem box36647_12_gram441_run16_eq : (box36647_12_gram441_run8.bind (run row36647Orientation.signs 8 0x312032103254315443a85397a3423120)) = box36647_12_gram441_run16 := by decide +kernel

private theorem box36647_12_gram441_run : box36647_12_gram440_left.bind (run row36647Orientation.signs 24 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a84296a34292a1a961a465a265a1656152) = box36647_12_gram441_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a84296a34292a1a961a465a265a1656152 box36647_12_gram441_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a8 box36647_12_gram441_run8_eq (box36647_12_gram441_run16_eq))

def box36647_12_gram441 : Tree 11 := .close 24 0x312032103254315443a85397a342312093a843a8985421549562a34285a943a84296a34292a1a961a465a265a1656152
private theorem box36647_12_gram441_checked : box36647_12_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram440_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram441_run (by decide +kernel)

private def box36647_12_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram440_right.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265a1657165986495648654615260525021))).map Grid.toRows)
private def box36647_12_gram442_run0 : Option (Grid 11) := box36647_12_gram442_run0Rows.map Grid.ofRows
private theorem box36647_12_gram442_run0_eq : (box36647_12_gram440_right.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265a1657165986495648654615260525021)) = box36647_12_gram442_run0 := by decide +kernel

private def box36647_12_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram442_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265))).map Grid.toRows)
private def box36647_12_gram442_run8 : Option (Grid 11) := box36647_12_gram442_run8Rows.map Grid.ofRows
private theorem box36647_12_gram442_run8_eq : (box36647_12_gram442_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265)) = box36647_12_gram442_run8 := by decide +kernel

private def box36647_12_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram442_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562))).map Grid.toRows)
private def box36647_12_gram442_run16 : Option (Grid 11) := box36647_12_gram442_run16Rows.map Grid.ofRows
private theorem box36647_12_gram442_run16_eq : (box36647_12_gram442_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562)) = box36647_12_gram442_run16 := by decide +kernel

private def box36647_12_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram442_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a9))).map Grid.toRows)
private def box36647_12_gram442_run24 : Option (Grid 11) := box36647_12_gram442_run24Rows.map Grid.ofRows
private theorem box36647_12_gram442_run24_eq : (box36647_12_gram442_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a9)) = box36647_12_gram442_run24 := by decide +kernel

private def box36647_12_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram442_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652))).map Grid.toRows)
private def box36647_12_gram442_run32 : Option (Grid 11) := box36647_12_gram442_run32Rows.map Grid.ofRows
private theorem box36647_12_gram442_run32_eq : (box36647_12_gram442_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652)) = box36647_12_gram442_run32 := by decide +kernel

private def box36647_12_gram442_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram442_run32.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a57495))).map Grid.toRows)
private def box36647_12_gram442_run40 : Option (Grid 11) := box36647_12_gram442_run40Rows.map Grid.ofRows
private theorem box36647_12_gram442_run40_eq : (box36647_12_gram442_run32.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a57495)) = box36647_12_gram442_run40 := by decide +kernel

private def box36647_12_gram442_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram442_run40.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a961))).map Grid.toRows)
private def box36647_12_gram442_run48 : Option (Grid 11) := box36647_12_gram442_run48Rows.map Grid.ofRows
private theorem box36647_12_gram442_run48_eq : (box36647_12_gram442_run40.bind (run row36647Orientation.signs 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a961)) = box36647_12_gram442_run48 := by decide +kernel

private def box36647_12_gram442_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram442_run48.bind (run row36647Orientation.signs 8 0x321032973197927672a5a79576949154))).map Grid.toRows)
private def box36647_12_gram442_run56 : Option (Grid 11) := box36647_12_gram442_run56Rows.map Grid.ofRows
private theorem box36647_12_gram442_run56_eq : (box36647_12_gram442_run48.bind (run row36647Orientation.signs 8 0x321032973197927672a5a79576949154)) = box36647_12_gram442_run56 := by decide +kernel

private theorem box36647_12_gram442_run : box36647_12_gram440_right.bind (run row36647Orientation.signs 64 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265a1657165986495648654615260525021) = box36647_12_gram442_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265a1657165986495648654615260525021 box36647_12_gram442_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265 box36647_12_gram442_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562 box36647_12_gram442_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a9 box36647_12_gram442_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652 box36647_12_gram442_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a57495 box36647_12_gram442_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x321032973197927672a5a795769491547154215474929372956292a1a791a961 box36647_12_gram442_run48_eq (box36647_12_gram442_run56_eq)))))))

def box36647_12_gram442 : Tree 11 := .close 64 0x321032973197927672a5a795769491547154215474929372956292a1a791a9613240312093a843a84296927672a574957195a16532a461849854915495628652a34292a1a7917691a961405185a982a943a84296927671957694985491549562a34292a1a961506185a9a4657465a265a1657165986495648654615260525021
private theorem box36647_12_gram442_checked : box36647_12_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram440_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram442_run (by decide +kernel)

def box36647_12_gram440 : Tree 11 := .split 20 0x215442969276769492a1a961437261522154429692a1a9619154956292a185a682a67465a2659564 5 6 (119029551451253) box36647_12_gram441 box36647_12_gram442
private theorem box36647_12_gram440_checked : box36647_12_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram436_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram440_run box36647_12_gram440_left_eq box36647_12_gram440_right_eq box36647_12_gram441_checked box36647_12_gram442_checked

def box36647_12_gram436 : Tree 11 := .split 16 0x618481a9a96161846152425181a921a9a9649154a4969276a465986495648654 5 6 (112815980040712) box36647_12_gram437 box36647_12_gram440
private theorem box36647_12_gram436_checked : box36647_12_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram435_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram436_run box36647_12_gram436_left_eq box36647_12_gram436_right_eq box36647_12_gram437_checked box36647_12_gram440_checked

private def box36647_12_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram435_right.bind (run row36647Orientation.signs 8 0x2154425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_12_gram443_run0 : Option (Grid 11) := box36647_12_gram443_run0Rows.map Grid.ofRows
private theorem box36647_12_gram443_run0_eq : (box36647_12_gram435_right.bind (run row36647Orientation.signs 8 0x2154425121a66194915442a6a4659564)) = box36647_12_gram443_run0 := by decide +kernel

private theorem box36647_12_gram443_run : box36647_12_gram435_right.bind (run row36647Orientation.signs 8 0x2154425121a66194915442a6a4659564) = box36647_12_gram443_run0 :=
  box36647_12_gram443_run0_eq

private def box36647_12_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram443_run0 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram443_left : Option (Grid 11) := box36647_12_gram443_leftRows.map Grid.ofRows
private theorem box36647_12_gram443_left_eq : splitChild? row36647Orientation.signs box36647_12_gram443_run0 0 0 5 6 (112815980040712) false = box36647_12_gram443_left := by decide +kernel

private def box36647_12_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram443_run0 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram443_right : Option (Grid 11) := box36647_12_gram443_rightRows.map Grid.ofRows
private theorem box36647_12_gram443_right_eq : splitChild? row36647Orientation.signs box36647_12_gram443_run0 0 0 5 6 (112815980040712) true = box36647_12_gram443_right := by decide +kernel

private def box36647_12_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram443_left.bind (run row36647Orientation.signs 8 0x51646154645261526542546142a6a465a26561546152))).map Grid.toRows)
private def box36647_12_gram444_run0 : Option (Grid 11) := box36647_12_gram444_run0Rows.map Grid.ofRows
private theorem box36647_12_gram444_run0_eq : (box36647_12_gram443_left.bind (run row36647Orientation.signs 8 0x51646154645261526542546142a6a465a26561546152)) = box36647_12_gram444_run0 := by decide +kernel

private def box36647_12_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram444_run0.bind (run row36647Orientation.signs 3 0x516461546452))).map Grid.toRows)
private def box36647_12_gram444_run8 : Option (Grid 11) := box36647_12_gram444_run8Rows.map Grid.ofRows
private theorem box36647_12_gram444_run8_eq : (box36647_12_gram444_run0.bind (run row36647Orientation.signs 3 0x516461546452)) = box36647_12_gram444_run8 := by decide +kernel

private theorem box36647_12_gram444_run : box36647_12_gram443_left.bind (run row36647Orientation.signs 11 0x51646154645261526542546142a6a465a26561546152) = box36647_12_gram444_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x51646154645261526542546142a6a465a26561546152 box36647_12_gram444_run0_eq (box36647_12_gram444_run8_eq)

def box36647_12_gram444 : Tree 11 := .close 11 0x51646154645261526542546142a6a465a26561546152
private theorem box36647_12_gram444_checked : box36647_12_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram443_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram444_run (by decide +kernel)

private def box36647_12_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram443_right.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265a1657165216598649564865461546152))).map Grid.toRows)
private def box36647_12_gram445_run0 : Option (Grid 11) := box36647_12_gram445_run0Rows.map Grid.ofRows
private theorem box36647_12_gram445_run0_eq : (box36647_12_gram443_right.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265a1657165216598649564865461546152)) = box36647_12_gram445_run0 := by decide +kernel

private def box36647_12_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram445_run0.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265))).map Grid.toRows)
private def box36647_12_gram445_run8 : Option (Grid 11) := box36647_12_gram445_run8Rows.map Grid.ofRows
private theorem box36647_12_gram445_run8_eq : (box36647_12_gram445_run0.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265)) = box36647_12_gram445_run8 := by decide +kernel

private def box36647_12_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram445_run8.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052))).map Grid.toRows)
private def box36647_12_gram445_run16 : Option (Grid 11) := box36647_12_gram445_run16Rows.map Grid.ofRows
private theorem box36647_12_gram445_run16_eq : (box36647_12_gram445_run8.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052)) = box36647_12_gram445_run16 := by decide +kernel

private def box36647_12_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram445_run16.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8))).map Grid.toRows)
private def box36647_12_gram445_run24 : Option (Grid 11) := box36647_12_gram445_run24Rows.map Grid.ofRows
private theorem box36647_12_gram445_run24_eq : (box36647_12_gram445_run16.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8)) = box36647_12_gram445_run24 := by decide +kernel

private def box36647_12_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram445_run24.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854))).map Grid.toRows)
private def box36647_12_gram445_run32 : Option (Grid 11) := box36647_12_gram445_run32Rows.map Grid.ofRows
private theorem box36647_12_gram445_run32_eq : (box36647_12_gram445_run24.bind (run row36647Orientation.signs 8 0x543043a853975062a34260a1324093a843a89854)) = box36647_12_gram445_run32 := by decide +kernel

private def box36647_12_gram445_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram445_run32.bind (run row36647Orientation.signs 2 0x543043a8))).map Grid.toRows)
private def box36647_12_gram445_run40 : Option (Grid 11) := box36647_12_gram445_run40Rows.map Grid.ofRows
private theorem box36647_12_gram445_run40_eq : (box36647_12_gram445_run32.bind (run row36647Orientation.signs 2 0x543043a8)) = box36647_12_gram445_run40 := by decide +kernel

private theorem box36647_12_gram445_run : box36647_12_gram443_right.bind (run row36647Orientation.signs 42 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265a1657165216598649564865461546152) = box36647_12_gram445_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265a1657165216598649564865461546152 box36647_12_gram445_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265 box36647_12_gram445_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052 box36647_12_gram445_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8 box36647_12_gram445_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x543043a853975062a34260a1324093a843a89854 box36647_12_gram445_run32_eq (box36647_12_gram445_run40_eq)))))

def box36647_12_gram445 : Tree 11 := .close 42 0x543043a853975062a34260a1324093a843a89854a083a34240518041324085a981a943a8a342a9615061405191544372a4526052854250617451502182a642a6a465a265a1657165216598649564865461546152
private theorem box36647_12_gram445_checked : box36647_12_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram443_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram445_run (by decide +kernel)

def box36647_12_gram443 : Tree 11 := .split 8 0x2154425121a66194915442a6a4659564 5 6 (112815980040712) box36647_12_gram444 box36647_12_gram445
private theorem box36647_12_gram443_checked : box36647_12_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram435_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram443_run box36647_12_gram443_left_eq box36647_12_gram443_right_eq box36647_12_gram444_checked box36647_12_gram445_checked

def box36647_12_gram435 : Tree 11 := .split 0 0x0 4 6 (-187378836967209) box36647_12_gram436 box36647_12_gram443
theorem box36647_12_gram435_checked : box36647_12_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram434_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram435_run box36647_12_gram435_left_eq box36647_12_gram435_right_eq box36647_12_gram436_checked box36647_12_gram443_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
