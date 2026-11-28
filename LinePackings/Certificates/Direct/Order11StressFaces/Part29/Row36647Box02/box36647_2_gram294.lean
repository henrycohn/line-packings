module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_2_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram256_right.bind (run row36647Orientation.signs 6 0x215091545041a45140519541))).map Grid.toRows)
private def box36647_2_gram294_run0 : Option (Grid 11) := box36647_2_gram294_run0Rows.map Grid.ofRows
private theorem box36647_2_gram294_run0_eq : (box36647_2_gram256_right.bind (run row36647Orientation.signs 6 0x215091545041a45140519541)) = box36647_2_gram294_run0 := by decide +kernel

private theorem box36647_2_gram294_run : box36647_2_gram256_right.bind (run row36647Orientation.signs 6 0x215091545041a45140519541) = box36647_2_gram294_run0 :=
  box36647_2_gram294_run0_eq

private def box36647_2_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram294_run0 0 0 4 6 (-143861397634744) false).map Grid.toRows)
private def box36647_2_gram294_left : Option (Grid 11) := box36647_2_gram294_leftRows.map Grid.ofRows
private theorem box36647_2_gram294_left_eq : splitChild? row36647Orientation.signs box36647_2_gram294_run0 0 0 4 6 (-143861397634744) false = box36647_2_gram294_left := by decide +kernel

private def box36647_2_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram294_run0 0 0 4 6 (-143861397634744) true).map Grid.toRows)
private def box36647_2_gram294_right : Option (Grid 11) := box36647_2_gram294_rightRows.map Grid.ofRows
private theorem box36647_2_gram294_right_eq : splitChild? row36647Orientation.signs box36647_2_gram294_run0 0 0 4 6 (-143861397634744) true = box36647_2_gram294_right := by decide +kernel

private def box36647_2_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram294_left.bind (run row36647Orientation.signs 2 0xa49686a4))).map Grid.toRows)
private def box36647_2_gram295_run0 : Option (Grid 11) := box36647_2_gram295_run0Rows.map Grid.ofRows
private theorem box36647_2_gram295_run0_eq : (box36647_2_gram294_left.bind (run row36647Orientation.signs 2 0xa49686a4)) = box36647_2_gram295_run0 := by decide +kernel

private theorem box36647_2_gram295_run : box36647_2_gram294_left.bind (run row36647Orientation.signs 2 0xa49686a4) = box36647_2_gram295_run0 :=
  box36647_2_gram295_run0_eq

private def box36647_2_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram295_run0 0 0 5 6 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram295_left : Option (Grid 11) := box36647_2_gram295_leftRows.map Grid.ofRows
private theorem box36647_2_gram295_left_eq : splitChild? row36647Orientation.signs box36647_2_gram295_run0 0 0 5 6 (40569534647557) false = box36647_2_gram295_left := by decide +kernel

private def box36647_2_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram295_run0 0 0 5 6 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram295_right : Option (Grid 11) := box36647_2_gram295_rightRows.map Grid.ofRows
private theorem box36647_2_gram295_right_eq : splitChild? row36647Orientation.signs box36647_2_gram295_run0 0 0 5 6 (40569534647557) true = box36647_2_gram295_right := by decide +kernel

private def box36647_2_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram295_left.bind (run row36647Orientation.signs 8 0x65a2a062605250417496a2657694715465a2a26565a240a17451a26565a2a06261a5a26576526052))).map Grid.toRows)
private def box36647_2_gram296_run0 : Option (Grid 11) := box36647_2_gram296_run0Rows.map Grid.ofRows
private theorem box36647_2_gram296_run0_eq : (box36647_2_gram295_left.bind (run row36647Orientation.signs 8 0x65a2a062605250417496a2657694715465a2a26565a240a17451a26565a2a06261a5a26576526052)) = box36647_2_gram296_run0 := by decide +kernel

private def box36647_2_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram296_run0.bind (run row36647Orientation.signs 8 0x65a2a062605250417496a2657694715465a2a26565a240a1))).map Grid.toRows)
private def box36647_2_gram296_run8 : Option (Grid 11) := box36647_2_gram296_run8Rows.map Grid.ofRows
private theorem box36647_2_gram296_run8_eq : (box36647_2_gram296_run0.bind (run row36647Orientation.signs 8 0x65a2a062605250417496a2657694715465a2a26565a240a1)) = box36647_2_gram296_run8 := by decide +kernel

private def box36647_2_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram296_run8.bind (run row36647Orientation.signs 4 0x65a2a06260525041))).map Grid.toRows)
private def box36647_2_gram296_run16 : Option (Grid 11) := box36647_2_gram296_run16Rows.map Grid.ofRows
private theorem box36647_2_gram296_run16_eq : (box36647_2_gram296_run8.bind (run row36647Orientation.signs 4 0x65a2a06260525041)) = box36647_2_gram296_run16 := by decide +kernel

private theorem box36647_2_gram296_run : box36647_2_gram295_left.bind (run row36647Orientation.signs 20 0x65a2a062605250417496a2657694715465a2a26565a240a17451a26565a2a06261a5a26576526052) = box36647_2_gram296_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x65a2a062605250417496a2657694715465a2a26565a240a17451a26565a2a06261a5a26576526052 box36647_2_gram296_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x65a2a062605250417496a2657694715465a2a26565a240a1 box36647_2_gram296_run8_eq (box36647_2_gram296_run16_eq))

private def box36647_2_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram296_run16 0 0 4 5 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram296_left : Option (Grid 11) := box36647_2_gram296_leftRows.map Grid.ofRows
private theorem box36647_2_gram296_left_eq : splitChild? row36647Orientation.signs box36647_2_gram296_run16 0 0 4 5 (169684363381540) false = box36647_2_gram296_left := by decide +kernel

private def box36647_2_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram296_run16 0 0 4 5 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram296_right : Option (Grid 11) := box36647_2_gram296_rightRows.map Grid.ofRows
private theorem box36647_2_gram296_right_eq : splitChild? row36647Orientation.signs box36647_2_gram296_run16 0 0 4 5 (169684363381540) true = box36647_2_gram296_right := by decide +kernel

private def box36647_2_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram296_left.bind (run row36647Orientation.signs 8 0x749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451749676947154745174967694619474967694915471547451))).map Grid.toRows)
private def box36647_2_gram297_run0 : Option (Grid 11) := box36647_2_gram297_run0Rows.map Grid.ofRows
private theorem box36647_2_gram297_run0_eq : (box36647_2_gram296_left.bind (run row36647Orientation.signs 8 0x749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451749676947154745174967694619474967694915471547451)) = box36647_2_gram297_run0 := by decide +kernel

private def box36647_2_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram297_run0.bind (run row36647Orientation.signs 8 0x7496769471547451749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451))).map Grid.toRows)
private def box36647_2_gram297_run8 : Option (Grid 11) := box36647_2_gram297_run8Rows.map Grid.ofRows
private theorem box36647_2_gram297_run8_eq : (box36647_2_gram297_run0.bind (run row36647Orientation.signs 8 0x7496769471547451749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451)) = box36647_2_gram297_run8 := by decide +kernel

private def box36647_2_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram297_run8.bind (run row36647Orientation.signs 8 0x74967694715474517496769471547451749676947154745174967694715474517496769471547451))).map Grid.toRows)
private def box36647_2_gram297_run16 : Option (Grid 11) := box36647_2_gram297_run16Rows.map Grid.ofRows
private theorem box36647_2_gram297_run16_eq : (box36647_2_gram297_run8.bind (run row36647Orientation.signs 8 0x74967694715474517496769471547451749676947154745174967694715474517496769471547451)) = box36647_2_gram297_run16 := by decide +kernel

private def box36647_2_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram297_run16.bind (run row36647Orientation.signs 8 0x749676947154745174967694715474517496769471547451))).map Grid.toRows)
private def box36647_2_gram297_run24 : Option (Grid 11) := box36647_2_gram297_run24Rows.map Grid.ofRows
private theorem box36647_2_gram297_run24_eq : (box36647_2_gram297_run16.bind (run row36647Orientation.signs 8 0x749676947154745174967694715474517496769471547451)) = box36647_2_gram297_run24 := by decide +kernel

private def box36647_2_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram297_run24.bind (run row36647Orientation.signs 4 0x7496769471547451))).map Grid.toRows)
private def box36647_2_gram297_run32 : Option (Grid 11) := box36647_2_gram297_run32Rows.map Grid.ofRows
private theorem box36647_2_gram297_run32_eq : (box36647_2_gram297_run24.bind (run row36647Orientation.signs 4 0x7496769471547451)) = box36647_2_gram297_run32 := by decide +kernel

private theorem box36647_2_gram297_run : box36647_2_gram296_left.bind (run row36647Orientation.signs 36 0x749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451749676947154745174967694619474967694915471547451) = box36647_2_gram297_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451749676947154745174967694619474967694915471547451 box36647_2_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x7496769471547451749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451 box36647_2_gram297_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x74967694715474517496769471547451749676947154745174967694715474517496769471547451 box36647_2_gram297_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x749676947154745174967694715474517496769471547451 box36647_2_gram297_run24_eq (box36647_2_gram297_run32_eq))))

private def box36647_2_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram297_run32 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram297_left : Option (Grid 11) := box36647_2_gram297_leftRows.map Grid.ofRows
private theorem box36647_2_gram297_left_eq : splitChild? row36647Orientation.signs box36647_2_gram297_run32 0 0 4 6 (-169684363381541) false = box36647_2_gram297_left := by decide +kernel

private def box36647_2_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram297_run32 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram297_right : Option (Grid 11) := box36647_2_gram297_rightRows.map Grid.ofRows
private theorem box36647_2_gram297_right_eq : splitChild? row36647Orientation.signs box36647_2_gram297_run32 0 0 4 6 (-169684363381541) true = box36647_2_gram297_right := by decide +kernel

private def box36647_2_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram297_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a46586a491a47694a9649864865471547451))).map Grid.toRows)
private def box36647_2_gram298_run0 : Option (Grid 11) := box36647_2_gram298_run0Rows.map Grid.ofRows
private theorem box36647_2_gram298_run0_eq : (box36647_2_gram297_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a46586a491a47694a9649864865471547451)) = box36647_2_gram298_run0 := by decide +kernel

private def box36647_2_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram298_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a465))).map Grid.toRows)
private def box36647_2_gram298_run8 : Option (Grid 11) := box36647_2_gram298_run8Rows.map Grid.ofRows
private theorem box36647_2_gram298_run8_eq : (box36647_2_gram298_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a465)) = box36647_2_gram298_run8 := by decide +kernel

private def box36647_2_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram298_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964))).map Grid.toRows)
private def box36647_2_gram298_run16 : Option (Grid 11) := box36647_2_gram298_run16Rows.map Grid.ofRows
private theorem box36647_2_gram298_run16_eq : (box36647_2_gram298_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964)) = box36647_2_gram298_run16 := by decide +kernel

private def box36647_2_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram298_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a6))).map Grid.toRows)
private def box36647_2_gram298_run24 : Option (Grid 11) := box36647_2_gram298_run24Rows.map Grid.ofRows
private theorem box36647_2_gram298_run24_eq : (box36647_2_gram298_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a6)) = box36647_2_gram298_run24 := by decide +kernel

private def box36647_2_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram298_run24.bind (run row36647Orientation.signs 2 0x40a8a084))).map Grid.toRows)
private def box36647_2_gram298_run32 : Option (Grid 11) := box36647_2_gram298_run32Rows.map Grid.ofRows
private theorem box36647_2_gram298_run32_eq : (box36647_2_gram298_run24.bind (run row36647Orientation.signs 2 0x40a8a084)) = box36647_2_gram298_run32 := by decide +kernel

private theorem box36647_2_gram298_run : box36647_2_gram297_left.bind (run row36647Orientation.signs 34 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a46586a491a47694a9649864865471547451) = box36647_2_gram298_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a46586a491a47694a9649864865471547451 box36647_2_gram298_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a465 box36647_2_gram298_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964 box36647_2_gram298_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a08480738742a0427042425182a992a682a6 box36647_2_gram298_run24_eq (box36647_2_gram298_run32_eq))))

def box36647_2_gram298 : Tree 11 := .close 34 0x40a8a08480738742a0427042425182a992a682a67496216586a461a4769461842174a964986440a1745181a942a6a4967496a46586a491a47694a9649864865471547451
private theorem box36647_2_gram298_checked : box36647_2_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram297_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram298_run (by decide +kernel)

private def box36647_2_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram297_right.bind (run row36647Orientation.signs 4 0x5164615461949164))).map Grid.toRows)
private def box36647_2_gram299_run0 : Option (Grid 11) := box36647_2_gram299_run0Rows.map Grid.ofRows
private theorem box36647_2_gram299_run0_eq : (box36647_2_gram297_right.bind (run row36647Orientation.signs 4 0x5164615461949164)) = box36647_2_gram299_run0 := by decide +kernel

private theorem box36647_2_gram299_run : box36647_2_gram297_right.bind (run row36647Orientation.signs 4 0x5164615461949164) = box36647_2_gram299_run0 :=
  box36647_2_gram299_run0_eq

def box36647_2_gram299 : Tree 11 := .close 4 0x5164615461949164
private theorem box36647_2_gram299_checked : box36647_2_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram297_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram299_run (by decide +kernel)

def box36647_2_gram297 : Tree 11 := .split 36 0x749676947154745174967694715474517496769471547451749676947154745174967694715474517496769471547451749676947154745174967694619474967694915471547451 4 6 (-169684363381541) box36647_2_gram298 box36647_2_gram299
private theorem box36647_2_gram297_checked : box36647_2_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram296_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram297_run box36647_2_gram297_left_eq box36647_2_gram297_right_eq box36647_2_gram298_checked box36647_2_gram299_checked

private def box36647_2_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram296_right.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694a9647154a062605240a1a45174515041))).map Grid.toRows)
private def box36647_2_gram300_run0 : Option (Grid 11) := box36647_2_gram300_run0Rows.map Grid.ofRows
private theorem box36647_2_gram300_run0_eq : (box36647_2_gram296_right.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694a9647154a062605240a1a45174515041)) = box36647_2_gram300_run0 := by decide +kernel

private def box36647_2_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram300_run0.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694))).map Grid.toRows)
private def box36647_2_gram300_run8 : Option (Grid 11) := box36647_2_gram300_run8Rows.map Grid.ofRows
private theorem box36647_2_gram300_run8_eq : (box36647_2_gram300_run0.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694)) = box36647_2_gram300_run8 := by decide +kernel

private def box36647_2_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram300_run8.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691))).map Grid.toRows)
private def box36647_2_gram300_run16 : Option (Grid 11) := box36647_2_gram300_run16Rows.map Grid.ofRows
private theorem box36647_2_gram300_run16_eq : (box36647_2_gram300_run8.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691)) = box36647_2_gram300_run16 := by decide +kernel

private def box36647_2_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram300_run16.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a96193206197))).map Grid.toRows)
private def box36647_2_gram300_run24 : Option (Grid 11) := box36647_2_gram300_run24Rows.map Grid.ofRows
private theorem box36647_2_gram300_run24_eq : (box36647_2_gram300_run16.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a96193206197)) = box36647_2_gram300_run24 := by decide +kernel

private def box36647_2_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram300_run24.bind (run row36647Orientation.signs 3 0x312032103297))).map Grid.toRows)
private def box36647_2_gram300_run32 : Option (Grid 11) := box36647_2_gram300_run32Rows.map Grid.ofRows
private theorem box36647_2_gram300_run32_eq : (box36647_2_gram300_run24.bind (run row36647Orientation.signs 3 0x312032103297)) = box36647_2_gram300_run32 := by decide +kernel

private theorem box36647_2_gram300_run : box36647_2_gram296_right.bind (run row36647Orientation.signs 35 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694a9647154a062605240a1a45174515041) = box36647_2_gram300_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694a9647154a062605240a1a45174515041 box36647_2_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694 box36647_2_gram300_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691 box36647_2_gram300_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x3120321032973197219792a671657691a96193206197 box36647_2_gram300_run24_eq (box36647_2_gram300_run32_eq))))

def box36647_2_gram300 : Tree 11 := .close 35 0x3120321032973197219792a671657691a9619320619792a691a490a47154a062605240a17691a9617451904150416197749691a47694a9647154a062605240a1a45174515041
private theorem box36647_2_gram300_checked : box36647_2_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram296_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram300_run (by decide +kernel)

def box36647_2_gram296 : Tree 11 := .split 20 0x65a2a062605250417496a2657694715465a2a26565a240a17451a26565a2a06261a5a26576526052 4 5 (169684363381540) box36647_2_gram297 box36647_2_gram300
private theorem box36647_2_gram296_checked : box36647_2_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram295_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram296_run box36647_2_gram296_left_eq box36647_2_gram296_right_eq box36647_2_gram297_checked box36647_2_gram300_checked

private def box36647_2_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram295_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_2_gram301_run0 : Option (Grid 11) := box36647_2_gram301_run0Rows.map Grid.ofRows
private theorem box36647_2_gram301_run0_eq : (box36647_2_gram295_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_2_gram301_run0 := by decide +kernel

private theorem box36647_2_gram301_run : box36647_2_gram295_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_2_gram301_run0 :=
  box36647_2_gram301_run0_eq

private def box36647_2_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram301_run0 0 0 4 5 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram301_left : Option (Grid 11) := box36647_2_gram301_leftRows.map Grid.ofRows
private theorem box36647_2_gram301_left_eq : splitChild? row36647Orientation.signs box36647_2_gram301_run0 0 0 4 5 (169684363381540) false = box36647_2_gram301_left := by decide +kernel

private def box36647_2_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram301_run0 0 0 4 5 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram301_right : Option (Grid 11) := box36647_2_gram301_rightRows.map Grid.ofRows
private theorem box36647_2_gram301_right_eq : splitChild? row36647Orientation.signs box36647_2_gram301_run0 0 0 4 5 (169684363381540) true = box36647_2_gram301_right := by decide +kernel

private def box36647_2_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram301_left.bind (run row36647Orientation.signs 5 0x91547154745195419154))).map Grid.toRows)
private def box36647_2_gram302_run0 : Option (Grid 11) := box36647_2_gram302_run0Rows.map Grid.ofRows
private theorem box36647_2_gram302_run0_eq : (box36647_2_gram301_left.bind (run row36647Orientation.signs 5 0x91547154745195419154)) = box36647_2_gram302_run0 := by decide +kernel

private theorem box36647_2_gram302_run : box36647_2_gram301_left.bind (run row36647Orientation.signs 5 0x91547154745195419154) = box36647_2_gram302_run0 :=
  box36647_2_gram302_run0_eq

private def box36647_2_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram302_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram302_left : Option (Grid 11) := box36647_2_gram302_leftRows.map Grid.ofRows
private theorem box36647_2_gram302_left_eq : splitChild? row36647Orientation.signs box36647_2_gram302_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram302_left := by decide +kernel

private def box36647_2_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram302_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram302_right : Option (Grid 11) := box36647_2_gram302_rightRows.map Grid.ofRows
private theorem box36647_2_gram302_right_eq : splitChild? row36647Orientation.signs box36647_2_gram302_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram302_right := by decide +kernel

private def box36647_2_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram302_left.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a476946184a96481a9a49691a4a96498648654))).map Grid.toRows)
private def box36647_2_gram303_run0 : Option (Grid 11) := box36647_2_gram303_run0Rows.map Grid.ofRows
private theorem box36647_2_gram303_run0_eq : (box36647_2_gram302_left.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a476946184a96481a9a49691a4a96498648654)) = box36647_2_gram303_run0 := by decide +kernel

private def box36647_2_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram303_run0.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a47694))).map Grid.toRows)
private def box36647_2_gram303_run8 : Option (Grid 11) := box36647_2_gram303_run8Rows.map Grid.ofRows
private theorem box36647_2_gram303_run8_eq : (box36647_2_gram303_run0.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a47694)) = box36647_2_gram303_run8 := by decide +kernel

private def box36647_2_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram303_run8.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691))).map Grid.toRows)
private def box36647_2_gram303_run16 : Option (Grid 11) := box36647_2_gram303_run16Rows.map Grid.ofRows
private theorem box36647_2_gram303_run16_eq : (box36647_2_gram303_run8.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691)) = box36647_2_gram303_run16 := by decide +kernel

private def box36647_2_gram303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram303_run16.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496))).map Grid.toRows)
private def box36647_2_gram303_run24 : Option (Grid 11) := box36647_2_gram303_run24Rows.map Grid.ofRows
private theorem box36647_2_gram303_run24_eq : (box36647_2_gram303_run16.bind (run row36647Orientation.signs 8 0x2176769191a471547496a4757691745191a471547496)) = box36647_2_gram303_run24 := by decide +kernel

private def box36647_2_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram303_run24.bind (run row36647Orientation.signs 3 0x2176769191a4))).map Grid.toRows)
private def box36647_2_gram303_run32 : Option (Grid 11) := box36647_2_gram303_run32Rows.map Grid.ofRows
private theorem box36647_2_gram303_run32_eq : (box36647_2_gram303_run24.bind (run row36647Orientation.signs 3 0x2176769191a4)) = box36647_2_gram303_run32 := by decide +kernel

private theorem box36647_2_gram303_run : box36647_2_gram302_left.bind (run row36647Orientation.signs 35 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a476946184a96481a9a49691a4a96498648654) = box36647_2_gram303_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a476946184a96481a9a49691a4a96498648654 box36647_2_gram303_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a47694 box36647_2_gram303_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691 box36647_2_gram303_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x2176769191a471547496a4757691745191a471547496 box36647_2_gram303_run24_eq (box36647_2_gram303_run32_eq))))

private def box36647_2_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram303_run32 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram303_left : Option (Grid 11) := box36647_2_gram303_leftRows.map Grid.ofRows
private theorem box36647_2_gram303_left_eq : splitChild? row36647Orientation.signs box36647_2_gram303_run32 0 0 5 6 (66392500394353) false = box36647_2_gram303_left := by decide +kernel

private def box36647_2_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram303_run32 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram303_right : Option (Grid 11) := box36647_2_gram303_rightRows.map Grid.ofRows
private theorem box36647_2_gram303_right_eq : splitChild? row36647Orientation.signs box36647_2_gram303_run32 0 0 5 6 (66392500394353) true = box36647_2_gram303_right := by decide +kernel

private def box36647_2_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram303_left.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a17691a9613120321071652165615285413120))).map Grid.toRows)
private def box36647_2_gram304_run0 : Option (Grid 11) := box36647_2_gram304_run0Rows.map Grid.ofRows
private theorem box36647_2_gram304_run0_eq : (box36647_2_gram303_left.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a17691a9613120321071652165615285413120)) = box36647_2_gram304_run0 := by decide +kernel

private def box36647_2_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram304_run0.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a17691))).map Grid.toRows)
private def box36647_2_gram304_run8 : Option (Grid 11) := box36647_2_gram304_run8Rows.map Grid.ofRows
private theorem box36647_2_gram304_run8_eq : (box36647_2_gram304_run0.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a17691)) = box36647_2_gram304_run8 := by decide +kernel

private def box36647_2_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram304_run8.bind (run row36647Orientation.signs 1 0x8732))).map Grid.toRows)
private def box36647_2_gram304_run16 : Option (Grid 11) := box36647_2_gram304_run16Rows.map Grid.ofRows
private theorem box36647_2_gram304_run16_eq : (box36647_2_gram304_run8.bind (run row36647Orientation.signs 1 0x8732)) = box36647_2_gram304_run16 := by decide +kernel

private theorem box36647_2_gram304_run : box36647_2_gram303_left.bind (run row36647Orientation.signs 17 0x873282303210319782a68765716593a17691a9613120321071652165615285413120) = box36647_2_gram304_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x873282303210319782a68765716593a17691a9613120321071652165615285413120 box36647_2_gram304_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x873282303210319782a68765716593a17691 box36647_2_gram304_run8_eq (box36647_2_gram304_run16_eq))

def box36647_2_gram304 : Tree 11 := .close 17 0x873282303210319782a68765716593a17691a9613120321071652165615285413120
private theorem box36647_2_gram304_checked : box36647_2_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram303_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram304_run (by decide +kernel)

private def box36647_2_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram303_right.bind (run row36647Orientation.signs 8 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5a2652165865482546152a96142513120))).map Grid.toRows)
private def box36647_2_gram305_run0 : Option (Grid 11) := box36647_2_gram305_run0Rows.map Grid.ofRows
private theorem box36647_2_gram305_run0_eq : (box36647_2_gram303_right.bind (run row36647Orientation.signs 8 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5a2652165865482546152a96142513120)) = box36647_2_gram305_run0 := by decide +kernel

private def box36647_2_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram305_run0.bind (run row36647Orientation.signs 8 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5))).map Grid.toRows)
private def box36647_2_gram305_run8 : Option (Grid 11) := box36647_2_gram305_run8Rows.map Grid.ofRows
private theorem box36647_2_gram305_run8_eq : (box36647_2_gram305_run0.bind (run row36647Orientation.signs 8 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5)) = box36647_2_gram305_run8 := by decide +kernel

private def box36647_2_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram305_run8.bind (run row36647Orientation.signs 8 0x8732321031978254915471547452874293a1a96195614251))).map Grid.toRows)
private def box36647_2_gram305_run16 : Option (Grid 11) := box36647_2_gram305_run16Rows.map Grid.ofRows
private theorem box36647_2_gram305_run16_eq : (box36647_2_gram305_run8.bind (run row36647Orientation.signs 8 0x8732321031978254915471547452874293a1a96195614251)) = box36647_2_gram305_run16 := by decide +kernel

private def box36647_2_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram305_run16.bind (run row36647Orientation.signs 4 0x8732321031978254))).map Grid.toRows)
private def box36647_2_gram305_run24 : Option (Grid 11) := box36647_2_gram305_run24Rows.map Grid.ofRows
private theorem box36647_2_gram305_run24_eq : (box36647_2_gram305_run16.bind (run row36647Orientation.signs 4 0x8732321031978254)) = box36647_2_gram305_run24 := by decide +kernel

private theorem box36647_2_gram305_run : box36647_2_gram303_right.bind (run row36647Orientation.signs 28 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5a2652165865482546152a96142513120) = box36647_2_gram305_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5a2652165865482546152a96142513120 box36647_2_gram305_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5 box36647_2_gram305_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x8732321031978254915471547452874293a1a96195614251 box36647_2_gram305_run16_eq (box36647_2_gram305_run24_eq)))

def box36647_2_gram305 : Tree 11 := .close 28 0x8732321031978254915471547452874293a1a961956142513120321095a682a642a6749676a572a5a2652165865482546152a96142513120
private theorem box36647_2_gram305_checked : box36647_2_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram303_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram305_run (by decide +kernel)

def box36647_2_gram303 : Tree 11 := .split 35 0x2176769191a471547496a4757691745191a471547496a475a7917691a9617451715474967691618471546152745181a921a691a476946184a96481a9a49691a4a96498648654 5 6 (66392500394353) box36647_2_gram304 box36647_2_gram305
private theorem box36647_2_gram303_checked : box36647_2_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram302_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram303_run box36647_2_gram303_left_eq box36647_2_gram303_right_eq box36647_2_gram304_checked box36647_2_gram305_checked

private def box36647_2_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram302_right.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184615281a921a691a476946194a9649864))).map Grid.toRows)
private def box36647_2_gram306_run0 : Option (Grid 11) := box36647_2_gram306_run0Rows.map Grid.ofRows
private theorem box36647_2_gram306_run0_eq : (box36647_2_gram302_right.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184615281a921a691a476946194a9649864)) = box36647_2_gram306_run0 := by decide +kernel

private def box36647_2_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram306_run0.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184))).map Grid.toRows)
private def box36647_2_gram306_run8 : Option (Grid 11) := box36647_2_gram306_run8Rows.map Grid.ofRows
private theorem box36647_2_gram306_run8_eq : (box36647_2_gram306_run0.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184)) = box36647_2_gram306_run8 := by decide +kernel

private def box36647_2_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram306_run8.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a6))).map Grid.toRows)
private def box36647_2_gram306_run16 : Option (Grid 11) := box36647_2_gram306_run16Rows.map Grid.ofRows
private theorem box36647_2_gram306_run16_eq : (box36647_2_gram306_run8.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a6)) = box36647_2_gram306_run16 := by decide +kernel

private def box36647_2_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram306_run16.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a1))).map Grid.toRows)
private def box36647_2_gram306_run24 : Option (Grid 11) := box36647_2_gram306_run24Rows.map Grid.ofRows
private theorem box36647_2_gram306_run24_eq : (box36647_2_gram306_run16.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732769185413210319782a67165825493a1)) = box36647_2_gram306_run24 := by decide +kernel

private def box36647_2_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram306_run24.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732))).map Grid.toRows)
private def box36647_2_gram306_run32 : Option (Grid 11) := box36647_2_gram306_run32Rows.map Grid.ofRows
private theorem box36647_2_gram306_run32_eq : (box36647_2_gram306_run24.bind (run row36647Orientation.signs 8 0x42877496429692768276768592738732)) = box36647_2_gram306_run32 := by decide +kernel

private theorem box36647_2_gram306_run : box36647_2_gram302_right.bind (run row36647Orientation.signs 40 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184615281a921a691a476946194a9649864) = box36647_2_gram306_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184615281a921a691a476946194a9649864 box36647_2_gram306_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184 box36647_2_gram306_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a6 box36647_2_gram306_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x42877496429692768276768592738732769185413210319782a67165825493a1 box36647_2_gram306_run24_eq (box36647_2_gram306_run32_eq))))

def box36647_2_gram306 : Tree 11 := .close 40 0x42877496429692768276768592738732769185413210319782a67165825493a186917691a96142513120321081a921a67165916461527691a961312021a66184615281a921a691a476946194a9649864
private theorem box36647_2_gram306_checked : box36647_2_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram302_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram306_run (by decide +kernel)

def box36647_2_gram302 : Tree 11 := .split 5 0x91547154745195419154 4 6 (-169684363381541) box36647_2_gram303 box36647_2_gram306
private theorem box36647_2_gram302_checked : box36647_2_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram301_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram302_run box36647_2_gram302_left_eq box36647_2_gram302_right_eq box36647_2_gram303_checked box36647_2_gram306_checked

private def box36647_2_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram301_right.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194a9649864865491547154a45174519541))).map Grid.toRows)
private def box36647_2_gram307_run0 : Option (Grid 11) := box36647_2_gram307_run0Rows.map Grid.ofRows
private theorem box36647_2_gram307_run0_eq : (box36647_2_gram301_right.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194a9649864865491547154a45174519541)) = box36647_2_gram307_run0 := by decide +kernel

private def box36647_2_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_run0.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194))).map Grid.toRows)
private def box36647_2_gram307_run8 : Option (Grid 11) := box36647_2_gram307_run8Rows.map Grid.ofRows
private theorem box36647_2_gram307_run8_eq : (box36647_2_gram307_run0.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194)) = box36647_2_gram307_run8 := by decide +kernel

private def box36647_2_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_run8.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a9))).map Grid.toRows)
private def box36647_2_gram307_run16 : Option (Grid 11) := box36647_2_gram307_run16Rows.map Grid.ofRows
private theorem box36647_2_gram307_run16_eq : (box36647_2_gram307_run8.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a9)) = box36647_2_gram307_run16 := by decide +kernel

private def box36647_2_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_run16.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a9))).map Grid.toRows)
private def box36647_2_gram307_run24 : Option (Grid 11) := box36647_2_gram307_run24Rows.map Grid.ofRows
private theorem box36647_2_gram307_run24_eq : (box36647_2_gram307_run16.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a9)) = box36647_2_gram307_run24 := by decide +kernel

private def box36647_2_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_run24.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691))).map Grid.toRows)
private def box36647_2_gram307_run32 : Option (Grid 11) := box36647_2_gram307_run32Rows.map Grid.ofRows
private theorem box36647_2_gram307_run32_eq : (box36647_2_gram307_run24.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691)) = box36647_2_gram307_run32 := by decide +kernel

private def box36647_2_gram307_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_run32.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a47691745171547451))).map Grid.toRows)
private def box36647_2_gram307_run40 : Option (Grid 11) := box36647_2_gram307_run40Rows.map Grid.ofRows
private theorem box36647_2_gram307_run40_eq : (box36647_2_gram307_run32.bind (run row36647Orientation.signs 8 0x2176a47591a4715474967691745171547496a47591a47691745171547451)) = box36647_2_gram307_run40 := by decide +kernel

private def box36647_2_gram307_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_run40.bind (run row36647Orientation.signs 7 0x2176a47591a47154749676917451))).map Grid.toRows)
private def box36647_2_gram307_run48 : Option (Grid 11) := box36647_2_gram307_run48Rows.map Grid.ofRows
private theorem box36647_2_gram307_run48_eq : (box36647_2_gram307_run40.bind (run row36647Orientation.signs 7 0x2176a47591a47154749676917451)) = box36647_2_gram307_run48 := by decide +kernel

private theorem box36647_2_gram307_run : box36647_2_gram301_right.bind (run row36647Orientation.signs 55 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194a9649864865491547154a45174519541) = box36647_2_gram307_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194a9649864865491547154a45174519541 box36647_2_gram307_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194 box36647_2_gram307_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a9 box36647_2_gram307_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a9 box36647_2_gram307_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691 box36647_2_gram307_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x2176a47591a4715474967691745171547496a47591a47691745171547451 box36647_2_gram307_run40_eq (box36647_2_gram307_run48_eq))))))

private def box36647_2_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram307_run48 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram307_left : Option (Grid 11) := box36647_2_gram307_leftRows.map Grid.ofRows
private theorem box36647_2_gram307_left_eq : splitChild? row36647Orientation.signs box36647_2_gram307_run48 0 0 4 6 (-169684363381541) false = box36647_2_gram307_left := by decide +kernel

private def box36647_2_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram307_run48 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram307_right : Option (Grid 11) := box36647_2_gram307_rightRows.map Grid.ofRows
private theorem box36647_2_gram307_right_eq : splitChild? row36647Orientation.signs box36647_2_gram307_run48 0 0 4 6 (-169684363381541) true = box36647_2_gram307_right := by decide +kernel

private def box36647_2_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_left.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541312081a921a6a49691a4618498648654))).map Grid.toRows)
private def box36647_2_gram308_run0 : Option (Grid 11) := box36647_2_gram308_run0Rows.map Grid.ofRows
private theorem box36647_2_gram308_run0_eq : (box36647_2_gram307_left.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541312081a921a6a49691a4618498648654)) = box36647_2_gram308_run0 := by decide +kernel

private def box36647_2_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram308_run0.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541))).map Grid.toRows)
private def box36647_2_gram308_run8 : Option (Grid 11) := box36647_2_gram308_run8Rows.map Grid.ofRows
private theorem box36647_2_gram308_run8_eq : (box36647_2_gram308_run0.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541)) = box36647_2_gram308_run8 := by decide +kernel

private def box36647_2_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram308_run8.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a4))).map Grid.toRows)
private def box36647_2_gram308_run16 : Option (Grid 11) := box36647_2_gram308_run16Rows.map Grid.ofRows
private theorem box36647_2_gram308_run16_eq : (box36647_2_gram308_run8.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a4)) = box36647_2_gram308_run16 := by decide +kernel

private def box36647_2_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram308_run16.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a6))).map Grid.toRows)
private def box36647_2_gram308_run24 : Option (Grid 11) := box36647_2_gram308_run24Rows.map Grid.ofRows
private theorem box36647_2_gram308_run24_eq : (box36647_2_gram308_run16.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a6)) = box36647_2_gram308_run24 := by decide +kernel

private def box36647_2_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram308_run24.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1))).map Grid.toRows)
private def box36647_2_gram308_run32 : Option (Grid 11) := box36647_2_gram308_run32Rows.map Grid.ofRows
private theorem box36647_2_gram308_run32_eq : (box36647_2_gram308_run24.bind (run row36647Orientation.signs 8 0x91759184958371839873814353824382937243723172873293a1)) = box36647_2_gram308_run32 := by decide +kernel

private def box36647_2_gram308_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram308_run32.bind (run row36647Orientation.signs 5 0x91759184958371839873))).map Grid.toRows)
private def box36647_2_gram308_run40 : Option (Grid 11) := box36647_2_gram308_run40Rows.map Grid.ofRows
private theorem box36647_2_gram308_run40_eq : (box36647_2_gram308_run32.bind (run row36647Orientation.signs 5 0x91759184958371839873)) = box36647_2_gram308_run40 := by decide +kernel

private theorem box36647_2_gram308_run : box36647_2_gram307_left.bind (run row36647Orientation.signs 45 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541312081a921a6a49691a4618498648654) = box36647_2_gram308_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541312081a921a6a49691a4618498648654 box36647_2_gram308_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541 box36647_2_gram308_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a4 box36647_2_gram308_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a6 box36647_2_gram308_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x91759184958371839873814353824382937243723172873293a1 box36647_2_gram308_run32_eq (box36647_2_gram308_run40_eq)))))

def box36647_2_gram308 : Tree 11 := .close 45 0x91759184958371839873814353824382937243723172873293a1425185413120321081a95397319792a682a67496217642a58795719598a495a491a4a25495a193a17691a96142518541312081a921a6a49691a4618498648654
private theorem box36647_2_gram308_checked : box36647_2_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram307_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram308_run (by decide +kernel)

private def box36647_2_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram307_right.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a96142513120321021a6a475716591a46184769174513120))).map Grid.toRows)
private def box36647_2_gram309_run0 : Option (Grid 11) := box36647_2_gram309_run0Rows.map Grid.ofRows
private theorem box36647_2_gram309_run0_eq : (box36647_2_gram307_right.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a96142513120321021a6a475716591a46184769174513120)) = box36647_2_gram309_run0 := by decide +kernel

private def box36647_2_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram309_run0.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a961425131203210))).map Grid.toRows)
private def box36647_2_gram309_run8 : Option (Grid 11) := box36647_2_gram309_run8Rows.map Grid.ofRows
private theorem box36647_2_gram309_run8_eq : (box36647_2_gram309_run0.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a961425131203210)) = box36647_2_gram309_run8 := by decide +kernel

private def box36647_2_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram309_run8.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a482546372))).map Grid.toRows)
private def box36647_2_gram309_run16 : Option (Grid 11) := box36647_2_gram309_run16Rows.map Grid.ofRows
private theorem box36647_2_gram309_run16_eq : (box36647_2_gram309_run8.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a482546372)) = box36647_2_gram309_run16 := by decide +kernel

private def box36647_2_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram309_run16.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496))).map Grid.toRows)
private def box36647_2_gram309_run24 : Option (Grid 11) := box36647_2_gram309_run24Rows.map Grid.ofRows
private theorem box36647_2_gram309_run24_eq : (box36647_2_gram309_run16.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691639142513120321063a8319782a67496)) = box36647_2_gram309_run24 := by decide +kernel

private def box36647_2_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram309_run24.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691))).map Grid.toRows)
private def box36647_2_gram309_run32 : Option (Grid 11) := box36647_2_gram309_run32Rows.map Grid.ofRows
private theorem box36647_2_gram309_run32_eq : (box36647_2_gram309_run24.bind (run row36647Orientation.signs 8 0x76437482438263724372873276327691)) = box36647_2_gram309_run32 := by decide +kernel

private theorem box36647_2_gram309_run : box36647_2_gram307_right.bind (run row36647Orientation.signs 40 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a96142513120321021a6a475716591a46184769174513120) = box36647_2_gram309_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a96142513120321021a6a475716591a46184769174513120 box36647_2_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a961425131203210 box36647_2_gram309_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a482546372 box36647_2_gram309_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x76437482438263724372873276327691639142513120321063a8319782a67496 box36647_2_gram309_run24_eq (box36647_2_gram309_run32_eq))))

def box36647_2_gram309 : Tree 11 := .close 40 0x76437482438263724372873276327691639142513120321063a8319782a67496429692762176716586a491a48254637293a17691a3919271a96142513120321021a6a475716591a46184769174513120
private theorem box36647_2_gram309_checked : box36647_2_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram307_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram309_run (by decide +kernel)

def box36647_2_gram307 : Tree 11 := .split 55 0x2176a47591a4715474967691745171547496a47591a4769174517154745174967154a79176917451749671547691a96174966184715461527691745181a921a691a4618471546152a961745181a921a691a46184a96181a986a491a46194a9649864865491547154a45174519541 4 6 (-169684363381541) box36647_2_gram308 box36647_2_gram309
private theorem box36647_2_gram307_checked : box36647_2_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram301_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram307_run box36647_2_gram307_left_eq box36647_2_gram307_right_eq box36647_2_gram308_checked box36647_2_gram309_checked

def box36647_2_gram301 : Tree 11 := .split 2 0xa2656152 4 5 (169684363381540) box36647_2_gram302 box36647_2_gram307
private theorem box36647_2_gram301_checked : box36647_2_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram295_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram301_run box36647_2_gram301_left_eq box36647_2_gram301_right_eq box36647_2_gram302_checked box36647_2_gram307_checked

def box36647_2_gram295 : Tree 11 := .split 2 0xa49686a4 5 6 (40569534647557) box36647_2_gram296 box36647_2_gram301
private theorem box36647_2_gram295_checked : box36647_2_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram295_run box36647_2_gram295_left_eq box36647_2_gram295_right_eq box36647_2_gram296_checked box36647_2_gram301_checked

private def box36647_2_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram294_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_2_gram310_run0 : Option (Grid 11) := box36647_2_gram310_run0Rows.map Grid.ofRows
private theorem box36647_2_gram310_run0_eq : (box36647_2_gram294_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_2_gram310_run0 := by decide +kernel

private theorem box36647_2_gram310_run : box36647_2_gram294_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_2_gram310_run0 :=
  box36647_2_gram310_run0_eq

private def box36647_2_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram310_run0 0 0 5 6 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram310_left : Option (Grid 11) := box36647_2_gram310_leftRows.map Grid.ofRows
private theorem box36647_2_gram310_left_eq : splitChild? row36647Orientation.signs box36647_2_gram310_run0 0 0 5 6 (40569534647557) false = box36647_2_gram310_left := by decide +kernel

private def box36647_2_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram310_run0 0 0 5 6 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram310_right : Option (Grid 11) := box36647_2_gram310_rightRows.map Grid.ofRows
private theorem box36647_2_gram310_right_eq : splitChild? row36647Orientation.signs box36647_2_gram310_run0 0 0 5 6 (40569534647557) true = box36647_2_gram310_right := by decide +kernel

private def box36647_2_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram310_left.bind (run row36647Orientation.signs 3 0x65a261a5a265))).map Grid.toRows)
private def box36647_2_gram311_run0 : Option (Grid 11) := box36647_2_gram311_run0Rows.map Grid.ofRows
private theorem box36647_2_gram311_run0_eq : (box36647_2_gram310_left.bind (run row36647Orientation.signs 3 0x65a261a5a265)) = box36647_2_gram311_run0 := by decide +kernel

private theorem box36647_2_gram311_run : box36647_2_gram310_left.bind (run row36647Orientation.signs 3 0x65a261a5a265) = box36647_2_gram311_run0 :=
  box36647_2_gram311_run0_eq

private def box36647_2_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram311_run0 0 0 4 5 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram311_left : Option (Grid 11) := box36647_2_gram311_leftRows.map Grid.ofRows
private theorem box36647_2_gram311_left_eq : splitChild? row36647Orientation.signs box36647_2_gram311_run0 0 0 4 5 (169684363381540) false = box36647_2_gram311_left := by decide +kernel

private def box36647_2_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram311_run0 0 0 4 5 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram311_right : Option (Grid 11) := box36647_2_gram311_rightRows.map Grid.ofRows
private theorem box36647_2_gram311_right_eq : splitChild? row36647Orientation.signs box36647_2_gram311_run0 0 0 4 5 (169684363381540) true = box36647_2_gram311_right := by decide +kernel

private def box36647_2_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram311_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_2_gram312_run0 : Option (Grid 11) := box36647_2_gram312_run0Rows.map Grid.ofRows
private theorem box36647_2_gram312_run0_eq : (box36647_2_gram311_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_2_gram312_run0 := by decide +kernel

private theorem box36647_2_gram312_run : box36647_2_gram311_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_2_gram312_run0 :=
  box36647_2_gram312_run0_eq

def box36647_2_gram312 : Tree 11 := .close 3 0x619491646154
private theorem box36647_2_gram312_checked : box36647_2_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram311_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram312_run (by decide +kernel)

private def box36647_2_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram311_right.bind (run row36647Orientation.signs 6 0x516461546451619491649154))).map Grid.toRows)
private def box36647_2_gram313_run0 : Option (Grid 11) := box36647_2_gram313_run0Rows.map Grid.ofRows
private theorem box36647_2_gram313_run0_eq : (box36647_2_gram311_right.bind (run row36647Orientation.signs 6 0x516461546451619491649154)) = box36647_2_gram313_run0 := by decide +kernel

private theorem box36647_2_gram313_run : box36647_2_gram311_right.bind (run row36647Orientation.signs 6 0x516461546451619491649154) = box36647_2_gram313_run0 :=
  box36647_2_gram313_run0_eq

def box36647_2_gram313 : Tree 11 := .close 6 0x516461546451619491649154
private theorem box36647_2_gram313_checked : box36647_2_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram311_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram313_run (by decide +kernel)

def box36647_2_gram311 : Tree 11 := .split 3 0x65a261a5a265 4 5 (169684363381540) box36647_2_gram312 box36647_2_gram313
private theorem box36647_2_gram311_checked : box36647_2_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram310_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram311_run box36647_2_gram311_left_eq box36647_2_gram311_right_eq box36647_2_gram312_checked box36647_2_gram313_checked

private def box36647_2_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram310_right.bind (run row36647Orientation.signs 2 0x42a66152))).map Grid.toRows)
private def box36647_2_gram314_run0 : Option (Grid 11) := box36647_2_gram314_run0Rows.map Grid.ofRows
private theorem box36647_2_gram314_run0_eq : (box36647_2_gram310_right.bind (run row36647Orientation.signs 2 0x42a66152)) = box36647_2_gram314_run0 := by decide +kernel

private theorem box36647_2_gram314_run : box36647_2_gram310_right.bind (run row36647Orientation.signs 2 0x42a66152) = box36647_2_gram314_run0 :=
  box36647_2_gram314_run0_eq

private def box36647_2_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram314_run0 0 0 4 5 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram314_left : Option (Grid 11) := box36647_2_gram314_leftRows.map Grid.ofRows
private theorem box36647_2_gram314_left_eq : splitChild? row36647Orientation.signs box36647_2_gram314_run0 0 0 4 5 (169684363381540) false = box36647_2_gram314_left := by decide +kernel

private def box36647_2_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram314_run0 0 0 4 5 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram314_right : Option (Grid 11) := box36647_2_gram314_rightRows.map Grid.ofRows
private theorem box36647_2_gram314_right_eq : splitChild? row36647Orientation.signs box36647_2_gram314_run0 0 0 4 5 (169684363381540) true = box36647_2_gram314_right := by decide +kernel

private def box36647_2_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram314_left.bind (run row36647Orientation.signs 8 0x425142962196927692a491a461a4a264a46264527691a96142517694619491647154215461527451425121a661949154))).map Grid.toRows)
private def box36647_2_gram315_run0 : Option (Grid 11) := box36647_2_gram315_run0Rows.map Grid.ofRows
private theorem box36647_2_gram315_run0_eq : (box36647_2_gram314_left.bind (run row36647Orientation.signs 8 0x425142962196927692a491a461a4a264a46264527691a96142517694619491647154215461527451425121a661949154)) = box36647_2_gram315_run0 := by decide +kernel

private def box36647_2_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram315_run0.bind (run row36647Orientation.signs 8 0x425142962196927692a491a461a4a264a46264527691a9614251769461949164))).map Grid.toRows)
private def box36647_2_gram315_run8 : Option (Grid 11) := box36647_2_gram315_run8Rows.map Grid.ofRows
private theorem box36647_2_gram315_run8_eq : (box36647_2_gram315_run0.bind (run row36647Orientation.signs 8 0x425142962196927692a491a461a4a264a46264527691a9614251769461949164)) = box36647_2_gram315_run8 := by decide +kernel

private def box36647_2_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram315_run8.bind (run row36647Orientation.signs 8 0x425142962196927692a491a461a4a264))).map Grid.toRows)
private def box36647_2_gram315_run16 : Option (Grid 11) := box36647_2_gram315_run16Rows.map Grid.ofRows
private theorem box36647_2_gram315_run16_eq : (box36647_2_gram315_run8.bind (run row36647Orientation.signs 8 0x425142962196927692a491a461a4a264)) = box36647_2_gram315_run16 := by decide +kernel

private theorem box36647_2_gram315_run : box36647_2_gram314_left.bind (run row36647Orientation.signs 24 0x425142962196927692a491a461a4a264a46264527691a96142517694619491647154215461527451425121a661949154) = box36647_2_gram315_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x425142962196927692a491a461a4a264a46264527691a96142517694619491647154215461527451425121a661949154 box36647_2_gram315_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x425142962196927692a491a461a4a264a46264527691a9614251769461949164 box36647_2_gram315_run8_eq (box36647_2_gram315_run16_eq))

def box36647_2_gram315 : Tree 11 := .close 24 0x425142962196927692a491a461a4a264a46264527691a96142517694619491647154215461527451425121a661949154
private theorem box36647_2_gram315_checked : box36647_2_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram314_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram315_run (by decide +kernel)

private def box36647_2_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram314_right.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a691a46194a96491547154a45174519541))).map Grid.toRows)
private def box36647_2_gram316_run0 : Option (Grid 11) := box36647_2_gram316_run0Rows.map Grid.ofRows
private theorem box36647_2_gram316_run0_eq : (box36647_2_gram314_right.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a691a46194a96491547154a45174519541)) = box36647_2_gram316_run0 := by decide +kernel

private def box36647_2_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram316_run0.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a6))).map Grid.toRows)
private def box36647_2_gram316_run8 : Option (Grid 11) := box36647_2_gram316_run8Rows.map Grid.ofRows
private theorem box36647_2_gram316_run8_eq : (box36647_2_gram316_run0.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a6)) = box36647_2_gram316_run8 := by decide +kernel

private def box36647_2_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram316_run8.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120))).map Grid.toRows)
private def box36647_2_gram316_run16 : Option (Grid 11) := box36647_2_gram316_run16Rows.map Grid.ofRows
private theorem box36647_2_gram316_run16_eq : (box36647_2_gram316_run8.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120)) = box36647_2_gram316_run16 := by decide +kernel

private def box36647_2_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram316_run16.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a4))).map Grid.toRows)
private def box36647_2_gram316_run24 : Option (Grid 11) := box36647_2_gram316_run24Rows.map Grid.ofRows
private theorem box36647_2_gram316_run24_eq : (box36647_2_gram316_run16.bind (run row36647Orientation.signs 8 0x763263a17691639193613120321063a8319721a6716586a491a4)) = box36647_2_gram316_run24 := by decide +kernel

private def box36647_2_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram316_run24.bind (run row36647Orientation.signs 5 0x763263a1769163919361))).map Grid.toRows)
private def box36647_2_gram316_run32 : Option (Grid 11) := box36647_2_gram316_run32Rows.map Grid.ofRows
private theorem box36647_2_gram316_run32_eq : (box36647_2_gram316_run24.bind (run row36647Orientation.signs 5 0x763263a1769163919361)) = box36647_2_gram316_run32 := by decide +kernel

private theorem box36647_2_gram316_run : box36647_2_gram314_right.bind (run row36647Orientation.signs 37 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a691a46194a96491547154a45174519541) = box36647_2_gram316_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a691a46194a96491547154a45174519541 box36647_2_gram316_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a6 box36647_2_gram316_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120 box36647_2_gram316_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x763263a17691639193613120321063a8319721a6716586a491a4 box36647_2_gram316_run24_eq (box36647_2_gram316_run32_eq))))

def box36647_2_gram316 : Tree 11 := .close 37 0x763263a17691639193613120321063a8319721a6716586a491a461a4637293a17691a391a961a4613120321021a691a461a461946152a96121a691a46194a96491547154a45174519541
private theorem box36647_2_gram316_checked : box36647_2_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram314_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram316_run (by decide +kernel)

def box36647_2_gram314 : Tree 11 := .split 2 0x42a66152 4 5 (169684363381540) box36647_2_gram315 box36647_2_gram316
private theorem box36647_2_gram314_checked : box36647_2_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram310_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram314_run box36647_2_gram314_left_eq box36647_2_gram314_right_eq box36647_2_gram315_checked box36647_2_gram316_checked

def box36647_2_gram310 : Tree 11 := .split 1 0x6194 5 6 (40569534647557) box36647_2_gram311 box36647_2_gram314
private theorem box36647_2_gram310_checked : box36647_2_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram310_run box36647_2_gram310_left_eq box36647_2_gram310_right_eq box36647_2_gram311_checked box36647_2_gram314_checked

def box36647_2_gram294 : Tree 11 := .split 6 0x215091545041a45140519541 4 6 (-143861397634744) box36647_2_gram295 box36647_2_gram310
theorem box36647_2_gram294_checked : box36647_2_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram294_run box36647_2_gram294_left_eq box36647_2_gram294_right_eq box36647_2_gram295_checked box36647_2_gram310_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
