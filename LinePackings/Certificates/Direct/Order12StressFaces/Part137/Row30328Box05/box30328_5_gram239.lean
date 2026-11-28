module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram229_right.bind (run row30328Orientation.signs 3 0xb052a0522150))).map Grid.toRows)
private def box30328_5_gram239_run0 : Option (Grid 12) := box30328_5_gram239_run0Rows.map Grid.ofRows
private theorem box30328_5_gram239_run0_eq : (box30328_5_gram229_right.bind (run row30328Orientation.signs 3 0xb052a0522150)) = box30328_5_gram239_run0 := by decide +kernel

private theorem box30328_5_gram239_run : box30328_5_gram229_right.bind (run row30328Orientation.signs 3 0xb052a0522150) = box30328_5_gram239_run0 :=
  box30328_5_gram239_run0_eq

private def box30328_5_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram239_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram239_left : Option (Grid 12) := box30328_5_gram239_leftRows.map Grid.ofRows
private theorem box30328_5_gram239_left_eq : splitChild? row30328Orientation.signs box30328_5_gram239_run0 0 0 0 7 (134169114948800) false = box30328_5_gram239_left := by decide +kernel

private def box30328_5_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram239_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram239_right : Option (Grid 12) := box30328_5_gram239_rightRows.map Grid.ofRows
private theorem box30328_5_gram239_right_eq : splitChild? row30328Orientation.signs box30328_5_gram239_run0 0 0 0 7 (134169114948800) true = box30328_5_gram239_right := by decide +kernel

private def box30328_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram239_left.bind (run row30328Orientation.signs 3 0x6372327072a0))).map Grid.toRows)
private def box30328_5_gram240_run0 : Option (Grid 12) := box30328_5_gram240_run0Rows.map Grid.ofRows
private theorem box30328_5_gram240_run0_eq : (box30328_5_gram239_left.bind (run row30328Orientation.signs 3 0x6372327072a0)) = box30328_5_gram240_run0 := by decide +kernel

private theorem box30328_5_gram240_run : box30328_5_gram239_left.bind (run row30328Orientation.signs 3 0x6372327072a0) = box30328_5_gram240_run0 :=
  box30328_5_gram240_run0_eq

private def box30328_5_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram240_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram240_left : Option (Grid 12) := box30328_5_gram240_leftRows.map Grid.ofRows
private theorem box30328_5_gram240_left_eq : splitChild? row30328Orientation.signs box30328_5_gram240_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram240_left := by decide +kernel

private def box30328_5_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram240_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram240_right : Option (Grid 12) := box30328_5_gram240_rightRows.map Grid.ofRows
private theorem box30328_5_gram240_right_eq : splitChild? row30328Orientation.signs box30328_5_gram240_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram240_right := by decide +kernel

private def box30328_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram240_left.bind (run row30328Orientation.signs 32 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram241_run0 : Option (Grid 12) := box30328_5_gram241_run0Rows.map Grid.ofRows
private theorem box30328_5_gram241_run0_eq : (box30328_5_gram240_left.bind (run row30328Orientation.signs 32 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_5_gram241_run0 := by decide +kernel

private def box30328_5_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram241_run0.bind (run row30328Orientation.signs 32 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052))).map Grid.toRows)
private def box30328_5_gram241_run32 : Option (Grid 12) := box30328_5_gram241_run32Rows.map Grid.ofRows
private theorem box30328_5_gram241_run32_eq : (box30328_5_gram241_run0.bind (run row30328Orientation.signs 32 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052)) = box30328_5_gram241_run32 := by decide +kernel

private def box30328_5_gram241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram241_run32.bind (run row30328Orientation.signs 26 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5))).map Grid.toRows)
private def box30328_5_gram241_run64 : Option (Grid 12) := box30328_5_gram241_run64Rows.map Grid.ofRows
private theorem box30328_5_gram241_run64_eq : (box30328_5_gram241_run32.bind (run row30328Orientation.signs 26 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5)) = box30328_5_gram241_run64 := by decide +kernel

private theorem box30328_5_gram241_run : box30328_5_gram240_left.bind (run row30328Orientation.signs 90 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_5_gram241_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 box30328_5_gram241_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052 box30328_5_gram241_run32_eq (box30328_5_gram241_run64_eq))

private def box30328_5_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram241_run64 0 0 0 5 (145956960933885) false).map Grid.toRows)
private def box30328_5_gram241_left : Option (Grid 12) := box30328_5_gram241_leftRows.map Grid.ofRows
private theorem box30328_5_gram241_left_eq : splitChild? row30328Orientation.signs box30328_5_gram241_run64 0 0 0 5 (145956960933885) false = box30328_5_gram241_left := by decide +kernel

private def box30328_5_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram241_run64 0 0 0 5 (145956960933885) true).map Grid.toRows)
private def box30328_5_gram241_right : Option (Grid 12) := box30328_5_gram241_rightRows.map Grid.ofRows
private theorem box30328_5_gram241_right_eq : splitChild? row30328Orientation.signs box30328_5_gram241_run64 0 0 0 5 (145956960933885) true = box30328_5_gram241_right := by decide +kernel

private def box30328_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram241_left.bind (run row30328Orientation.signs 32 0x876376828672637287628732763263b882b6825386a0531032108073a8538753a672a3726072a8b072a053203120b3103210a8b753b7a0b580738753b052a051b3a031703150215082305310))).map Grid.toRows)
private def box30328_5_gram242_run0 : Option (Grid 12) := box30328_5_gram242_run0Rows.map Grid.ofRows
private theorem box30328_5_gram242_run0_eq : (box30328_5_gram241_left.bind (run row30328Orientation.signs 32 0x876376828672637287628732763263b882b6825386a0531032108073a8538753a672a3726072a8b072a053203120b3103210a8b753b7a0b580738753b052a051b3a031703150215082305310)) = box30328_5_gram242_run0 := by decide +kernel

private def box30328_5_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram242_run0.bind (run row30328Orientation.signs 6 0x876376828672637287628732))).map Grid.toRows)
private def box30328_5_gram242_run32 : Option (Grid 12) := box30328_5_gram242_run32Rows.map Grid.ofRows
private theorem box30328_5_gram242_run32_eq : (box30328_5_gram242_run0.bind (run row30328Orientation.signs 6 0x876376828672637287628732)) = box30328_5_gram242_run32 := by decide +kernel

private theorem box30328_5_gram242_run : box30328_5_gram241_left.bind (run row30328Orientation.signs 38 0x876376828672637287628732763263b882b6825386a0531032108073a8538753a672a3726072a8b072a053203120b3103210a8b753b7a0b580738753b052a051b3a031703150215082305310) = box30328_5_gram242_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x876376828672637287628732763263b882b6825386a0531032108073a8538753a672a3726072a8b072a053203120b3103210a8b753b7a0b580738753b052a051b3a031703150215082305310 box30328_5_gram242_run0_eq (box30328_5_gram242_run32_eq)

def box30328_5_gram242 : Tree 12 := .close 38 0x876376828672637287628732763263b882b6825386a0531032108073a8538753a672a3726072a8b072a053203120b3103210a8b753b7a0b580738753b052a051b3a031703150215082305310
private theorem box30328_5_gram242_checked : box30328_5_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram241_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram242_run (by decide +kernel)

private def box30328_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram241_right.bind (run row30328Orientation.signs 32 0x80738762805282b686a072a08073a8538753a2538253a672a3726052a051a8b065b0a1b06520a8b753b7a0b5b07380738753a253a372b0526052a05165b0a1b0b3a0b2a072a082305310321053b7a0b5b07380738753b0526052a051b3a03170215071305310))).map Grid.toRows)
private def box30328_5_gram243_run0 : Option (Grid 12) := box30328_5_gram243_run0Rows.map Grid.ofRows
private theorem box30328_5_gram243_run0_eq : (box30328_5_gram241_right.bind (run row30328Orientation.signs 32 0x80738762805282b686a072a08073a8538753a2538253a672a3726052a051a8b065b0a1b06520a8b753b7a0b5b07380738753a253a372b0526052a05165b0a1b0b3a0b2a072a082305310321053b7a0b5b07380738753b0526052a051b3a03170215071305310)) = box30328_5_gram243_run0 := by decide +kernel

private def box30328_5_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram243_run0.bind (run row30328Orientation.signs 19 0x80738762805282b686a072a08073a8538753a2538253a672a3726052a051a8b065b0a1b06520))).map Grid.toRows)
private def box30328_5_gram243_run32 : Option (Grid 12) := box30328_5_gram243_run32Rows.map Grid.ofRows
private theorem box30328_5_gram243_run32_eq : (box30328_5_gram243_run0.bind (run row30328Orientation.signs 19 0x80738762805282b686a072a08073a8538753a2538253a672a3726052a051a8b065b0a1b06520)) = box30328_5_gram243_run32 := by decide +kernel

private theorem box30328_5_gram243_run : box30328_5_gram241_right.bind (run row30328Orientation.signs 51 0x80738762805282b686a072a08073a8538753a2538253a672a3726052a051a8b065b0a1b06520a8b753b7a0b5b07380738753a253a372b0526052a05165b0a1b0b3a0b2a072a082305310321053b7a0b5b07380738753b0526052a051b3a03170215071305310) = box30328_5_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x80738762805282b686a072a08073a8538753a2538253a672a3726052a051a8b065b0a1b06520a8b753b7a0b5b07380738753a253a372b0526052a05165b0a1b0b3a0b2a072a082305310321053b7a0b5b07380738753b0526052a051b3a03170215071305310 box30328_5_gram243_run0_eq (box30328_5_gram243_run32_eq)

def box30328_5_gram243 : Tree 12 := .close 51 0x80738762805282b686a072a08073a8538753a2538253a672a3726052a051a8b065b0a1b06520a8b753b7a0b5b07380738753a253a372b0526052a05165b0a1b0b3a0b2a072a082305310321053b7a0b5b07380738753b0526052a051b3a03170215071305310
private theorem box30328_5_gram243_checked : box30328_5_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram243_run (by decide +kernel)

def box30328_5_gram241 : Tree 12 := .split 90 0x53b7a3723172b052a051a1b0b3a0b2a072a032a07130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b3a032a0a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (145956960933885) box30328_5_gram242 box30328_5_gram243
private theorem box30328_5_gram241_checked : box30328_5_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram240_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram241_run box30328_5_gram241_left_eq box30328_5_gram241_right_eq box30328_5_gram242_checked box30328_5_gram243_checked

private def box30328_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram240_right.bind (run row30328Orientation.signs 17 0x63b8b2a7b37672a063b8b376a0b5867063708073605265b765a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_5_gram244_run0 : Option (Grid 12) := box30328_5_gram244_run0Rows.map Grid.ofRows
private theorem box30328_5_gram244_run0_eq : (box30328_5_gram240_right.bind (run row30328Orientation.signs 17 0x63b8b2a7b37672a063b8b376a0b5867063708073605265b765a7b3a7b0a787b5ba75)) = box30328_5_gram244_run0 := by decide +kernel

private theorem box30328_5_gram244_run : box30328_5_gram240_right.bind (run row30328Orientation.signs 17 0x63b8b2a7b37672a063b8b376a0b5867063708073605265b765a7b3a7b0a787b5ba75) = box30328_5_gram244_run0 :=
  box30328_5_gram244_run0_eq

private def box30328_5_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram244_run0 0 0 0 5 (145956960933885) false).map Grid.toRows)
private def box30328_5_gram244_left : Option (Grid 12) := box30328_5_gram244_leftRows.map Grid.ofRows
private theorem box30328_5_gram244_left_eq : splitChild? row30328Orientation.signs box30328_5_gram244_run0 0 0 0 5 (145956960933885) false = box30328_5_gram244_left := by decide +kernel

private def box30328_5_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram244_run0 0 0 0 5 (145956960933885) true).map Grid.toRows)
private def box30328_5_gram244_right : Option (Grid 12) := box30328_5_gram244_rightRows.map Grid.ofRows
private theorem box30328_5_gram244_right_eq : splitChild? row30328Orientation.signs box30328_5_gram244_run0 0 0 0 5 (145956960933885) true = box30328_5_gram244_right := by decide +kernel

private def box30328_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram244_left.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a0531063b8a3b753b7a0b782b6a2b572b53172b052a051a1b0b3a072a0b210a3b7a0b771a5b073b052a051b3a0b2a032a08230a1203120a3b7a0b7b376b05232707120b21063b886502150))).map Grid.toRows)
private def box30328_5_gram245_run0 : Option (Grid 12) := box30328_5_gram245_run0Rows.map Grid.ofRows
private theorem box30328_5_gram245_run0_eq : (box30328_5_gram244_left.bind (run row30328Orientation.signs 32 0x82656583865382536372653272a032a0531063b8a3b753b7a0b782b6a2b572b53172b052a051a1b0b3a072a0b210a3b7a0b771a5b073b052a051b3a0b2a032a08230a1203120a3b7a0b7b376b05232707120b21063b886502150)) = box30328_5_gram245_run0 := by decide +kernel

private def box30328_5_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram245_run0.bind (run row30328Orientation.signs 13 0x82656583865382536372653272a032a0531063b8a3b753b7a0b7))).map Grid.toRows)
private def box30328_5_gram245_run32 : Option (Grid 12) := box30328_5_gram245_run32Rows.map Grid.ofRows
private theorem box30328_5_gram245_run32_eq : (box30328_5_gram245_run0.bind (run row30328Orientation.signs 13 0x82656583865382536372653272a032a0531063b8a3b753b7a0b7)) = box30328_5_gram245_run32 := by decide +kernel

private theorem box30328_5_gram245_run : box30328_5_gram244_left.bind (run row30328Orientation.signs 45 0x82656583865382536372653272a032a0531063b8a3b753b7a0b782b6a2b572b53172b052a051a1b0b3a072a0b210a3b7a0b771a5b073b052a051b3a0b2a032a08230a1203120a3b7a0b7b376b05232707120b21063b886502150) = box30328_5_gram245_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x82656583865382536372653272a032a0531063b8a3b753b7a0b782b6a2b572b53172b052a051a1b0b3a072a0b210a3b7a0b771a5b073b052a051b3a0b2a032a08230a1203120a3b7a0b7b376b05232707120b21063b886502150 box30328_5_gram245_run0_eq (box30328_5_gram245_run32_eq)

def box30328_5_gram245 : Tree 12 := .close 45 0x82656583865382536372653272a032a0531063b8a3b753b7a0b782b6a2b572b53172b052a051a1b0b3a072a0b210a3b7a0b771a5b073b052a051b3a0b2a032a08230a1203120a3b7a0b7b376b05232707120b21063b886502150
private theorem box30328_5_gram245_checked : box30328_5_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram244_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram245_run (by decide +kernel)

private def box30328_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram244_right.bind (run row30328Orientation.signs 32 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a0637063b8a3b7b376a0b571a5a172b0526052b2a072a08670637065207120a0b571a5a152b05260522150))).map Grid.toRows)
private def box30328_5_gram246_run0 : Option (Grid 12) := box30328_5_gram246_run0Rows.map Grid.ofRows
private theorem box30328_5_gram246_run0_eq : (box30328_5_gram244_right.bind (run row30328Orientation.signs 32 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a0637063b8a3b7b376a0b571a5a172b0526052b2a072a08670637065207120a0b571a5a152b05260522150)) = box30328_5_gram246_run0 := by decide +kernel

private def box30328_5_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram246_run0.bind (run row30328Orientation.signs 32 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376))).map Grid.toRows)
private def box30328_5_gram246_run32 : Option (Grid 12) := box30328_5_gram246_run32Rows.map Grid.ofRows
private theorem box30328_5_gram246_run32_eq : (box30328_5_gram246_run0.bind (run row30328Orientation.signs 32 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376)) = box30328_5_gram246_run32 := by decide +kernel

private def box30328_5_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram246_run32.bind (run row30328Orientation.signs 30 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a1723172))).map Grid.toRows)
private def box30328_5_gram246_run64 : Option (Grid 12) := box30328_5_gram246_run64Rows.map Grid.ofRows
private theorem box30328_5_gram246_run64_eq : (box30328_5_gram246_run32.bind (run row30328Orientation.signs 30 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a1723172)) = box30328_5_gram246_run64 := by decide +kernel

private theorem box30328_5_gram246_run : box30328_5_gram244_right.bind (run row30328Orientation.signs 94 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a0637063b8a3b7b376a0b571a5a172b0526052b2a072a08670637065207120a0b571a5a152b05260522150) = box30328_5_gram246_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a0637063b8a3b7b376a0b571a5a172b0526052b2a072a08670637065207120a0b571a5a152b05260522150 box30328_5_gram246_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376 box30328_5_gram246_run32_eq (box30328_5_gram246_run64_eq))

def box30328_5_gram246 : Tree 12 := .close 94 0x7653538232a08250652063b8a3b753b7b38782b6a2b5a0b586758765b0736073b0528052b271873071306520531063b882b6b37671a56073a17231728052605272a032a086706370825087307130652063b882b6b376a0b571a58673b0736073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a0637063b8a3b7b376a0b571a5a172b0526052b2a072a08670637065207120a0b571a5a152b05260522150
private theorem box30328_5_gram246_checked : box30328_5_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram244_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram246_run (by decide +kernel)

def box30328_5_gram244 : Tree 12 := .split 17 0x63b8b2a7b37672a063b8b376a0b5867063708073605265b765a7b3a7b0a787b5ba75 0 5 (145956960933885) box30328_5_gram245 box30328_5_gram246
private theorem box30328_5_gram244_checked : box30328_5_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram244_run box30328_5_gram244_left_eq box30328_5_gram244_right_eq box30328_5_gram245_checked box30328_5_gram246_checked

def box30328_5_gram240 : Tree 12 := .split 3 0x6372327072a0 5 7 (-136654405605973) box30328_5_gram241 box30328_5_gram244
private theorem box30328_5_gram240_checked : box30328_5_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram239_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram240_run box30328_5_gram240_left_eq box30328_5_gram240_right_eq box30328_5_gram241_checked box30328_5_gram244_checked

private def box30328_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram239_right.bind (run row30328Orientation.signs 32 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a032707130712031a2a372a172a07272a03270713031a2a372a07272a0327071206372a07272a0a120a0b5b0a5a073807332707230))).map Grid.toRows)
private def box30328_5_gram247_run0 : Option (Grid 12) := box30328_5_gram247_run0Rows.map Grid.ofRows
private theorem box30328_5_gram247_run0_eq : (box30328_5_gram239_right.bind (run row30328Orientation.signs 32 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a032707130712031a2a372a172a07272a03270713031a2a372a07272a0327071206372a07272a0a120a0b5b0a5a073807332707230)) = box30328_5_gram247_run0 := by decide +kernel

private def box30328_5_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram247_run0.bind (run row30328Orientation.signs 32 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5))).map Grid.toRows)
private def box30328_5_gram247_run32 : Option (Grid 12) := box30328_5_gram247_run32Rows.map Grid.ofRows
private theorem box30328_5_gram247_run32_eq : (box30328_5_gram247_run0.bind (run row30328Orientation.signs 32 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5)) = box30328_5_gram247_run32 := by decide +kernel

private def box30328_5_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram247_run32.bind (run row30328Orientation.signs 24 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5))).map Grid.toRows)
private def box30328_5_gram247_run64 : Option (Grid 12) := box30328_5_gram247_run64Rows.map Grid.ofRows
private theorem box30328_5_gram247_run64_eq : (box30328_5_gram247_run32.bind (run row30328Orientation.signs 24 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5)) = box30328_5_gram247_run64 := by decide +kernel

private theorem box30328_5_gram247_run : box30328_5_gram239_right.bind (run row30328Orientation.signs 88 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a032707130712031a2a372a172a07272a03270713031a2a372a07272a0327071206372a07272a0a120a0b5b0a5a073807332707230) = box30328_5_gram247_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a032707130712031a2a372a172a07272a03270713031a2a372a07272a0327071206372a07272a0a120a0b5b0a5a073807332707230 box30328_5_gram247_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5 box30328_5_gram247_run32_eq (box30328_5_gram247_run64_eq))

private def box30328_5_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram247_run64 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram247_left : Option (Grid 12) := box30328_5_gram247_leftRows.map Grid.ofRows
private theorem box30328_5_gram247_left_eq : splitChild? row30328Orientation.signs box30328_5_gram247_run64 0 0 5 7 (-136654405605973) false = box30328_5_gram247_left := by decide +kernel

private def box30328_5_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram247_run64 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram247_right : Option (Grid 12) := box30328_5_gram247_rightRows.map Grid.ofRows
private theorem box30328_5_gram247_right_eq : splitChild? row30328Orientation.signs box30328_5_gram247_run64 0 0 5 7 (-136654405605973) true = box30328_5_gram247_right := by decide +kernel

private def box30328_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram247_left.bind (run row30328Orientation.signs 32 0x32a77286827676858765658382535382a3728732653286b086a065a063a032a08730531063b853b782b680b6a0b5a8538253a3723172b052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a265723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310))).map Grid.toRows)
private def box30328_5_gram248_run0 : Option (Grid 12) := box30328_5_gram248_run0Rows.map Grid.ofRows
private theorem box30328_5_gram248_run0_eq : (box30328_5_gram247_left.bind (run row30328Orientation.signs 32 0x32a77286827676858765658382535382a3728732653286b086a065a063a032a08730531063b853b782b680b6a0b5a8538253a3723172b052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a265723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310)) = box30328_5_gram248_run0 := by decide +kernel

private def box30328_5_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram248_run0.bind (run row30328Orientation.signs 30 0x32a77286827676858765658382535382a3728732653286b086a065a063a032a08730531063b853b782b680b6a0b5a8538253a3723172b052a8b0a6b0))).map Grid.toRows)
private def box30328_5_gram248_run32 : Option (Grid 12) := box30328_5_gram248_run32Rows.map Grid.ofRows
private theorem box30328_5_gram248_run32_eq : (box30328_5_gram248_run0.bind (run row30328Orientation.signs 30 0x32a77286827676858765658382535382a3728732653286b086a065a063a032a08730531063b853b782b680b6a0b5a8538253a3723172b052a8b0a6b0)) = box30328_5_gram248_run32 := by decide +kernel

private theorem box30328_5_gram248_run : box30328_5_gram247_left.bind (run row30328Orientation.signs 62 0x32a77286827676858765658382535382a3728732653286b086a065a063a032a08730531063b853b782b680b6a0b5a8538253a3723172b052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a265723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310) = box30328_5_gram248_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x32a77286827676858765658382535382a3728732653286b086a065a063a032a08730531063b853b782b680b6a0b5a8538253a3723172b052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a265723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310 box30328_5_gram248_run0_eq (box30328_5_gram248_run32_eq)

def box30328_5_gram248 : Tree 12 := .close 62 0x32a77286827676858765658382535382a3728732653286b086a065a063a032a08730531063b853b782b680b6a0b5a8538253a3723172b052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a265723172b052605286a0b2a072a032a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310
private theorem box30328_5_gram248_checked : box30328_5_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram248_run (by decide +kernel)

private def box30328_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram247_right.bind (run row30328Orientation.signs 32 0x538663856583865363727632653272a05310321063b853b731b7a0b5b3a5b1a571a5a175b073a372a172b052b27186a072a0713053103210b3a5b1a571a58073a672a1723172a0726052a8b072a032a071305310a8b765a7b3a787b571a5b0a5ba756572a372a1723172a072b052b2717130))).map Grid.toRows)
private def box30328_5_gram249_run0 : Option (Grid 12) := box30328_5_gram249_run0Rows.map Grid.ofRows
private theorem box30328_5_gram249_run0_eq : (box30328_5_gram247_right.bind (run row30328Orientation.signs 32 0x538663856583865363727632653272a05310321063b853b731b7a0b5b3a5b1a571a5a175b073a372a172b052b27186a072a0713053103210b3a5b1a571a58073a672a1723172a0726052a8b072a032a071305310a8b765a7b3a787b571a5b0a5ba756572a372a1723172a072b052b2717130)) = box30328_5_gram249_run0 := by decide +kernel

private def box30328_5_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram249_run0.bind (run row30328Orientation.signs 25 0x538663856583865363727632653272a05310321063b853b731b7a0b5b3a5b1a571a5a175b073a372a172b052b27186a072a0))).map Grid.toRows)
private def box30328_5_gram249_run32 : Option (Grid 12) := box30328_5_gram249_run32Rows.map Grid.ofRows
private theorem box30328_5_gram249_run32_eq : (box30328_5_gram249_run0.bind (run row30328Orientation.signs 25 0x538663856583865363727632653272a05310321063b853b731b7a0b5b3a5b1a571a5a175b073a372a172b052b27186a072a0)) = box30328_5_gram249_run32 := by decide +kernel

private theorem box30328_5_gram249_run : box30328_5_gram247_right.bind (run row30328Orientation.signs 57 0x538663856583865363727632653272a05310321063b853b731b7a0b5b3a5b1a571a5a175b073a372a172b052b27186a072a0713053103210b3a5b1a571a58073a672a1723172a0726052a8b072a032a071305310a8b765a7b3a787b571a5b0a5ba756572a372a1723172a072b052b2717130) = box30328_5_gram249_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x538663856583865363727632653272a05310321063b853b731b7a0b5b3a5b1a571a5a175b073a372a172b052b27186a072a0713053103210b3a5b1a571a58073a672a1723172a0726052a8b072a032a071305310a8b765a7b3a787b571a5b0a5ba756572a372a1723172a072b052b2717130 box30328_5_gram249_run0_eq (box30328_5_gram249_run32_eq)

def box30328_5_gram249 : Tree 12 := .close 57 0x538663856583865363727632653272a05310321063b853b731b7a0b5b3a5b1a571a5a175b073a372a172b052b27186a072a0713053103210b3a5b1a571a58073a672a1723172a0726052a8b072a032a071305310a8b765a7b3a787b571a5b0a5ba756572a372a1723172a072b052b2717130
private theorem box30328_5_gram249_checked : box30328_5_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram247_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram249_run (by decide +kernel)

def box30328_5_gram247 : Tree 12 := .split 88 0x53a771a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a032707130712031a2a372a172a07272a03270713031a2a372a07272a0327071206372a07272a0a120a0b5b0a5a073807332707230 5 7 (-136654405605973) box30328_5_gram248 box30328_5_gram249
private theorem box30328_5_gram247_checked : box30328_5_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram239_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram247_run box30328_5_gram247_left_eq box30328_5_gram247_right_eq box30328_5_gram248_checked box30328_5_gram249_checked

def box30328_5_gram239 : Tree 12 := .split 3 0xb052a0522150 0 7 (134169114948800) box30328_5_gram240 box30328_5_gram247
theorem box30328_5_gram239_checked : box30328_5_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram229_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram239_run box30328_5_gram239_left_eq box30328_5_gram239_right_eq box30328_5_gram240_checked box30328_5_gram247_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
