module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_30_gram422_run : box30328_30_gram378_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram378_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram378_right

private def box30328_30_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram378_right 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram422_left : Option (Grid 12) := box30328_30_gram422_leftRows.map Grid.ofRows
private theorem box30328_30_gram422_left_eq : splitChild? row30328Orientation.signs box30328_30_gram378_right 0 0 5 7 (-189682446628139) false = box30328_30_gram422_left := by decide +kernel

private def box30328_30_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram378_right 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram422_right : Option (Grid 12) := box30328_30_gram422_rightRows.map Grid.ofRows
private theorem box30328_30_gram422_right_eq : splitChild? row30328Orientation.signs box30328_30_gram378_right 0 0 5 7 (-189682446628139) true = box30328_30_gram422_right := by decide +kernel

private def box30328_30_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram422_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram423_run0 : Option (Grid 12) := box30328_30_gram423_run0Rows.map Grid.ofRows
private theorem box30328_30_gram423_run0_eq : (box30328_30_gram422_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram423_run0 := by decide +kernel

private theorem box30328_30_gram423_run : box30328_30_gram422_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram423_run0 :=
  box30328_30_gram423_run0_eq

def box30328_30_gram423 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram423_checked : box30328_30_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram422_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram423_run (by decide +kernel)

private def box30328_30_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram422_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram424_run0 : Option (Grid 12) := box30328_30_gram424_run0Rows.map Grid.ofRows
private theorem box30328_30_gram424_run0_eq : (box30328_30_gram422_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_30_gram424_run0 := by decide +kernel

private def box30328_30_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram424_run0.bind (run row30328Orientation.signs 1 0xa051))).map Grid.toRows)
private def box30328_30_gram424_run32 : Option (Grid 12) := box30328_30_gram424_run32Rows.map Grid.ofRows
private theorem box30328_30_gram424_run32_eq : (box30328_30_gram424_run0.bind (run row30328Orientation.signs 1 0xa051)) = box30328_30_gram424_run32 := by decide +kernel

private theorem box30328_30_gram424_run : box30328_30_gram422_right.bind (run row30328Orientation.signs 33 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_30_gram424_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_30_gram424_run0_eq (box30328_30_gram424_run32_eq)

private def box30328_30_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram424_run32 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram424_left : Option (Grid 12) := box30328_30_gram424_leftRows.map Grid.ofRows
private theorem box30328_30_gram424_left_eq : splitChild? row30328Orientation.signs box30328_30_gram424_run32 0 0 0 7 (108467895340888) false = box30328_30_gram424_left := by decide +kernel

private def box30328_30_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram424_run32 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram424_right : Option (Grid 12) := box30328_30_gram424_rightRows.map Grid.ofRows
private theorem box30328_30_gram424_right_eq : splitChild? row30328Orientation.signs box30328_30_gram424_run32 0 0 0 7 (108467895340888) true = box30328_30_gram424_right := by decide +kernel

private def box30328_30_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram424_left.bind (run row30328Orientation.signs 8 0xa1b0b2a0a0b5b0a5b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_30_gram425_run0 : Option (Grid 12) := box30328_30_gram425_run0Rows.map Grid.ofRows
private theorem box30328_30_gram425_run0_eq : (box30328_30_gram424_left.bind (run row30328Orientation.signs 8 0xa1b0b2a0a0b5b0a5b052a051a1b0b2a0)) = box30328_30_gram425_run0 := by decide +kernel

private theorem box30328_30_gram425_run : box30328_30_gram424_left.bind (run row30328Orientation.signs 8 0xa1b0b2a0a0b5b0a5b052a051a1b0b2a0) = box30328_30_gram425_run0 :=
  box30328_30_gram425_run0_eq

private def box30328_30_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram425_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram425_left : Option (Grid 12) := box30328_30_gram425_leftRows.map Grid.ofRows
private theorem box30328_30_gram425_left_eq : splitChild? row30328Orientation.signs box30328_30_gram425_run0 0 0 0 5 (153377337276481) false = box30328_30_gram425_left := by decide +kernel

private def box30328_30_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram425_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram425_right : Option (Grid 12) := box30328_30_gram425_rightRows.map Grid.ofRows
private theorem box30328_30_gram425_right_eq : splitChild? row30328Orientation.signs box30328_30_gram425_run0 0 0 0 5 (153377337276481) true = box30328_30_gram425_right := by decide +kernel

private def box30328_30_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram425_left.bind (run row30328Orientation.signs 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150))).map Grid.toRows)
private def box30328_30_gram426_run0 : Option (Grid 12) := box30328_30_gram426_run0Rows.map Grid.ofRows
private theorem box30328_30_gram426_run0_eq : (box30328_30_gram425_left.bind (run row30328Orientation.signs 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150)) = box30328_30_gram426_run0 := by decide +kernel

private theorem box30328_30_gram426_run : box30328_30_gram425_left.bind (run row30328Orientation.signs 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150) = box30328_30_gram426_run0 :=
  box30328_30_gram426_run0_eq

private def box30328_30_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram426_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram426_left : Option (Grid 12) := box30328_30_gram426_leftRows.map Grid.ofRows
private theorem box30328_30_gram426_left_eq : splitChild? row30328Orientation.signs box30328_30_gram426_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram426_left := by decide +kernel

private def box30328_30_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram426_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram426_right : Option (Grid 12) := box30328_30_gram426_rightRows.map Grid.ofRows
private theorem box30328_30_gram426_right_eq : splitChild? row30328Orientation.signs box30328_30_gram426_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram426_right := by decide +kernel

private def box30328_30_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram426_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram427_run0 : Option (Grid 12) := box30328_30_gram427_run0Rows.map Grid.ofRows
private theorem box30328_30_gram427_run0_eq : (box30328_30_gram426_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram427_run0 := by decide +kernel

private theorem box30328_30_gram427_run : box30328_30_gram426_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram427_run0 :=
  box30328_30_gram427_run0_eq

def box30328_30_gram427 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram427_checked : box30328_30_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram426_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram427_run (by decide +kernel)

private def box30328_30_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram426_right.bind (run row30328Orientation.signs 32 0x6520658787656073605265326370873063b8658787658073607387538653538280528732653263b882b68653653263b88673875382536572637282305310321063b886a031708073a8538753a672317271b072a032a0a3b753b7a2b5b1a56072a1b0b2a072a0b370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram428_run0 : Option (Grid 12) := box30328_30_gram428_run0Rows.map Grid.ofRows
private theorem box30328_30_gram428_run0_eq : (box30328_30_gram426_right.bind (run row30328Orientation.signs 32 0x6520658787656073605265326370873063b8658787658073607387538653538280528732653263b882b68653653263b88673875382536572637282305310321063b886a031708073a8538753a672317271b072a032a0a3b753b7a2b5b1a56072a1b0b2a072a0b370a8b572b5a0b571a5b0a5ba75)) = box30328_30_gram428_run0 := by decide +kernel

private def box30328_30_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram428_run0.bind (run row30328Orientation.signs 26 0x6520658787656073605265326370873063b8658787658073607387538653538280528732653263b882b68653653263b886738753))).map Grid.toRows)
private def box30328_30_gram428_run32 : Option (Grid 12) := box30328_30_gram428_run32Rows.map Grid.ofRows
private theorem box30328_30_gram428_run32_eq : (box30328_30_gram428_run0.bind (run row30328Orientation.signs 26 0x6520658787656073605265326370873063b8658787658073607387538653538280528732653263b882b68653653263b886738753)) = box30328_30_gram428_run32 := by decide +kernel

private theorem box30328_30_gram428_run : box30328_30_gram426_right.bind (run row30328Orientation.signs 58 0x6520658787656073605265326370873063b8658787658073607387538653538280528732653263b882b68653653263b88673875382536572637282305310321063b886a031708073a8538753a672317271b072a032a0a3b753b7a2b5b1a56072a1b0b2a072a0b370a8b572b5a0b571a5b0a5ba75) = box30328_30_gram428_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x6520658787656073605265326370873063b8658787658073607387538653538280528732653263b882b68653653263b88673875382536572637282305310321063b886a031708073a8538753a672317271b072a032a0a3b753b7a2b5b1a56072a1b0b2a072a0b370a8b572b5a0b571a5b0a5ba75 box30328_30_gram428_run0_eq (box30328_30_gram428_run32_eq)

def box30328_30_gram428 : Tree 12 := .close 58 0x6520658787656073605265326370873063b8658787658073607387538653538280528732653263b882b68653653263b88673875382536572637282305310321063b886a031708073a8538753a672317271b072a032a0a3b753b7a2b5b1a56072a1b0b2a072a0b370a8b572b5a0b571a5b0a5ba75
private theorem box30328_30_gram428_checked : box30328_30_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram426_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram428_run (by decide +kernel)

def box30328_30_gram426 : Tree 12 := .split 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150 5 7 (-179766600094222) box30328_30_gram427 box30328_30_gram428
private theorem box30328_30_gram426_checked : box30328_30_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram425_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram426_run box30328_30_gram426_left_eq box30328_30_gram426_right_eq box30328_30_gram427_checked box30328_30_gram428_checked

private def box30328_30_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram425_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram429_run0 : Option (Grid 12) := box30328_30_gram429_run0Rows.map Grid.ofRows
private theorem box30328_30_gram429_run0_eq : (box30328_30_gram425_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram429_run0 := by decide +kernel

private theorem box30328_30_gram429_run : box30328_30_gram425_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram429_run0 :=
  box30328_30_gram429_run0_eq

def box30328_30_gram429 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram429_checked : box30328_30_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram425_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram429_run (by decide +kernel)

def box30328_30_gram425 : Tree 12 := .split 8 0xa1b0b2a0a0b5b0a5b052a051a1b0b2a0 0 5 (153377337276481) box30328_30_gram426 box30328_30_gram429
private theorem box30328_30_gram425_checked : box30328_30_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram424_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram425_run box30328_30_gram425_left_eq box30328_30_gram425_right_eq box30328_30_gram426_checked box30328_30_gram429_checked

private def box30328_30_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram424_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram430_run0 : Option (Grid 12) := box30328_30_gram430_run0Rows.map Grid.ofRows
private theorem box30328_30_gram430_run0_eq : (box30328_30_gram424_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram430_run0 := by decide +kernel

private theorem box30328_30_gram430_run : box30328_30_gram424_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram430_run0 :=
  box30328_30_gram430_run0_eq

def box30328_30_gram430 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram430_checked : box30328_30_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram424_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram430_run (by decide +kernel)

def box30328_30_gram424 : Tree 12 := .split 33 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 7 (108467895340888) box30328_30_gram425 box30328_30_gram430
private theorem box30328_30_gram424_checked : box30328_30_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram422_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram424_run box30328_30_gram424_left_eq box30328_30_gram424_right_eq box30328_30_gram425_checked box30328_30_gram430_checked

def box30328_30_gram422 : Tree 12 := .split 0 0x0 5 7 (-189682446628139) box30328_30_gram423 box30328_30_gram424
theorem box30328_30_gram422_checked : box30328_30_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram378_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram422_run box30328_30_gram422_left_eq box30328_30_gram422_right_eq box30328_30_gram423_checked box30328_30_gram424_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
