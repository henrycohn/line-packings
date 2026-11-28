module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1157_right.bind (run row17503Orientation.signs 3 0x91a4a341a031))).map Grid.toRows)
private def box17503_6_gram1197_run0 : Option (Grid 11) := box17503_6_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1197_run0_eq : (box17503_6_gram1157_right.bind (run row17503Orientation.signs 3 0x91a4a341a031)) = box17503_6_gram1197_run0 := by decide +kernel

private theorem box17503_6_gram1197_run : box17503_6_gram1157_right.bind (run row17503Orientation.signs 3 0x91a4a341a031) = box17503_6_gram1197_run0 :=
  box17503_6_gram1197_run0_eq

private def box17503_6_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1197_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram1197_left : Option (Grid 11) := box17503_6_gram1197_leftRows.map Grid.ofRows
private theorem box17503_6_gram1197_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1197_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram1197_left := by decide +kernel

private def box17503_6_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1197_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram1197_right : Option (Grid 11) := box17503_6_gram1197_rightRows.map Grid.ofRows
private theorem box17503_6_gram1197_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1197_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram1197_right := by decide +kernel

private def box17503_6_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1197_left.bind (run row17503Orientation.signs 8 0x91a4a94191a4a941503153a8519891a451a495a39381a941a31053a891a891a440a1a981a081))).map Grid.toRows)
private def box17503_6_gram1198_run0 : Option (Grid 11) := box17503_6_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1198_run0_eq : (box17503_6_gram1197_left.bind (run row17503Orientation.signs 8 0x91a4a94191a4a941503153a8519891a451a495a39381a941a31053a891a891a440a1a981a081)) = box17503_6_gram1198_run0 := by decide +kernel

private def box17503_6_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1198_run0.bind (run row17503Orientation.signs 8 0x91a4a94191a4a941503153a8519891a451a495a39381))).map Grid.toRows)
private def box17503_6_gram1198_run8 : Option (Grid 11) := box17503_6_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1198_run8_eq : (box17503_6_gram1198_run0.bind (run row17503Orientation.signs 8 0x91a4a94191a4a941503153a8519891a451a495a39381)) = box17503_6_gram1198_run8 := by decide +kernel

private def box17503_6_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1198_run8.bind (run row17503Orientation.signs 3 0x91a4a94191a4))).map Grid.toRows)
private def box17503_6_gram1198_run16 : Option (Grid 11) := box17503_6_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1198_run16_eq : (box17503_6_gram1198_run8.bind (run row17503Orientation.signs 3 0x91a4a94191a4)) = box17503_6_gram1198_run16 := by decide +kernel

private theorem box17503_6_gram1198_run : box17503_6_gram1197_left.bind (run row17503Orientation.signs 19 0x91a4a94191a4a941503153a8519891a451a495a39381a941a31053a891a891a440a1a981a081) = box17503_6_gram1198_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a4a94191a4a941503153a8519891a451a495a39381a941a31053a891a891a440a1a981a081 box17503_6_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4a94191a4a941503153a8519891a451a495a39381 box17503_6_gram1198_run8_eq (box17503_6_gram1198_run16_eq))

private def box17503_6_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1198_run16 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1198_left : Option (Grid 11) := box17503_6_gram1198_leftRows.map Grid.ofRows
private theorem box17503_6_gram1198_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1198_run16 0 0 1 8 (172583114980650) false = box17503_6_gram1198_left := by decide +kernel

private def box17503_6_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1198_run16 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1198_right : Option (Grid 11) := box17503_6_gram1198_rightRows.map Grid.ofRows
private theorem box17503_6_gram1198_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1198_run16 0 0 1 8 (172583114980650) true = box17503_6_gram1198_right := by decide +kernel

private def box17503_6_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1198_left.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7718387a184a154a184919381a0818031))).map Grid.toRows)
private def box17503_6_gram1199_run0 : Option (Grid 11) := box17503_6_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1199_run0_eq : (box17503_6_gram1198_left.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7718387a184a154a184919381a0818031)) = box17503_6_gram1199_run0 := by decide +kernel

private def box17503_6_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1199_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7))).map Grid.toRows)
private def box17503_6_gram1199_run8 : Option (Grid 11) := box17503_6_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1199_run8_eq : (box17503_6_gram1199_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7)) = box17503_6_gram1199_run8 := by decide +kernel

private def box17503_6_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1199_run8.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946084648032108671215051a4619454a342516480))).map Grid.toRows)
private def box17503_6_gram1199_run16 : Option (Grid 11) := box17503_6_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1199_run16_eq : (box17503_6_gram1199_run8.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946084648032108671215051a4619454a342516480)) = box17503_6_gram1199_run16 := by decide +kernel

private def box17503_6_gram1199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1199_run16.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619460846480))).map Grid.toRows)
private def box17503_6_gram1199_run24 : Option (Grid 11) := box17503_6_gram1199_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1199_run24_eq : (box17503_6_gram1199_run16.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619460846480)) = box17503_6_gram1199_run24 := by decide +kernel

private def box17503_6_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1199_run24.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_6_gram1199_run32 : Option (Grid 11) := box17503_6_gram1199_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1199_run32_eq : (box17503_6_gram1199_run24.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_6_gram1199_run32 := by decide +kernel

private theorem box17503_6_gram1199_run : box17503_6_gram1198_left.bind (run row17503Orientation.signs 34 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7718387a184a154a184919381a0818031) = box17503_6_gram1199_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7718387a184a154a184919381a0818031 box17503_6_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7 box17503_6_gram1199_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x867161946480867161946480867161946084648032108671215051a4619454a342516480 box17503_6_gram1199_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8671619464808671619464808671619460846480 box17503_6_gram1199_run24_eq (box17503_6_gram1199_run32_eq))))

private def box17503_6_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1199_run32 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1199_left : Option (Grid 11) := box17503_6_gram1199_leftRows.map Grid.ofRows
private theorem box17503_6_gram1199_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1199_run32 0 0 1 10 (184507073086180) false = box17503_6_gram1199_left := by decide +kernel

private def box17503_6_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1199_run32 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1199_right : Option (Grid 11) := box17503_6_gram1199_rightRows.map Grid.ofRows
private theorem box17503_6_gram1199_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1199_run32 0 0 1 10 (184507073086180) true = box17503_6_gram1199_right := by decide +kernel

private def box17503_6_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1199_left.bind (run row17503Orientation.signs 8 0x9052504254a192319031324095a850a8429691a451a492a354a140a1a251a941a0316480))).map Grid.toRows)
private def box17503_6_gram1200_run0 : Option (Grid 11) := box17503_6_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1200_run0_eq : (box17503_6_gram1199_left.bind (run row17503Orientation.signs 8 0x9052504254a192319031324095a850a8429691a451a492a354a140a1a251a941a0316480)) = box17503_6_gram1200_run0 := by decide +kernel

private def box17503_6_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1200_run0.bind (run row17503Orientation.signs 8 0x9052504254a192319031324095a850a8429691a4))).map Grid.toRows)
private def box17503_6_gram1200_run8 : Option (Grid 11) := box17503_6_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1200_run8_eq : (box17503_6_gram1200_run0.bind (run row17503Orientation.signs 8 0x9052504254a192319031324095a850a8429691a4)) = box17503_6_gram1200_run8 := by decide +kernel

private def box17503_6_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1200_run8.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_6_gram1200_run16 : Option (Grid 11) := box17503_6_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1200_run16_eq : (box17503_6_gram1200_run8.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_6_gram1200_run16 := by decide +kernel

private theorem box17503_6_gram1200_run : box17503_6_gram1199_left.bind (run row17503Orientation.signs 18 0x9052504254a192319031324095a850a8429691a451a492a354a140a1a251a941a0316480) = box17503_6_gram1200_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9052504254a192319031324095a850a8429691a451a492a354a140a1a251a941a0316480 box17503_6_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504254a192319031324095a850a8429691a4 box17503_6_gram1200_run8_eq (box17503_6_gram1200_run16_eq))

def box17503_6_gram1200 : Tree 11 := .close 18 0x9052504254a192319031324095a850a8429691a451a492a354a140a1a251a941a0316480
private theorem box17503_6_gram1200_checked : box17503_6_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1199_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1200_run (by decide +kernel)

private def box17503_6_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1199_right.bind (run row17503Orientation.signs 8 0x72919781726121a0a280a250a24050a861874296829591a495a392a387a140a1a981a381a081a251a031))).map Grid.toRows)
private def box17503_6_gram1201_run0 : Option (Grid 11) := box17503_6_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1201_run0_eq : (box17503_6_gram1199_right.bind (run row17503Orientation.signs 8 0x72919781726121a0a280a250a24050a861874296829591a495a392a387a140a1a981a381a081a251a031)) = box17503_6_gram1201_run0 := by decide +kernel

private def box17503_6_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1201_run0.bind (run row17503Orientation.signs 8 0x72919781726121a0a280a250a24050a861874296829591a495a3))).map Grid.toRows)
private def box17503_6_gram1201_run8 : Option (Grid 11) := box17503_6_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1201_run8_eq : (box17503_6_gram1201_run0.bind (run row17503Orientation.signs 8 0x72919781726121a0a280a250a24050a861874296829591a495a3)) = box17503_6_gram1201_run8 := by decide +kernel

private def box17503_6_gram1201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1201_run8.bind (run row17503Orientation.signs 5 0x72919781726121a0a280))).map Grid.toRows)
private def box17503_6_gram1201_run16 : Option (Grid 11) := box17503_6_gram1201_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1201_run16_eq : (box17503_6_gram1201_run8.bind (run row17503Orientation.signs 5 0x72919781726121a0a280)) = box17503_6_gram1201_run16 := by decide +kernel

private theorem box17503_6_gram1201_run : box17503_6_gram1199_right.bind (run row17503Orientation.signs 21 0x72919781726121a0a280a250a24050a861874296829591a495a392a387a140a1a981a381a081a251a031) = box17503_6_gram1201_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x72919781726121a0a280a250a24050a861874296829591a495a392a387a140a1a981a381a081a251a031 box17503_6_gram1201_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x72919781726121a0a280a250a24050a861874296829591a495a3 box17503_6_gram1201_run8_eq (box17503_6_gram1201_run16_eq))

def box17503_6_gram1201 : Tree 11 := .close 21 0x72919781726121a0a280a250a24050a861874296829591a495a392a387a140a1a981a381a081a251a031
private theorem box17503_6_gram1201_checked : box17503_6_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1199_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1201_run (by decide +kernel)

def box17503_6_gram1199 : Tree 11 := .split 34 0x867161946480867161946480867161946084648032108671215051a4619454a34251648053a860524381a31061a850a8519886a7718387a184a154a184919381a0818031 1 10 (184507073086180) box17503_6_gram1200 box17503_6_gram1201
private theorem box17503_6_gram1199_checked : box17503_6_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1198_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1199_run box17503_6_gram1199_left_eq box17503_6_gram1199_right_eq box17503_6_gram1200_checked box17503_6_gram1201_checked

private def box17503_6_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1198_right.bind (run row17503Orientation.signs 1 0xa581))).map Grid.toRows)
private def box17503_6_gram1202_run0 : Option (Grid 11) := box17503_6_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1202_run0_eq : (box17503_6_gram1198_right.bind (run row17503Orientation.signs 1 0xa581)) = box17503_6_gram1202_run0 := by decide +kernel

private theorem box17503_6_gram1202_run : box17503_6_gram1198_right.bind (run row17503Orientation.signs 1 0xa581) = box17503_6_gram1202_run0 :=
  box17503_6_gram1202_run0_eq

def box17503_6_gram1202 : Tree 11 := .close 1 0xa581
private theorem box17503_6_gram1202_checked : box17503_6_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1198_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1202_run (by decide +kernel)

def box17503_6_gram1198 : Tree 11 := .split 19 0x91a4a94191a4a941503153a8519891a451a495a39381a941a31053a891a891a440a1a981a081 1 8 (172583114980650) box17503_6_gram1199 box17503_6_gram1202
private theorem box17503_6_gram1198_checked : box17503_6_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1197_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1198_run box17503_6_gram1198_left_eq box17503_6_gram1198_right_eq box17503_6_gram1199_checked box17503_6_gram1202_checked

private def box17503_6_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1197_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a454a1a94151a491a851a8))).map Grid.toRows)
private def box17503_6_gram1203_run0 : Option (Grid 11) := box17503_6_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1203_run0_eq : (box17503_6_gram1197_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a454a1a94151a491a851a8)) = box17503_6_gram1203_run0 := by decide +kernel

private def box17503_6_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1203_run0.bind (run row17503Orientation.signs 3 0x91a451a454a1))).map Grid.toRows)
private def box17503_6_gram1203_run8 : Option (Grid 11) := box17503_6_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1203_run8_eq : (box17503_6_gram1203_run0.bind (run row17503Orientation.signs 3 0x91a451a454a1)) = box17503_6_gram1203_run8 := by decide +kernel

private theorem box17503_6_gram1203_run : box17503_6_gram1197_right.bind (run row17503Orientation.signs 11 0x91a451a454a1a94191a451a454a1a94151a491a851a8) = box17503_6_gram1203_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a451a454a1a94191a451a454a1a94151a491a851a8 box17503_6_gram1203_run0_eq (box17503_6_gram1203_run8_eq)

private def box17503_6_gram1203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1203_run8 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1203_left : Option (Grid 11) := box17503_6_gram1203_leftRows.map Grid.ofRows
private theorem box17503_6_gram1203_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1203_run8 0 0 1 8 (172583114980650) false = box17503_6_gram1203_left := by decide +kernel

private def box17503_6_gram1203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1203_run8 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1203_right : Option (Grid 11) := box17503_6_gram1203_rightRows.map Grid.ofRows
private theorem box17503_6_gram1203_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1203_run8 0 0 1 8 (172583114980650) true = box17503_6_gram1203_right := by decide +kernel

private def box17503_6_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1203_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram1204_run0 : Option (Grid 11) := box17503_6_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1204_run0_eq : (box17503_6_gram1203_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram1204_run0 := by decide +kernel

private theorem box17503_6_gram1204_run : box17503_6_gram1203_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram1204_run0 :=
  box17503_6_gram1204_run0_eq

private def box17503_6_gram1204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1204_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1204_left : Option (Grid 11) := box17503_6_gram1204_leftRows.map Grid.ofRows
private theorem box17503_6_gram1204_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1204_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1204_left := by decide +kernel

private def box17503_6_gram1204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1204_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1204_right : Option (Grid 11) := box17503_6_gram1204_rightRows.map Grid.ofRows
private theorem box17503_6_gram1204_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1204_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1204_right := by decide +kernel

private def box17503_6_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1204_left.bind (run row17503Orientation.signs 8 0x84a551a454a1a371a94151a8718387a184a1))).map Grid.toRows)
private def box17503_6_gram1205_run0 : Option (Grid 11) := box17503_6_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1205_run0_eq : (box17503_6_gram1204_left.bind (run row17503Orientation.signs 8 0x84a551a454a1a371a94151a8718387a184a1)) = box17503_6_gram1205_run0 := by decide +kernel

private def box17503_6_gram1205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1205_run0.bind (run row17503Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box17503_6_gram1205_run8 : Option (Grid 11) := box17503_6_gram1205_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1205_run8_eq : (box17503_6_gram1205_run0.bind (run row17503Orientation.signs 1 0x84a5)) = box17503_6_gram1205_run8 := by decide +kernel

private theorem box17503_6_gram1205_run : box17503_6_gram1204_left.bind (run row17503Orientation.signs 9 0x84a551a454a1a371a94151a8718387a184a1) = box17503_6_gram1205_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a551a454a1a371a94151a8718387a184a1 box17503_6_gram1205_run0_eq (box17503_6_gram1205_run8_eq)

private def box17503_6_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1205_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1205_left : Option (Grid 11) := box17503_6_gram1205_leftRows.map Grid.ofRows
private theorem box17503_6_gram1205_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1205_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram1205_left := by decide +kernel

private def box17503_6_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1205_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1205_right : Option (Grid 11) := box17503_6_gram1205_rightRows.map Grid.ofRows
private theorem box17503_6_gram1205_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1205_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram1205_right := by decide +kernel

private def box17503_6_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1205_left.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a851a850a891a4718387a184a150a1a081))).map Grid.toRows)
private def box17503_6_gram1206_run0 : Option (Grid 11) := box17503_6_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1206_run0_eq : (box17503_6_gram1205_left.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a851a850a891a4718387a184a150a1a081)) = box17503_6_gram1206_run0 := by decide +kernel

private def box17503_6_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1206_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a8))).map Grid.toRows)
private def box17503_6_gram1206_run8 : Option (Grid 11) := box17503_6_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1206_run8_eq : (box17503_6_gram1206_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a8)) = box17503_6_gram1206_run8 := by decide +kernel

private def box17503_6_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1206_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4))).map Grid.toRows)
private def box17503_6_gram1206_run16 : Option (Grid 11) := box17503_6_gram1206_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1206_run16_eq : (box17503_6_gram1206_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4)) = box17503_6_gram1206_run16 := by decide +kernel

private def box17503_6_gram1206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1206_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a8))).map Grid.toRows)
private def box17503_6_gram1206_run24 : Option (Grid 11) := box17503_6_gram1206_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1206_run24_eq : (box17503_6_gram1206_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a8)) = box17503_6_gram1206_run24 := by decide +kernel

private def box17503_6_gram1206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1206_run24.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a4))).map Grid.toRows)
private def box17503_6_gram1206_run32 : Option (Grid 11) := box17503_6_gram1206_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1206_run32_eq : (box17503_6_gram1206_run24.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a4)) = box17503_6_gram1206_run32 := by decide +kernel

private def box17503_6_gram1206_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1206_run32.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391))).map Grid.toRows)
private def box17503_6_gram1206_run40 : Option (Grid 11) := box17503_6_gram1206_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1206_run40_eq : (box17503_6_gram1206_run32.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a29392a1a391)) = box17503_6_gram1206_run40 := by decide +kernel

private theorem box17503_6_gram1206_run : box17503_6_gram1205_left.bind (run row17503Orientation.signs 48 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a851a850a891a4718387a184a150a1a081) = box17503_6_gram1206_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a851a850a891a4718387a184a150a1a081 box17503_6_gram1206_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a8 box17503_6_gram1206_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4 box17503_6_gram1206_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a8 box17503_6_gram1206_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a4 box17503_6_gram1206_run32_eq (box17503_6_gram1206_run40_eq)))))

def box17503_6_gram1206 : Tree 11 := .close 48 0x321032a8219882a582a3a29392a1a391a251a94191802130321093a8329591a490529271a94192319031215097a895a893a891a4a94153a891a8a98591a451a4954354a193814381a371a94153a891a851a850a891a4718387a184a150a1a081
private theorem box17503_6_gram1206_checked : box17503_6_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1205_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1206_run (by decide +kernel)

private def box17503_6_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1205_right.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a1438184a551a4954354a14381503193a853a851a8))).map Grid.toRows)
private def box17503_6_gram1207_run0 : Option (Grid 11) := box17503_6_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1207_run0_eq : (box17503_6_gram1205_right.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a1438184a551a4954354a14381503193a853a851a8)) = box17503_6_gram1207_run0 := by decide +kernel

private def box17503_6_gram1207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1207_run0.bind (run row17503Orientation.signs 7 0xa25193a851a4a94354a1438184a5))).map Grid.toRows)
private def box17503_6_gram1207_run8 : Option (Grid 11) := box17503_6_gram1207_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1207_run8_eq : (box17503_6_gram1207_run0.bind (run row17503Orientation.signs 7 0xa25193a851a4a94354a1438184a5)) = box17503_6_gram1207_run8 := by decide +kernel

private theorem box17503_6_gram1207_run : box17503_6_gram1205_right.bind (run row17503Orientation.signs 15 0xa25193a851a4a94354a1438184a551a4954354a14381503193a853a851a8) = box17503_6_gram1207_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25193a851a4a94354a1438184a551a4954354a14381503193a853a851a8 box17503_6_gram1207_run0_eq (box17503_6_gram1207_run8_eq)

private def box17503_6_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1207_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1207_left : Option (Grid 11) := box17503_6_gram1207_leftRows.map Grid.ofRows
private theorem box17503_6_gram1207_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1207_run8 0 0 1 8 (160261277774816) false = box17503_6_gram1207_left := by decide +kernel

private def box17503_6_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1207_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1207_right : Option (Grid 11) := box17503_6_gram1207_rightRows.map Grid.ofRows
private theorem box17503_6_gram1207_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1207_run8 0 0 1 8 (160261277774816) true = box17503_6_gram1207_right := by decide +kernel

private def box17503_6_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1207_left.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a850a891a4a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram1208_run0 : Option (Grid 11) := box17503_6_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1208_run0_eq : (box17503_6_gram1207_left.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a850a891a4a94384a1a3814381a0818031)) = box17503_6_gram1208_run0 := by decide +kernel

private def box17503_6_gram1208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1208_run0.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a8))).map Grid.toRows)
private def box17503_6_gram1208_run8 : Option (Grid 11) := box17503_6_gram1208_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1208_run8_eq : (box17503_6_gram1208_run0.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a8)) = box17503_6_gram1208_run8 := by decide +kernel

private def box17503_6_gram1208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1208_run8.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a1))).map Grid.toRows)
private def box17503_6_gram1208_run16 : Option (Grid 11) := box17503_6_gram1208_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1208_run16_eq : (box17503_6_gram1208_run8.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a1)) = box17503_6_gram1208_run16 := by decide +kernel

private def box17503_6_gram1208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1208_run16.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a8))).map Grid.toRows)
private def box17503_6_gram1208_run24 : Option (Grid 11) := box17503_6_gram1208_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1208_run24_eq : (box17503_6_gram1208_run16.bind (run row17503Orientation.signs 8 0xa932a921a321a28091802130321093a8)) = box17503_6_gram1208_run24 := by decide +kernel

private theorem box17503_6_gram1208_run : box17503_6_gram1207_left.bind (run row17503Orientation.signs 32 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a850a891a4a94384a1a3814381a0818031) = box17503_6_gram1208_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a850a891a4a94384a1a3814381a0818031 box17503_6_gram1208_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a8 box17503_6_gram1208_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a1 box17503_6_gram1208_run16_eq (box17503_6_gram1208_run24_eq)))

def box17503_6_gram1208 : Tree 11 := .close 32 0xa932a921a321a28091802130321093a832a8a09882959285a293a943905292a14381a251903182a0215095a893a851a850a891a4a94384a1a3814381a0818031
private theorem box17503_6_gram1208_checked : box17503_6_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1207_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1208_run (by decide +kernel)

private def box17503_6_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1207_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_6_gram1209_run0 : Option (Grid 11) := box17503_6_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1209_run0_eq : (box17503_6_gram1207_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031)) = box17503_6_gram1209_run0 := by decide +kernel

private def box17503_6_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1209_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a8))).map Grid.toRows)
private def box17503_6_gram1209_run8 : Option (Grid 11) := box17503_6_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1209_run8_eq : (box17503_6_gram1209_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a8)) = box17503_6_gram1209_run8 := by decide +kernel

private def box17503_6_gram1209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1209_run8.bind (run row17503Orientation.signs 5 0x321032a882a521a551a4))).map Grid.toRows)
private def box17503_6_gram1209_run16 : Option (Grid 11) := box17503_6_gram1209_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1209_run16_eq : (box17503_6_gram1209_run8.bind (run row17503Orientation.signs 5 0x321032a882a521a551a4)) = box17503_6_gram1209_run16 := by decide +kernel

private theorem box17503_6_gram1209_run : box17503_6_gram1207_right.bind (run row17503Orientation.signs 21 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031) = box17503_6_gram1209_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031 box17503_6_gram1209_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a882a521a551a4a293a94354a14381a251215093a851a8 box17503_6_gram1209_run8_eq (box17503_6_gram1209_run16_eq))

def box17503_6_gram1209 : Tree 11 := .close 21 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031
private theorem box17503_6_gram1209_checked : box17503_6_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1207_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1209_run (by decide +kernel)

def box17503_6_gram1207 : Tree 11 := .split 15 0xa25193a851a4a94354a1438184a551a4954354a14381503193a853a851a8 1 8 (160261277774816) box17503_6_gram1208 box17503_6_gram1209
private theorem box17503_6_gram1207_checked : box17503_6_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1205_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1207_run box17503_6_gram1207_left_eq box17503_6_gram1207_right_eq box17503_6_gram1208_checked box17503_6_gram1209_checked

def box17503_6_gram1205 : Tree 11 := .split 9 0x84a551a454a1a371a94151a8718387a184a1 8 10 (-57309910024797) box17503_6_gram1206 box17503_6_gram1207
private theorem box17503_6_gram1205_checked : box17503_6_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1204_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1205_run box17503_6_gram1205_left_eq box17503_6_gram1205_right_eq box17503_6_gram1206_checked box17503_6_gram1207_checked

private def box17503_6_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1204_right.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a850a851a450a484a154a140a1a081a031))).map Grid.toRows)
private def box17503_6_gram1210_run0 : Option (Grid 11) := box17503_6_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run0_eq : (box17503_6_gram1204_right.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a850a851a450a484a154a140a1a081a031)) = box17503_6_gram1210_run0 := by decide +kernel

private def box17503_6_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run0.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a8))).map Grid.toRows)
private def box17503_6_gram1210_run8 : Option (Grid 11) := box17503_6_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run8_eq : (box17503_6_gram1210_run0.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a8)) = box17503_6_gram1210_run8 := by decide +kernel

private def box17503_6_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run8.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a19381))).map Grid.toRows)
private def box17503_6_gram1210_run16 : Option (Grid 11) := box17503_6_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run16_eq : (box17503_6_gram1210_run8.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a19381)) = box17503_6_gram1210_run16 := by decide +kernel

private def box17503_6_gram1210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run16.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150))).map Grid.toRows)
private def box17503_6_gram1210_run24 : Option (Grid 11) := box17503_6_gram1210_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run24_eq : (box17503_6_gram1210_run16.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150)) = box17503_6_gram1210_run24 := by decide +kernel

private def box17503_6_gram1210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run24.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a4))).map Grid.toRows)
private def box17503_6_gram1210_run32 : Option (Grid 11) := box17503_6_gram1210_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run32_eq : (box17503_6_gram1210_run24.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a4)) = box17503_6_gram1210_run32 := by decide +kernel

private def box17503_6_gram1210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run32.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a9439052))).map Grid.toRows)
private def box17503_6_gram1210_run40 : Option (Grid 11) := box17503_6_gram1210_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run40_eq : (box17503_6_gram1210_run32.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a9439052)) = box17503_6_gram1210_run40 := by decide +kernel

private def box17503_6_gram1210_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run40.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0))).map Grid.toRows)
private def box17503_6_gram1210_run48 : Option (Grid 11) := box17503_6_gram1210_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run48_eq : (box17503_6_gram1210_run40.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0)) = box17503_6_gram1210_run48 := by decide +kernel

private def box17503_6_gram1210_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run48.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5))).map Grid.toRows)
private def box17503_6_gram1210_run56 : Option (Grid 11) := box17503_6_gram1210_run56Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run56_eq : (box17503_6_gram1210_run48.bind (run row17503Orientation.signs 8 0x9321913021309320321032a993a8219882a5)) = box17503_6_gram1210_run56 := by decide +kernel

private def box17503_6_gram1210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1210_run56.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_6_gram1210_run64 : Option (Grid 11) := box17503_6_gram1210_run64Rows.map Grid.ofRows
private theorem box17503_6_gram1210_run64_eq : (box17503_6_gram1210_run56.bind (run row17503Orientation.signs 1 0x9321)) = box17503_6_gram1210_run64 := by decide +kernel

private theorem box17503_6_gram1210_run : box17503_6_gram1204_right.bind (run row17503Orientation.signs 65 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a850a851a450a484a154a140a1a081a031) = box17503_6_gram1210_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a850a851a450a484a154a140a1a081a031 box17503_6_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a8 box17503_6_gram1210_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a19381 box17503_6_gram1210_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150 box17503_6_gram1210_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a4 box17503_6_gram1210_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a9439052 box17503_6_gram1210_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0 box17503_6_gram1210_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x9321913021309320321032a993a8219882a5 box17503_6_gram1210_run56_eq (box17503_6_gram1210_run64_eq))))))))

def box17503_6_gram1210 : Tree 11 := .close 65 0x9321913021309320321032a993a8219882a5a285928591a4a293a9439052438182a0849095a893a884a392a3a293a94390524381a25190312150321095a893a891a451a484a392a3a94354a14381a2512150321093a8519851a495a384a354a193814381a94121508410a31053a891a851a850a851a450a484a154a140a1a081a031
private theorem box17503_6_gram1210_checked : box17503_6_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1204_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1210_run (by decide +kernel)

def box17503_6_gram1204 : Tree 11 := .split 1 0x8031 1 10 (184507073086180) box17503_6_gram1205 box17503_6_gram1210
private theorem box17503_6_gram1204_checked : box17503_6_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1203_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1204_run box17503_6_gram1204_left_eq box17503_6_gram1204_right_eq box17503_6_gram1205_checked box17503_6_gram1210_checked

private def box17503_6_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1203_right.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a891a484a1a981a381a081508184318031))).map Grid.toRows)
private def box17503_6_gram1211_run0 : Option (Grid 11) := box17503_6_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1211_run0_eq : (box17503_6_gram1203_right.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a891a484a1a981a381a081508184318031)) = box17503_6_gram1211_run0 := by decide +kernel

private def box17503_6_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1211_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram1211_run8 : Option (Grid 11) := box17503_6_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1211_run8_eq : (box17503_6_gram1211_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a8)) = box17503_6_gram1211_run8 := by decide +kernel

private def box17503_6_gram1211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1211_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a3))).map Grid.toRows)
private def box17503_6_gram1211_run16 : Option (Grid 11) := box17503_6_gram1211_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1211_run16_eq : (box17503_6_gram1211_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a3)) = box17503_6_gram1211_run16 := by decide +kernel

private def box17503_6_gram1211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1211_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150))).map Grid.toRows)
private def box17503_6_gram1211_run24 : Option (Grid 11) := box17503_6_gram1211_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1211_run24_eq : (box17503_6_gram1211_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150)) = box17503_6_gram1211_run24 := by decide +kernel

private def box17503_6_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1211_run24.bind (run row17503Orientation.signs 7 0xa921a2802130321032a8a19882a5))).map Grid.toRows)
private def box17503_6_gram1211_run32 : Option (Grid 11) := box17503_6_gram1211_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1211_run32_eq : (box17503_6_gram1211_run24.bind (run row17503Orientation.signs 7 0xa921a2802130321032a8a19882a5)) = box17503_6_gram1211_run32 := by decide +kernel

private theorem box17503_6_gram1211_run : box17503_6_gram1203_right.bind (run row17503Orientation.signs 39 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a891a484a1a981a381a081508184318031) = box17503_6_gram1211_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a891a484a1a981a381a081508184318031 box17503_6_gram1211_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a8 box17503_6_gram1211_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a3 box17503_6_gram1211_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150 box17503_6_gram1211_run24_eq (box17503_6_gram1211_run32_eq))))

def box17503_6_gram1211 : Tree 11 := .close 39 0xa921a2802130321032a8a19882a591a492a3a293a9434351a251a0312150321093a853a8a198519891a451a454a34381a9412150a31053a891a851a850a891a484a1a981a381a081508184318031
private theorem box17503_6_gram1211_checked : box17503_6_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1203_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1211_run (by decide +kernel)

def box17503_6_gram1203 : Tree 11 := .split 11 0x91a451a454a1a94191a451a454a1a94151a491a851a8 1 8 (172583114980650) box17503_6_gram1204 box17503_6_gram1211
private theorem box17503_6_gram1203_checked : box17503_6_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1197_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1203_run box17503_6_gram1203_left_eq box17503_6_gram1203_right_eq box17503_6_gram1204_checked box17503_6_gram1211_checked

def box17503_6_gram1197 : Tree 11 := .split 3 0x91a4a341a031 8 10 (-70029626330935) box17503_6_gram1198 box17503_6_gram1203
theorem box17503_6_gram1197_checked : box17503_6_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1157_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1197_run box17503_6_gram1197_left_eq box17503_6_gram1197_right_eq box17503_6_gram1198_checked box17503_6_gram1203_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
