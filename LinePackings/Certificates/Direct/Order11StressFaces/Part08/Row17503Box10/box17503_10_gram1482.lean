module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1466_right.bind (run row17503Orientation.signs 2 0x91838431))).map Grid.toRows)
private def box17503_10_gram1482_run0 : Option (Grid 11) := box17503_10_gram1482_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1482_run0_eq : (box17503_10_gram1466_right.bind (run row17503Orientation.signs 2 0x91838431)) = box17503_10_gram1482_run0 := by decide +kernel

private theorem box17503_10_gram1482_run : box17503_10_gram1466_right.bind (run row17503Orientation.signs 2 0x91838431) = box17503_10_gram1482_run0 :=
  box17503_10_gram1482_run0_eq

private def box17503_10_gram1482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1482_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1482_left : Option (Grid 11) := box17503_10_gram1482_leftRows.map Grid.ofRows
private theorem box17503_10_gram1482_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1482_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1482_left := by decide +kernel

private def box17503_10_gram1482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1482_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1482_right : Option (Grid 11) := box17503_10_gram1482_rightRows.map Grid.ofRows
private theorem box17503_10_gram1482_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1482_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1482_right := by decide +kernel

private def box17503_10_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1482_left.bind (run row17503Orientation.signs 4 0x9031938191839381))).map Grid.toRows)
private def box17503_10_gram1483_run0 : Option (Grid 11) := box17503_10_gram1483_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1483_run0_eq : (box17503_10_gram1482_left.bind (run row17503Orientation.signs 4 0x9031938191839381)) = box17503_10_gram1483_run0 := by decide +kernel

private theorem box17503_10_gram1483_run : box17503_10_gram1482_left.bind (run row17503Orientation.signs 4 0x9031938191839381) = box17503_10_gram1483_run0 :=
  box17503_10_gram1483_run0_eq

private def box17503_10_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1483_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1483_left : Option (Grid 11) := box17503_10_gram1483_leftRows.map Grid.ofRows
private theorem box17503_10_gram1483_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1483_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1483_left := by decide +kernel

private def box17503_10_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1483_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1483_right : Option (Grid 11) := box17503_10_gram1483_rightRows.map Grid.ofRows
private theorem box17503_10_gram1483_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1483_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1483_right := by decide +kernel

private theorem box17503_10_gram1484_run : box17503_10_gram1483_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1483_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1483_left

private def box17503_10_gram1484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1483_left 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1484_left : Option (Grid 11) := box17503_10_gram1484_leftRows.map Grid.ofRows
private theorem box17503_10_gram1484_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1483_left 0 0 1 8 (186794272551659) false = box17503_10_gram1484_left := by decide +kernel

private def box17503_10_gram1484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1483_left 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1484_right : Option (Grid 11) := box17503_10_gram1484_rightRows.map Grid.ofRows
private theorem box17503_10_gram1484_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1483_left 0 0 1 8 (186794272551659) true = box17503_10_gram1484_right := by decide +kernel

private def box17503_10_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1484_left.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1485_run0 : Option (Grid 11) := box17503_10_gram1485_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run0_eq : (box17503_10_gram1484_left.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1485_run0 := by decide +kernel

private def box17503_10_gram1485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a8))).map Grid.toRows)
private def box17503_10_gram1485_run8 : Option (Grid 11) := box17503_10_gram1485_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run8_eq : (box17503_10_gram1485_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a8)) = box17503_10_gram1485_run8 := by decide +kernel

private def box17503_10_gram1485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a941))).map Grid.toRows)
private def box17503_10_gram1485_run16 : Option (Grid 11) := box17503_10_gram1485_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run16_eq : (box17503_10_gram1485_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a941)) = box17503_10_gram1485_run16 := by decide +kernel

private def box17503_10_gram1485_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_10_gram1485_run24 : Option (Grid 11) := box17503_10_gram1485_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run24_eq : (box17503_10_gram1485_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285)) = box17503_10_gram1485_run24 := by decide +kernel

private def box17503_10_gram1485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8))).map Grid.toRows)
private def box17503_10_gram1485_run32 : Option (Grid 11) := box17503_10_gram1485_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run32_eq : (box17503_10_gram1485_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8)) = box17503_10_gram1485_run32 := by decide +kernel

private def box17503_10_gram1485_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run32.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285))).map Grid.toRows)
private def box17503_10_gram1485_run40 : Option (Grid 11) := box17503_10_gram1485_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run40_eq : (box17503_10_gram1485_run32.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285)) = box17503_10_gram1485_run40 := by decide +kernel

private def box17503_10_gram1485_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run40.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a490439052))).map Grid.toRows)
private def box17503_10_gram1485_run48 : Option (Grid 11) := box17503_10_gram1485_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run48_eq : (box17503_10_gram1485_run40.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a490439052)) = box17503_10_gram1485_run48 := by decide +kernel

private def box17503_10_gram1485_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run48.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490))).map Grid.toRows)
private def box17503_10_gram1485_run56 : Option (Grid 11) := box17503_10_gram1485_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run56_eq : (box17503_10_gram1485_run48.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490)) = box17503_10_gram1485_run56 := by decide +kernel

private def box17503_10_gram1485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run56.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a1))).map Grid.toRows)
private def box17503_10_gram1485_run64 : Option (Grid 11) := box17503_10_gram1485_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run64_eq : (box17503_10_gram1485_run56.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a1)) = box17503_10_gram1485_run64 := by decide +kernel

private def box17503_10_gram1485_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1485_run64.bind (run row17503Orientation.signs 7 0x5420421021a950a8a29840989276))).map Grid.toRows)
private def box17503_10_gram1485_run72 : Option (Grid 11) := box17503_10_gram1485_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1485_run72_eq : (box17503_10_gram1485_run64.bind (run row17503Orientation.signs 7 0x5420421021a950a8a29840989276)) = box17503_10_gram1485_run72 := by decide +kernel

private theorem box17503_10_gram1485_run : box17503_10_gram1484_left.bind (run row17503Orientation.signs 79 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1485_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a850a89184918384a1a3819381a0818031 box17503_10_gram1485_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a8 box17503_10_gram1485_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a941 box17503_10_gram1485_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285 box17503_10_gram1485_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8 box17503_10_gram1485_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285 box17503_10_gram1485_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a490439052 box17503_10_gram1485_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490 box17503_10_gram1485_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a1 box17503_10_gram1485_run64_eq (box17503_10_gram1485_run72_eq)))))))))

def box17503_10_gram1485 : Tree 11 := .close 79 0x5420421021a950a8a29840989276a285928591a4a9439543905297a192a140a143817251a941a04182a021a08490a98093a850a84098a28591a49043905240a1a941a04182a0a9804098a2859285905282a0a28592859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a075a154a14381a251903153a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1485_checked : box17503_10_gram1485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1484_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1485_run (by decide +kernel)

private def box17503_10_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1484_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a943954393a8a94354a193814381a251a941215053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1486_run0 : Option (Grid 11) := box17503_10_gram1486_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1486_run0_eq : (box17503_10_gram1484_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a943954393a8a94354a193814381a251a941215053a891a851a850a884a1a381a0818031)) = box17503_10_gram1486_run0 := by decide +kernel

private def box17503_10_gram1486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1486_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a943954393a8a94354a193814381a251a9412150))).map Grid.toRows)
private def box17503_10_gram1486_run8 : Option (Grid 11) := box17503_10_gram1486_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1486_run8_eq : (box17503_10_gram1486_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a943954393a8a94354a193814381a251a9412150)) = box17503_10_gram1486_run8 := by decide +kernel

private def box17503_10_gram1486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1486_run8.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9439543))).map Grid.toRows)
private def box17503_10_gram1486_run16 : Option (Grid 11) := box17503_10_gram1486_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1486_run16_eq : (box17503_10_gram1486_run8.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9439543)) = box17503_10_gram1486_run16 := by decide +kernel

private theorem box17503_10_gram1486_run : box17503_10_gram1484_right.bind (run row17503Orientation.signs 22 0x93a8a941918393a8a943954393a8a94354a193814381a251a941215053a891a851a850a884a1a381a0818031) = box17503_10_gram1486_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a8a941918393a8a943954393a8a94354a193814381a251a941215053a891a851a850a884a1a381a0818031 box17503_10_gram1486_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a941918393a8a943954393a8a94354a193814381a251a9412150 box17503_10_gram1486_run8_eq (box17503_10_gram1486_run16_eq))

private def box17503_10_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1486_run16 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1486_left : Option (Grid 11) := box17503_10_gram1486_leftRows.map Grid.ofRows
private theorem box17503_10_gram1486_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1486_run16 0 0 1 10 (130056968752688) false = box17503_10_gram1486_left := by decide +kernel

private def box17503_10_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1486_run16 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1486_right : Option (Grid 11) := box17503_10_gram1486_rightRows.map Grid.ofRows
private theorem box17503_10_gram1486_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1486_run16 0 0 1 10 (130056968752688) true = box17503_10_gram1486_right := by decide +kernel

private def box17503_10_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1486_left.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a89184918384a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1487_run0 : Option (Grid 11) := box17503_10_gram1487_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1487_run0_eq : (box17503_10_gram1486_left.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a89184918384a140a1a381a081a251a941)) = box17503_10_gram1487_run0 := by decide +kernel

private def box17503_10_gram1487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1487_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a8))).map Grid.toRows)
private def box17503_10_gram1487_run8 : Option (Grid 11) := box17503_10_gram1487_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1487_run8_eq : (box17503_10_gram1487_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a8)) = box17503_10_gram1487_run8 := by decide +kernel

private def box17503_10_gram1487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1487_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251))).map Grid.toRows)
private def box17503_10_gram1487_run16 : Option (Grid 11) := box17503_10_gram1487_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1487_run16_eq : (box17503_10_gram1487_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251)) = box17503_10_gram1487_run16 := by decide +kernel

private def box17503_10_gram1487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1487_run16.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a28592859043))).map Grid.toRows)
private def box17503_10_gram1487_run24 : Option (Grid 11) := box17503_10_gram1487_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1487_run24_eq : (box17503_10_gram1487_run16.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a28592859043)) = box17503_10_gram1487_run24 := by decide +kernel

private def box17503_10_gram1487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1487_run24.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a041))).map Grid.toRows)
private def box17503_10_gram1487_run32 : Option (Grid 11) := box17503_10_gram1487_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1487_run32_eq : (box17503_10_gram1487_run24.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a041)) = box17503_10_gram1487_run32 := by decide +kernel

private def box17503_10_gram1487_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1487_run32.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a285))).map Grid.toRows)
private def box17503_10_gram1487_run40 : Option (Grid 11) := box17503_10_gram1487_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1487_run40_eq : (box17503_10_gram1487_run32.bind (run row17503Orientation.signs 8 0x8094905292a150a1a251a941a04121a08490913095a84098a285)) = box17503_10_gram1487_run40 := by decide +kernel

private def box17503_10_gram1487_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1487_run40.bind (run row17503Orientation.signs 5 0x8094905292a150a1a251))).map Grid.toRows)
private def box17503_10_gram1487_run48 : Option (Grid 11) := box17503_10_gram1487_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1487_run48_eq : (box17503_10_gram1487_run40.bind (run row17503Orientation.signs 5 0x8094905292a150a1a251)) = box17503_10_gram1487_run48 := by decide +kernel

private theorem box17503_10_gram1487_run : box17503_10_gram1486_left.bind (run row17503Orientation.signs 53 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a89184918384a140a1a381a081a251a941) = box17503_10_gram1487_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a89184918384a140a1a381a081a251a941 box17503_10_gram1487_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a8 box17503_10_gram1487_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251 box17503_10_gram1487_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a28592859043 box17503_10_gram1487_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a041 box17503_10_gram1487_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a150a1a251a941a04121a08490913095a84098a285 box17503_10_gram1487_run40_eq (box17503_10_gram1487_run48_eq))))))

def box17503_10_gram1487 : Tree 11 := .close 53 0x8094905292a150a1a251a941a04121a08490913095a84098a2859184a94390435043905240a14381a04182a0849095a893a84098a285928590439052a94182a095a89285918354a1a251a94182a0215095a893a853a851a850a89184918384a140a1a381a081a251a941
private theorem box17503_10_gram1487_checked : box17503_10_gram1487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1486_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1487_run (by decide +kernel)

private def box17503_10_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1486_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1488_run0 : Option (Grid 11) := box17503_10_gram1488_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run0_eq : (box17503_10_gram1486_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081)) = box17503_10_gram1488_run0 := by decide +kernel

private def box17503_10_gram1488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1488_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a8))).map Grid.toRows)
private def box17503_10_gram1488_run8 : Option (Grid 11) := box17503_10_gram1488_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run8_eq : (box17503_10_gram1488_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a8)) = box17503_10_gram1488_run8 := by decide +kernel

private def box17503_10_gram1488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1488_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a9435043))).map Grid.toRows)
private def box17503_10_gram1488_run16 : Option (Grid 11) := box17503_10_gram1488_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run16_eq : (box17503_10_gram1488_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a9435043)) = box17503_10_gram1488_run16 := by decide +kernel

private def box17503_10_gram1488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1488_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052))).map Grid.toRows)
private def box17503_10_gram1488_run24 : Option (Grid 11) := box17503_10_gram1488_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run24_eq : (box17503_10_gram1488_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052)) = box17503_10_gram1488_run24 := by decide +kernel

private def box17503_10_gram1488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1488_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052))).map Grid.toRows)
private def box17503_10_gram1488_run32 : Option (Grid 11) := box17503_10_gram1488_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run32_eq : (box17503_10_gram1488_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052)) = box17503_10_gram1488_run32 := by decide +kernel

private def box17503_10_gram1488_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1488_run32.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381))).map Grid.toRows)
private def box17503_10_gram1488_run40 : Option (Grid 11) := box17503_10_gram1488_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run40_eq : (box17503_10_gram1488_run32.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381)) = box17503_10_gram1488_run40 := by decide +kernel

private def box17503_10_gram1488_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1488_run40.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a8))).map Grid.toRows)
private def box17503_10_gram1488_run48 : Option (Grid 11) := box17503_10_gram1488_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run48_eq : (box17503_10_gram1488_run40.bind (run row17503Orientation.signs 8 0x80944093905292a1a25121a0913095a893a8)) = box17503_10_gram1488_run48 := by decide +kernel

private def box17503_10_gram1488_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1488_run48.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1488_run56 : Option (Grid 11) := box17503_10_gram1488_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1488_run56_eq : (box17503_10_gram1488_run48.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1488_run56 := by decide +kernel

private theorem box17503_10_gram1488_run : box17503_10_gram1486_right.bind (run row17503Orientation.signs 57 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081) = box17503_10_gram1488_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081 box17503_10_gram1488_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a8 box17503_10_gram1488_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a9435043 box17503_10_gram1488_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052 box17503_10_gram1488_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052 box17503_10_gram1488_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381 box17503_10_gram1488_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905292a1a25121a0913095a893a8 box17503_10_gram1488_run48_eq (box17503_10_gram1488_run56_eq)))))))

def box17503_10_gram1488 : Tree 11 := .close 57 0x80944093905292a1a25121a0913095a893a850a891849084a9435043905240a14381a251a041849021504098928550439052438182a0849095a89285a94390439052a25182a0215095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081
private theorem box17503_10_gram1488_checked : box17503_10_gram1488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1486_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1488_run (by decide +kernel)

def box17503_10_gram1486 : Tree 11 := .split 22 0x93a8a941918393a8a943954393a8a94354a193814381a251a941215053a891a851a850a884a1a381a0818031 1 10 (130056968752688) box17503_10_gram1487 box17503_10_gram1488
private theorem box17503_10_gram1486_checked : box17503_10_gram1486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1484_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1486_run box17503_10_gram1486_left_eq box17503_10_gram1486_right_eq box17503_10_gram1487_checked box17503_10_gram1488_checked

def box17503_10_gram1484 : Tree 11 := .split 0 0x0 1 8 (186794272551659) box17503_10_gram1485 box17503_10_gram1486
private theorem box17503_10_gram1484_checked : box17503_10_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1483_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1484_run box17503_10_gram1484_left_eq box17503_10_gram1484_right_eq box17503_10_gram1485_checked box17503_10_gram1486_checked

private theorem box17503_10_gram1489_run : box17503_10_gram1483_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1483_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1483_right

private def box17503_10_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1483_right 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1489_left : Option (Grid 11) := box17503_10_gram1489_leftRows.map Grid.ofRows
private theorem box17503_10_gram1489_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1483_right 0 0 1 8 (186794272551659) false = box17503_10_gram1489_left := by decide +kernel

private def box17503_10_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1483_right 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1489_right : Option (Grid 11) := box17503_10_gram1489_rightRows.map Grid.ofRows
private theorem box17503_10_gram1489_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1483_right 0 0 1 8 (186794272551659) true = box17503_10_gram1489_right := by decide +kernel

private def box17503_10_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1489_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a887a14381a941918487a384a1a38193818031))).map Grid.toRows)
private def box17503_10_gram1490_run0 : Option (Grid 11) := box17503_10_gram1490_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1490_run0_eq : (box17503_10_gram1489_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a887a14381a941918487a384a1a38193818031)) = box17503_10_gram1490_run0 := by decide +kernel

private def box17503_10_gram1490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1490_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a887a1))).map Grid.toRows)
private def box17503_10_gram1490_run8 : Option (Grid 11) := box17503_10_gram1490_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1490_run8_eq : (box17503_10_gram1490_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a887a1)) = box17503_10_gram1490_run8 := by decide +kernel

private def box17503_10_gram1490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1490_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_10_gram1490_run16 : Option (Grid 11) := box17503_10_gram1490_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1490_run16_eq : (box17503_10_gram1490_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_10_gram1490_run16 := by decide +kernel

private theorem box17503_10_gram1490_run : box17503_10_gram1489_left.bind (run row17503Orientation.signs 17 0x918393a8a941918393a8a941918393a887a14381a941918487a384a1a38193818031) = box17503_10_gram1490_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a941918393a887a14381a941918487a384a1a38193818031 box17503_10_gram1490_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a941918393a887a1 box17503_10_gram1490_run8_eq (box17503_10_gram1490_run16_eq))

private def box17503_10_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1490_run16 0 0 8 10 (-29854378347437) false).map Grid.toRows)
private def box17503_10_gram1490_left : Option (Grid 11) := box17503_10_gram1490_leftRows.map Grid.ofRows
private theorem box17503_10_gram1490_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1490_run16 0 0 8 10 (-29854378347437) false = box17503_10_gram1490_left := by decide +kernel

private def box17503_10_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1490_run16 0 0 8 10 (-29854378347437) true).map Grid.toRows)
private def box17503_10_gram1490_right : Option (Grid 11) := box17503_10_gram1490_rightRows.map Grid.ofRows
private theorem box17503_10_gram1490_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1490_run16 0 0 8 10 (-29854378347437) true = box17503_10_gram1490_right := by decide +kernel

private def box17503_10_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1490_left.bind (run row17503Orientation.signs 8 0xa84184908410409890529276954354a192a143814081a2517251215097a895a875a853a851a850a884a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1491_run0 : Option (Grid 11) := box17503_10_gram1491_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1491_run0_eq : (box17503_10_gram1490_left.bind (run row17503Orientation.signs 8 0xa84184908410409890529276954354a192a143814081a2517251215097a895a875a853a851a850a884a1a381a081a941)) = box17503_10_gram1491_run0 := by decide +kernel

private def box17503_10_gram1491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1491_run0.bind (run row17503Orientation.signs 8 0xa84184908410409890529276954354a192a143814081a2517251215097a895a8))).map Grid.toRows)
private def box17503_10_gram1491_run8 : Option (Grid 11) := box17503_10_gram1491_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1491_run8_eq : (box17503_10_gram1491_run0.bind (run row17503Orientation.signs 8 0xa84184908410409890529276954354a192a143814081a2517251215097a895a8)) = box17503_10_gram1491_run8 := by decide +kernel

private def box17503_10_gram1491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1491_run8.bind (run row17503Orientation.signs 8 0xa84184908410409890529276954354a1))).map Grid.toRows)
private def box17503_10_gram1491_run16 : Option (Grid 11) := box17503_10_gram1491_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1491_run16_eq : (box17503_10_gram1491_run8.bind (run row17503Orientation.signs 8 0xa84184908410409890529276954354a1)) = box17503_10_gram1491_run16 := by decide +kernel

private theorem box17503_10_gram1491_run : box17503_10_gram1490_left.bind (run row17503Orientation.signs 24 0xa84184908410409890529276954354a192a143814081a2517251215097a895a875a853a851a850a884a1a381a081a941) = box17503_10_gram1491_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa84184908410409890529276954354a192a143814081a2517251215097a895a875a853a851a850a884a1a381a081a941 box17503_10_gram1491_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa84184908410409890529276954354a192a143814081a2517251215097a895a8 box17503_10_gram1491_run8_eq (box17503_10_gram1491_run16_eq))

def box17503_10_gram1491 : Tree 11 := .close 24 0xa84184908410409890529276954354a192a143814081a2517251215097a895a875a853a851a850a884a1a381a081a941
private theorem box17503_10_gram1491_checked : box17503_10_gram1491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1490_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1491_run (by decide +kernel)

private def box17503_10_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1490_right.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a851a870a850a8918487a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram1492_run0 : Option (Grid 11) := box17503_10_gram1492_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1492_run0_eq : (box17503_10_gram1490_right.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a851a870a850a8918487a184a1a381a081)) = box17503_10_gram1492_run0 := by decide +kernel

private def box17503_10_gram1492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1492_run0.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a8))).map Grid.toRows)
private def box17503_10_gram1492_run8 : Option (Grid 11) := box17503_10_gram1492_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1492_run8_eq : (box17503_10_gram1492_run0.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a8)) = box17503_10_gram1492_run8 := by decide +kernel

private def box17503_10_gram1492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1492_run8.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276a2859285a94182a097a891a891839543))).map Grid.toRows)
private def box17503_10_gram1492_run16 : Option (Grid 11) := box17503_10_gram1492_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1492_run16_eq : (box17503_10_gram1492_run8.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276a2859285a94182a097a891a891839543)) = box17503_10_gram1492_run16 := by decide +kernel

private def box17503_10_gram1492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1492_run16.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276))).map Grid.toRows)
private def box17503_10_gram1492_run24 : Option (Grid 11) := box17503_10_gram1492_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1492_run24_eq : (box17503_10_gram1492_run16.bind (run row17503Orientation.signs 8 0x906292769285607282a097a890a872969276)) = box17503_10_gram1492_run24 := by decide +kernel

private def box17503_10_gram1492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1492_run24.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_10_gram1492_run32 : Option (Grid 11) := box17503_10_gram1492_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1492_run32_eq : (box17503_10_gram1492_run24.bind (run row17503Orientation.signs 1 0x9062)) = box17503_10_gram1492_run32 := by decide +kernel

private theorem box17503_10_gram1492_run : box17503_10_gram1490_right.bind (run row17503Orientation.signs 33 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a851a870a850a8918487a184a1a381a081) = box17503_10_gram1492_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a851a870a850a8918487a184a1a381a081 box17503_10_gram1492_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a8 box17503_10_gram1492_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x906292769285607282a097a890a872969276a2859285a94182a097a891a891839543 box17503_10_gram1492_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x906292769285607282a097a890a872969276 box17503_10_gram1492_run24_eq (box17503_10_gram1492_run32_eq))))

def box17503_10_gram1492 : Tree 11 := .close 33 0x906292769285607282a097a890a872969276a2859285a94182a097a891a89183954354a1a2517251a941215075a893a853a851a870a850a8918487a184a1a381a081
private theorem box17503_10_gram1492_checked : box17503_10_gram1492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1490_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1492_run (by decide +kernel)

def box17503_10_gram1490 : Tree 11 := .split 17 0x918393a8a941918393a8a941918393a887a14381a941918487a384a1a38193818031 8 10 (-29854378347437) box17503_10_gram1491 box17503_10_gram1492
private theorem box17503_10_gram1490_checked : box17503_10_gram1490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1489_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1490_run box17503_10_gram1490_left_eq box17503_10_gram1490_right_eq box17503_10_gram1491_checked box17503_10_gram1492_checked

private def box17503_10_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1489_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a94191a8a38193818031))).map Grid.toRows)
private def box17503_10_gram1493_run0 : Option (Grid 11) := box17503_10_gram1493_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1493_run0_eq : (box17503_10_gram1489_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a94191a8a38193818031)) = box17503_10_gram1493_run0 := by decide +kernel

private def box17503_10_gram1493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1493_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a89183a94193a89183))).map Grid.toRows)
private def box17503_10_gram1493_run8 : Option (Grid 11) := box17503_10_gram1493_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1493_run8_eq : (box17503_10_gram1493_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a89183a94193a89183)) = box17503_10_gram1493_run8 := by decide +kernel

private def box17503_10_gram1493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1493_run8.bind (run row17503Orientation.signs 4 0x93a891a8a94191a8))).map Grid.toRows)
private def box17503_10_gram1493_run16 : Option (Grid 11) := box17503_10_gram1493_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1493_run16_eq : (box17503_10_gram1493_run8.bind (run row17503Orientation.signs 4 0x93a891a8a94191a8)) = box17503_10_gram1493_run16 := by decide +kernel

private theorem box17503_10_gram1493_run : box17503_10_gram1489_right.bind (run row17503Orientation.signs 20 0x93a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a94191a8a38193818031) = box17503_10_gram1493_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a94191a8a38193818031 box17503_10_gram1493_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a8a94191a89183a94193a891a89183a94193a89183 box17503_10_gram1493_run8_eq (box17503_10_gram1493_run16_eq))

private def box17503_10_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1493_run16 0 0 8 10 (-29854378347437) false).map Grid.toRows)
private def box17503_10_gram1493_left : Option (Grid 11) := box17503_10_gram1493_leftRows.map Grid.ofRows
private theorem box17503_10_gram1493_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1493_run16 0 0 8 10 (-29854378347437) false = box17503_10_gram1493_left := by decide +kernel

private def box17503_10_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1493_run16 0 0 8 10 (-29854378347437) true).map Grid.toRows)
private def box17503_10_gram1493_right : Option (Grid 11) := box17503_10_gram1493_rightRows.map Grid.ofRows
private theorem box17503_10_gram1493_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1493_run16 0 0 8 10 (-29854378347437) true = box17503_10_gram1493_right := by decide +kernel

private def box17503_10_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1493_left.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a851a850a8918384a140a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1494_run0 : Option (Grid 11) := box17503_10_gram1494_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1494_run0_eq : (box17503_10_gram1493_left.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a851a850a8918384a140a1a381a081a941)) = box17503_10_gram1494_run0 := by decide +kernel

private def box17503_10_gram1494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1494_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a8))).map Grid.toRows)
private def box17503_10_gram1494_run8 : Option (Grid 11) := box17503_10_gram1494_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1494_run8_eq : (box17503_10_gram1494_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a8)) = box17503_10_gram1494_run8 := by decide +kernel

private def box17503_10_gram1494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1494_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94195a891a891839543))).map Grid.toRows)
private def box17503_10_gram1494_run16 : Option (Grid 11) := box17503_10_gram1494_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1494_run16_eq : (box17503_10_gram1494_run8.bind (run row17503Orientation.signs 8 0x843043104098905292a1a94195a891a891839543)) = box17503_10_gram1494_run16 := by decide +kernel

private def box17503_10_gram1494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1494_run16.bind (run row17503Orientation.signs 2 0x84304310))).map Grid.toRows)
private def box17503_10_gram1494_run24 : Option (Grid 11) := box17503_10_gram1494_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1494_run24_eq : (box17503_10_gram1494_run16.bind (run row17503Orientation.signs 2 0x84304310)) = box17503_10_gram1494_run24 := by decide +kernel

private theorem box17503_10_gram1494_run : box17503_10_gram1493_left.bind (run row17503Orientation.signs 26 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a851a850a8918384a140a1a381a081a941) = box17503_10_gram1494_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a851a850a8918384a140a1a381a081a941 box17503_10_gram1494_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a8 box17503_10_gram1494_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x843043104098905292a1a94195a891a891839543 box17503_10_gram1494_run16_eq (box17503_10_gram1494_run24_eq)))

def box17503_10_gram1494 : Tree 11 := .close 26 0x843043104098905292a1a94195a891a89183954354a14381a251a941215093a853a891a851a850a8918384a140a1a381a081a941
private theorem box17503_10_gram1494_checked : box17503_10_gram1494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1493_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1494_run (by decide +kernel)

private def box17503_10_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1493_right.bind (run row17503Orientation.signs 8 0x84939183438193a891a884934381a94193a853a891a851a8918384a1a381))).map Grid.toRows)
private def box17503_10_gram1495_run0 : Option (Grid 11) := box17503_10_gram1495_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1495_run0_eq : (box17503_10_gram1493_right.bind (run row17503Orientation.signs 8 0x84939183438193a891a884934381a94193a853a891a851a8918384a1a381)) = box17503_10_gram1495_run0 := by decide +kernel

private def box17503_10_gram1495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1495_run0.bind (run row17503Orientation.signs 7 0x84939183438193a891a884934381))).map Grid.toRows)
private def box17503_10_gram1495_run8 : Option (Grid 11) := box17503_10_gram1495_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1495_run8_eq : (box17503_10_gram1495_run0.bind (run row17503Orientation.signs 7 0x84939183438193a891a884934381)) = box17503_10_gram1495_run8 := by decide +kernel

private theorem box17503_10_gram1495_run : box17503_10_gram1493_right.bind (run row17503Orientation.signs 15 0x84939183438193a891a884934381a94193a853a891a851a8918384a1a381) = box17503_10_gram1495_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84939183438193a891a884934381a94193a853a891a851a8918384a1a381 box17503_10_gram1495_run0_eq (box17503_10_gram1495_run8_eq)

private def box17503_10_gram1495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1495_run8 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1495_left : Option (Grid 11) := box17503_10_gram1495_leftRows.map Grid.ofRows
private theorem box17503_10_gram1495_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1495_run8 0 0 1 10 (130056968752688) false = box17503_10_gram1495_left := by decide +kernel

private def box17503_10_gram1495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1495_run8 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1495_right : Option (Grid 11) := box17503_10_gram1495_rightRows.map Grid.ofRows
private theorem box17503_10_gram1495_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1495_run8 0 0 1 10 (130056968752688) true = box17503_10_gram1495_right := by decide +kernel

private def box17503_10_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1495_left.bind (run row17503Orientation.signs 8 0x905292a1a25195a890a850a8954354a14381a081a941))).map Grid.toRows)
private def box17503_10_gram1496_run0 : Option (Grid 11) := box17503_10_gram1496_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1496_run0_eq : (box17503_10_gram1495_left.bind (run row17503Orientation.signs 8 0x905292a1a25195a890a850a8954354a14381a081a941)) = box17503_10_gram1496_run0 := by decide +kernel

private def box17503_10_gram1496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1496_run0.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_10_gram1496_run8 : Option (Grid 11) := box17503_10_gram1496_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1496_run8_eq : (box17503_10_gram1496_run0.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_10_gram1496_run8 := by decide +kernel

private theorem box17503_10_gram1496_run : box17503_10_gram1495_left.bind (run row17503Orientation.signs 11 0x905292a1a25195a890a850a8954354a14381a081a941) = box17503_10_gram1496_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x905292a1a25195a890a850a8954354a14381a081a941 box17503_10_gram1496_run0_eq (box17503_10_gram1496_run8_eq)

def box17503_10_gram1496 : Tree 11 := .close 11 0x905292a1a25195a890a850a8954354a14381a081a941
private theorem box17503_10_gram1496_checked : box17503_10_gram1496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1495_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1496_run (by decide +kernel)

private def box17503_10_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1495_right.bind (run row17503Orientation.signs 8 0x905292a1215095a890a850a8954354a14381a081a941))).map Grid.toRows)
private def box17503_10_gram1497_run0 : Option (Grid 11) := box17503_10_gram1497_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1497_run0_eq : (box17503_10_gram1495_right.bind (run row17503Orientation.signs 8 0x905292a1215095a890a850a8954354a14381a081a941)) = box17503_10_gram1497_run0 := by decide +kernel

private def box17503_10_gram1497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1497_run0.bind (run row17503Orientation.signs 3 0x905292a12150))).map Grid.toRows)
private def box17503_10_gram1497_run8 : Option (Grid 11) := box17503_10_gram1497_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1497_run8_eq : (box17503_10_gram1497_run0.bind (run row17503Orientation.signs 3 0x905292a12150)) = box17503_10_gram1497_run8 := by decide +kernel

private theorem box17503_10_gram1497_run : box17503_10_gram1495_right.bind (run row17503Orientation.signs 11 0x905292a1215095a890a850a8954354a14381a081a941) = box17503_10_gram1497_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x905292a1215095a890a850a8954354a14381a081a941 box17503_10_gram1497_run0_eq (box17503_10_gram1497_run8_eq)

def box17503_10_gram1497 : Tree 11 := .close 11 0x905292a1215095a890a850a8954354a14381a081a941
private theorem box17503_10_gram1497_checked : box17503_10_gram1497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1495_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1497_run (by decide +kernel)

def box17503_10_gram1495 : Tree 11 := .split 15 0x84939183438193a891a884934381a94193a853a891a851a8918384a1a381 1 10 (130056968752688) box17503_10_gram1496 box17503_10_gram1497
private theorem box17503_10_gram1495_checked : box17503_10_gram1495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1493_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1495_run box17503_10_gram1495_left_eq box17503_10_gram1495_right_eq box17503_10_gram1496_checked box17503_10_gram1497_checked

def box17503_10_gram1493 : Tree 11 := .split 20 0x93a891a8a94191a89183a94193a891a89183a94193a89183a94193a89183a94191a8a38193818031 8 10 (-29854378347437) box17503_10_gram1494 box17503_10_gram1495
private theorem box17503_10_gram1493_checked : box17503_10_gram1493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1489_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1493_run box17503_10_gram1493_left_eq box17503_10_gram1493_right_eq box17503_10_gram1494_checked box17503_10_gram1495_checked

def box17503_10_gram1489 : Tree 11 := .split 0 0x0 1 8 (186794272551659) box17503_10_gram1490 box17503_10_gram1493
private theorem box17503_10_gram1489_checked : box17503_10_gram1489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1483_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1489_run box17503_10_gram1489_left_eq box17503_10_gram1489_right_eq box17503_10_gram1490_checked box17503_10_gram1493_checked

def box17503_10_gram1483 : Tree 11 := .split 4 0x9031938191839381 8 10 (-36117040247765) box17503_10_gram1484 box17503_10_gram1489
private theorem box17503_10_gram1483_checked : box17503_10_gram1483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1482_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1483_run box17503_10_gram1483_left_eq box17503_10_gram1483_right_eq box17503_10_gram1484_checked box17503_10_gram1489_checked

private def box17503_10_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1482_right.bind (run row17503Orientation.signs 4 0x91a451a491839381))).map Grid.toRows)
private def box17503_10_gram1498_run0 : Option (Grid 11) := box17503_10_gram1498_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1498_run0_eq : (box17503_10_gram1482_right.bind (run row17503Orientation.signs 4 0x91a451a491839381)) = box17503_10_gram1498_run0 := by decide +kernel

private theorem box17503_10_gram1498_run : box17503_10_gram1482_right.bind (run row17503Orientation.signs 4 0x91a451a491839381) = box17503_10_gram1498_run0 :=
  box17503_10_gram1498_run0_eq

private def box17503_10_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1498_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1498_left : Option (Grid 11) := box17503_10_gram1498_leftRows.map Grid.ofRows
private theorem box17503_10_gram1498_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1498_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1498_left := by decide +kernel

private def box17503_10_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1498_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1498_right : Option (Grid 11) := box17503_10_gram1498_rightRows.map Grid.ofRows
private theorem box17503_10_gram1498_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1498_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1498_right := by decide +kernel

private def box17503_10_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1498_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram1499_run0 : Option (Grid 11) := box17503_10_gram1499_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1499_run0_eq : (box17503_10_gram1498_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram1499_run0 := by decide +kernel

private theorem box17503_10_gram1499_run : box17503_10_gram1498_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_10_gram1499_run0 :=
  box17503_10_gram1499_run0_eq

private def box17503_10_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1499_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1499_left : Option (Grid 11) := box17503_10_gram1499_leftRows.map Grid.ofRows
private theorem box17503_10_gram1499_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1499_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1499_left := by decide +kernel

private def box17503_10_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1499_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1499_right : Option (Grid 11) := box17503_10_gram1499_rightRows.map Grid.ofRows
private theorem box17503_10_gram1499_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1499_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1499_right := by decide +kernel

private def box17503_10_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1499_left.bind (run row17503Orientation.signs 8 0x928595a8a94382a093a8a943954354a14381a25193a853a851a884a1a381a081a94190318031))).map Grid.toRows)
private def box17503_10_gram1500_run0 : Option (Grid 11) := box17503_10_gram1500_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1500_run0_eq : (box17503_10_gram1499_left.bind (run row17503Orientation.signs 8 0x928595a8a94382a093a8a943954354a14381a25193a853a851a884a1a381a081a94190318031)) = box17503_10_gram1500_run0 := by decide +kernel

private def box17503_10_gram1500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1500_run0.bind (run row17503Orientation.signs 8 0x928595a8a94382a093a8a943954354a14381a25193a8))).map Grid.toRows)
private def box17503_10_gram1500_run8 : Option (Grid 11) := box17503_10_gram1500_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1500_run8_eq : (box17503_10_gram1500_run0.bind (run row17503Orientation.signs 8 0x928595a8a94382a093a8a943954354a14381a25193a8)) = box17503_10_gram1500_run8 := by decide +kernel

private def box17503_10_gram1500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1500_run8.bind (run row17503Orientation.signs 3 0x928595a8a943))).map Grid.toRows)
private def box17503_10_gram1500_run16 : Option (Grid 11) := box17503_10_gram1500_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1500_run16_eq : (box17503_10_gram1500_run8.bind (run row17503Orientation.signs 3 0x928595a8a943)) = box17503_10_gram1500_run16 := by decide +kernel

private theorem box17503_10_gram1500_run : box17503_10_gram1499_left.bind (run row17503Orientation.signs 19 0x928595a8a94382a093a8a943954354a14381a25193a853a851a884a1a381a081a94190318031) = box17503_10_gram1500_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x928595a8a94382a093a8a943954354a14381a25193a853a851a884a1a381a081a94190318031 box17503_10_gram1500_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x928595a8a94382a093a8a943954354a14381a25193a8 box17503_10_gram1500_run8_eq (box17503_10_gram1500_run16_eq))

private def box17503_10_gram1500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1500_run16 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1500_left : Option (Grid 11) := box17503_10_gram1500_leftRows.map Grid.ofRows
private theorem box17503_10_gram1500_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1500_run16 0 0 1 10 (142582292553344) false = box17503_10_gram1500_left := by decide +kernel

private def box17503_10_gram1500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1500_run16 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1500_right : Option (Grid 11) := box17503_10_gram1500_rightRows.map Grid.ofRows
private theorem box17503_10_gram1500_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1500_run16 0 0 1 10 (142582292553344) true = box17503_10_gram1500_right := by decide +kernel

private def box17503_10_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1500_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1501_run0 : Option (Grid 11) := box17503_10_gram1501_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1501_run0_eq : (box17503_10_gram1500_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a851a850a8a94384a140a1a381a081a251)) = box17503_10_gram1501_run0 := by decide +kernel

private def box17503_10_gram1501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1501_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a8))).map Grid.toRows)
private def box17503_10_gram1501_run8 : Option (Grid 11) := box17503_10_gram1501_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1501_run8_eq : (box17503_10_gram1501_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a8)) = box17503_10_gram1501_run8 := by decide +kernel

private def box17503_10_gram1501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1501_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098))).map Grid.toRows)
private def box17503_10_gram1501_run16 : Option (Grid 11) := box17503_10_gram1501_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1501_run16_eq : (box17503_10_gram1501_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098)) = box17503_10_gram1501_run16 := by decide +kernel

private def box17503_10_gram1501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1501_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a94390439052))).map Grid.toRows)
private def box17503_10_gram1501_run24 : Option (Grid 11) := box17503_10_gram1501_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1501_run24_eq : (box17503_10_gram1501_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a94390439052)) = box17503_10_gram1501_run24 := by decide +kernel

private def box17503_10_gram1501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1501_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980))).map Grid.toRows)
private def box17503_10_gram1501_run32 : Option (Grid 11) := box17503_10_gram1501_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1501_run32_eq : (box17503_10_gram1501_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a980)) = box17503_10_gram1501_run32 := by decide +kernel

private def box17503_10_gram1501_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1501_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_10_gram1501_run40 : Option (Grid 11) := box17503_10_gram1501_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1501_run40_eq : (box17503_10_gram1501_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_10_gram1501_run40 := by decide +kernel

private theorem box17503_10_gram1501_run : box17503_10_gram1500_left.bind (run row17503Orientation.signs 41 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a851a850a8a94384a140a1a381a081a251) = box17503_10_gram1501_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a851a850a8a94384a140a1a381a081a251 box17503_10_gram1501_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a8 box17503_10_gram1501_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098 box17503_10_gram1501_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a94390439052 box17503_10_gram1501_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a251a941a04121a0a980 box17503_10_gram1501_run32_eq (box17503_10_gram1501_run40_eq)))))

def box17503_10_gram1501 : Tree 11 := .close 41 0x905292a190a150a1a251a941a04121a0a9809130a0984098a2859184a9439043905240a14381a04182a0849095a893a84098a2859285a94390439052438182a095a851a850a8a94384a140a1a381a081a251
private theorem box17503_10_gram1501_checked : box17503_10_gram1501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1500_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1501_run (by decide +kernel)

private def box17503_10_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1500_right.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1502_run0 : Option (Grid 11) := box17503_10_gram1502_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1502_run0_eq : (box17503_10_gram1500_right.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081)) = box17503_10_gram1502_run0 := by decide +kernel

private def box17503_10_gram1502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1502_run0.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a8))).map Grid.toRows)
private def box17503_10_gram1502_run8 : Option (Grid 11) := box17503_10_gram1502_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1502_run8_eq : (box17503_10_gram1502_run0.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a8)) = box17503_10_gram1502_run8 := by decide +kernel

private def box17503_10_gram1502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1502_run8.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a943904350439052))).map Grid.toRows)
private def box17503_10_gram1502_run16 : Option (Grid 11) := box17503_10_gram1502_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1502_run16_eq : (box17503_10_gram1502_run8.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a943904350439052)) = box17503_10_gram1502_run16 := by decide +kernel

private def box17503_10_gram1502_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1502_run16.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a8429840988295928590524251))).map Grid.toRows)
private def box17503_10_gram1502_run24 : Option (Grid 11) := box17503_10_gram1502_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1502_run24_eq : (box17503_10_gram1502_run16.bind (run row17503Orientation.signs 8 0x20544293504350a1a04132903240431093a8429840988295928590524251)) = box17503_10_gram1502_run24 := by decide +kernel

private def box17503_10_gram1502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1502_run24.bind (run row17503Orientation.signs 7 0x20544293504350a1a04132903240))).map Grid.toRows)
private def box17503_10_gram1502_run32 : Option (Grid 11) := box17503_10_gram1502_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1502_run32_eq : (box17503_10_gram1502_run24.bind (run row17503Orientation.signs 7 0x20544293504350a1a04132903240)) = box17503_10_gram1502_run32 := by decide +kernel

private theorem box17503_10_gram1502_run : box17503_10_gram1500_right.bind (run row17503Orientation.signs 39 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081) = box17503_10_gram1502_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081 box17503_10_gram1502_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a8 box17503_10_gram1502_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a943904350439052 box17503_10_gram1502_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x20544293504350a1a04132903240431093a8429840988295928590524251 box17503_10_gram1502_run24_eq (box17503_10_gram1502_run32_eq))))

def box17503_10_gram1502 : Tree 11 := .close 39 0x20544293504350a1a04132903240431093a842984098829592859052425182a0849095a89285a94390435043905254a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081
private theorem box17503_10_gram1502_checked : box17503_10_gram1502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1500_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1502_run (by decide +kernel)

def box17503_10_gram1500 : Tree 11 := .split 19 0x928595a8a94382a093a8a943954354a14381a25193a853a851a884a1a381a081a94190318031 1 10 (142582292553344) box17503_10_gram1501 box17503_10_gram1502
private theorem box17503_10_gram1500_checked : box17503_10_gram1500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1499_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1500_run box17503_10_gram1500_left_eq box17503_10_gram1500_right_eq box17503_10_gram1501_checked box17503_10_gram1502_checked

private def box17503_10_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1499_right.bind (run row17503Orientation.signs 8 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a94190318031))).map Grid.toRows)
private def box17503_10_gram1503_run0 : Option (Grid 11) := box17503_10_gram1503_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1503_run0_eq : (box17503_10_gram1499_right.bind (run row17503Orientation.signs 8 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a94190318031)) = box17503_10_gram1503_run0 := by decide +kernel

private def box17503_10_gram1503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1503_run0.bind (run row17503Orientation.signs 8 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a8))).map Grid.toRows)
private def box17503_10_gram1503_run8 : Option (Grid 11) := box17503_10_gram1503_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1503_run8_eq : (box17503_10_gram1503_run0.bind (run row17503Orientation.signs 8 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a8)) = box17503_10_gram1503_run8 := by decide +kernel

private def box17503_10_gram1503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1503_run8.bind (run row17503Orientation.signs 8 0xa285829595a893a89285a943215095a893a882a5))).map Grid.toRows)
private def box17503_10_gram1503_run16 : Option (Grid 11) := box17503_10_gram1503_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1503_run16_eq : (box17503_10_gram1503_run8.bind (run row17503Orientation.signs 8 0xa285829595a893a89285a943215095a893a882a5)) = box17503_10_gram1503_run16 := by decide +kernel

private def box17503_10_gram1503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1503_run16.bind (run row17503Orientation.signs 2 0xa2858295))).map Grid.toRows)
private def box17503_10_gram1503_run24 : Option (Grid 11) := box17503_10_gram1503_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1503_run24_eq : (box17503_10_gram1503_run16.bind (run row17503Orientation.signs 2 0xa2858295)) = box17503_10_gram1503_run24 := by decide +kernel

private theorem box17503_10_gram1503_run : box17503_10_gram1499_right.bind (run row17503Orientation.signs 26 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a94190318031) = box17503_10_gram1503_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a94190318031 box17503_10_gram1503_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a8 box17503_10_gram1503_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa285829595a893a89285a943215095a893a882a5 box17503_10_gram1503_run16_eq (box17503_10_gram1503_run24_eq)))

private def box17503_10_gram1503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1503_run24 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1503_left : Option (Grid 11) := box17503_10_gram1503_leftRows.map Grid.ofRows
private theorem box17503_10_gram1503_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1503_run24 0 0 1 10 (142582292553344) false = box17503_10_gram1503_left := by decide +kernel

private def box17503_10_gram1503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1503_run24 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1503_right : Option (Grid 11) := box17503_10_gram1503_rightRows.map Grid.ofRows
private theorem box17503_10_gram1503_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1503_run24 0 0 1 10 (142582292553344) true = box17503_10_gram1503_right := by decide +kernel

private def box17503_10_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1503_left.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a850a8a943904384a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1504_run0 : Option (Grid 11) := box17503_10_gram1504_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1504_run0_eq : (box17503_10_gram1503_left.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a850a8a943904384a140a1a381a081a251)) = box17503_10_gram1504_run0 := by decide +kernel

private def box17503_10_gram1504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1504_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a8))).map Grid.toRows)
private def box17503_10_gram1504_run8 : Option (Grid 11) := box17503_10_gram1504_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1504_run8_eq : (box17503_10_gram1504_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a8)) = box17503_10_gram1504_run8 := by decide +kernel

private def box17503_10_gram1504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1504_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381))).map Grid.toRows)
private def box17503_10_gram1504_run16 : Option (Grid 11) := box17503_10_gram1504_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1504_run16_eq : (box17503_10_gram1504_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381)) = box17503_10_gram1504_run16 := by decide +kernel

private def box17503_10_gram1504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1504_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a04184904098))).map Grid.toRows)
private def box17503_10_gram1504_run24 : Option (Grid 11) := box17503_10_gram1504_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1504_run24_eq : (box17503_10_gram1504_run16.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a04184904098)) = box17503_10_gram1504_run24 := by decide +kernel

private def box17503_10_gram1504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1504_run24.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a943))).map Grid.toRows)
private def box17503_10_gram1504_run32 : Option (Grid 11) := box17503_10_gram1504_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1504_run32_eq : (box17503_10_gram1504_run24.bind (run row17503Orientation.signs 8 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a943)) = box17503_10_gram1504_run32 := by decide +kernel

private def box17503_10_gram1504_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1504_run32.bind (run row17503Orientation.signs 7 0x80944093905292a150a1a251a041))).map Grid.toRows)
private def box17503_10_gram1504_run40 : Option (Grid 11) := box17503_10_gram1504_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1504_run40_eq : (box17503_10_gram1504_run32.bind (run row17503Orientation.signs 7 0x80944093905292a150a1a251a041)) = box17503_10_gram1504_run40 := by decide +kernel

private theorem box17503_10_gram1504_run : box17503_10_gram1503_left.bind (run row17503Orientation.signs 47 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a850a8a943904384a140a1a381a081a251) = box17503_10_gram1504_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a850a8a943904384a140a1a381a081a251 box17503_10_gram1504_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a8 box17503_10_gram1504_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381 box17503_10_gram1504_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a04184904098 box17503_10_gram1504_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a943 box17503_10_gram1504_run32_eq (box17503_10_gram1504_run40_eq)))))

def box17503_10_gram1504 : Tree 11 := .close 47 0x80944093905292a150a1a251a04121a0913095a893a84098a2859184a9435043905250a14381a251a041849040988295905221a095a89285a94354a14381a251503182a021a095a893a853a851a850a8a943904384a140a1a381a081a251
private theorem box17503_10_gram1504_checked : box17503_10_gram1504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1503_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1504_run (by decide +kernel)

private def box17503_10_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1503_right.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a851a850a851a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1505_run0 : Option (Grid 11) := box17503_10_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1505_run0_eq : (box17503_10_gram1503_right.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a851a850a851a4a94384a140a1a381a081)) = box17503_10_gram1505_run0 := by decide +kernel

private def box17503_10_gram1505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1505_run0.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a8))).map Grid.toRows)
private def box17503_10_gram1505_run8 : Option (Grid 11) := box17503_10_gram1505_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1505_run8_eq : (box17503_10_gram1505_run0.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a8)) = box17503_10_gram1505_run8 := by decide +kernel

private def box17503_10_gram1505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1505_run8.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a4))).map Grid.toRows)
private def box17503_10_gram1505_run16 : Option (Grid 11) := box17503_10_gram1505_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1505_run16_eq : (box17503_10_gram1505_run8.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a4)) = box17503_10_gram1505_run16 := by decide +kernel

private def box17503_10_gram1505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1505_run16.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a9439043))).map Grid.toRows)
private def box17503_10_gram1505_run24 : Option (Grid 11) := box17503_10_gram1505_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1505_run24_eq : (box17503_10_gram1505_run16.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a9439043)) = box17503_10_gram1505_run24 := by decide +kernel

private def box17503_10_gram1505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1505_run24.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941))).map Grid.toRows)
private def box17503_10_gram1505_run32 : Option (Grid 11) := box17503_10_gram1505_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1505_run32_eq : (box17503_10_gram1505_run24.bind (run row17503Orientation.signs 8 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941)) = box17503_10_gram1505_run32 := by decide +kernel

private def box17503_10_gram1505_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1505_run32.bind (run row17503Orientation.signs 6 0xa291a921a2802130321082a9))).map Grid.toRows)
private def box17503_10_gram1505_run40 : Option (Grid 11) := box17503_10_gram1505_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1505_run40_eq : (box17503_10_gram1505_run32.bind (run row17503Orientation.signs 6 0xa291a921a2802130321082a9)) = box17503_10_gram1505_run40 := by decide +kernel

private theorem box17503_10_gram1505_run : box17503_10_gram1503_right.bind (run row17503Orientation.signs 46 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a851a850a851a4a94384a140a1a381a081) = box17503_10_gram1505_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a851a850a851a4a94384a140a1a381a081 box17503_10_gram1505_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a8 box17503_10_gram1505_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a4 box17503_10_gram1505_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a9439043 box17503_10_gram1505_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941 box17503_10_gram1505_run32_eq (box17503_10_gram1505_run40_eq)))))

def box17503_10_gram1505 : Tree 11 := .close 46 0xa291a921a2802130321082a932a993a892a8a29882a591a4a251a941918021509130a310a0985098a94390439052503195a893a892a882a5829591a451a4a94354a14381a251215095a893a851a850a851a4a94384a140a1a381a081
private theorem box17503_10_gram1505_checked : box17503_10_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1503_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1505_run (by decide +kernel)

def box17503_10_gram1503 : Tree 11 := .split 26 0xa285829595a893a89285a943215095a893a882a5a943954354a14381a25193a853a851a850a884a150a1a381a081a94190318031 1 10 (142582292553344) box17503_10_gram1504 box17503_10_gram1505
private theorem box17503_10_gram1503_checked : box17503_10_gram1503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1499_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1503_run box17503_10_gram1503_left_eq box17503_10_gram1503_right_eq box17503_10_gram1504_checked box17503_10_gram1505_checked

def box17503_10_gram1499 : Tree 11 := .split 1 0x91a8 1 8 (186794272551659) box17503_10_gram1500 box17503_10_gram1503
private theorem box17503_10_gram1499_checked : box17503_10_gram1499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1498_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1499_run box17503_10_gram1499_left_eq box17503_10_gram1499_right_eq box17503_10_gram1500_checked box17503_10_gram1503_checked

private def box17503_10_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1498_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_10_gram1506_run0 : Option (Grid 11) := box17503_10_gram1506_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1506_run0_eq : (box17503_10_gram1498_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_10_gram1506_run0 := by decide +kernel

private theorem box17503_10_gram1506_run : box17503_10_gram1498_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_10_gram1506_run0 :=
  box17503_10_gram1506_run0_eq

private def box17503_10_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1506_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1506_left : Option (Grid 11) := box17503_10_gram1506_leftRows.map Grid.ofRows
private theorem box17503_10_gram1506_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1506_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1506_left := by decide +kernel

private def box17503_10_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1506_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1506_right : Option (Grid 11) := box17503_10_gram1506_rightRows.map Grid.ofRows
private theorem box17503_10_gram1506_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1506_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1506_right := by decide +kernel

private def box17503_10_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1506_left.bind (run row17503Orientation.signs 8 0x93a8a9419183a25193a851a8a381a94190318031))).map Grid.toRows)
private def box17503_10_gram1507_run0 : Option (Grid 11) := box17503_10_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1507_run0_eq : (box17503_10_gram1506_left.bind (run row17503Orientation.signs 8 0x93a8a9419183a25193a851a8a381a94190318031)) = box17503_10_gram1507_run0 := by decide +kernel

private def box17503_10_gram1507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1507_run0.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_10_gram1507_run8 : Option (Grid 11) := box17503_10_gram1507_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1507_run8_eq : (box17503_10_gram1507_run0.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_10_gram1507_run8 := by decide +kernel

private theorem box17503_10_gram1507_run : box17503_10_gram1506_left.bind (run row17503Orientation.signs 10 0x93a8a9419183a25193a851a8a381a94190318031) = box17503_10_gram1507_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a9419183a25193a851a8a381a94190318031 box17503_10_gram1507_run0_eq (box17503_10_gram1507_run8_eq)

private def box17503_10_gram1507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1507_run8 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1507_left : Option (Grid 11) := box17503_10_gram1507_leftRows.map Grid.ofRows
private theorem box17503_10_gram1507_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1507_run8 0 0 1 10 (142582292553344) false = box17503_10_gram1507_left := by decide +kernel

private def box17503_10_gram1507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1507_run8 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1507_right : Option (Grid 11) := box17503_10_gram1507_rightRows.map Grid.ofRows
private theorem box17503_10_gram1507_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1507_run8 0 0 1 10 (142582292553344) true = box17503_10_gram1507_right := by decide +kernel

private def box17503_10_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1507_left.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1508_run0 : Option (Grid 11) := box17503_10_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1508_run0_eq : (box17503_10_gram1507_left.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251)) = box17503_10_gram1508_run0 := by decide +kernel

private def box17503_10_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1508_run0.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8))).map Grid.toRows)
private def box17503_10_gram1508_run8 : Option (Grid 11) := box17503_10_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1508_run8_eq : (box17503_10_gram1508_run0.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8)) = box17503_10_gram1508_run8 := by decide +kernel

private def box17503_10_gram1508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1508_run8.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a2859543))).map Grid.toRows)
private def box17503_10_gram1508_run16 : Option (Grid 11) := box17503_10_gram1508_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1508_run16_eq : (box17503_10_gram1508_run8.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a2859543)) = box17503_10_gram1508_run16 := by decide +kernel

private def box17503_10_gram1508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1508_run16.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285))).map Grid.toRows)
private def box17503_10_gram1508_run24 : Option (Grid 11) := box17503_10_gram1508_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1508_run24_eq : (box17503_10_gram1508_run16.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285)) = box17503_10_gram1508_run24 := by decide +kernel

private def box17503_10_gram1508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1508_run24.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072))).map Grid.toRows)
private def box17503_10_gram1508_run32 : Option (Grid 11) := box17503_10_gram1508_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1508_run32_eq : (box17503_10_gram1508_run24.bind (run row17503Orientation.signs 8 0x84104098906240a1a041849090a8409892856072)) = box17503_10_gram1508_run32 := by decide +kernel

private def box17503_10_gram1508_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1508_run32.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_10_gram1508_run40 : Option (Grid 11) := box17503_10_gram1508_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1508_run40_eq : (box17503_10_gram1508_run32.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_10_gram1508_run40 := by decide +kernel

private theorem box17503_10_gram1508_run : box17503_10_gram1507_left.bind (run row17503Orientation.signs 42 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251) = box17503_10_gram1508_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251 box17503_10_gram1508_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8 box17503_10_gram1508_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a2859543 box17503_10_gram1508_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285 box17503_10_gram1508_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098906240a1a041849090a8409892856072 box17503_10_gram1508_run32_eq (box17503_10_gram1508_run40_eq)))))

def box17503_10_gram1508 : Tree 11 := .close 42 0x84104098906240a1a041849090a8409892856072905282a07296a285928582a097a8a285a94182a0a285918382a093a8a285954354a14381a94182a053a851a870a850a8918487a3918384a140a1a381a081a251
private theorem box17503_10_gram1508_checked : box17503_10_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1507_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1508_run (by decide +kernel)

private def box17503_10_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1507_right.bind (run row17503Orientation.signs 8 0x84904098905295a89285a943954354a1438182a053a851a850a851a484a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1509_run0 : Option (Grid 11) := box17503_10_gram1509_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1509_run0_eq : (box17503_10_gram1507_right.bind (run row17503Orientation.signs 8 0x84904098905295a89285a943954354a1438182a053a851a850a851a484a140a1a381a081)) = box17503_10_gram1509_run0 := by decide +kernel

private def box17503_10_gram1509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1509_run0.bind (run row17503Orientation.signs 8 0x84904098905295a89285a943954354a1438182a0))).map Grid.toRows)
private def box17503_10_gram1509_run8 : Option (Grid 11) := box17503_10_gram1509_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1509_run8_eq : (box17503_10_gram1509_run0.bind (run row17503Orientation.signs 8 0x84904098905295a89285a943954354a1438182a0)) = box17503_10_gram1509_run8 := by decide +kernel

private def box17503_10_gram1509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1509_run8.bind (run row17503Orientation.signs 2 0x84904098))).map Grid.toRows)
private def box17503_10_gram1509_run16 : Option (Grid 11) := box17503_10_gram1509_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1509_run16_eq : (box17503_10_gram1509_run8.bind (run row17503Orientation.signs 2 0x84904098)) = box17503_10_gram1509_run16 := by decide +kernel

private theorem box17503_10_gram1509_run : box17503_10_gram1507_right.bind (run row17503Orientation.signs 18 0x84904098905295a89285a943954354a1438182a053a851a850a851a484a140a1a381a081) = box17503_10_gram1509_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x84904098905295a89285a943954354a1438182a053a851a850a851a484a140a1a381a081 box17503_10_gram1509_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x84904098905295a89285a943954354a1438182a0 box17503_10_gram1509_run8_eq (box17503_10_gram1509_run16_eq))

def box17503_10_gram1509 : Tree 11 := .close 18 0x84904098905295a89285a943954354a1438182a053a851a850a851a484a140a1a381a081
private theorem box17503_10_gram1509_checked : box17503_10_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1507_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1509_run (by decide +kernel)

def box17503_10_gram1507 : Tree 11 := .split 10 0x93a8a9419183a25193a851a8a381a94190318031 1 10 (142582292553344) box17503_10_gram1508 box17503_10_gram1509
private theorem box17503_10_gram1507_checked : box17503_10_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1506_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1507_run box17503_10_gram1507_left_eq box17503_10_gram1507_right_eq box17503_10_gram1508_checked box17503_10_gram1509_checked

private def box17503_10_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1506_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a853a851a884a1a3815081a94190318031))).map Grid.toRows)
private def box17503_10_gram1510_run0 : Option (Grid 11) := box17503_10_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1510_run0_eq : (box17503_10_gram1506_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a853a851a884a1a3815081a94190318031)) = box17503_10_gram1510_run0 := by decide +kernel

private def box17503_10_gram1510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1510_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8))).map Grid.toRows)
private def box17503_10_gram1510_run8 : Option (Grid 11) := box17503_10_gram1510_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1510_run8_eq : (box17503_10_gram1510_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8)) = box17503_10_gram1510_run8 := by decide +kernel

private theorem box17503_10_gram1510_run : box17503_10_gram1506_right.bind (run row17503Orientation.signs 16 0x918393a8a941918393a8a941918393a853a851a884a1a3815081a94190318031) = box17503_10_gram1510_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a941918393a8a941918393a853a851a884a1a3815081a94190318031 box17503_10_gram1510_run0_eq (box17503_10_gram1510_run8_eq)

private def box17503_10_gram1510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1510_run8 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1510_left : Option (Grid 11) := box17503_10_gram1510_leftRows.map Grid.ofRows
private theorem box17503_10_gram1510_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1510_run8 0 0 1 10 (142582292553344) false = box17503_10_gram1510_left := by decide +kernel

private def box17503_10_gram1510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1510_run8 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1510_right : Option (Grid 11) := box17503_10_gram1510_rightRows.map Grid.ofRows
private theorem box17503_10_gram1510_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1510_run8 0 0 1 10 (142582292553344) true = box17503_10_gram1510_right := by decide +kernel

private def box17503_10_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1510_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a89184954384a154a140a1a3814381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1511_run0 : Option (Grid 11) := box17503_10_gram1511_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1511_run0_eq : (box17503_10_gram1510_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a89184954384a154a140a1a3814381a081a251a941)) = box17503_10_gram1511_run0 := by decide +kernel

private def box17503_10_gram1511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1511_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a891849543))).map Grid.toRows)
private def box17503_10_gram1511_run8 : Option (Grid 11) := box17503_10_gram1511_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1511_run8_eq : (box17503_10_gram1511_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a891849543)) = box17503_10_gram1511_run8 := by decide +kernel

private def box17503_10_gram1511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1511_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a8409892859043905292a1a251a9415031))).map Grid.toRows)
private def box17503_10_gram1511_run16 : Option (Grid 11) := box17503_10_gram1511_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1511_run16_eq : (box17503_10_gram1511_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a8409892859043905292a1a251a9415031)) = box17503_10_gram1511_run16 := by decide +kernel

private def box17503_10_gram1511_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1511_run16.bind (run row17503Orientation.signs 7 0x8094905250a140a1a041849095a8))).map Grid.toRows)
private def box17503_10_gram1511_run24 : Option (Grid 11) := box17503_10_gram1511_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1511_run24_eq : (box17503_10_gram1511_run16.bind (run row17503Orientation.signs 7 0x8094905250a140a1a041849095a8)) = box17503_10_gram1511_run24 := by decide +kernel

private theorem box17503_10_gram1511_run : box17503_10_gram1510_left.bind (run row17503Orientation.signs 31 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a89184954384a154a140a1a3814381a081a251a941) = box17503_10_gram1511_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a89184954384a154a140a1a3814381a081a251a941 box17503_10_gram1511_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a891849543 box17503_10_gram1511_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905250a140a1a041849095a8409892859043905292a1a251a9415031 box17503_10_gram1511_run16_eq (box17503_10_gram1511_run24_eq)))

def box17503_10_gram1511 : Tree 11 := .close 31 0x8094905250a140a1a041849095a8409892859043905292a1a251a941503182a0215095a853a851a850a89184954384a154a140a1a3814381a081a251a941
private theorem box17503_10_gram1511_checked : box17503_10_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1510_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1511_run (by decide +kernel)

private def box17503_10_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1510_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1512_run0 : Option (Grid 11) := box17503_10_gram1512_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1512_run0_eq : (box17503_10_gram1510_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941)) = box17503_10_gram1512_run0 := by decide +kernel

private def box17503_10_gram1512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1512_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a49543))).map Grid.toRows)
private def box17503_10_gram1512_run8 : Option (Grid 11) := box17503_10_gram1512_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1512_run8_eq : (box17503_10_gram1512_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a49543)) = box17503_10_gram1512_run8 := by decide +kernel

private def box17503_10_gram1512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1512_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0))).map Grid.toRows)
private def box17503_10_gram1512_run16 : Option (Grid 11) := box17503_10_gram1512_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1512_run16_eq : (box17503_10_gram1512_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0)) = box17503_10_gram1512_run16 := by decide +kernel

private def box17503_10_gram1512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1512_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a943))).map Grid.toRows)
private def box17503_10_gram1512_run24 : Option (Grid 11) := box17503_10_gram1512_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1512_run24_eq : (box17503_10_gram1512_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a840989285a943)) = box17503_10_gram1512_run24 := by decide +kernel

private def box17503_10_gram1512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1512_run24.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_10_gram1512_run32 : Option (Grid 11) := box17503_10_gram1512_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1512_run32_eq : (box17503_10_gram1512_run24.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_10_gram1512_run32 := by decide +kernel

private theorem box17503_10_gram1512_run : box17503_10_gram1510_right.bind (run row17503Orientation.signs 35 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941) = box17503_10_gram1512_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941 box17503_10_gram1512_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a49543 box17503_10_gram1512_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0 box17503_10_gram1512_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094905250a140a1a041849095a840989285a943 box17503_10_gram1512_run24_eq (box17503_10_gram1512_run32_eq))))

def box17503_10_gram1512 : Tree 11 := .close 35 0x40988094905250a140a1a041849095a840989285a9439043905292a14381a251a941503182a0215095a853a851a850a891a451a4954384a154a140a1a3814381a081a251a941
private theorem box17503_10_gram1512_checked : box17503_10_gram1512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1510_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1512_run (by decide +kernel)

def box17503_10_gram1510 : Tree 11 := .split 16 0x918393a8a941918393a8a941918393a853a851a884a1a3815081a94190318031 1 10 (142582292553344) box17503_10_gram1511 box17503_10_gram1512
private theorem box17503_10_gram1510_checked : box17503_10_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1506_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1510_run box17503_10_gram1510_left_eq box17503_10_gram1510_right_eq box17503_10_gram1511_checked box17503_10_gram1512_checked

def box17503_10_gram1506 : Tree 11 := .split 1 0x9381 1 8 (186794272551659) box17503_10_gram1507 box17503_10_gram1510
private theorem box17503_10_gram1506_checked : box17503_10_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1498_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1506_run box17503_10_gram1506_left_eq box17503_10_gram1506_right_eq box17503_10_gram1507_checked box17503_10_gram1510_checked

def box17503_10_gram1498 : Tree 11 := .split 4 0x91a451a491839381 8 10 (-36117040247765) box17503_10_gram1499 box17503_10_gram1506
private theorem box17503_10_gram1498_checked : box17503_10_gram1498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1482_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1498_run box17503_10_gram1498_left_eq box17503_10_gram1498_right_eq box17503_10_gram1499_checked box17503_10_gram1506_checked

def box17503_10_gram1482 : Tree 11 := .split 2 0x91838431 1 10 (136319630653016) box17503_10_gram1483 box17503_10_gram1498
theorem box17503_10_gram1482_checked : box17503_10_gram1482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1466_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1482_run box17503_10_gram1482_left_eq box17503_10_gram1482_right_eq box17503_10_gram1483_checked box17503_10_gram1498_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
