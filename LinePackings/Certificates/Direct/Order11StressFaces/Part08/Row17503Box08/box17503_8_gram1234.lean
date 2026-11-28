module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1218_right.bind (run row17503Orientation.signs 4 0x9183938191838431))).map Grid.toRows)
private def box17503_8_gram1234_run0 : Option (Grid 11) := box17503_8_gram1234_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1234_run0_eq : (box17503_8_gram1218_right.bind (run row17503Orientation.signs 4 0x9183938191838431)) = box17503_8_gram1234_run0 := by decide +kernel

private theorem box17503_8_gram1234_run : box17503_8_gram1218_right.bind (run row17503Orientation.signs 4 0x9183938191838431) = box17503_8_gram1234_run0 :=
  box17503_8_gram1234_run0_eq

private def box17503_8_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1234_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1234_left : Option (Grid 11) := box17503_8_gram1234_leftRows.map Grid.ofRows
private theorem box17503_8_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1234_run0 0 0 1 10 (134972278045933) false = box17503_8_gram1234_left := by decide +kernel

private def box17503_8_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1234_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1234_right : Option (Grid 11) := box17503_8_gram1234_rightRows.map Grid.ofRows
private theorem box17503_8_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1234_run0 0 0 1 10 (134972278045933) true = box17503_8_gram1234_right := by decide +kernel

private def box17503_8_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1234_left.bind (run row17503Orientation.signs 4 0xa941903191839381))).map Grid.toRows)
private def box17503_8_gram1235_run0 : Option (Grid 11) := box17503_8_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1235_run0_eq : (box17503_8_gram1234_left.bind (run row17503Orientation.signs 4 0xa941903191839381)) = box17503_8_gram1235_run0 := by decide +kernel

private theorem box17503_8_gram1235_run : box17503_8_gram1234_left.bind (run row17503Orientation.signs 4 0xa941903191839381) = box17503_8_gram1235_run0 :=
  box17503_8_gram1235_run0_eq

private def box17503_8_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1235_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1235_left : Option (Grid 11) := box17503_8_gram1235_leftRows.map Grid.ofRows
private theorem box17503_8_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1235_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1235_left := by decide +kernel

private def box17503_8_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1235_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1235_right : Option (Grid 11) := box17503_8_gram1235_rightRows.map Grid.ofRows
private theorem box17503_8_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1235_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1235_right := by decide +kernel

private def box17503_8_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1235_left.bind (run row17503Orientation.signs 4 0x74a1745154a151a8))).map Grid.toRows)
private def box17503_8_gram1236_run0 : Option (Grid 11) := box17503_8_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1236_run0_eq : (box17503_8_gram1235_left.bind (run row17503Orientation.signs 4 0x74a1745154a151a8)) = box17503_8_gram1236_run0 := by decide +kernel

private theorem box17503_8_gram1236_run : box17503_8_gram1235_left.bind (run row17503Orientation.signs 4 0x74a1745154a151a8) = box17503_8_gram1236_run0 :=
  box17503_8_gram1236_run0_eq

private def box17503_8_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1236_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1236_left : Option (Grid 11) := box17503_8_gram1236_leftRows.map Grid.ofRows
private theorem box17503_8_gram1236_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1236_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1236_left := by decide +kernel

private def box17503_8_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1236_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1236_right : Option (Grid 11) := box17503_8_gram1236_rightRows.map Grid.ofRows
private theorem box17503_8_gram1236_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1236_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1236_right := by decide +kernel

private def box17503_8_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1236_left.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1237_run0 : Option (Grid 11) := box17503_8_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1237_run0_eq : (box17503_8_gram1236_left.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a851a850a8918484a1a3819381a0818031)) = box17503_8_gram1237_run0 := by decide +kernel

private def box17503_8_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1237_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a8))).map Grid.toRows)
private def box17503_8_gram1237_run8 : Option (Grid 11) := box17503_8_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1237_run8_eq : (box17503_8_gram1237_run0.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a8)) = box17503_8_gram1237_run8 := by decide +kernel

private def box17503_8_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1237_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a09183))).map Grid.toRows)
private def box17503_8_gram1237_run16 : Option (Grid 11) := box17503_8_gram1237_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1237_run16_eq : (box17503_8_gram1237_run8.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a09183)) = box17503_8_gram1237_run16 := by decide +kernel

private def box17503_8_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1237_run16.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a285))).map Grid.toRows)
private def box17503_8_gram1237_run24 : Option (Grid 11) := box17503_8_gram1237_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1237_run24_eq : (box17503_8_gram1237_run16.bind (run row17503Orientation.signs 8 0x9276928597a49543725182a021a0a98043104098a285905282a0a285)) = box17503_8_gram1237_run24 := by decide +kernel

private def box17503_8_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1237_run24.bind (run row17503Orientation.signs 6 0x9276928597a49543725182a0))).map Grid.toRows)
private def box17503_8_gram1237_run32 : Option (Grid 11) := box17503_8_gram1237_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1237_run32_eq : (box17503_8_gram1237_run24.bind (run row17503Orientation.signs 6 0x9276928597a49543725182a0)) = box17503_8_gram1237_run32 := by decide +kernel

private theorem box17503_8_gram1237_run : box17503_8_gram1236_left.bind (run row17503Orientation.signs 38 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a851a850a8918484a1a3819381a0818031) = box17503_8_gram1237_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a851a850a8918484a1a3819381a0818031 box17503_8_gram1237_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a8 box17503_8_gram1237_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a09183 box17503_8_gram1237_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9276928597a49543725182a021a0a98043104098a285905282a0a285 box17503_8_gram1237_run24_eq (box17503_8_gram1237_run32_eq))))

def box17503_8_gram1237 : Tree 11 := .close 38 0x9276928597a49543725182a021a0a98043104098a285905282a0a2859285954382a093a8a285a94182a0918375a154a143814081a251215093a853a851a850a8918484a1a3819381a0818031
private theorem box17503_8_gram1237_checked : box17503_8_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1236_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1237_run (by decide +kernel)

private def box17503_8_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1236_right.bind (run row17503Orientation.signs 8 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a851a850a8918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1238_run0 : Option (Grid 11) := box17503_8_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1238_run0_eq : (box17503_8_gram1236_right.bind (run row17503Orientation.signs 8 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a851a850a8918384a1a3819381a0818031)) = box17503_8_gram1238_run0 := by decide +kernel

private def box17503_8_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1238_run0.bind (run row17503Orientation.signs 8 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a8))).map Grid.toRows)
private def box17503_8_gram1238_run8 : Option (Grid 11) := box17503_8_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1238_run8_eq : (box17503_8_gram1238_run0.bind (run row17503Orientation.signs 8 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a8)) = box17503_8_gram1238_run8 := by decide +kernel

private def box17503_8_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1238_run8.bind (run row17503Orientation.signs 8 0x918395a893a8a941918393a8a94191839543))).map Grid.toRows)
private def box17503_8_gram1238_run16 : Option (Grid 11) := box17503_8_gram1238_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1238_run16_eq : (box17503_8_gram1238_run8.bind (run row17503Orientation.signs 8 0x918395a893a8a941918393a8a94191839543)) = box17503_8_gram1238_run16 := by decide +kernel

private def box17503_8_gram1238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1238_run16.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_8_gram1238_run24 : Option (Grid 11) := box17503_8_gram1238_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1238_run24_eq : (box17503_8_gram1238_run16.bind (run row17503Orientation.signs 1 0x9183)) = box17503_8_gram1238_run24 := by decide +kernel

private theorem box17503_8_gram1238_run : box17503_8_gram1236_right.bind (run row17503Orientation.signs 25 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a851a850a8918384a1a3819381a0818031) = box17503_8_gram1238_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a851a850a8918384a1a3819381a0818031 box17503_8_gram1238_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a8 box17503_8_gram1238_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x918395a893a8a941918393a8a94191839543 box17503_8_gram1238_run16_eq (box17503_8_gram1238_run24_eq)))

private def box17503_8_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1238_run24 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1238_left : Option (Grid 11) := box17503_8_gram1238_leftRows.map Grid.ofRows
private theorem box17503_8_gram1238_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1238_run24 0 0 1 10 (128660853898095) false = box17503_8_gram1238_left := by decide +kernel

private def box17503_8_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1238_run24 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1238_right : Option (Grid 11) := box17503_8_gram1238_rightRows.map Grid.ofRows
private theorem box17503_8_gram1238_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1238_run24 0 0 1 10 (128660853898095) true = box17503_8_gram1238_right := by decide +kernel

private def box17503_8_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1238_left.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8918487a375a184a1a381a081a251a941))).map Grid.toRows)
private def box17503_8_gram1239_run0 : Option (Grid 11) := box17503_8_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1239_run0_eq : (box17503_8_gram1238_left.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8918487a375a184a1a381a081a251a941)) = box17503_8_gram1239_run0 := by decide +kernel

private def box17503_8_gram1239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1239_run0.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8))).map Grid.toRows)
private def box17503_8_gram1239_run8 : Option (Grid 11) := box17503_8_gram1239_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1239_run8_eq : (box17503_8_gram1239_run0.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8)) = box17503_8_gram1239_run8 := by decide +kernel

private def box17503_8_gram1239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1239_run8.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251))).map Grid.toRows)
private def box17503_8_gram1239_run16 : Option (Grid 11) := box17503_8_gram1239_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1239_run16_eq : (box17503_8_gram1239_run8.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251)) = box17503_8_gram1239_run16 := by decide +kernel

private def box17503_8_gram1239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1239_run16.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a098))).map Grid.toRows)
private def box17503_8_gram1239_run24 : Option (Grid 11) := box17503_8_gram1239_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1239_run24_eq : (box17503_8_gram1239_run16.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a098)) = box17503_8_gram1239_run24 := by decide +kernel

private def box17503_8_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1239_run24.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941))).map Grid.toRows)
private def box17503_8_gram1239_run32 : Option (Grid 11) := box17503_8_gram1239_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1239_run32_eq : (box17503_8_gram1239_run24.bind (run row17503Orientation.signs 8 0x10535092905292a190a150a1a271a251a941)) = box17503_8_gram1239_run32 := by decide +kernel

private def box17503_8_gram1239_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1239_run32.bind (run row17503Orientation.signs 1 0x1053))).map Grid.toRows)
private def box17503_8_gram1239_run40 : Option (Grid 11) := box17503_8_gram1239_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1239_run40_eq : (box17503_8_gram1239_run32.bind (run row17503Orientation.signs 1 0x1053)) = box17503_8_gram1239_run40 := by decide +kernel

private theorem box17503_8_gram1239_run : box17503_8_gram1238_left.bind (run row17503Orientation.signs 41 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8918487a375a184a1a381a081a251a941) = box17503_8_gram1239_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8918487a375a184a1a381a081a251a941 box17503_8_gram1239_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8 box17503_8_gram1239_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251 box17503_8_gram1239_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a098 box17503_8_gram1239_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x10535092905292a190a150a1a271a251a941 box17503_8_gram1239_run32_eq (box17503_8_gram1239_run40_eq)))))

def box17503_8_gram1239 : Tree 11 := .close 41 0x10535092905292a190a150a1a271a251a941a04121a0a9809180913093a890a8a0984098729692769285905292a1a2517251a94182a0215097a895a853a851a850a8918487a375a184a1a381a081a251a941
private theorem box17503_8_gram1239_checked : box17503_8_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1238_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1239_run (by decide +kernel)

private def box17503_8_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1238_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a850a89285918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram1240_run0 : Option (Grid 11) := box17503_8_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1240_run0_eq : (box17503_8_gram1238_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a850a89285918484a140a1a381a081a941)) = box17503_8_gram1240_run0 := by decide +kernel

private def box17503_8_gram1240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1240_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a8))).map Grid.toRows)
private def box17503_8_gram1240_run8 : Option (Grid 11) := box17503_8_gram1240_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1240_run8_eq : (box17503_8_gram1240_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a8)) = box17503_8_gram1240_run8 := by decide +kernel

private def box17503_8_gram1240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1240_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098))).map Grid.toRows)
private def box17503_8_gram1240_run16 : Option (Grid 11) := box17503_8_gram1240_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1240_run16_eq : (box17503_8_gram1240_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098)) = box17503_8_gram1240_run16 := by decide +kernel

private def box17503_8_gram1240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1240_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a84098))).map Grid.toRows)
private def box17503_8_gram1240_run24 : Option (Grid 11) := box17503_8_gram1240_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1240_run24_eq : (box17503_8_gram1240_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a0a9809140913093a850a84098)) = box17503_8_gram1240_run24 := by decide +kernel

private def box17503_8_gram1240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1240_run24.bind (run row17503Orientation.signs 6 0x905292a190a150a1a251a941))).map Grid.toRows)
private def box17503_8_gram1240_run32 : Option (Grid 11) := box17503_8_gram1240_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1240_run32_eq : (box17503_8_gram1240_run24.bind (run row17503Orientation.signs 6 0x905292a190a150a1a251a941)) = box17503_8_gram1240_run32 := by decide +kernel

private theorem box17503_8_gram1240_run : box17503_8_gram1238_right.bind (run row17503Orientation.signs 38 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a850a89285918484a140a1a381a081a941) = box17503_8_gram1240_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a850a89285918484a140a1a381a081a941 box17503_8_gram1240_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a8 box17503_8_gram1240_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098 box17503_8_gram1240_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a190a150a1a251a941a04121a0a9809140913093a850a84098 box17503_8_gram1240_run24_eq (box17503_8_gram1240_run32_eq))))

def box17503_8_gram1240 : Tree 11 := .close 38 0x905292a190a150a1a251a941a04121a0a9809140913093a850a8409891849052a251a0418490215095a84098928590439052a94182a095a893a851a850a89285918484a140a1a381a081a941
private theorem box17503_8_gram1240_checked : box17503_8_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1238_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1240_run (by decide +kernel)

def box17503_8_gram1238 : Tree 11 := .split 25 0x918395a893a8a941918393a8a9419183954382a093a854a14381a251a941215053a851a850a8918384a1a3819381a0818031 1 10 (128660853898095) box17503_8_gram1239 box17503_8_gram1240
private theorem box17503_8_gram1238_checked : box17503_8_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1236_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1238_run box17503_8_gram1238_left_eq box17503_8_gram1238_right_eq box17503_8_gram1239_checked box17503_8_gram1240_checked

def box17503_8_gram1236 : Tree 11 := .split 4 0x74a1745154a151a8 1 8 (185849149819938) box17503_8_gram1237 box17503_8_gram1238
private theorem box17503_8_gram1236_checked : box17503_8_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1235_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1236_run box17503_8_gram1236_left_eq box17503_8_gram1236_right_eq box17503_8_gram1237_checked box17503_8_gram1238_checked

private def box17503_8_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1235_right.bind (run row17503Orientation.signs 3 0x87a575a151a8))).map Grid.toRows)
private def box17503_8_gram1241_run0 : Option (Grid 11) := box17503_8_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1241_run0_eq : (box17503_8_gram1235_right.bind (run row17503Orientation.signs 3 0x87a575a151a8)) = box17503_8_gram1241_run0 := by decide +kernel

private theorem box17503_8_gram1241_run : box17503_8_gram1235_right.bind (run row17503Orientation.signs 3 0x87a575a151a8) = box17503_8_gram1241_run0 :=
  box17503_8_gram1241_run0_eq

private def box17503_8_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1241_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1241_left : Option (Grid 11) := box17503_8_gram1241_leftRows.map Grid.ofRows
private theorem box17503_8_gram1241_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1241_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1241_left := by decide +kernel

private def box17503_8_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1241_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1241_right : Option (Grid 11) := box17503_8_gram1241_rightRows.map Grid.ofRows
private theorem box17503_8_gram1241_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1241_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1241_right := by decide +kernel

private def box17503_8_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1241_left.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1242_run0 : Option (Grid 11) := box17503_8_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1242_run0_eq : (box17503_8_gram1241_left.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a89184918387a184a1a3819381a0818031)) = box17503_8_gram1242_run0 := by decide +kernel

private def box17503_8_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1242_run0.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a8))).map Grid.toRows)
private def box17503_8_gram1242_run8 : Option (Grid 11) := box17503_8_gram1242_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1242_run8_eq : (box17503_8_gram1242_run0.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a8)) = box17503_8_gram1242_run8 := by decide +kernel

private def box17503_8_gram1242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1242_run8.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a8))).map Grid.toRows)
private def box17503_8_gram1242_run16 : Option (Grid 11) := box17503_8_gram1242_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1242_run16_eq : (box17503_8_gram1242_run8.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a8)) = box17503_8_gram1242_run16 := by decide +kernel

private def box17503_8_gram1242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1242_run16.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8))).map Grid.toRows)
private def box17503_8_gram1242_run24 : Option (Grid 11) := box17503_8_gram1242_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1242_run24_eq : (box17503_8_gram1242_run16.bind (run row17503Orientation.signs 8 0x4098906292a8a285607282a07296a285928582a097a8)) = box17503_8_gram1242_run24 := by decide +kernel

private def box17503_8_gram1242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1242_run24.bind (run row17503Orientation.signs 3 0x4098906292a8))).map Grid.toRows)
private def box17503_8_gram1242_run32 : Option (Grid 11) := box17503_8_gram1242_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1242_run32_eq : (box17503_8_gram1242_run24.bind (run row17503Orientation.signs 3 0x4098906292a8)) = box17503_8_gram1242_run32 := by decide +kernel

private theorem box17503_8_gram1242_run : box17503_8_gram1241_left.bind (run row17503Orientation.signs 35 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a89184918387a184a1a3819381a0818031) = box17503_8_gram1242_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a89184918387a184a1a3819381a0818031 box17503_8_gram1242_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a8 box17503_8_gram1242_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a8 box17503_8_gram1242_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x4098906292a8a285607282a07296a285928582a097a8 box17503_8_gram1242_run24_eq (box17503_8_gram1242_run32_eq))))

def box17503_8_gram1242 : Tree 11 := .close 35 0x4098906292a8a285607282a07296a285928582a097a8a285a94182a0a2859183954382a093a854a143814081a251a94153a851a870a89184918387a184a1a3819381a0818031
private theorem box17503_8_gram1242_checked : box17503_8_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1241_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1242_run (by decide +kernel)

private def box17503_8_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1241_right.bind (run row17503Orientation.signs 8 0x84939183438193a891a88493a94193a891a84381a941918393a8a94151a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_8_gram1243_run0 : Option (Grid 11) := box17503_8_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1243_run0_eq : (box17503_8_gram1241_right.bind (run row17503Orientation.signs 8 0x84939183438193a891a88493a94193a891a84381a941918393a8a94151a89184918384a1a38193818031)) = box17503_8_gram1243_run0 := by decide +kernel

private def box17503_8_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1243_run0.bind (run row17503Orientation.signs 8 0x84939183438193a891a88493a94193a891a84381a941918393a8))).map Grid.toRows)
private def box17503_8_gram1243_run8 : Option (Grid 11) := box17503_8_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1243_run8_eq : (box17503_8_gram1243_run0.bind (run row17503Orientation.signs 8 0x84939183438193a891a88493a94193a891a84381a941918393a8)) = box17503_8_gram1243_run8 := by decide +kernel

private def box17503_8_gram1243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1243_run8.bind (run row17503Orientation.signs 5 0x84939183438193a891a8))).map Grid.toRows)
private def box17503_8_gram1243_run16 : Option (Grid 11) := box17503_8_gram1243_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1243_run16_eq : (box17503_8_gram1243_run8.bind (run row17503Orientation.signs 5 0x84939183438193a891a8)) = box17503_8_gram1243_run16 := by decide +kernel

private theorem box17503_8_gram1243_run : box17503_8_gram1241_right.bind (run row17503Orientation.signs 21 0x84939183438193a891a88493a94193a891a84381a941918393a8a94151a89184918384a1a38193818031) = box17503_8_gram1243_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x84939183438193a891a88493a94193a891a84381a941918393a8a94151a89184918384a1a38193818031 box17503_8_gram1243_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x84939183438193a891a88493a94193a891a84381a941918393a8 box17503_8_gram1243_run8_eq (box17503_8_gram1243_run16_eq))

private def box17503_8_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1243_run16 0 0 1 10 (128660853898095) false).map Grid.toRows)
private def box17503_8_gram1243_left : Option (Grid 11) := box17503_8_gram1243_leftRows.map Grid.ofRows
private theorem box17503_8_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1243_run16 0 0 1 10 (128660853898095) false = box17503_8_gram1243_left := by decide +kernel

private def box17503_8_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1243_run16 0 0 1 10 (128660853898095) true).map Grid.toRows)
private def box17503_8_gram1243_right : Option (Grid 11) := box17503_8_gram1243_rightRows.map Grid.ofRows
private theorem box17503_8_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1243_run16 0 0 1 10 (128660853898095) true = box17503_8_gram1243_right := by decide +kernel

private def box17503_8_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1243_left.bind (run row17503Orientation.signs 8 0x905292a1a27191a890a87296927695a192a1a2517251a941215097a891a851a850a887a175a1a081a941))).map Grid.toRows)
private def box17503_8_gram1244_run0 : Option (Grid 11) := box17503_8_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1244_run0_eq : (box17503_8_gram1243_left.bind (run row17503Orientation.signs 8 0x905292a1a27191a890a87296927695a192a1a2517251a941215097a891a851a850a887a175a1a081a941)) = box17503_8_gram1244_run0 := by decide +kernel

private def box17503_8_gram1244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1244_run0.bind (run row17503Orientation.signs 8 0x905292a1a27191a890a87296927695a192a1a2517251a9412150))).map Grid.toRows)
private def box17503_8_gram1244_run8 : Option (Grid 11) := box17503_8_gram1244_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1244_run8_eq : (box17503_8_gram1244_run0.bind (run row17503Orientation.signs 8 0x905292a1a27191a890a87296927695a192a1a2517251a9412150)) = box17503_8_gram1244_run8 := by decide +kernel

private def box17503_8_gram1244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1244_run8.bind (run row17503Orientation.signs 5 0x905292a1a27191a890a8))).map Grid.toRows)
private def box17503_8_gram1244_run16 : Option (Grid 11) := box17503_8_gram1244_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1244_run16_eq : (box17503_8_gram1244_run8.bind (run row17503Orientation.signs 5 0x905292a1a27191a890a8)) = box17503_8_gram1244_run16 := by decide +kernel

private theorem box17503_8_gram1244_run : box17503_8_gram1243_left.bind (run row17503Orientation.signs 21 0x905292a1a27191a890a87296927695a192a1a2517251a941215097a891a851a850a887a175a1a081a941) = box17503_8_gram1244_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292a1a27191a890a87296927695a192a1a2517251a941215097a891a851a850a887a175a1a081a941 box17503_8_gram1244_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a27191a890a87296927695a192a1a2517251a9412150 box17503_8_gram1244_run8_eq (box17503_8_gram1244_run16_eq))

def box17503_8_gram1244 : Tree 11 := .close 21 0x905292a1a27191a890a87296927695a192a1a2517251a941215097a891a851a850a887a175a1a081a941
private theorem box17503_8_gram1244_checked : box17503_8_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1243_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1244_run (by decide +kernel)

private def box17503_8_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1243_right.bind (run row17503Orientation.signs 8 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a850a851a4849340a1a3814381a081a941))).map Grid.toRows)
private def box17503_8_gram1245_run0 : Option (Grid 11) := box17503_8_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1245_run0_eq : (box17503_8_gram1243_right.bind (run row17503Orientation.signs 8 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a850a851a4849340a1a3814381a081a941)) = box17503_8_gram1245_run0 := by decide +kernel

private def box17503_8_gram1245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1245_run0.bind (run row17503Orientation.signs 8 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a8))).map Grid.toRows)
private def box17503_8_gram1245_run8 : Option (Grid 11) := box17503_8_gram1245_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1245_run8_eq : (box17503_8_gram1245_run0.bind (run row17503Orientation.signs 8 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a8)) = box17503_8_gram1245_run8 := by decide +kernel

private def box17503_8_gram1245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1245_run8.bind (run row17503Orientation.signs 7 0x80944093905292a195a893a89543))).map Grid.toRows)
private def box17503_8_gram1245_run16 : Option (Grid 11) := box17503_8_gram1245_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1245_run16_eq : (box17503_8_gram1245_run8.bind (run row17503Orientation.signs 7 0x80944093905292a195a893a89543)) = box17503_8_gram1245_run16 := by decide +kernel

private theorem box17503_8_gram1245_run : box17503_8_gram1243_right.bind (run row17503Orientation.signs 23 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a850a851a4849340a1a3814381a081a941) = box17503_8_gram1245_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a850a851a4849340a1a3814381a081a941 box17503_8_gram1245_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a8 box17503_8_gram1245_run8_eq (box17503_8_gram1245_run16_eq))

def box17503_8_gram1245 : Tree 11 := .close 23 0x80944093905292a195a893a8954354a14381a251a94153a891a851a890a850a851a4849340a1a3814381a081a941
private theorem box17503_8_gram1245_checked : box17503_8_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1243_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1245_run (by decide +kernel)

def box17503_8_gram1243 : Tree 11 := .split 21 0x84939183438193a891a88493a94193a891a84381a941918393a8a94151a89184918384a1a38193818031 1 10 (128660853898095) box17503_8_gram1244 box17503_8_gram1245
private theorem box17503_8_gram1243_checked : box17503_8_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1241_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1243_run box17503_8_gram1243_left_eq box17503_8_gram1243_right_eq box17503_8_gram1244_checked box17503_8_gram1245_checked

def box17503_8_gram1241 : Tree 11 := .split 3 0x87a575a151a8 1 8 (185849149819938) box17503_8_gram1242 box17503_8_gram1243
private theorem box17503_8_gram1241_checked : box17503_8_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1235_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1241_run box17503_8_gram1241_left_eq box17503_8_gram1241_right_eq box17503_8_gram1242_checked box17503_8_gram1243_checked

def box17503_8_gram1235 : Tree 11 := .split 4 0xa941903191839381 8 10 (-33989491680532) box17503_8_gram1236 box17503_8_gram1241
private theorem box17503_8_gram1235_checked : box17503_8_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1234_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1235_run box17503_8_gram1235_left_eq box17503_8_gram1235_right_eq box17503_8_gram1236_checked box17503_8_gram1241_checked

private def box17503_8_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1234_right.bind (run row17503Orientation.signs 4 0x938191a451a4a371))).map Grid.toRows)
private def box17503_8_gram1246_run0 : Option (Grid 11) := box17503_8_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1246_run0_eq : (box17503_8_gram1234_right.bind (run row17503Orientation.signs 4 0x938191a451a4a371)) = box17503_8_gram1246_run0 := by decide +kernel

private theorem box17503_8_gram1246_run : box17503_8_gram1234_right.bind (run row17503Orientation.signs 4 0x938191a451a4a371) = box17503_8_gram1246_run0 :=
  box17503_8_gram1246_run0_eq

private def box17503_8_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1246_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1246_left : Option (Grid 11) := box17503_8_gram1246_leftRows.map Grid.ofRows
private theorem box17503_8_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1246_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1246_left := by decide +kernel

private def box17503_8_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1246_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1246_right : Option (Grid 11) := box17503_8_gram1246_rightRows.map Grid.ofRows
private theorem box17503_8_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1246_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1246_right := by decide +kernel

private def box17503_8_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1246_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183))).map Grid.toRows)
private def box17503_8_gram1247_run0 : Option (Grid 11) := box17503_8_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1247_run0_eq : (box17503_8_gram1246_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183)) = box17503_8_gram1247_run0 := by decide +kernel

private theorem box17503_8_gram1247_run : box17503_8_gram1246_left.bind (run row17503Orientation.signs 4 0x918393a8a9419183) = box17503_8_gram1247_run0 :=
  box17503_8_gram1247_run0_eq

private def box17503_8_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1247_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1247_left : Option (Grid 11) := box17503_8_gram1247_leftRows.map Grid.ofRows
private theorem box17503_8_gram1247_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1247_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1247_left := by decide +kernel

private def box17503_8_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1247_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1247_right : Option (Grid 11) := box17503_8_gram1247_rightRows.map Grid.ofRows
private theorem box17503_8_gram1247_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1247_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1247_right := by decide +kernel

private def box17503_8_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1247_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a851a850a884a1a381a081a94190318031))).map Grid.toRows)
private def box17503_8_gram1248_run0 : Option (Grid 11) := box17503_8_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1248_run0_eq : (box17503_8_gram1247_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a851a850a884a1a381a081a94190318031)) = box17503_8_gram1248_run0 := by decide +kernel

private def box17503_8_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1248_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_8_gram1248_run8 : Option (Grid 11) := box17503_8_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1248_run8_eq : (box17503_8_gram1248_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a8)) = box17503_8_gram1248_run8 := by decide +kernel

private def box17503_8_gram1248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1248_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0))).map Grid.toRows)
private def box17503_8_gram1248_run16 : Option (Grid 11) := box17503_8_gram1248_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1248_run16_eq : (box17503_8_gram1248_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0)) = box17503_8_gram1248_run16 := by decide +kernel

private def box17503_8_gram1248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1248_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041409892859052))).map Grid.toRows)
private def box17503_8_gram1248_run24 : Option (Grid 11) := box17503_8_gram1248_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1248_run24_eq : (box17503_8_gram1248_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041409892859052)) = box17503_8_gram1248_run24 := by decide +kernel

private theorem box17503_8_gram1248_run : box17503_8_gram1247_left.bind (run row17503Orientation.signs 32 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a851a850a884a1a381a081a94190318031) = box17503_8_gram1248_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a851a850a884a1a381a081a94190318031 box17503_8_gram1248_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a8 box17503_8_gram1248_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0 box17503_8_gram1248_run16_eq (box17503_8_gram1248_run24_eq)))

def box17503_8_gram1248 : Tree 11 := .close 32 0x8094905250a140a1a04140989285905282a0a285928582a095a8a285a94382a0a28582a0954354a14381a25193a853a851a850a884a1a381a081a94190318031
private theorem box17503_8_gram1248_checked : box17503_8_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1247_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1248_run (by decide +kernel)

private def box17503_8_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1247_right.bind (run row17503Orientation.signs 8 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a851a850a884a1a381a081508190318031))).map Grid.toRows)
private def box17503_8_gram1249_run0 : Option (Grid 11) := box17503_8_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1249_run0_eq : (box17503_8_gram1247_right.bind (run row17503Orientation.signs 8 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a851a850a884a1a381a081508190318031)) = box17503_8_gram1249_run0 := by decide +kernel

private def box17503_8_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1249_run0.bind (run row17503Orientation.signs 8 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a8))).map Grid.toRows)
private def box17503_8_gram1249_run8 : Option (Grid 11) := box17503_8_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1249_run8_eq : (box17503_8_gram1249_run0.bind (run row17503Orientation.signs 8 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a8)) = box17503_8_gram1249_run8 := by decide +kernel

private def box17503_8_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1249_run8.bind (run row17503Orientation.signs 6 0x928595a893a8a94393a882a5))).map Grid.toRows)
private def box17503_8_gram1249_run16 : Option (Grid 11) := box17503_8_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1249_run16_eq : (box17503_8_gram1249_run8.bind (run row17503Orientation.signs 6 0x928595a893a8a94393a882a5)) = box17503_8_gram1249_run16 := by decide +kernel

private theorem box17503_8_gram1249_run : box17503_8_gram1247_right.bind (run row17503Orientation.signs 22 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a851a850a884a1a381a081508190318031) = box17503_8_gram1249_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a851a850a884a1a381a081508190318031 box17503_8_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a8 box17503_8_gram1249_run8_eq (box17503_8_gram1249_run16_eq))

private def box17503_8_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1249_run16 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1249_left : Option (Grid 11) := box17503_8_gram1249_leftRows.map Grid.ofRows
private theorem box17503_8_gram1249_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1249_run16 0 0 1 10 (141283702193771) false = box17503_8_gram1249_left := by decide +kernel

private def box17503_8_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1249_run16 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1249_right : Option (Grid 11) := box17503_8_gram1249_rightRows.map Grid.ofRows
private theorem box17503_8_gram1249_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1249_run16 0 0 1 10 (141283702193771) true = box17503_8_gram1249_right := by decide +kernel

private def box17503_8_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1249_left.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1250_run0 : Option (Grid 11) := box17503_8_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1250_run0_eq : (box17503_8_gram1249_left.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251)) = box17503_8_gram1250_run0 := by decide +kernel

private def box17503_8_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1250_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a8))).map Grid.toRows)
private def box17503_8_gram1250_run8 : Option (Grid 11) := box17503_8_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1250_run8_eq : (box17503_8_gram1250_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a8)) = box17503_8_gram1250_run8 := by decide +kernel

private def box17503_8_gram1250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1250_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a1))).map Grid.toRows)
private def box17503_8_gram1250_run16 : Option (Grid 11) := box17503_8_gram1250_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1250_run16_eq : (box17503_8_gram1250_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a1)) = box17503_8_gram1250_run16 := by decide +kernel

private def box17503_8_gram1250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1250_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0))).map Grid.toRows)
private def box17503_8_gram1250_run24 : Option (Grid 11) := box17503_8_gram1250_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1250_run24_eq : (box17503_8_gram1250_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0)) = box17503_8_gram1250_run24 := by decide +kernel

private def box17503_8_gram1250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1250_run24.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a098409882959285))).map Grid.toRows)
private def box17503_8_gram1250_run32 : Option (Grid 11) := box17503_8_gram1250_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1250_run32_eq : (box17503_8_gram1250_run24.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a098409882959285)) = box17503_8_gram1250_run32 := by decide +kernel

private def box17503_8_gram1250_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1250_run32.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130))).map Grid.toRows)
private def box17503_8_gram1250_run40 : Option (Grid 11) := box17503_8_gram1250_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1250_run40_eq : (box17503_8_gram1250_run32.bind (run row17503Orientation.signs 8 0xa932a251a941a34121a0329043803240914084309130)) = box17503_8_gram1250_run40 := by decide +kernel

private def box17503_8_gram1250_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1250_run40.bind (run row17503Orientation.signs 3 0xa932a251a941))).map Grid.toRows)
private def box17503_8_gram1250_run48 : Option (Grid 11) := box17503_8_gram1250_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1250_run48_eq : (box17503_8_gram1250_run40.bind (run row17503Orientation.signs 3 0xa932a251a941)) = box17503_8_gram1250_run48 := by decide +kernel

private theorem box17503_8_gram1250_run : box17503_8_gram1249_left.bind (run row17503Orientation.signs 51 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251) = box17503_8_gram1250_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251 box17503_8_gram1250_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a8 box17503_8_gram1250_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a1 box17503_8_gram1250_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0 box17503_8_gram1250_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a098409882959285 box17503_8_gram1250_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa932a251a941a34121a0329043803240914084309130 box17503_8_gram1250_run40_eq (box17503_8_gram1250_run48_eq))))))

def box17503_8_gram1250 : Tree 11 := .close 51 0xa932a251a941a34121a0329043803240914084309130431093a8a2984298a0984098829592859184a943904390524381a25182a021a0849095a893a89285a9435043905254a14381a251503182a021a095a893a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_8_gram1250_checked : box17503_8_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1249_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1250_run (by decide +kernel)

private def box17503_8_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1249_right.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1251_run0 : Option (Grid 11) := box17503_8_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1251_run0_eq : (box17503_8_gram1249_right.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081)) = box17503_8_gram1251_run0 := by decide +kernel

private def box17503_8_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1251_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a8))).map Grid.toRows)
private def box17503_8_gram1251_run8 : Option (Grid 11) := box17503_8_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1251_run8_eq : (box17503_8_gram1251_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a8)) = box17503_8_gram1251_run8 := by decide +kernel

private def box17503_8_gram1251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1251_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a94390439052))).map Grid.toRows)
private def box17503_8_gram1251_run16 : Option (Grid 11) := box17503_8_gram1251_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1251_run16_eq : (box17503_8_gram1251_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a94390439052)) = box17503_8_gram1251_run16 := by decide +kernel

private def box17503_8_gram1251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1251_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a8))).map Grid.toRows)
private def box17503_8_gram1251_run24 : Option (Grid 11) := box17503_8_gram1251_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1251_run24_eq : (box17503_8_gram1251_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a8)) = box17503_8_gram1251_run24 := by decide +kernel

private def box17503_8_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1251_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a943))).map Grid.toRows)
private def box17503_8_gram1251_run32 : Option (Grid 11) := box17503_8_gram1251_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1251_run32_eq : (box17503_8_gram1251_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a310421093a8a09840988295a943)) = box17503_8_gram1251_run32 := by decide +kernel

private def box17503_8_gram1251_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1251_run32.bind (run row17503Orientation.signs 5 0xa932a9413290a2809180))).map Grid.toRows)
private def box17503_8_gram1251_run40 : Option (Grid 11) := box17503_8_gram1251_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1251_run40_eq : (box17503_8_gram1251_run32.bind (run row17503Orientation.signs 5 0xa932a9413290a2809180)) = box17503_8_gram1251_run40 := by decide +kernel

private theorem box17503_8_gram1251_run : box17503_8_gram1249_right.bind (run row17503Orientation.signs 45 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081) = box17503_8_gram1251_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081 box17503_8_gram1251_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a8 box17503_8_gram1251_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a94390439052 box17503_8_gram1251_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a8 box17503_8_gram1251_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a9413290a28091803240a310421093a8a09840988295a943 box17503_8_gram1251_run32_eq (box17503_8_gram1251_run40_eq)))))

def box17503_8_gram1251 : Tree 11 := .close 45 0xa932a9413290a28091803240a310421093a8a09840988295a9439043905250a14381a0418490913095a893a892a8409882a58295a943904390524381a2515031215095a893a853a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_8_gram1251_checked : box17503_8_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1249_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1251_run (by decide +kernel)

def box17503_8_gram1249 : Tree 11 := .split 22 0x928595a893a8a94393a882a5a943954354a14381a251215093a853a851a850a884a1a381a081508190318031 1 10 (141283702193771) box17503_8_gram1250 box17503_8_gram1251
private theorem box17503_8_gram1249_checked : box17503_8_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1247_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1249_run box17503_8_gram1249_left_eq box17503_8_gram1249_right_eq box17503_8_gram1250_checked box17503_8_gram1251_checked

def box17503_8_gram1247 : Tree 11 := .split 4 0x918393a8a9419183 1 8 (185849149819938) box17503_8_gram1248 box17503_8_gram1249
private theorem box17503_8_gram1247_checked : box17503_8_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1246_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1247_run box17503_8_gram1247_left_eq box17503_8_gram1247_right_eq box17503_8_gram1248_checked box17503_8_gram1249_checked

private def box17503_8_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1246_right.bind (run row17503Orientation.signs 4 0x918393a8a9419183))).map Grid.toRows)
private def box17503_8_gram1252_run0 : Option (Grid 11) := box17503_8_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1252_run0_eq : (box17503_8_gram1246_right.bind (run row17503Orientation.signs 4 0x918393a8a9419183)) = box17503_8_gram1252_run0 := by decide +kernel

private theorem box17503_8_gram1252_run : box17503_8_gram1246_right.bind (run row17503Orientation.signs 4 0x918393a8a9419183) = box17503_8_gram1252_run0 :=
  box17503_8_gram1252_run0_eq

private def box17503_8_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1252_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1252_left : Option (Grid 11) := box17503_8_gram1252_leftRows.map Grid.ofRows
private theorem box17503_8_gram1252_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1252_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1252_left := by decide +kernel

private def box17503_8_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1252_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1252_right : Option (Grid 11) := box17503_8_gram1252_rightRows.map Grid.ofRows
private theorem box17503_8_gram1252_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1252_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1252_right := by decide +kernel

private def box17503_8_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1252_left.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a850a8918484a1a381a081a94190318031))).map Grid.toRows)
private def box17503_8_gram1253_run0 : Option (Grid 11) := box17503_8_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1253_run0_eq : (box17503_8_gram1252_left.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a850a8918484a1a381a081a94190318031)) = box17503_8_gram1253_run0 := by decide +kernel

private def box17503_8_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1253_run0.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a8))).map Grid.toRows)
private def box17503_8_gram1253_run8 : Option (Grid 11) := box17503_8_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1253_run8_eq : (box17503_8_gram1253_run0.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a8)) = box17503_8_gram1253_run8 := by decide +kernel

private def box17503_8_gram1253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1253_run8.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1253_run16 : Option (Grid 11) := box17503_8_gram1253_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1253_run16_eq : (box17503_8_gram1253_run8.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0)) = box17503_8_gram1253_run16 := by decide +kernel

private def box17503_8_gram1253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1253_run16.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram1253_run24 : Option (Grid 11) := box17503_8_gram1253_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1253_run24_eq : (box17503_8_gram1253_run16.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285)) = box17503_8_gram1253_run24 := by decide +kernel

private def box17503_8_gram1253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1253_run24.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a28592859183))).map Grid.toRows)
private def box17503_8_gram1253_run32 : Option (Grid 11) := box17503_8_gram1253_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1253_run32_eq : (box17503_8_gram1253_run24.bind (run row17503Orientation.signs 8 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a28592859183)) = box17503_8_gram1253_run32 := by decide +kernel

private def box17503_8_gram1253_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1253_run32.bind (run row17503Orientation.signs 7 0x92a8a285905282a092a8a28582a0))).map Grid.toRows)
private def box17503_8_gram1253_run40 : Option (Grid 11) := box17503_8_gram1253_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1253_run40_eq : (box17503_8_gram1253_run32.bind (run row17503Orientation.signs 7 0x92a8a285905282a092a8a28582a0)) = box17503_8_gram1253_run40 := by decide +kernel

private theorem box17503_8_gram1253_run : box17503_8_gram1252_left.bind (run row17503Orientation.signs 47 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a850a8918484a1a381a081a94190318031) = box17503_8_gram1253_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a850a8918484a1a381a081a94190318031 box17503_8_gram1253_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a8 box17503_8_gram1253_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0 box17503_8_gram1253_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285 box17503_8_gram1253_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a28592859183 box17503_8_gram1253_run32_eq (box17503_8_gram1253_run40_eq)))))

private def box17503_8_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1253_run40 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1253_left : Option (Grid 11) := box17503_8_gram1253_leftRows.map Grid.ofRows
private theorem box17503_8_gram1253_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1253_run40 0 0 1 10 (141283702193771) false = box17503_8_gram1253_left := by decide +kernel

private def box17503_8_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1253_run40 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1253_right : Option (Grid 11) := box17503_8_gram1253_rightRows.map Grid.ofRows
private theorem box17503_8_gram1253_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1253_run40 0 0 1 10 (141283702193771) true = box17503_8_gram1253_right := by decide +kernel

private def box17503_8_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1253_left.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a941a04121a0849090a84098a28591a49543905284a154a140a1a08182a0a980))).map Grid.toRows)
private def box17503_8_gram1254_run0 : Option (Grid 11) := box17503_8_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1254_run0_eq : (box17503_8_gram1253_left.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a941a04121a0849090a84098a28591a49543905284a154a140a1a08182a0a980)) = box17503_8_gram1254_run0 := by decide +kernel

private def box17503_8_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1254_run0.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a941a04121a0849090a84098a28591a4))).map Grid.toRows)
private def box17503_8_gram1254_run8 : Option (Grid 11) := box17503_8_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1254_run8_eq : (box17503_8_gram1254_run0.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a941a04121a0849090a84098a28591a4)) = box17503_8_gram1254_run8 := by decide +kernel

private def box17503_8_gram1254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1254_run8.bind (run row17503Orientation.signs 5 0x9084905292a150a140a1))).map Grid.toRows)
private def box17503_8_gram1254_run16 : Option (Grid 11) := box17503_8_gram1254_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1254_run16_eq : (box17503_8_gram1254_run8.bind (run row17503Orientation.signs 5 0x9084905292a150a140a1)) = box17503_8_gram1254_run16 := by decide +kernel

private theorem box17503_8_gram1254_run : box17503_8_gram1253_left.bind (run row17503Orientation.signs 21 0x9084905292a150a140a1a941a04121a0849090a84098a28591a49543905284a154a140a1a08182a0a980) = box17503_8_gram1254_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9084905292a150a140a1a941a04121a0849090a84098a28591a49543905284a154a140a1a08182a0a980 box17503_8_gram1254_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9084905292a150a140a1a941a04121a0849090a84098a28591a4 box17503_8_gram1254_run8_eq (box17503_8_gram1254_run16_eq))

def box17503_8_gram1254 : Tree 11 := .close 21 0x9084905292a150a140a1a941a04121a0849090a84098a28591a49543905284a154a140a1a08182a0a980
private theorem box17503_8_gram1254_checked : box17503_8_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1253_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1254_run (by decide +kernel)

private def box17503_8_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1253_right.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a98051a84098a28591a4905284a1a08182a0a980))).map Grid.toRows)
private def box17503_8_gram1255_run0 : Option (Grid 11) := box17503_8_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1255_run0_eq : (box17503_8_gram1253_right.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a98051a84098a28591a4905284a1a08182a0a980)) = box17503_8_gram1255_run0 := by decide +kernel

private def box17503_8_gram1255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1255_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a98051a8))).map Grid.toRows)
private def box17503_8_gram1255_run8 : Option (Grid 11) := box17503_8_gram1255_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1255_run8_eq : (box17503_8_gram1255_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a941a04121a0a98051a8)) = box17503_8_gram1255_run8 := by decide +kernel

private def box17503_8_gram1255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1255_run8.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_8_gram1255_run16 : Option (Grid 11) := box17503_8_gram1255_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1255_run16_eq : (box17503_8_gram1255_run8.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_8_gram1255_run16 := by decide +kernel

private theorem box17503_8_gram1255_run : box17503_8_gram1253_right.bind (run row17503Orientation.signs 18 0x905295a192a190a150a1a941a04121a0a98051a84098a28591a4905284a1a08182a0a980) = box17503_8_gram1255_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905295a192a190a150a1a941a04121a0a98051a84098a28591a4905284a1a08182a0a980 box17503_8_gram1255_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a190a150a1a941a04121a0a98051a8 box17503_8_gram1255_run8_eq (box17503_8_gram1255_run16_eq))

def box17503_8_gram1255 : Tree 11 := .close 18 0x905295a192a190a150a1a941a04121a0a98051a84098a28591a4905284a1a08182a0a980
private theorem box17503_8_gram1255_checked : box17503_8_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1253_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1255_run (by decide +kernel)

def box17503_8_gram1253 : Tree 11 := .split 47 0x92a8a285905282a092a8a28582a0a285a94182a0a28582a0a2859285918382a093a8a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a09183954354a14381a25193a853a851a850a8918484a1a381a081a94190318031 1 10 (141283702193771) box17503_8_gram1254 box17503_8_gram1255
private theorem box17503_8_gram1253_checked : box17503_8_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1252_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1253_run box17503_8_gram1253_left_eq box17503_8_gram1253_right_eq box17503_8_gram1254_checked box17503_8_gram1255_checked

private def box17503_8_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1252_right.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8918384a1a381a0815081a94190318031))).map Grid.toRows)
private def box17503_8_gram1256_run0 : Option (Grid 11) := box17503_8_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1256_run0_eq : (box17503_8_gram1252_right.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8918384a1a381a0815081a94190318031)) = box17503_8_gram1256_run0 := by decide +kernel

private def box17503_8_gram1256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1256_run0.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8))).map Grid.toRows)
private def box17503_8_gram1256_run8 : Option (Grid 11) := box17503_8_gram1256_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1256_run8_eq : (box17503_8_gram1256_run0.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8)) = box17503_8_gram1256_run8 := by decide +kernel

private def box17503_8_gram1256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1256_run8.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a941))).map Grid.toRows)
private def box17503_8_gram1256_run16 : Option (Grid 11) := box17503_8_gram1256_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1256_run16_eq : (box17503_8_gram1256_run8.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a941)) = box17503_8_gram1256_run16 := by decide +kernel

private def box17503_8_gram1256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1256_run16.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a88493))).map Grid.toRows)
private def box17503_8_gram1256_run24 : Option (Grid 11) := box17503_8_gram1256_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1256_run24_eq : (box17503_8_gram1256_run16.bind (run row17503Orientation.signs 8 0x91a8a94191a8849391834381a94193a88493)) = box17503_8_gram1256_run24 := by decide +kernel

private def box17503_8_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1256_run24.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_8_gram1256_run32 : Option (Grid 11) := box17503_8_gram1256_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1256_run32_eq : (box17503_8_gram1256_run24.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_8_gram1256_run32 := by decide +kernel

private theorem box17503_8_gram1256_run : box17503_8_gram1252_right.bind (run row17503Orientation.signs 33 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8918384a1a381a0815081a94190318031) = box17503_8_gram1256_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8918384a1a381a0815081a94190318031 box17503_8_gram1256_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8 box17503_8_gram1256_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a941 box17503_8_gram1256_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x91a8a94191a8849391834381a94193a88493 box17503_8_gram1256_run24_eq (box17503_8_gram1256_run32_eq))))

private def box17503_8_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1256_run32 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1256_left : Option (Grid 11) := box17503_8_gram1256_leftRows.map Grid.ofRows
private theorem box17503_8_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1256_run32 0 0 1 10 (141283702193771) false = box17503_8_gram1256_left := by decide +kernel

private def box17503_8_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1256_run32 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1256_right : Option (Grid 11) := box17503_8_gram1256_rightRows.map Grid.ofRows
private theorem box17503_8_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1256_run32 0 0 1 10 (141283702193771) true = box17503_8_gram1256_right := by decide +kernel

private def box17503_8_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1256_left.bind (run row17503Orientation.signs 8 0x841040988493905292a14381a251a941215095a893a891a851a850a88493954384a154a140a1a3814381a081a941))).map Grid.toRows)
private def box17503_8_gram1257_run0 : Option (Grid 11) := box17503_8_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1257_run0_eq : (box17503_8_gram1256_left.bind (run row17503Orientation.signs 8 0x841040988493905292a14381a251a941215095a893a891a851a850a88493954384a154a140a1a3814381a081a941)) = box17503_8_gram1257_run0 := by decide +kernel

private def box17503_8_gram1257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1257_run0.bind (run row17503Orientation.signs 8 0x841040988493905292a14381a251a941215095a893a891a851a850a88493))).map Grid.toRows)
private def box17503_8_gram1257_run8 : Option (Grid 11) := box17503_8_gram1257_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1257_run8_eq : (box17503_8_gram1257_run0.bind (run row17503Orientation.signs 8 0x841040988493905292a14381a251a941215095a893a891a851a850a88493)) = box17503_8_gram1257_run8 := by decide +kernel

private def box17503_8_gram1257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1257_run8.bind (run row17503Orientation.signs 7 0x841040988493905292a14381a251))).map Grid.toRows)
private def box17503_8_gram1257_run16 : Option (Grid 11) := box17503_8_gram1257_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1257_run16_eq : (box17503_8_gram1257_run8.bind (run row17503Orientation.signs 7 0x841040988493905292a14381a251)) = box17503_8_gram1257_run16 := by decide +kernel

private theorem box17503_8_gram1257_run : box17503_8_gram1256_left.bind (run row17503Orientation.signs 23 0x841040988493905292a14381a251a941215095a893a891a851a850a88493954384a154a140a1a3814381a081a941) = box17503_8_gram1257_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x841040988493905292a14381a251a941215095a893a891a851a850a88493954384a154a140a1a3814381a081a941 box17503_8_gram1257_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x841040988493905292a14381a251a941215095a893a891a851a850a88493 box17503_8_gram1257_run8_eq (box17503_8_gram1257_run16_eq))

def box17503_8_gram1257 : Tree 11 := .close 23 0x841040988493905292a14381a251a941215095a893a891a851a850a88493954384a154a140a1a3814381a081a941
private theorem box17503_8_gram1257_checked : box17503_8_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1256_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1257_run (by decide +kernel)

private def box17503_8_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1256_right.bind (run row17503Orientation.signs 8 0xa84184909052503195a853a851a850a8928551a4954354a140a1a3814381a081a941))).map Grid.toRows)
private def box17503_8_gram1258_run0 : Option (Grid 11) := box17503_8_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1258_run0_eq : (box17503_8_gram1256_right.bind (run row17503Orientation.signs 8 0xa84184909052503195a853a851a850a8928551a4954354a140a1a3814381a081a941)) = box17503_8_gram1258_run0 := by decide +kernel

private def box17503_8_gram1258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1258_run0.bind (run row17503Orientation.signs 8 0xa84184909052503195a853a851a850a89285))).map Grid.toRows)
private def box17503_8_gram1258_run8 : Option (Grid 11) := box17503_8_gram1258_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1258_run8_eq : (box17503_8_gram1258_run0.bind (run row17503Orientation.signs 8 0xa84184909052503195a853a851a850a89285)) = box17503_8_gram1258_run8 := by decide +kernel

private def box17503_8_gram1258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1258_run8.bind (run row17503Orientation.signs 1 0xa841))).map Grid.toRows)
private def box17503_8_gram1258_run16 : Option (Grid 11) := box17503_8_gram1258_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1258_run16_eq : (box17503_8_gram1258_run8.bind (run row17503Orientation.signs 1 0xa841)) = box17503_8_gram1258_run16 := by decide +kernel

private theorem box17503_8_gram1258_run : box17503_8_gram1256_right.bind (run row17503Orientation.signs 17 0xa84184909052503195a853a851a850a8928551a4954354a140a1a3814381a081a941) = box17503_8_gram1258_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa84184909052503195a853a851a850a8928551a4954354a140a1a3814381a081a941 box17503_8_gram1258_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa84184909052503195a853a851a850a89285 box17503_8_gram1258_run8_eq (box17503_8_gram1258_run16_eq))

def box17503_8_gram1258 : Tree 11 := .close 17 0xa84184909052503195a853a851a850a8928551a4954354a140a1a3814381a081a941
private theorem box17503_8_gram1258_checked : box17503_8_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1256_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1258_run (by decide +kernel)

def box17503_8_gram1256 : Tree 11 := .split 33 0x91a8a94191a8849391834381a94193a8849391834381a94193a8849391834381a94182a093a89183a251a94193a853a851a8918384a1a381a0815081a94190318031 1 10 (141283702193771) box17503_8_gram1257 box17503_8_gram1258
private theorem box17503_8_gram1256_checked : box17503_8_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1252_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1256_run box17503_8_gram1256_left_eq box17503_8_gram1256_right_eq box17503_8_gram1257_checked box17503_8_gram1258_checked

def box17503_8_gram1252 : Tree 11 := .split 4 0x918393a8a9419183 1 8 (185849149819938) box17503_8_gram1253 box17503_8_gram1256
private theorem box17503_8_gram1252_checked : box17503_8_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1246_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1252_run box17503_8_gram1252_left_eq box17503_8_gram1252_right_eq box17503_8_gram1253_checked box17503_8_gram1256_checked

def box17503_8_gram1246 : Tree 11 := .split 4 0x938191a451a4a371 8 10 (-33989491680532) box17503_8_gram1247 box17503_8_gram1252
private theorem box17503_8_gram1246_checked : box17503_8_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1234_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1246_run box17503_8_gram1246_left_eq box17503_8_gram1246_right_eq box17503_8_gram1247_checked box17503_8_gram1252_checked

def box17503_8_gram1234 : Tree 11 := .split 4 0x9183938191838431 1 10 (134972278045933) box17503_8_gram1235 box17503_8_gram1246
theorem box17503_8_gram1234_checked : box17503_8_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1218_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1234_run box17503_8_gram1234_left_eq box17503_8_gram1234_right_eq box17503_8_gram1235_checked box17503_8_gram1246_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
