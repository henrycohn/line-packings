module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2678_left.bind (run row17503Orientation.signs 2 0x904191a4))).map Grid.toRows)
private def box17503_15_gram2679_run0 : Option (Grid 11) := box17503_15_gram2679_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2679_run0_eq : (box17503_15_gram2678_left.bind (run row17503Orientation.signs 2 0x904191a4)) = box17503_15_gram2679_run0 := by decide +kernel

private theorem box17503_15_gram2679_run : box17503_15_gram2678_left.bind (run row17503Orientation.signs 2 0x904191a4) = box17503_15_gram2679_run0 :=
  box17503_15_gram2679_run0_eq

private def box17503_15_gram2679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2679_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2679_left : Option (Grid 11) := box17503_15_gram2679_leftRows.map Grid.ofRows
private theorem box17503_15_gram2679_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2679_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2679_left := by decide +kernel

private def box17503_15_gram2679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2679_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2679_right : Option (Grid 11) := box17503_15_gram2679_rightRows.map Grid.ofRows
private theorem box17503_15_gram2679_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2679_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2679_right := by decide +kernel

private def box17503_15_gram2680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2679_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2680_run0 : Option (Grid 11) := box17503_15_gram2680_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2680_run0_eq : (box17503_15_gram2679_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2680_run0 := by decide +kernel

private theorem box17503_15_gram2680_run : box17503_15_gram2679_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram2680_run0 :=
  box17503_15_gram2680_run0_eq

private def box17503_15_gram2680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2680_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2680_left : Option (Grid 11) := box17503_15_gram2680_leftRows.map Grid.ofRows
private theorem box17503_15_gram2680_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2680_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2680_left := by decide +kernel

private def box17503_15_gram2680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2680_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2680_right : Option (Grid 11) := box17503_15_gram2680_rightRows.map Grid.ofRows
private theorem box17503_15_gram2680_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2680_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2680_right := by decide +kernel

private def box17503_15_gram2681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2680_left.bind (run row17503Orientation.signs 6 0x51a8918484a19381a0818031))).map Grid.toRows)
private def box17503_15_gram2681_run0 : Option (Grid 11) := box17503_15_gram2681_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2681_run0_eq : (box17503_15_gram2680_left.bind (run row17503Orientation.signs 6 0x51a8918484a19381a0818031)) = box17503_15_gram2681_run0 := by decide +kernel

private theorem box17503_15_gram2681_run : box17503_15_gram2680_left.bind (run row17503Orientation.signs 6 0x51a8918484a19381a0818031) = box17503_15_gram2681_run0 :=
  box17503_15_gram2681_run0_eq

private def box17503_15_gram2681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2681_run0 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2681_left : Option (Grid 11) := box17503_15_gram2681_leftRows.map Grid.ofRows
private theorem box17503_15_gram2681_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2681_run0 0 0 1 10 (158120333435148) false = box17503_15_gram2681_left := by decide +kernel

private def box17503_15_gram2681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2681_run0 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2681_right : Option (Grid 11) := box17503_15_gram2681_rightRows.map Grid.ofRows
private theorem box17503_15_gram2681_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2681_run0 0 0 1 10 (158120333435148) true = box17503_15_gram2681_right := by decide +kernel

private def box17503_15_gram2682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2681_left.bind (run row17503Orientation.signs 8 0xa251213051a4325454a1a9814381425153a851a851a484a154a1a381a081))).map Grid.toRows)
private def box17503_15_gram2682_run0 : Option (Grid 11) := box17503_15_gram2682_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2682_run0_eq : (box17503_15_gram2681_left.bind (run row17503Orientation.signs 8 0xa251213051a4325454a1a9814381425153a851a851a484a154a1a381a081)) = box17503_15_gram2682_run0 := by decide +kernel

private def box17503_15_gram2682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2682_run0.bind (run row17503Orientation.signs 7 0xa251213051a4325454a1a9814381))).map Grid.toRows)
private def box17503_15_gram2682_run8 : Option (Grid 11) := box17503_15_gram2682_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2682_run8_eq : (box17503_15_gram2682_run0.bind (run row17503Orientation.signs 7 0xa251213051a4325454a1a9814381)) = box17503_15_gram2682_run8 := by decide +kernel

private theorem box17503_15_gram2682_run : box17503_15_gram2681_left.bind (run row17503Orientation.signs 15 0xa251213051a4325454a1a9814381425153a851a851a484a154a1a381a081) = box17503_15_gram2682_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa251213051a4325454a1a9814381425153a851a851a484a154a1a381a081 box17503_15_gram2682_run0_eq (box17503_15_gram2682_run8_eq)

private def box17503_15_gram2682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2682_run8 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2682_left : Option (Grid 11) := box17503_15_gram2682_leftRows.map Grid.ofRows
private theorem box17503_15_gram2682_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2682_run8 0 0 8 10 (-23055288560168) false = box17503_15_gram2682_left := by decide +kernel

private def box17503_15_gram2682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2682_run8 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2682_right : Option (Grid 11) := box17503_15_gram2682_rightRows.map Grid.ofRows
private theorem box17503_15_gram2682_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2682_run8 0 0 8 10 (-23055288560168) true = box17503_15_gram2682_right := by decide +kernel

private def box17503_15_gram2683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2682_left.bind (run row17503Orientation.signs 8 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2683_run0 : Option (Grid 11) := box17503_15_gram2683_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2683_run0_eq : (box17503_15_gram2682_left.bind (run row17503Orientation.signs 8 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a850a8a285918484a140a1a381a08182a0)) = box17503_15_gram2683_run0 := by decide +kernel

private def box17503_15_gram2683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2683_run0.bind (run row17503Orientation.signs 8 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a8))).map Grid.toRows)
private def box17503_15_gram2683_run8 : Option (Grid 11) := box17503_15_gram2683_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2683_run8_eq : (box17503_15_gram2683_run0.bind (run row17503Orientation.signs 8 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a8)) = box17503_15_gram2683_run8 := by decide +kernel

private def box17503_15_gram2683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2683_run8.bind (run row17503Orientation.signs 8 0x809490524081954184909580918091309285905282a093a890a8a2859285a943))).map Grid.toRows)
private def box17503_15_gram2683_run16 : Option (Grid 11) := box17503_15_gram2683_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2683_run16_eq : (box17503_15_gram2683_run8.bind (run row17503Orientation.signs 8 0x809490524081954184909580918091309285905282a093a890a8a2859285a943)) = box17503_15_gram2683_run16 := by decide +kernel

private def box17503_15_gram2683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2683_run16.bind (run row17503Orientation.signs 8 0x80949052408195418490958091809130))).map Grid.toRows)
private def box17503_15_gram2683_run24 : Option (Grid 11) := box17503_15_gram2683_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2683_run24_eq : (box17503_15_gram2683_run16.bind (run row17503Orientation.signs 8 0x80949052408195418490958091809130)) = box17503_15_gram2683_run24 := by decide +kernel

private theorem box17503_15_gram2683_run : box17503_15_gram2682_left.bind (run row17503Orientation.signs 32 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a850a8a285918484a140a1a381a08182a0) = box17503_15_gram2683_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a850a8a285918484a140a1a381a08182a0 box17503_15_gram2683_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a8 box17503_15_gram2683_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490524081954184909580918091309285905282a093a890a8a2859285a943 box17503_15_gram2683_run16_eq (box17503_15_gram2683_run24_eq)))

def box17503_15_gram2683 : Tree 11 := .close 32 0x809490524081954184909580918091309285905282a093a890a8a2859285a943954354a1438182a095a893a853a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_15_gram2683_checked : box17503_15_gram2683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2682_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2683_run (by decide +kernel)

private def box17503_15_gram2684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2682_right.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a853a851a850a8a285918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram2684_run0 : Option (Grid 11) := box17503_15_gram2684_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run0_eq : (box17503_15_gram2682_right.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a853a851a850a8a285918484a1a381a081)) = box17503_15_gram2684_run0 := by decide +kernel

private def box17503_15_gram2684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run0.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a8))).map Grid.toRows)
private def box17503_15_gram2684_run8 : Option (Grid 11) := box17503_15_gram2684_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run8_eq : (box17503_15_gram2684_run0.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a8)) = box17503_15_gram2684_run8 := by decide +kernel

private def box17503_15_gram2684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run8.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183))).map Grid.toRows)
private def box17503_15_gram2684_run16 : Option (Grid 11) := box17503_15_gram2684_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run16_eq : (box17503_15_gram2684_run8.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183)) = box17503_15_gram2684_run16 := by decide +kernel

private def box17503_15_gram2684_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run16.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130))).map Grid.toRows)
private def box17503_15_gram2684_run24 : Option (Grid 11) := box17503_15_gram2684_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run24_eq : (box17503_15_gram2684_run16.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130)) = box17503_15_gram2684_run24 := by decide +kernel

private def box17503_15_gram2684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run24.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a285219390529231))).map Grid.toRows)
private def box17503_15_gram2684_run32 : Option (Grid 11) := box17503_15_gram2684_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run32_eq : (box17503_15_gram2684_run24.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a285219390529231)) = box17503_15_gram2684_run32 := by decide +kernel

private def box17503_15_gram2684_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run32.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0))).map Grid.toRows)
private def box17503_15_gram2684_run40 : Option (Grid 11) := box17503_15_gram2684_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run40_eq : (box17503_15_gram2684_run32.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0)) = box17503_15_gram2684_run40 := by decide +kernel

private def box17503_15_gram2684_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run40.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a940))).map Grid.toRows)
private def box17503_15_gram2684_run48 : Option (Grid 11) := box17503_15_gram2684_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run48_eq : (box17503_15_gram2684_run40.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a940)) = box17503_15_gram2684_run48 := by decide +kernel

private def box17503_15_gram2684_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run48.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8))).map Grid.toRows)
private def box17503_15_gram2684_run56 : Option (Grid 11) := box17503_15_gram2684_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run56_eq : (box17503_15_gram2684_run48.bind (run row17503Orientation.signs 8 0x54204210409821a4429390626032425192312130321093a8)) = box17503_15_gram2684_run56 := by decide +kernel

private def box17503_15_gram2684_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2684_run56.bind (run row17503Orientation.signs 4 0x54204210409821a4))).map Grid.toRows)
private def box17503_15_gram2684_run64 : Option (Grid 11) := box17503_15_gram2684_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2684_run64_eq : (box17503_15_gram2684_run56.bind (run row17503Orientation.signs 4 0x54204210409821a4)) = box17503_15_gram2684_run64 := by decide +kernel

private theorem box17503_15_gram2684_run : box17503_15_gram2682_right.bind (run row17503Orientation.signs 68 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a853a851a850a8a285918484a1a381a081) = box17503_15_gram2684_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a853a851a850a8a285918484a1a381a081 box17503_15_gram2684_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a8 box17503_15_gram2684_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183 box17503_15_gram2684_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130 box17503_15_gram2684_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a285219390529231 box17503_15_gram2684_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0 box17503_15_gram2684_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a940 box17503_15_gram2684_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x54204210409821a4429390626032425192312130321093a8 box17503_15_gram2684_run56_eq (box17503_15_gram2684_run64_eq))))))))

def box17503_15_gram2684 : Tree 11 := .close 68 0x54204210409821a4429390626032425192312130321093a8a28591a421936392923182a0a980a9402130321093a8a28521939052923182a0a980a94021303210a28521939052923182a021303210a285219382a032a02130a285405182a032a093a890a832549183a943954354a14381a251215095a893a853a851a850a8a285918484a1a381a081
private theorem box17503_15_gram2684_checked : box17503_15_gram2684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2682_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2684_run (by decide +kernel)

def box17503_15_gram2682 : Tree 11 := .split 15 0xa251213051a4325454a1a9814381425153a851a851a484a154a1a381a081 8 10 (-23055288560168) box17503_15_gram2683 box17503_15_gram2684
private theorem box17503_15_gram2682_checked : box17503_15_gram2682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2681_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2682_run box17503_15_gram2682_left_eq box17503_15_gram2682_right_eq box17503_15_gram2683_checked box17503_15_gram2684_checked

private def box17503_15_gram2685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2681_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a853a851a851a484a154a1a981a381a041))).map Grid.toRows)
private def box17503_15_gram2685_run0 : Option (Grid 11) := box17503_15_gram2685_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2685_run0_eq : (box17503_15_gram2681_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a853a851a851a484a154a1a981a381a041)) = box17503_15_gram2685_run0 := by decide +kernel

private def box17503_15_gram2685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2685_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a8))).map Grid.toRows)
private def box17503_15_gram2685_run8 : Option (Grid 11) := box17503_15_gram2685_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2685_run8_eq : (box17503_15_gram2685_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a8)) = box17503_15_gram2685_run8 := by decide +kernel

private def box17503_15_gram2685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2685_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251))).map Grid.toRows)
private def box17503_15_gram2685_run16 : Option (Grid 11) := box17503_15_gram2685_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2685_run16_eq : (box17503_15_gram2685_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251)) = box17503_15_gram2685_run16 := by decide +kernel

private def box17503_15_gram2685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2685_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2685_run24 : Option (Grid 11) := box17503_15_gram2685_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2685_run24_eq : (box17503_15_gram2685_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram2685_run24 := by decide +kernel

private def box17503_15_gram2685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2685_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2685_run32 : Option (Grid 11) := box17503_15_gram2685_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2685_run32_eq : (box17503_15_gram2685_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2685_run32 := by decide +kernel

private theorem box17503_15_gram2685_run : box17503_15_gram2681_right.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a853a851a851a484a154a1a981a381a041) = box17503_15_gram2685_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a853a851a851a484a154a1a981a381a041 box17503_15_gram2685_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a8 box17503_15_gram2685_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a251 box17503_15_gram2685_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram2685_run24_eq (box17503_15_gram2685_run32_eq))))

private def box17503_15_gram2685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2685_run32 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2685_left : Option (Grid 11) := box17503_15_gram2685_leftRows.map Grid.ofRows
private theorem box17503_15_gram2685_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2685_run32 0 0 8 10 (-23055288560168) false = box17503_15_gram2685_left := by decide +kernel

private def box17503_15_gram2685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2685_run32 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2685_right : Option (Grid 11) := box17503_15_gram2685_rightRows.map Grid.ofRows
private theorem box17503_15_gram2685_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2685_run32 0 0 8 10 (-23055288560168) true = box17503_15_gram2685_right := by decide +kernel

private def box17503_15_gram2686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2685_left.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a853a851a850a8a28584a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2686_run0 : Option (Grid 11) := box17503_15_gram2686_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2686_run0_eq : (box17503_15_gram2685_left.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a853a851a850a8a28584a140a1a381a081)) = box17503_15_gram2686_run0 := by decide +kernel

private def box17503_15_gram2686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2686_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a8))).map Grid.toRows)
private def box17503_15_gram2686_run8 : Option (Grid 11) := box17503_15_gram2686_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2686_run8_eq : (box17503_15_gram2686_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a8)) = box17503_15_gram2686_run8 := by decide +kernel

private def box17503_15_gram2686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2686_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_15_gram2686_run16 : Option (Grid 11) := box17503_15_gram2686_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2686_run16_eq : (box17503_15_gram2686_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_15_gram2686_run16 := by decide +kernel

private theorem box17503_15_gram2686_run : box17503_15_gram2685_left.bind (run row17503Orientation.signs 17 0x4098809490529285954354a1438182a095a853a851a850a8a28584a140a1a381a081) = box17503_15_gram2686_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4098809490529285954354a1438182a095a853a851a850a8a28584a140a1a381a081 box17503_15_gram2686_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490529285954354a1438182a095a8 box17503_15_gram2686_run8_eq (box17503_15_gram2686_run16_eq))

def box17503_15_gram2686 : Tree 11 := .close 17 0x4098809490529285954354a1438182a095a853a851a850a8a28584a140a1a381a081
private theorem box17503_15_gram2686_checked : box17503_15_gram2686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2685_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2686_run (by decide +kernel)

private def box17503_15_gram2687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2685_right.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a850a8a2859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2687_run0 : Option (Grid 11) := box17503_15_gram2687_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2687_run0_eq : (box17503_15_gram2685_right.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a850a8a2859184a94384a1a381a08182a0)) = box17503_15_gram2687_run0 := by decide +kernel

private def box17503_15_gram2687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2687_run0.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a8))).map Grid.toRows)
private def box17503_15_gram2687_run8 : Option (Grid 11) := box17503_15_gram2687_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2687_run8_eq : (box17503_15_gram2687_run0.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a8)) = box17503_15_gram2687_run8 := by decide +kernel

private def box17503_15_gram2687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2687_run8.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a14381))).map Grid.toRows)
private def box17503_15_gram2687_run16 : Option (Grid 11) := box17503_15_gram2687_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2687_run16_eq : (box17503_15_gram2687_run8.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a14381)) = box17503_15_gram2687_run16 := by decide +kernel

private def box17503_15_gram2687_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2687_run16.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8))).map Grid.toRows)
private def box17503_15_gram2687_run24 : Option (Grid 11) := box17503_15_gram2687_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2687_run24_eq : (box17503_15_gram2687_run16.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8)) = box17503_15_gram2687_run24 := by decide +kernel

private def box17503_15_gram2687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2687_run24.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a980213032109285))).map Grid.toRows)
private def box17503_15_gram2687_run32 : Option (Grid 11) := box17503_15_gram2687_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2687_run32_eq : (box17503_15_gram2687_run24.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a891a4219390524051a980213032109285)) = box17503_15_gram2687_run32 := by decide +kernel

private def box17503_15_gram2687_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2687_run32.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a8))).map Grid.toRows)
private def box17503_15_gram2687_run40 : Option (Grid 11) := box17503_15_gram2687_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2687_run40_eq : (box17503_15_gram2687_run32.bind (run row17503Orientation.signs 8 0x42104098215442939052438142519231849095402130321095a8)) = box17503_15_gram2687_run40 := by decide +kernel

private def box17503_15_gram2687_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2687_run40.bind (run row17503Orientation.signs 5 0x42104098215442939052))).map Grid.toRows)
private def box17503_15_gram2687_run48 : Option (Grid 11) := box17503_15_gram2687_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2687_run48_eq : (box17503_15_gram2687_run40.bind (run row17503Orientation.signs 5 0x42104098215442939052)) = box17503_15_gram2687_run48 := by decide +kernel

private theorem box17503_15_gram2687_run : box17503_15_gram2685_right.bind (run row17503Orientation.signs 53 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a850a8a2859184a94384a1a381a08182a0) = box17503_15_gram2687_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a850a8a2859184a94384a1a381a08182a0 box17503_15_gram2687_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a8 box17503_15_gram2687_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a14381 box17503_15_gram2687_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8 box17503_15_gram2687_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x42104098215442939052438142519231849095402130321095a891a4219390524051a980213032109285 box17503_15_gram2687_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x42104098215442939052438142519231849095402130321095a8 box17503_15_gram2687_run40_eq (box17503_15_gram2687_run48_eq))))))

def box17503_15_gram2687 : Tree 11 := .close 53 0x42104098215442939052438142519231849095402130321095a891a4219390524051a98021303210928521939543905254a182a02130321090a8a285928551a421939183954354a1438182a032a0215095a893a853a832a851a850a8a2859184a94384a1a381a08182a0
private theorem box17503_15_gram2687_checked : box17503_15_gram2687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2685_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2687_run (by decide +kernel)

def box17503_15_gram2685 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2512130325454a1425151a454a1438193a853a851a851a484a154a1a981a381a041 8 10 (-23055288560168) box17503_15_gram2686 box17503_15_gram2687
private theorem box17503_15_gram2685_checked : box17503_15_gram2685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2681_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2685_run box17503_15_gram2685_left_eq box17503_15_gram2685_right_eq box17503_15_gram2686_checked box17503_15_gram2687_checked

def box17503_15_gram2681 : Tree 11 := .split 6 0x51a8918484a19381a0818031 1 10 (158120333435148) box17503_15_gram2682 box17503_15_gram2685
private theorem box17503_15_gram2681_checked : box17503_15_gram2681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2680_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2681_run box17503_15_gram2681_left_eq box17503_15_gram2681_right_eq box17503_15_gram2682_checked box17503_15_gram2685_checked

private def box17503_15_gram2688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2680_right.bind (run row17503Orientation.signs 4 0xa941918393818031))).map Grid.toRows)
private def box17503_15_gram2688_run0 : Option (Grid 11) := box17503_15_gram2688_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2688_run0_eq : (box17503_15_gram2680_right.bind (run row17503Orientation.signs 4 0xa941918393818031)) = box17503_15_gram2688_run0 := by decide +kernel

private theorem box17503_15_gram2688_run : box17503_15_gram2680_right.bind (run row17503Orientation.signs 4 0xa941918393818031) = box17503_15_gram2688_run0 :=
  box17503_15_gram2688_run0_eq

private def box17503_15_gram2688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2688_run0 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2688_left : Option (Grid 11) := box17503_15_gram2688_leftRows.map Grid.ofRows
private theorem box17503_15_gram2688_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2688_run0 0 0 1 10 (158120333435148) false = box17503_15_gram2688_left := by decide +kernel

private def box17503_15_gram2688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2688_run0 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2688_right : Option (Grid 11) := box17503_15_gram2688_rightRows.map Grid.ofRows
private theorem box17503_15_gram2688_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2688_run0 0 0 1 10 (158120333435148) true = box17503_15_gram2688_right := by decide +kernel

private def box17503_15_gram2689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2688_left.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425121303254425151a454a1438193a853a851a851a484a154a1a381a081))).map Grid.toRows)
private def box17503_15_gram2689_run0 : Option (Grid 11) := box17503_15_gram2689_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2689_run0_eq : (box17503_15_gram2688_left.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425121303254425151a454a1438193a853a851a851a484a154a1a381a081)) = box17503_15_gram2689_run0 := by decide +kernel

private def box17503_15_gram2689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2689_run0.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425121303254425151a454a14381))).map Grid.toRows)
private def box17503_15_gram2689_run8 : Option (Grid 11) := box17503_15_gram2689_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2689_run8_eq : (box17503_15_gram2689_run0.bind (run row17503Orientation.signs 8 0x82a0a25121303254425121303254425121303254425151a454a14381)) = box17503_15_gram2689_run8 := by decide +kernel

private def box17503_15_gram2689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2689_run8.bind (run row17503Orientation.signs 6 0x82a0a2512130325442512130))).map Grid.toRows)
private def box17503_15_gram2689_run16 : Option (Grid 11) := box17503_15_gram2689_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2689_run16_eq : (box17503_15_gram2689_run8.bind (run row17503Orientation.signs 6 0x82a0a2512130325442512130)) = box17503_15_gram2689_run16 := by decide +kernel

private theorem box17503_15_gram2689_run : box17503_15_gram2688_left.bind (run row17503Orientation.signs 22 0x82a0a25121303254425121303254425121303254425151a454a1438193a853a851a851a484a154a1a381a081) = box17503_15_gram2689_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x82a0a25121303254425121303254425121303254425151a454a1438193a853a851a851a484a154a1a381a081 box17503_15_gram2689_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x82a0a25121303254425121303254425121303254425151a454a14381 box17503_15_gram2689_run8_eq (box17503_15_gram2689_run16_eq))

private def box17503_15_gram2689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2689_run16 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2689_left : Option (Grid 11) := box17503_15_gram2689_leftRows.map Grid.ofRows
private theorem box17503_15_gram2689_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2689_run16 0 0 8 10 (-23055288560168) false = box17503_15_gram2689_left := by decide +kernel

private def box17503_15_gram2689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2689_run16 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2689_right : Option (Grid 11) := box17503_15_gram2689_rightRows.map Grid.ofRows
private theorem box17503_15_gram2689_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2689_run16 0 0 8 10 (-23055288560168) true = box17503_15_gram2689_right := by decide +kernel

private def box17503_15_gram2690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2689_left.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a850a8a2859184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2690_run0 : Option (Grid 11) := box17503_15_gram2690_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2690_run0_eq : (box17503_15_gram2689_left.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a850a8a2859184a94384a140a1a381a081)) = box17503_15_gram2690_run0 := by decide +kernel

private def box17503_15_gram2690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2690_run0.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a8))).map Grid.toRows)
private def box17503_15_gram2690_run8 : Option (Grid 11) := box17503_15_gram2690_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2690_run8_eq : (box17503_15_gram2690_run0.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a8)) = box17503_15_gram2690_run8 := by decide +kernel

private def box17503_15_gram2690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2690_run8.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a1))).map Grid.toRows)
private def box17503_15_gram2690_run16 : Option (Grid 11) := box17503_15_gram2690_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2690_run16_eq : (box17503_15_gram2690_run8.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a1)) = box17503_15_gram2690_run16 := by decide +kernel

private def box17503_15_gram2690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2690_run16.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4))).map Grid.toRows)
private def box17503_15_gram2690_run24 : Option (Grid 11) := box17503_15_gram2690_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2690_run24_eq : (box17503_15_gram2690_run16.bind (run row17503Orientation.signs 8 0x80944093905240a143819541a0418490918091304098928551a4)) = box17503_15_gram2690_run24 := by decide +kernel

private def box17503_15_gram2690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2690_run24.bind (run row17503Orientation.signs 5 0x80944093905240a14381))).map Grid.toRows)
private def box17503_15_gram2690_run32 : Option (Grid 11) := box17503_15_gram2690_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2690_run32_eq : (box17503_15_gram2690_run24.bind (run row17503Orientation.signs 5 0x80944093905240a14381)) = box17503_15_gram2690_run32 := by decide +kernel

private theorem box17503_15_gram2690_run : box17503_15_gram2689_left.bind (run row17503Orientation.signs 37 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a850a8a2859184a94384a140a1a381a081) = box17503_15_gram2690_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a850a8a2859184a94384a140a1a381a081 box17503_15_gram2690_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a8 box17503_15_gram2690_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a1 box17503_15_gram2690_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905240a143819541a0418490918091304098928551a4 box17503_15_gram2690_run24_eq (box17503_15_gram2690_run32_eq))))

def box17503_15_gram2690 : Tree 11 := .close 37 0x80944093905240a143819541a0418490918091304098928551a4905282a093a890a89285a943954354a14381a25182a0215095a893a853a851a850a8a2859184a94384a140a1a381a081
private theorem box17503_15_gram2690_checked : box17503_15_gram2690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2689_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2690_run (by decide +kernel)

private def box17503_15_gram2691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2689_right.bind (run row17503Orientation.signs 8 0x928582a0a25121303240405151a43254954354a14381425195a893a853a851a850a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2691_run0 : Option (Grid 11) := box17503_15_gram2691_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2691_run0_eq : (box17503_15_gram2689_right.bind (run row17503Orientation.signs 8 0x928582a0a25121303240405151a43254954354a14381425195a893a853a851a850a8a285a94384a1a381a081)) = box17503_15_gram2691_run0 := by decide +kernel

private def box17503_15_gram2691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2691_run0.bind (run row17503Orientation.signs 8 0x928582a0a25121303240405151a43254954354a14381425195a893a8))).map Grid.toRows)
private def box17503_15_gram2691_run8 : Option (Grid 11) := box17503_15_gram2691_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2691_run8_eq : (box17503_15_gram2691_run0.bind (run row17503Orientation.signs 8 0x928582a0a25121303240405151a43254954354a14381425195a893a8)) = box17503_15_gram2691_run8 := by decide +kernel

private def box17503_15_gram2691_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2691_run8.bind (run row17503Orientation.signs 6 0x928582a0a251213032404051))).map Grid.toRows)
private def box17503_15_gram2691_run16 : Option (Grid 11) := box17503_15_gram2691_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2691_run16_eq : (box17503_15_gram2691_run8.bind (run row17503Orientation.signs 6 0x928582a0a251213032404051)) = box17503_15_gram2691_run16 := by decide +kernel

private theorem box17503_15_gram2691_run : box17503_15_gram2689_right.bind (run row17503Orientation.signs 22 0x928582a0a25121303240405151a43254954354a14381425195a893a853a851a850a8a285a94384a1a381a081) = box17503_15_gram2691_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x928582a0a25121303240405151a43254954354a14381425195a893a853a851a850a8a285a94384a1a381a081 box17503_15_gram2691_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x928582a0a25121303240405151a43254954354a14381425195a893a8 box17503_15_gram2691_run8_eq (box17503_15_gram2691_run16_eq))

private def box17503_15_gram2691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2691_run16 0 0 1 8 (171259400323337) false).map Grid.toRows)
private def box17503_15_gram2691_left : Option (Grid 11) := box17503_15_gram2691_leftRows.map Grid.ofRows
private theorem box17503_15_gram2691_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2691_run16 0 0 1 8 (171259400323337) false = box17503_15_gram2691_left := by decide +kernel

private def box17503_15_gram2691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2691_run16 0 0 1 8 (171259400323337) true).map Grid.toRows)
private def box17503_15_gram2691_right : Option (Grid 11) := box17503_15_gram2691_rightRows.map Grid.ofRows
private theorem box17503_15_gram2691_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2691_run16 0 0 1 8 (171259400323337) true = box17503_15_gram2691_right := by decide +kernel

private def box17503_15_gram2692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2691_left.bind (run row17503Orientation.signs 8 0x9052923132a0215090a850a89184a943954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2692_run0 : Option (Grid 11) := box17503_15_gram2692_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2692_run0_eq : (box17503_15_gram2691_left.bind (run row17503Orientation.signs 8 0x9052923132a0215090a850a89184a943954384a1a3814381a0818031)) = box17503_15_gram2692_run0 := by decide +kernel

private def box17503_15_gram2692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2692_run0.bind (run row17503Orientation.signs 6 0x9052923132a0215090a850a8))).map Grid.toRows)
private def box17503_15_gram2692_run8 : Option (Grid 11) := box17503_15_gram2692_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2692_run8_eq : (box17503_15_gram2692_run0.bind (run row17503Orientation.signs 6 0x9052923132a0215090a850a8)) = box17503_15_gram2692_run8 := by decide +kernel

private theorem box17503_15_gram2692_run : box17503_15_gram2691_left.bind (run row17503Orientation.signs 14 0x9052923132a0215090a850a89184a943954384a1a3814381a0818031) = box17503_15_gram2692_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052923132a0215090a850a89184a943954384a1a3814381a0818031 box17503_15_gram2692_run0_eq (box17503_15_gram2692_run8_eq)

def box17503_15_gram2692 : Tree 11 := .close 14 0x9052923132a0215090a850a89184a943954384a1a3814381a0818031
private theorem box17503_15_gram2692_checked : box17503_15_gram2692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2691_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2692_run (by decide +kernel)

private def box17503_15_gram2693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2691_right.bind (run row17503Orientation.signs 8 0xa84084104098905284a140a1a08150818031))).map Grid.toRows)
private def box17503_15_gram2693_run0 : Option (Grid 11) := box17503_15_gram2693_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2693_run0_eq : (box17503_15_gram2691_right.bind (run row17503Orientation.signs 8 0xa84084104098905284a140a1a08150818031)) = box17503_15_gram2693_run0 := by decide +kernel

private def box17503_15_gram2693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2693_run0.bind (run row17503Orientation.signs 1 0xa840))).map Grid.toRows)
private def box17503_15_gram2693_run8 : Option (Grid 11) := box17503_15_gram2693_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2693_run8_eq : (box17503_15_gram2693_run0.bind (run row17503Orientation.signs 1 0xa840)) = box17503_15_gram2693_run8 := by decide +kernel

private theorem box17503_15_gram2693_run : box17503_15_gram2691_right.bind (run row17503Orientation.signs 9 0xa84084104098905284a140a1a08150818031) = box17503_15_gram2693_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa84084104098905284a140a1a08150818031 box17503_15_gram2693_run0_eq (box17503_15_gram2693_run8_eq)

def box17503_15_gram2693 : Tree 11 := .close 9 0xa84084104098905284a140a1a08150818031
private theorem box17503_15_gram2693_checked : box17503_15_gram2693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2691_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2693_run (by decide +kernel)

def box17503_15_gram2691 : Tree 11 := .split 22 0x928582a0a25121303240405151a43254954354a14381425195a893a853a851a850a8a285a94384a1a381a081 1 8 (171259400323337) box17503_15_gram2692 box17503_15_gram2693
private theorem box17503_15_gram2691_checked : box17503_15_gram2691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2689_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2691_run box17503_15_gram2691_left_eq box17503_15_gram2691_right_eq box17503_15_gram2692_checked box17503_15_gram2693_checked

def box17503_15_gram2689 : Tree 11 := .split 22 0x82a0a25121303254425121303254425121303254425151a454a1438193a853a851a851a484a154a1a381a081 8 10 (-23055288560168) box17503_15_gram2690 box17503_15_gram2691
private theorem box17503_15_gram2689_checked : box17503_15_gram2689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2688_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2689_run box17503_15_gram2689_left_eq box17503_15_gram2689_right_eq box17503_15_gram2690_checked box17503_15_gram2691_checked

private def box17503_15_gram2694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2688_right.bind (run row17503Orientation.signs 8 0x54a15081a25151a454a1438193a851a851a487a154a1a381))).map Grid.toRows)
private def box17503_15_gram2694_run0 : Option (Grid 11) := box17503_15_gram2694_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2694_run0_eq : (box17503_15_gram2688_right.bind (run row17503Orientation.signs 8 0x54a15081a25151a454a1438193a851a851a487a154a1a381)) = box17503_15_gram2694_run0 := by decide +kernel

private def box17503_15_gram2694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2694_run0.bind (run row17503Orientation.signs 4 0x54a15081a25151a4))).map Grid.toRows)
private def box17503_15_gram2694_run8 : Option (Grid 11) := box17503_15_gram2694_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2694_run8_eq : (box17503_15_gram2694_run0.bind (run row17503Orientation.signs 4 0x54a15081a25151a4)) = box17503_15_gram2694_run8 := by decide +kernel

private theorem box17503_15_gram2694_run : box17503_15_gram2688_right.bind (run row17503Orientation.signs 12 0x54a15081a25151a454a1438193a851a851a487a154a1a381) = box17503_15_gram2694_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a15081a25151a454a1438193a851a851a487a154a1a381 box17503_15_gram2694_run0_eq (box17503_15_gram2694_run8_eq)

private def box17503_15_gram2694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2694_run8 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2694_left : Option (Grid 11) := box17503_15_gram2694_leftRows.map Grid.ofRows
private theorem box17503_15_gram2694_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2694_run8 0 0 8 10 (-23055288560168) false = box17503_15_gram2694_left := by decide +kernel

private def box17503_15_gram2694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2694_run8 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2694_right : Option (Grid 11) := box17503_15_gram2694_rightRows.map Grid.ofRows
private theorem box17503_15_gram2694_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2694_run8 0 0 8 10 (-23055288560168) true = box17503_15_gram2694_right := by decide +kernel

private def box17503_15_gram2695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2694_left.bind (run row17503Orientation.signs 8 0x8094905295a890a89285a9439543438182a093a853a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2695_run0 : Option (Grid 11) := box17503_15_gram2695_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2695_run0_eq : (box17503_15_gram2694_left.bind (run row17503Orientation.signs 8 0x8094905295a890a89285a9439543438182a093a853a850a8a94384a140a1a381a081)) = box17503_15_gram2695_run0 := by decide +kernel

private def box17503_15_gram2695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2695_run0.bind (run row17503Orientation.signs 8 0x8094905295a890a89285a9439543438182a0))).map Grid.toRows)
private def box17503_15_gram2695_run8 : Option (Grid 11) := box17503_15_gram2695_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2695_run8_eq : (box17503_15_gram2695_run0.bind (run row17503Orientation.signs 8 0x8094905295a890a89285a9439543438182a0)) = box17503_15_gram2695_run8 := by decide +kernel

private def box17503_15_gram2695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2695_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram2695_run16 : Option (Grid 11) := box17503_15_gram2695_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2695_run16_eq : (box17503_15_gram2695_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram2695_run16 := by decide +kernel

private theorem box17503_15_gram2695_run : box17503_15_gram2694_left.bind (run row17503Orientation.signs 17 0x8094905295a890a89285a9439543438182a093a853a850a8a94384a140a1a381a081) = box17503_15_gram2695_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905295a890a89285a9439543438182a093a853a850a8a94384a140a1a381a081 box17503_15_gram2695_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905295a890a89285a9439543438182a0 box17503_15_gram2695_run8_eq (box17503_15_gram2695_run16_eq))

def box17503_15_gram2695 : Tree 11 := .close 17 0x8094905295a890a89285a9439543438182a093a853a850a8a94384a140a1a381a081
private theorem box17503_15_gram2695_checked : box17503_15_gram2695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2694_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2695_run (by decide +kernel)

private def box17503_15_gram2696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2694_right.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a851a850a8a28587a3a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2696_run0 : Option (Grid 11) := box17503_15_gram2696_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2696_run0_eq : (box17503_15_gram2694_right.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a851a850a8a28587a3a94384a1a381a081)) = box17503_15_gram2696_run0 := by decide +kernel

private def box17503_15_gram2696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2696_run0.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a8))).map Grid.toRows)
private def box17503_15_gram2696_run8 : Option (Grid 11) := box17503_15_gram2696_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2696_run8_eq : (box17503_15_gram2696_run0.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a8)) = box17503_15_gram2696_run8 := by decide +kernel

private def box17503_15_gram2696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2696_run8.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a46054a9439543))).map Grid.toRows)
private def box17503_15_gram2696_run16 : Option (Grid 11) := box17503_15_gram2696_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2696_run16_eq : (box17503_15_gram2696_run8.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a46054a9439543)) = box17503_15_gram2696_run16 := by decide +kernel

private def box17503_15_gram2696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2696_run16.bind (run row17503Orientation.signs 3 0x809440939062))).map Grid.toRows)
private def box17503_15_gram2696_run24 : Option (Grid 11) := box17503_15_gram2696_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2696_run24_eq : (box17503_15_gram2696_run16.bind (run row17503Orientation.signs 3 0x809440939062)) = box17503_15_gram2696_run24 := by decide +kernel

private theorem box17503_15_gram2696_run : box17503_15_gram2694_right.bind (run row17503Orientation.signs 27 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a851a850a8a28587a3a94384a1a381a081) = box17503_15_gram2696_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a851a850a8a28587a3a94384a1a381a081 box17503_15_gram2696_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a8 box17503_15_gram2696_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809440939062405193a890a8928551a46054a9439543 box17503_15_gram2696_run16_eq (box17503_15_gram2696_run24_eq)))

def box17503_15_gram2696 : Tree 11 := .close 27 0x809440939062405193a890a8928551a46054a943954354a143816571405182a075a893a853a851a850a8a28587a3a94384a1a381a081
private theorem box17503_15_gram2696_checked : box17503_15_gram2696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2694_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2696_run (by decide +kernel)

def box17503_15_gram2694 : Tree 11 := .split 12 0x54a15081a25151a454a1438193a851a851a487a154a1a381 8 10 (-23055288560168) box17503_15_gram2695 box17503_15_gram2696
private theorem box17503_15_gram2694_checked : box17503_15_gram2694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2688_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2694_run box17503_15_gram2694_left_eq box17503_15_gram2694_right_eq box17503_15_gram2695_checked box17503_15_gram2696_checked

def box17503_15_gram2688 : Tree 11 := .split 4 0xa941918393818031 1 10 (158120333435148) box17503_15_gram2689 box17503_15_gram2694
private theorem box17503_15_gram2688_checked : box17503_15_gram2688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2680_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2688_run box17503_15_gram2688_left_eq box17503_15_gram2688_right_eq box17503_15_gram2689_checked box17503_15_gram2694_checked

def box17503_15_gram2680 : Tree 11 := .split 1 0xa285 1 8 (165292165390749) box17503_15_gram2681 box17503_15_gram2688
private theorem box17503_15_gram2680_checked : box17503_15_gram2680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2679_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2680_run box17503_15_gram2680_left_eq box17503_15_gram2680_right_eq box17503_15_gram2681_checked box17503_15_gram2688_checked

private def box17503_15_gram2697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2679_right.bind (run row17503Orientation.signs 3 0x95a875a887a5))).map Grid.toRows)
private def box17503_15_gram2697_run0 : Option (Grid 11) := box17503_15_gram2697_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2697_run0_eq : (box17503_15_gram2679_right.bind (run row17503Orientation.signs 3 0x95a875a887a5)) = box17503_15_gram2697_run0 := by decide +kernel

private theorem box17503_15_gram2697_run : box17503_15_gram2679_right.bind (run row17503Orientation.signs 3 0x95a875a887a5) = box17503_15_gram2697_run0 :=
  box17503_15_gram2697_run0_eq

private def box17503_15_gram2697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2697_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2697_left : Option (Grid 11) := box17503_15_gram2697_leftRows.map Grid.ofRows
private theorem box17503_15_gram2697_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2697_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2697_left := by decide +kernel

private def box17503_15_gram2697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2697_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2697_right : Option (Grid 11) := box17503_15_gram2697_rightRows.map Grid.ofRows
private theorem box17503_15_gram2697_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2697_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2697_right := by decide +kernel

private def box17503_15_gram2698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2697_left.bind (run row17503Orientation.signs 8 0x65714251213051a43254425154a193814381a94153a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2698_run0 : Option (Grid 11) := box17503_15_gram2698_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2698_run0_eq : (box17503_15_gram2697_left.bind (run row17503Orientation.signs 8 0x65714251213051a43254425154a193814381a94153a851a89184918384a1a3819381a0818031)) = box17503_15_gram2698_run0 := by decide +kernel

private def box17503_15_gram2698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2698_run0.bind (run row17503Orientation.signs 8 0x65714251213051a43254425154a193814381a94153a8))).map Grid.toRows)
private def box17503_15_gram2698_run8 : Option (Grid 11) := box17503_15_gram2698_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2698_run8_eq : (box17503_15_gram2698_run0.bind (run row17503Orientation.signs 8 0x65714251213051a43254425154a193814381a94153a8)) = box17503_15_gram2698_run8 := by decide +kernel

private def box17503_15_gram2698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2698_run8.bind (run row17503Orientation.signs 3 0x657142512130))).map Grid.toRows)
private def box17503_15_gram2698_run16 : Option (Grid 11) := box17503_15_gram2698_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2698_run16_eq : (box17503_15_gram2698_run8.bind (run row17503Orientation.signs 3 0x657142512130)) = box17503_15_gram2698_run16 := by decide +kernel

private theorem box17503_15_gram2698_run : box17503_15_gram2697_left.bind (run row17503Orientation.signs 19 0x65714251213051a43254425154a193814381a94153a851a89184918384a1a3819381a0818031) = box17503_15_gram2698_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x65714251213051a43254425154a193814381a94153a851a89184918384a1a3819381a0818031 box17503_15_gram2698_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x65714251213051a43254425154a193814381a94153a8 box17503_15_gram2698_run8_eq (box17503_15_gram2698_run16_eq))

private def box17503_15_gram2698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2698_run16 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2698_left : Option (Grid 11) := box17503_15_gram2698_leftRows.map Grid.ofRows
private theorem box17503_15_gram2698_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2698_run16 0 0 1 10 (158120333435148) false = box17503_15_gram2698_left := by decide +kernel

private def box17503_15_gram2698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2698_run16 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2698_right : Option (Grid 11) := box17503_15_gram2698_rightRows.map Grid.ofRows
private theorem box17503_15_gram2698_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2698_run16 0 0 1 10 (158120333435148) true = box17503_15_gram2698_right := by decide +kernel

private def box17503_15_gram2699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2698_left.bind (run row17503Orientation.signs 8 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184325487a3a94384a154a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2699_run0 : Option (Grid 11) := box17503_15_gram2699_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2699_run0_eq : (box17503_15_gram2698_left.bind (run row17503Orientation.signs 8 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184325487a3a94384a154a1a381a081a251)) = box17503_15_gram2699_run0 := by decide +kernel

private def box17503_15_gram2699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2699_run0.bind (run row17503Orientation.signs 8 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184))).map Grid.toRows)
private def box17503_15_gram2699_run8 : Option (Grid 11) := box17503_15_gram2699_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2699_run8_eq : (box17503_15_gram2699_run0.bind (run row17503Orientation.signs 8 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184)) = box17503_15_gram2699_run8 := by decide +kernel

private def box17503_15_gram2699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2699_run8.bind (run row17503Orientation.signs 8 0x8094906240519231605454a165714051))).map Grid.toRows)
private def box17503_15_gram2699_run16 : Option (Grid 11) := box17503_15_gram2699_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2699_run16_eq : (box17503_15_gram2699_run8.bind (run row17503Orientation.signs 8 0x8094906240519231605454a165714051)) = box17503_15_gram2699_run16 := by decide +kernel

private theorem box17503_15_gram2699_run : box17503_15_gram2698_left.bind (run row17503Orientation.signs 24 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184325487a3a94384a154a1a381a081a251) = box17503_15_gram2699_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184325487a3a94384a154a1a381a081a251 box17503_15_gram2699_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184 box17503_15_gram2699_run8_eq (box17503_15_gram2699_run16_eq))

def box17503_15_gram2699 : Tree 11 := .close 24 0x8094906240519231605454a16571405132a0213075a893a851a850a851a49184325487a3a94384a154a1a381a081a251
private theorem box17503_15_gram2699_checked : box17503_15_gram2699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2698_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2699_run (by decide +kernel)

private def box17503_15_gram2700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2698_right.bind (run row17503Orientation.signs 8 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a491843254a94384a154a140a1a381a041))).map Grid.toRows)
private def box17503_15_gram2700_run0 : Option (Grid 11) := box17503_15_gram2700_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2700_run0_eq : (box17503_15_gram2698_right.bind (run row17503Orientation.signs 8 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a491843254a94384a154a140a1a381a041)) = box17503_15_gram2700_run0 := by decide +kernel

private def box17503_15_gram2700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2700_run0.bind (run row17503Orientation.signs 8 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a4))).map Grid.toRows)
private def box17503_15_gram2700_run8 : Option (Grid 11) := box17503_15_gram2700_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2700_run8_eq : (box17503_15_gram2700_run0.bind (run row17503Orientation.signs 8 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a4)) = box17503_15_gram2700_run8 := by decide +kernel

private def box17503_15_gram2700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2700_run8.bind (run row17503Orientation.signs 8 0x809490624051923132404296605454a165714251))).map Grid.toRows)
private def box17503_15_gram2700_run16 : Option (Grid 11) := box17503_15_gram2700_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2700_run16_eq : (box17503_15_gram2700_run8.bind (run row17503Orientation.signs 8 0x809490624051923132404296605454a165714251)) = box17503_15_gram2700_run16 := by decide +kernel

private def box17503_15_gram2700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2700_run16.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_15_gram2700_run24 : Option (Grid 11) := box17503_15_gram2700_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2700_run24_eq : (box17503_15_gram2700_run16.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_15_gram2700_run24 := by decide +kernel

private theorem box17503_15_gram2700_run : box17503_15_gram2698_right.bind (run row17503Orientation.signs 26 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a491843254a94384a154a140a1a381a041) = box17503_15_gram2700_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a491843254a94384a154a140a1a381a041 box17503_15_gram2700_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a4 box17503_15_gram2700_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490624051923132404296605454a165714251 box17503_15_gram2700_run16_eq (box17503_15_gram2700_run24_eq)))

def box17503_15_gram2700 : Tree 11 := .close 26 0x809490624051923132404296605454a165714251405192316450213093a851a850a851a491843254a94384a154a140a1a381a041
private theorem box17503_15_gram2700_checked : box17503_15_gram2700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2698_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2700_run (by decide +kernel)

def box17503_15_gram2698 : Tree 11 := .split 19 0x65714251213051a43254425154a193814381a94153a851a89184918384a1a3819381a0818031 1 10 (158120333435148) box17503_15_gram2699 box17503_15_gram2700
private theorem box17503_15_gram2698_checked : box17503_15_gram2698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2697_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2698_run box17503_15_gram2698_left_eq box17503_15_gram2698_right_eq box17503_15_gram2699_checked box17503_15_gram2700_checked

private def box17503_15_gram2701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2697_right.bind (run row17503Orientation.signs 8 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2701_run0 : Option (Grid 11) := box17503_15_gram2701_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2701_run0_eq : (box17503_15_gram2697_right.bind (run row17503Orientation.signs 8 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a850a89184918384a1a3819381a0818031)) = box17503_15_gram2701_run0 := by decide +kernel

private def box17503_15_gram2701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2701_run0.bind (run row17503Orientation.signs 8 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a8))).map Grid.toRows)
private def box17503_15_gram2701_run8 : Option (Grid 11) := box17503_15_gram2701_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2701_run8_eq : (box17503_15_gram2701_run0.bind (run row17503Orientation.signs 8 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a8)) = box17503_15_gram2701_run8 := by decide +kernel

private def box17503_15_gram2701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2701_run8.bind (run row17503Orientation.signs 8 0x65714251213061203254425121303254918350814251405154a193a8))).map Grid.toRows)
private def box17503_15_gram2701_run16 : Option (Grid 11) := box17503_15_gram2701_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2701_run16_eq : (box17503_15_gram2701_run8.bind (run row17503Orientation.signs 8 0x65714251213061203254425121303254918350814251405154a193a8)) = box17503_15_gram2701_run16 := by decide +kernel

private def box17503_15_gram2701_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2701_run16.bind (run row17503Orientation.signs 6 0x657142512130612032544251))).map Grid.toRows)
private def box17503_15_gram2701_run24 : Option (Grid 11) := box17503_15_gram2701_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2701_run24_eq : (box17503_15_gram2701_run16.bind (run row17503Orientation.signs 6 0x657142512130612032544251)) = box17503_15_gram2701_run24 := by decide +kernel

private theorem box17503_15_gram2701_run : box17503_15_gram2697_right.bind (run row17503Orientation.signs 30 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a850a89184918384a1a3819381a0818031) = box17503_15_gram2701_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a850a89184918384a1a3819381a0818031 box17503_15_gram2701_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a8 box17503_15_gram2701_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x65714251213061203254425121303254918350814251405154a193a8 box17503_15_gram2701_run16_eq (box17503_15_gram2701_run24_eq)))

private def box17503_15_gram2701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2701_run24 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2701_left : Option (Grid 11) := box17503_15_gram2701_leftRows.map Grid.ofRows
private theorem box17503_15_gram2701_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2701_run24 0 0 1 10 (158120333435148) false = box17503_15_gram2701_left := by decide +kernel

private def box17503_15_gram2701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2701_run24 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2701_right : Option (Grid 11) := box17503_15_gram2701_rightRows.map Grid.ofRows
private theorem box17503_15_gram2701_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2701_run24 0 0 1 10 (158120333435148) true = box17503_15_gram2701_right := by decide +kernel

private def box17503_15_gram2702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2701_left.bind (run row17503Orientation.signs 8 0x409880949062925140519541923151a851a49184605484a154a1))).map Grid.toRows)
private def box17503_15_gram2702_run0 : Option (Grid 11) := box17503_15_gram2702_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2702_run0_eq : (box17503_15_gram2701_left.bind (run row17503Orientation.signs 8 0x409880949062925140519541923151a851a49184605484a154a1)) = box17503_15_gram2702_run0 := by decide +kernel

private def box17503_15_gram2702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2702_run0.bind (run row17503Orientation.signs 5 0x40988094906292514051))).map Grid.toRows)
private def box17503_15_gram2702_run8 : Option (Grid 11) := box17503_15_gram2702_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2702_run8_eq : (box17503_15_gram2702_run0.bind (run row17503Orientation.signs 5 0x40988094906292514051)) = box17503_15_gram2702_run8 := by decide +kernel

private theorem box17503_15_gram2702_run : box17503_15_gram2701_left.bind (run row17503Orientation.signs 13 0x409880949062925140519541923151a851a49184605484a154a1) = box17503_15_gram2702_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x409880949062925140519541923151a851a49184605484a154a1 box17503_15_gram2702_run0_eq (box17503_15_gram2702_run8_eq)

def box17503_15_gram2702 : Tree 11 := .close 13 0x409880949062925140519541923151a851a49184605484a154a1
private theorem box17503_15_gram2702_checked : box17503_15_gram2702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2701_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2702_run (by decide +kernel)

private def box17503_15_gram2703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2701_right.bind (run row17503Orientation.signs 8 0x4098809490629251405195419231213051a851a491843254605484a154a1))).map Grid.toRows)
private def box17503_15_gram2703_run0 : Option (Grid 11) := box17503_15_gram2703_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2703_run0_eq : (box17503_15_gram2701_right.bind (run row17503Orientation.signs 8 0x4098809490629251405195419231213051a851a491843254605484a154a1)) = box17503_15_gram2703_run0 := by decide +kernel

private def box17503_15_gram2703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2703_run0.bind (run row17503Orientation.signs 7 0x4098809490629251405195419231))).map Grid.toRows)
private def box17503_15_gram2703_run8 : Option (Grid 11) := box17503_15_gram2703_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2703_run8_eq : (box17503_15_gram2703_run0.bind (run row17503Orientation.signs 7 0x4098809490629251405195419231)) = box17503_15_gram2703_run8 := by decide +kernel

private theorem box17503_15_gram2703_run : box17503_15_gram2701_right.bind (run row17503Orientation.signs 15 0x4098809490629251405195419231213051a851a491843254605484a154a1) = box17503_15_gram2703_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4098809490629251405195419231213051a851a491843254605484a154a1 box17503_15_gram2703_run0_eq (box17503_15_gram2703_run8_eq)

def box17503_15_gram2703 : Tree 11 := .close 15 0x4098809490629251405195419231213051a851a491843254605484a154a1
private theorem box17503_15_gram2703_checked : box17503_15_gram2703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2701_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2703_run (by decide +kernel)

def box17503_15_gram2701 : Tree 11 := .split 30 0x65714251213061203254425121303254918350814251405154a193a851a4a94354a193814381a94153a851a850a89184918384a1a3819381a0818031 1 10 (158120333435148) box17503_15_gram2702 box17503_15_gram2703
private theorem box17503_15_gram2701_checked : box17503_15_gram2701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2697_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2701_run box17503_15_gram2701_left_eq box17503_15_gram2701_right_eq box17503_15_gram2702_checked box17503_15_gram2703_checked

def box17503_15_gram2697 : Tree 11 := .split 3 0x95a875a887a5 1 8 (165292165390749) box17503_15_gram2698 box17503_15_gram2701
private theorem box17503_15_gram2697_checked : box17503_15_gram2697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2679_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2697_run box17503_15_gram2697_left_eq box17503_15_gram2697_right_eq box17503_15_gram2698_checked box17503_15_gram2701_checked

def box17503_15_gram2679 : Tree 11 := .split 2 0x904191a4 8 10 (-16915968338578) box17503_15_gram2680 box17503_15_gram2697
theorem box17503_15_gram2679_checked : box17503_15_gram2679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2678_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2679_run box17503_15_gram2679_left_eq box17503_15_gram2679_right_eq box17503_15_gram2680_checked box17503_15_gram2697_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
