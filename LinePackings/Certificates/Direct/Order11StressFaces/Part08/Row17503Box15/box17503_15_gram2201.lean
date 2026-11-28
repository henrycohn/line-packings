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
private def box17503_15_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2181_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram2201_run0 : Option (Grid 11) := box17503_15_gram2201_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2201_run0_eq : (box17503_15_gram2181_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram2201_run0 := by decide +kernel

private theorem box17503_15_gram2201_run : box17503_15_gram2181_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_15_gram2201_run0 :=
  box17503_15_gram2201_run0_eq

private def box17503_15_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2201_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2201_left : Option (Grid 11) := box17503_15_gram2201_leftRows.map Grid.ofRows
private theorem box17503_15_gram2201_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2201_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram2201_left := by decide +kernel

private def box17503_15_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2201_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2201_right : Option (Grid 11) := box17503_15_gram2201_rightRows.map Grid.ofRows
private theorem box17503_15_gram2201_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2201_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram2201_right := by decide +kernel

private def box17503_15_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2201_left.bind (run row17503Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box17503_15_gram2202_run0 : Option (Grid 11) := box17503_15_gram2202_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2202_run0_eq : (box17503_15_gram2201_left.bind (run row17503Orientation.signs 2 0x90319381)) = box17503_15_gram2202_run0 := by decide +kernel

private theorem box17503_15_gram2202_run : box17503_15_gram2201_left.bind (run row17503Orientation.signs 2 0x90319381) = box17503_15_gram2202_run0 :=
  box17503_15_gram2202_run0_eq

private def box17503_15_gram2202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2202_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2202_left : Option (Grid 11) := box17503_15_gram2202_leftRows.map Grid.ofRows
private theorem box17503_15_gram2202_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2202_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2202_left := by decide +kernel

private def box17503_15_gram2202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2202_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2202_right : Option (Grid 11) := box17503_15_gram2202_rightRows.map Grid.ofRows
private theorem box17503_15_gram2202_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2202_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2202_right := by decide +kernel

private def box17503_15_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2202_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2203_run0 : Option (Grid 11) := box17503_15_gram2203_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2203_run0_eq : (box17503_15_gram2202_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a251215053a851a850a8918484a1a381a0818031)) = box17503_15_gram2203_run0 := by decide +kernel

private def box17503_15_gram2203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2203_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a2512150))).map Grid.toRows)
private def box17503_15_gram2203_run8 : Option (Grid 11) := box17503_15_gram2203_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2203_run8_eq : (box17503_15_gram2203_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a2512150)) = box17503_15_gram2203_run8 := by decide +kernel

private def box17503_15_gram2203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2203_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a28591839381))).map Grid.toRows)
private def box17503_15_gram2203_run16 : Option (Grid 11) := box17503_15_gram2203_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2203_run16_eq : (box17503_15_gram2203_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a28591839381)) = box17503_15_gram2203_run16 := by decide +kernel

private def box17503_15_gram2203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2203_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2203_run24 : Option (Grid 11) := box17503_15_gram2203_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2203_run24_eq : (box17503_15_gram2203_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram2203_run24 := by decide +kernel

private theorem box17503_15_gram2203_run : box17503_15_gram2202_left.bind (run row17503Orientation.signs 30 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a251215053a851a850a8918484a1a381a0818031) = box17503_15_gram2203_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a251215053a851a850a8918484a1a381a0818031 box17503_15_gram2203_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a2512150 box17503_15_gram2203_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a28591839381 box17503_15_gram2203_run16_eq (box17503_15_gram2203_run24_eq)))

private def box17503_15_gram2203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2203_run24 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2203_left : Option (Grid 11) := box17503_15_gram2203_leftRows.map Grid.ofRows
private theorem box17503_15_gram2203_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2203_run24 0 0 1 10 (145841692991968) false = box17503_15_gram2203_left := by decide +kernel

private def box17503_15_gram2203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2203_run24 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2203_right : Option (Grid 11) := box17503_15_gram2203_rightRows.map Grid.ofRows
private theorem box17503_15_gram2203_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2203_run24 0 0 1 10 (145841692991968) true = box17503_15_gram2203_right := by decide +kernel

private def box17503_15_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2203_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a093a853a851a884a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram2204_run0 : Option (Grid 11) := box17503_15_gram2204_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2204_run0_eq : (box17503_15_gram2203_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a093a853a851a884a140a1a981a381a081)) = box17503_15_gram2204_run0 := by decide +kernel

private def box17503_15_gram2204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2204_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a0))).map Grid.toRows)
private def box17503_15_gram2204_run8 : Option (Grid 11) := box17503_15_gram2204_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2204_run8_eq : (box17503_15_gram2204_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a0)) = box17503_15_gram2204_run8 := by decide +kernel

private def box17503_15_gram2204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2204_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298))).map Grid.toRows)
private def box17503_15_gram2204_run16 : Option (Grid 11) := box17503_15_gram2204_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2204_run16_eq : (box17503_15_gram2204_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298)) = box17503_15_gram2204_run16 := by decide +kernel

private theorem box17503_15_gram2204_run : box17503_15_gram2203_left.bind (run row17503Orientation.signs 24 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a093a853a851a884a140a1a981a381a081) = box17503_15_gram2204_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a093a853a851a884a140a1a981a381a081 box17503_15_gram2204_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a0 box17503_15_gram2204_run8_eq (box17503_15_gram2204_run16_eq))

def box17503_15_gram2204 : Tree 11 := .close 24 0x4210409821a442939052324093a84298a2859285a943954354a1438182a042a093a853a851a884a140a1a981a381a081
private theorem box17503_15_gram2204_checked : box17503_15_gram2204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2203_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2204_run (by decide +kernel)

private def box17503_15_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2203_right.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a981a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2205_run0 : Option (Grid 11) := box17503_15_gram2205_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2205_run0_eq : (box17503_15_gram2203_right.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a981a381a08182a0)) = box17503_15_gram2205_run0 := by decide +kernel

private def box17503_15_gram2205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2205_run0.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943))).map Grid.toRows)
private def box17503_15_gram2205_run8 : Option (Grid 11) := box17503_15_gram2205_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2205_run8_eq : (box17503_15_gram2205_run0.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943)) = box17503_15_gram2205_run8 := by decide +kernel

private def box17503_15_gram2205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2205_run8.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a0))).map Grid.toRows)
private def box17503_15_gram2205_run16 : Option (Grid 11) := box17503_15_gram2205_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2205_run16_eq : (box17503_15_gram2205_run8.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a0)) = box17503_15_gram2205_run16 := by decide +kernel

private def box17503_15_gram2205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2205_run16.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a8))).map Grid.toRows)
private def box17503_15_gram2205_run24 : Option (Grid 11) := box17503_15_gram2205_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2205_run24_eq : (box17503_15_gram2205_run16.bind (run row17503Orientation.signs 8 0x90844093905240a14381a041849095a893a890a8)) = box17503_15_gram2205_run24 := by decide +kernel

private def box17503_15_gram2205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2205_run24.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_15_gram2205_run32 : Option (Grid 11) := box17503_15_gram2205_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2205_run32_eq : (box17503_15_gram2205_run24.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_15_gram2205_run32 := by decide +kernel

private theorem box17503_15_gram2205_run : box17503_15_gram2203_right.bind (run row17503Orientation.signs 34 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a981a381a08182a0) = box17503_15_gram2205_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a981a381a08182a0 box17503_15_gram2205_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943 box17503_15_gram2205_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a0 box17503_15_gram2205_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90844093905240a14381a041849095a893a890a8 box17503_15_gram2205_run24_eq (box17503_15_gram2205_run32_eq))))

def box17503_15_gram2205 : Tree 11 := .close 34 0x90844093905240a14381a041849095a893a890a840989285a9439543905254a1438182a093a853a892a851a850a8a2859285a943954384a154a140a1a981a381a08182a0
private theorem box17503_15_gram2205_checked : box17503_15_gram2205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2203_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2205_run (by decide +kernel)

def box17503_15_gram2203 : Tree 11 := .split 30 0xa28582a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a285918382a093814381a251215053a851a850a8918484a1a381a0818031 1 10 (145841692991968) box17503_15_gram2204 box17503_15_gram2205
private theorem box17503_15_gram2203_checked : box17503_15_gram2203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2202_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2203_run box17503_15_gram2203_left_eq box17503_15_gram2203_right_eq box17503_15_gram2204_checked box17503_15_gram2205_checked

private def box17503_15_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2202_right.bind (run row17503Orientation.signs 8 0x93a8a94393814381a94153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_15_gram2206_run0 : Option (Grid 11) := box17503_15_gram2206_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2206_run0_eq : (box17503_15_gram2202_right.bind (run row17503Orientation.signs 8 0x93a8a94393814381a94153a891a851a884a1a3818031)) = box17503_15_gram2206_run0 := by decide +kernel

private def box17503_15_gram2206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2206_run0.bind (run row17503Orientation.signs 3 0x93a8a9439381))).map Grid.toRows)
private def box17503_15_gram2206_run8 : Option (Grid 11) := box17503_15_gram2206_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2206_run8_eq : (box17503_15_gram2206_run0.bind (run row17503Orientation.signs 3 0x93a8a9439381)) = box17503_15_gram2206_run8 := by decide +kernel

private theorem box17503_15_gram2206_run : box17503_15_gram2202_right.bind (run row17503Orientation.signs 11 0x93a8a94393814381a94153a891a851a884a1a3818031) = box17503_15_gram2206_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a94393814381a94153a891a851a884a1a3818031 box17503_15_gram2206_run0_eq (box17503_15_gram2206_run8_eq)

private def box17503_15_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2206_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2206_left : Option (Grid 11) := box17503_15_gram2206_leftRows.map Grid.ofRows
private theorem box17503_15_gram2206_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2206_run8 0 0 1 10 (145841692991968) false = box17503_15_gram2206_left := by decide +kernel

private def box17503_15_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2206_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2206_right : Option (Grid 11) := box17503_15_gram2206_rightRows.map Grid.ofRows
private theorem box17503_15_gram2206_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2206_run8 0 0 1 10 (145841692991968) true = box17503_15_gram2206_right := by decide +kernel

private def box17503_15_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2206_left.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2207_run0 : Option (Grid 11) := box17503_15_gram2207_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2207_run0_eq : (box17503_15_gram2206_left.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a851a850a8a94384a140a1a381a081a251)) = box17503_15_gram2207_run0 := by decide +kernel

private def box17503_15_gram2207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2207_run0.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a8))).map Grid.toRows)
private def box17503_15_gram2207_run8 : Option (Grid 11) := box17503_15_gram2207_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2207_run8_eq : (box17503_15_gram2207_run0.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a8)) = box17503_15_gram2207_run8 := by decide +kernel

private def box17503_15_gram2207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2207_run8.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8))).map Grid.toRows)
private def box17503_15_gram2207_run16 : Option (Grid 11) := box17503_15_gram2207_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2207_run16_eq : (box17503_15_gram2207_run8.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8)) = box17503_15_gram2207_run16 := by decide +kernel

private def box17503_15_gram2207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2207_run16.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8))).map Grid.toRows)
private def box17503_15_gram2207_run24 : Option (Grid 11) := box17503_15_gram2207_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2207_run24_eq : (box17503_15_gram2207_run16.bind (run row17503Orientation.signs 8 0x8094905240a1a041849040989285905282a0849095a8)) = box17503_15_gram2207_run24 := by decide +kernel

private def box17503_15_gram2207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2207_run24.bind (run row17503Orientation.signs 3 0x8094905240a1))).map Grid.toRows)
private def box17503_15_gram2207_run32 : Option (Grid 11) := box17503_15_gram2207_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2207_run32_eq : (box17503_15_gram2207_run24.bind (run row17503Orientation.signs 3 0x8094905240a1)) = box17503_15_gram2207_run32 := by decide +kernel

private theorem box17503_15_gram2207_run : box17503_15_gram2206_left.bind (run row17503Orientation.signs 35 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a851a850a8a94384a140a1a381a081a251) = box17503_15_gram2207_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a851a850a8a94384a140a1a381a081a251 box17503_15_gram2207_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a8 box17503_15_gram2207_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8 box17503_15_gram2207_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905240a1a041849040989285905282a0849095a8 box17503_15_gram2207_run24_eq (box17503_15_gram2207_run32_eq))))

def box17503_15_gram2207 : Tree 11 := .close 35 0x8094905240a1a041849040989285905282a0849095a8a2859285a9439043905282a095a893a8a2859285a943954354a1438182a093a851a850a8a94384a140a1a381a081a251
private theorem box17503_15_gram2207_checked : box17503_15_gram2207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2206_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2207_run (by decide +kernel)

private def box17503_15_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2206_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a850a8a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2208_run0 : Option (Grid 11) := box17503_15_gram2208_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2208_run0_eq : (box17503_15_gram2206_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a850a8a943954384a154a140a1a381a081)) = box17503_15_gram2208_run0 := by decide +kernel

private def box17503_15_gram2208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2208_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a8))).map Grid.toRows)
private def box17503_15_gram2208_run8 : Option (Grid 11) := box17503_15_gram2208_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2208_run8_eq : (box17503_15_gram2208_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a8)) = box17503_15_gram2208_run8 := by decide +kernel

private def box17503_15_gram2208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2208_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a0))).map Grid.toRows)
private def box17503_15_gram2208_run16 : Option (Grid 11) := box17503_15_gram2208_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2208_run16_eq : (box17503_15_gram2208_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a0)) = box17503_15_gram2208_run16 := by decide +kernel

private def box17503_15_gram2208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2208_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285))).map Grid.toRows)
private def box17503_15_gram2208_run24 : Option (Grid 11) := box17503_15_gram2208_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2208_run24_eq : (box17503_15_gram2208_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285)) = box17503_15_gram2208_run24 := by decide +kernel

private def box17503_15_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2208_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941))).map Grid.toRows)
private def box17503_15_gram2208_run32 : Option (Grid 11) := box17503_15_gram2208_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2208_run32_eq : (box17503_15_gram2208_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941)) = box17503_15_gram2208_run32 := by decide +kernel

private def box17503_15_gram2208_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2208_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a8))).map Grid.toRows)
private def box17503_15_gram2208_run40 : Option (Grid 11) := box17503_15_gram2208_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2208_run40_eq : (box17503_15_gram2208_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a941a04121a0a980952095a850a8)) = box17503_15_gram2208_run40 := by decide +kernel

private def box17503_15_gram2208_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2208_run40.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_15_gram2208_run48 : Option (Grid 11) := box17503_15_gram2208_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2208_run48_eq : (box17503_15_gram2208_run40.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_15_gram2208_run48 := by decide +kernel

private theorem box17503_15_gram2208_run : box17503_15_gram2206_right.bind (run row17503Orientation.signs 51 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a850a8a943954384a154a140a1a381a081) = box17503_15_gram2208_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a850a8a943954384a154a140a1a381a081 box17503_15_gram2208_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a8 box17503_15_gram2208_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a0 box17503_15_gram2208_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285 box17503_15_gram2208_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941 box17503_15_gram2208_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a150a1a941a04121a0a980952095a850a8 box17503_15_gram2208_run40_eq (box17503_15_gram2208_run48_eq))))))

def box17503_15_gram2208 : Tree 11 := .close 51 0x905292a190a150a1a941a04121a0a980952095a850a84098a285928591849084905240a1a941a04182a08490918091304098a2859285905282a095a8a2859285a943904382a095a893a8a9434381a251215093a851a850a8a943954384a154a140a1a381a081
private theorem box17503_15_gram2208_checked : box17503_15_gram2208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2206_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2208_run (by decide +kernel)

def box17503_15_gram2206 : Tree 11 := .split 11 0x93a8a94393814381a94153a891a851a884a1a3818031 1 10 (145841692991968) box17503_15_gram2207 box17503_15_gram2208
private theorem box17503_15_gram2206_checked : box17503_15_gram2206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2202_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2206_run box17503_15_gram2206_left_eq box17503_15_gram2206_right_eq box17503_15_gram2207_checked box17503_15_gram2208_checked

def box17503_15_gram2202 : Tree 11 := .split 2 0x90319381 1 8 (165292165390749) box17503_15_gram2203 box17503_15_gram2206
private theorem box17503_15_gram2202_checked : box17503_15_gram2202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2201_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2202_run box17503_15_gram2202_left_eq box17503_15_gram2202_right_eq box17503_15_gram2203_checked box17503_15_gram2206_checked

private def box17503_15_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2201_right.bind (run row17503Orientation.signs 3 0x904195a840a1))).map Grid.toRows)
private def box17503_15_gram2209_run0 : Option (Grid 11) := box17503_15_gram2209_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2209_run0_eq : (box17503_15_gram2201_right.bind (run row17503Orientation.signs 3 0x904195a840a1)) = box17503_15_gram2209_run0 := by decide +kernel

private theorem box17503_15_gram2209_run : box17503_15_gram2201_right.bind (run row17503Orientation.signs 3 0x904195a840a1) = box17503_15_gram2209_run0 :=
  box17503_15_gram2209_run0_eq

private def box17503_15_gram2209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2209_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2209_left : Option (Grid 11) := box17503_15_gram2209_leftRows.map Grid.ofRows
private theorem box17503_15_gram2209_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2209_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2209_left := by decide +kernel

private def box17503_15_gram2209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2209_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2209_right : Option (Grid 11) := box17503_15_gram2209_rightRows.map Grid.ofRows
private theorem box17503_15_gram2209_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2209_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2209_right := by decide +kernel

private def box17503_15_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2209_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_15_gram2210_run0 : Option (Grid 11) := box17503_15_gram2210_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2210_run0_eq : (box17503_15_gram2209_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031)) = box17503_15_gram2210_run0 := by decide +kernel

private def box17503_15_gram2210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2210_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381))).map Grid.toRows)
private def box17503_15_gram2210_run8 : Option (Grid 11) := box17503_15_gram2210_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2210_run8_eq : (box17503_15_gram2210_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381)) = box17503_15_gram2210_run8 := by decide +kernel

private def box17503_15_gram2210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2210_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2210_run16 : Option (Grid 11) := box17503_15_gram2210_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2210_run16_eq : (box17503_15_gram2210_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram2210_run16 := by decide +kernel

private def box17503_15_gram2210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2210_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2210_run24 : Option (Grid 11) := box17503_15_gram2210_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2210_run24_eq : (box17503_15_gram2210_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram2210_run24 := by decide +kernel

private theorem box17503_15_gram2210_run : box17503_15_gram2209_left.bind (run row17503Orientation.signs 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031) = box17503_15_gram2210_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031 box17503_15_gram2210_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381 box17503_15_gram2210_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_15_gram2210_run16_eq (box17503_15_gram2210_run24_eq)))

private def box17503_15_gram2210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2210_run24 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2210_left : Option (Grid 11) := box17503_15_gram2210_leftRows.map Grid.ofRows
private theorem box17503_15_gram2210_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2210_run24 0 0 1 10 (145841692991968) false = box17503_15_gram2210_left := by decide +kernel

private def box17503_15_gram2210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2210_run24 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2210_right : Option (Grid 11) := box17503_15_gram2210_rightRows.map Grid.ofRows
private theorem box17503_15_gram2210_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2210_run24 0 0 1 10 (145841692991968) true = box17503_15_gram2210_right := by decide +kernel

private def box17503_15_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2210_left.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2211_run0 : Option (Grid 11) := box17503_15_gram2211_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2211_run0_eq : (box17503_15_gram2210_left.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_15_gram2211_run0 := by decide +kernel

private def box17503_15_gram2211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2211_run0.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram2211_run8 : Option (Grid 11) := box17503_15_gram2211_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2211_run8_eq : (box17503_15_gram2211_run0.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8)) = box17503_15_gram2211_run8 := by decide +kernel

private def box17503_15_gram2211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2211_run8.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a28592859543))).map Grid.toRows)
private def box17503_15_gram2211_run16 : Option (Grid 11) := box17503_15_gram2211_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2211_run16_eq : (box17503_15_gram2211_run8.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a28592859543)) = box17503_15_gram2211_run16 := by decide +kernel

private def box17503_15_gram2211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2211_run16.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a285))).map Grid.toRows)
private def box17503_15_gram2211_run24 : Option (Grid 11) := box17503_15_gram2211_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2211_run24_eq : (box17503_15_gram2211_run16.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a285)) = box17503_15_gram2211_run24 := by decide +kernel

private def box17503_15_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2211_run24.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a8))).map Grid.toRows)
private def box17503_15_gram2211_run32 : Option (Grid 11) := box17503_15_gram2211_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2211_run32_eq : (box17503_15_gram2211_run24.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a8)) = box17503_15_gram2211_run32 := by decide +kernel

private def box17503_15_gram2211_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2211_run32.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a49183))).map Grid.toRows)
private def box17503_15_gram2211_run40 : Option (Grid 11) := box17503_15_gram2211_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2211_run40_eq : (box17503_15_gram2211_run32.bind (run row17503Orientation.signs 8 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a49183)) = box17503_15_gram2211_run40 := by decide +kernel

private def box17503_15_gram2211_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2211_run40.bind (run row17503Orientation.signs 7 0x90a2905290a150a1a091a0419231))).map Grid.toRows)
private def box17503_15_gram2211_run48 : Option (Grid 11) := box17503_15_gram2211_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2211_run48_eq : (box17503_15_gram2211_run40.bind (run row17503Orientation.signs 7 0x90a2905290a150a1a091a0419231)) = box17503_15_gram2211_run48 := by decide +kernel

private theorem box17503_15_gram2211_run : box17503_15_gram2210_left.bind (run row17503Orientation.signs 55 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_15_gram2211_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_15_gram2211_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8 box17503_15_gram2211_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a28592859543 box17503_15_gram2211_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a285 box17503_15_gram2211_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a8 box17503_15_gram2211_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a49183 box17503_15_gram2211_run40_eq (box17503_15_gram2211_run48_eq))))))

def box17503_15_gram2211 : Tree 11 := .close 55 0x90a2905290a150a1a091a041923121a0a9809580a9404098a28591a4918350929052903182a0a98095a893a892a832a8a28591a4905282a0a980a940a28592859543905282a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_15_gram2211_checked : box17503_15_gram2211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2210_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2211_run (by decide +kernel)

private def box17503_15_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2210_right.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a853a851a850a884a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram2212_run0 : Option (Grid 11) := box17503_15_gram2212_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2212_run0_eq : (box17503_15_gram2210_right.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a853a851a850a884a140a1a981a381a081)) = box17503_15_gram2212_run0 := by decide +kernel

private def box17503_15_gram2212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2212_run0.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a8))).map Grid.toRows)
private def box17503_15_gram2212_run8 : Option (Grid 11) := box17503_15_gram2212_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2212_run8_eq : (box17503_15_gram2212_run0.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a8)) = box17503_15_gram2212_run8 := by decide +kernel

private def box17503_15_gram2212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2212_run8.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8))).map Grid.toRows)
private def box17503_15_gram2212_run16 : Option (Grid 11) := box17503_15_gram2212_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2212_run16_eq : (box17503_15_gram2212_run8.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8)) = box17503_15_gram2212_run16 := by decide +kernel

private def box17503_15_gram2212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2212_run16.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490))).map Grid.toRows)
private def box17503_15_gram2212_run24 : Option (Grid 11) := box17503_15_gram2212_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2212_run24_eq : (box17503_15_gram2212_run16.bind (run row17503Orientation.signs 8 0x3190918093a890a891a4a943905243818490)) = box17503_15_gram2212_run24 := by decide +kernel

private def box17503_15_gram2212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2212_run24.bind (run row17503Orientation.signs 1 0x3190))).map Grid.toRows)
private def box17503_15_gram2212_run32 : Option (Grid 11) := box17503_15_gram2212_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2212_run32_eq : (box17503_15_gram2212_run24.bind (run row17503Orientation.signs 1 0x3190)) = box17503_15_gram2212_run32 := by decide +kernel

private theorem box17503_15_gram2212_run : box17503_15_gram2210_right.bind (run row17503Orientation.signs 33 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a853a851a850a884a140a1a981a381a081) = box17503_15_gram2212_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a853a851a850a884a140a1a981a381a081 box17503_15_gram2212_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a8 box17503_15_gram2212_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8 box17503_15_gram2212_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x3190918093a890a891a4a943905243818490 box17503_15_gram2212_run24_eq (box17503_15_gram2212_run32_eq))))

def box17503_15_gram2212 : Tree 11 := .close 33 0x3190918093a890a891a4a943905243818490a98092a89543905282a093a892a890a8a2859285a943954354a1438182a093a853a851a850a884a140a1a981a381a081
private theorem box17503_15_gram2212_checked : box17503_15_gram2212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2210_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2212_run (by decide +kernel)

def box17503_15_gram2210 : Tree 11 := .split 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031 1 10 (145841692991968) box17503_15_gram2211 box17503_15_gram2212
private theorem box17503_15_gram2210_checked : box17503_15_gram2210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2209_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2210_run box17503_15_gram2210_left_eq box17503_15_gram2210_right_eq box17503_15_gram2211_checked box17503_15_gram2212_checked

private def box17503_15_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2209_right.bind (run row17503Orientation.signs 8 0xa941918393a8a9419183938143819184918384a1a38193818031))).map Grid.toRows)
private def box17503_15_gram2213_run0 : Option (Grid 11) := box17503_15_gram2213_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2213_run0_eq : (box17503_15_gram2209_right.bind (run row17503Orientation.signs 8 0xa941918393a8a9419183938143819184918384a1a38193818031)) = box17503_15_gram2213_run0 := by decide +kernel

private def box17503_15_gram2213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2213_run0.bind (run row17503Orientation.signs 5 0xa941918393a8a9419183))).map Grid.toRows)
private def box17503_15_gram2213_run8 : Option (Grid 11) := box17503_15_gram2213_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2213_run8_eq : (box17503_15_gram2213_run0.bind (run row17503Orientation.signs 5 0xa941918393a8a9419183)) = box17503_15_gram2213_run8 := by decide +kernel

private theorem box17503_15_gram2213_run : box17503_15_gram2209_right.bind (run row17503Orientation.signs 13 0xa941918393a8a9419183938143819184918384a1a38193818031) = box17503_15_gram2213_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa941918393a8a9419183938143819184918384a1a38193818031 box17503_15_gram2213_run0_eq (box17503_15_gram2213_run8_eq)

private def box17503_15_gram2213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2213_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2213_left : Option (Grid 11) := box17503_15_gram2213_leftRows.map Grid.ofRows
private theorem box17503_15_gram2213_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2213_run8 0 0 1 10 (145841692991968) false = box17503_15_gram2213_left := by decide +kernel

private def box17503_15_gram2213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2213_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2213_right : Option (Grid 11) := box17503_15_gram2213_rightRows.map Grid.ofRows
private theorem box17503_15_gram2213_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2213_run8 0 0 1 10 (145841692991968) true = box17503_15_gram2213_right := by decide +kernel

private def box17503_15_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2213_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381a25193a853a851a8a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2214_run0 : Option (Grid 11) := box17503_15_gram2214_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2214_run0_eq : (box17503_15_gram2213_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381a25193a853a851a8a94384a1a381a081)) = box17503_15_gram2214_run0 := by decide +kernel

private def box17503_15_gram2214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2214_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381))).map Grid.toRows)
private def box17503_15_gram2214_run8 : Option (Grid 11) := box17503_15_gram2214_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2214_run8_eq : (box17503_15_gram2214_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381)) = box17503_15_gram2214_run8 := by decide +kernel

private def box17503_15_gram2214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2214_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2214_run16 : Option (Grid 11) := box17503_15_gram2214_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2214_run16_eq : (box17503_15_gram2214_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram2214_run16 := by decide +kernel

private def box17503_15_gram2214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2214_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2214_run24 : Option (Grid 11) := box17503_15_gram2214_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2214_run24_eq : (box17503_15_gram2214_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram2214_run24 := by decide +kernel

private def box17503_15_gram2214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2214_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2214_run32 : Option (Grid 11) := box17503_15_gram2214_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2214_run32_eq : (box17503_15_gram2214_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2214_run32 := by decide +kernel

private theorem box17503_15_gram2214_run : box17503_15_gram2213_left.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381a25193a853a851a8a94384a1a381a081) = box17503_15_gram2214_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381a25193a853a851a8a94384a1a381a081 box17503_15_gram2214_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381 box17503_15_gram2214_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram2214_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram2214_run24_eq (box17503_15_gram2214_run32_eq))))

private def box17503_15_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2214_run32 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2214_left : Option (Grid 11) := box17503_15_gram2214_leftRows.map Grid.ofRows
private theorem box17503_15_gram2214_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2214_run32 0 0 8 10 (-35333929003348) false = box17503_15_gram2214_left := by decide +kernel

private def box17503_15_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2214_run32 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2214_right : Option (Grid 11) := box17503_15_gram2214_rightRows.map Grid.ofRows
private theorem box17503_15_gram2214_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2214_run32 0 0 8 10 (-35333929003348) true = box17503_15_gram2214_right := by decide +kernel

private def box17503_15_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2214_left.bind (run row17503Orientation.signs 8 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8a28592859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2215_run0 : Option (Grid 11) := box17503_15_gram2215_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2215_run0_eq : (box17503_15_gram2214_left.bind (run row17503Orientation.signs 8 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8a28592859184a94384a1a381a08182a0)) = box17503_15_gram2215_run0 := by decide +kernel

private def box17503_15_gram2215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2215_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8))).map Grid.toRows)
private def box17503_15_gram2215_run8 : Option (Grid 11) := box17503_15_gram2215_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2215_run8_eq : (box17503_15_gram2215_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8)) = box17503_15_gram2215_run8 := by decide +kernel

private def box17503_15_gram2215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2215_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a04195a8409892859183))).map Grid.toRows)
private def box17503_15_gram2215_run16 : Option (Grid 11) := box17503_15_gram2215_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2215_run16_eq : (box17503_15_gram2215_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a04195a8409892859183)) = box17503_15_gram2215_run16 := by decide +kernel

private theorem box17503_15_gram2215_run : box17503_15_gram2214_left.bind (run row17503Orientation.signs 24 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8a28592859184a94384a1a381a08182a0) = box17503_15_gram2215_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8a28592859184a94384a1a381a08182a0 box17503_15_gram2215_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8 box17503_15_gram2215_run8_eq (box17503_15_gram2215_run16_eq))

def box17503_15_gram2215 : Tree 11 := .close 24 0x905290a150a1a04195a84098928591839543905254a195a853a892a851a850a8a28592859184a94384a1a381a08182a0
private theorem box17503_15_gram2215_checked : box17503_15_gram2215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2214_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2215_run (by decide +kernel)

private def box17503_15_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2214_right.bind (run row17503Orientation.signs 8 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8a2859285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2216_run0 : Option (Grid 11) := box17503_15_gram2216_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2216_run0_eq : (box17503_15_gram2214_right.bind (run row17503Orientation.signs 8 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8a2859285a94384a140a1a381a08182a0)) = box17503_15_gram2216_run0 := by decide +kernel

private def box17503_15_gram2216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2216_run0.bind (run row17503Orientation.signs 8 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8))).map Grid.toRows)
private def box17503_15_gram2216_run8 : Option (Grid 11) := box17503_15_gram2216_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2216_run8_eq : (box17503_15_gram2216_run0.bind (run row17503Orientation.signs 8 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8)) = box17503_15_gram2216_run8 := by decide +kernel

private def box17503_15_gram2216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2216_run8.bind (run row17503Orientation.signs 8 0x8094905240a1a0418490958040989285954350929052))).map Grid.toRows)
private def box17503_15_gram2216_run16 : Option (Grid 11) := box17503_15_gram2216_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2216_run16_eq : (box17503_15_gram2216_run8.bind (run row17503Orientation.signs 8 0x8094905240a1a0418490958040989285954350929052)) = box17503_15_gram2216_run16 := by decide +kernel

private def box17503_15_gram2216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2216_run16.bind (run row17503Orientation.signs 3 0x8094905240a1))).map Grid.toRows)
private def box17503_15_gram2216_run24 : Option (Grid 11) := box17503_15_gram2216_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2216_run24_eq : (box17503_15_gram2216_run16.bind (run row17503Orientation.signs 3 0x8094905240a1)) = box17503_15_gram2216_run24 := by decide +kernel

private theorem box17503_15_gram2216_run : box17503_15_gram2214_right.bind (run row17503Orientation.signs 27 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8a2859285a94384a140a1a381a08182a0) = box17503_15_gram2216_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8a2859285a94384a140a1a381a08182a0 box17503_15_gram2216_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8 box17503_15_gram2216_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905240a1a0418490958040989285954350929052 box17503_15_gram2216_run16_eq (box17503_15_gram2216_run24_eq)))

def box17503_15_gram2216 : Tree 11 := .close 27 0x8094905240a1a041849095804098928595435092905254a182a095a853a892a851a890a850a8a2859285a94384a140a1a381a08182a0
private theorem box17503_15_gram2216_checked : box17503_15_gram2216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2214_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2216_run (by decide +kernel)

def box17503_15_gram2214 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a943954354a14381a25193a853a851a8a94384a1a381a081 8 10 (-35333929003348) box17503_15_gram2215 box17503_15_gram2216
private theorem box17503_15_gram2214_checked : box17503_15_gram2214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2213_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2214_run box17503_15_gram2214_left_eq box17503_15_gram2214_right_eq box17503_15_gram2215_checked box17503_15_gram2216_checked

private def box17503_15_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2213_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2217_run0 : Option (Grid 11) := box17503_15_gram2217_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2217_run0_eq : (box17503_15_gram2213_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a850a8a94384a1a381a081)) = box17503_15_gram2217_run0 := by decide +kernel

private def box17503_15_gram2217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2217_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a2512150))).map Grid.toRows)
private def box17503_15_gram2217_run8 : Option (Grid 11) := box17503_15_gram2217_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2217_run8_eq : (box17503_15_gram2217_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a2512150)) = box17503_15_gram2217_run8 := by decide +kernel

private def box17503_15_gram2217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2217_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2217_run16 : Option (Grid 11) := box17503_15_gram2217_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2217_run16_eq : (box17503_15_gram2217_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram2217_run16 := by decide +kernel

private def box17503_15_gram2217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2217_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2217_run24 : Option (Grid 11) := box17503_15_gram2217_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2217_run24_eq : (box17503_15_gram2217_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_15_gram2217_run24 := by decide +kernel

private def box17503_15_gram2217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2217_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2217_run32 : Option (Grid 11) := box17503_15_gram2217_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2217_run32_eq : (box17503_15_gram2217_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2217_run32 := by decide +kernel

private theorem box17503_15_gram2217_run : box17503_15_gram2213_right.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a850a8a94384a1a381a081) = box17503_15_gram2217_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a850a8a94384a1a381a081 box17503_15_gram2217_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a2512150 box17503_15_gram2217_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram2217_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_15_gram2217_run24_eq (box17503_15_gram2217_run32_eq))))

private def box17503_15_gram2217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2217_run32 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2217_left : Option (Grid 11) := box17503_15_gram2217_leftRows.map Grid.ofRows
private theorem box17503_15_gram2217_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2217_run32 0 0 8 10 (-35333929003348) false = box17503_15_gram2217_left := by decide +kernel

private def box17503_15_gram2217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2217_run32 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2217_right : Option (Grid 11) := box17503_15_gram2217_rightRows.map Grid.ofRows
private theorem box17503_15_gram2217_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2217_run32 0 0 8 10 (-35333929003348) true = box17503_15_gram2217_right := by decide +kernel

private def box17503_15_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2217_left.bind (run row17503Orientation.signs 8 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2218_run0 : Option (Grid 11) := box17503_15_gram2218_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2218_run0_eq : (box17503_15_gram2217_left.bind (run row17503Orientation.signs 8 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0)) = box17503_15_gram2218_run0 := by decide +kernel

private def box17503_15_gram2218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2218_run0.bind (run row17503Orientation.signs 5 0xa0414098905295a892a8))).map Grid.toRows)
private def box17503_15_gram2218_run8 : Option (Grid 11) := box17503_15_gram2218_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2218_run8_eq : (box17503_15_gram2218_run0.bind (run row17503Orientation.signs 5 0xa0414098905295a892a8)) = box17503_15_gram2218_run8 := by decide +kernel

private theorem box17503_15_gram2218_run : box17503_15_gram2217_left.bind (run row17503Orientation.signs 13 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0) = box17503_15_gram2218_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0 box17503_15_gram2218_run0_eq (box17503_15_gram2218_run8_eq)

def box17503_15_gram2218 : Tree 11 := .close 13 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0
private theorem box17503_15_gram2218_checked : box17503_15_gram2218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2217_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2218_run (by decide +kernel)

private def box17503_15_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2217_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859184a9439543905254a182a095a851a850a8a285928584a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2219_run0 : Option (Grid 11) := box17503_15_gram2219_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2219_run0_eq : (box17503_15_gram2217_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859184a9439543905254a182a095a851a850a8a285928584a1a381a08182a0)) = box17503_15_gram2219_run0 := by decide +kernel

private def box17503_15_gram2219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2219_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859184a9439543905254a182a095a8))).map Grid.toRows)
private def box17503_15_gram2219_run8 : Option (Grid 11) := box17503_15_gram2219_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2219_run8_eq : (box17503_15_gram2219_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980409892859184a9439543905254a182a095a8)) = box17503_15_gram2219_run8 := by decide +kernel

private def box17503_15_gram2219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2219_run8.bind (run row17503Orientation.signs 6 0x905290a150a1a041a9804098))).map Grid.toRows)
private def box17503_15_gram2219_run16 : Option (Grid 11) := box17503_15_gram2219_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2219_run16_eq : (box17503_15_gram2219_run8.bind (run row17503Orientation.signs 6 0x905290a150a1a041a9804098)) = box17503_15_gram2219_run16 := by decide +kernel

private theorem box17503_15_gram2219_run : box17503_15_gram2217_right.bind (run row17503Orientation.signs 22 0x905290a150a1a041a980409892859184a9439543905254a182a095a851a850a8a285928584a1a381a08182a0) = box17503_15_gram2219_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905290a150a1a041a980409892859184a9439543905254a182a095a851a850a8a285928584a1a381a08182a0 box17503_15_gram2219_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905290a150a1a041a980409892859184a9439543905254a182a095a8 box17503_15_gram2219_run8_eq (box17503_15_gram2219_run16_eq))

def box17503_15_gram2219 : Tree 11 := .close 22 0x905290a150a1a041a980409892859184a9439543905254a182a095a851a850a8a285928584a1a381a08182a0
private theorem box17503_15_gram2219_checked : box17503_15_gram2219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2217_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2219_run (by decide +kernel)

def box17503_15_gram2217 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a850a8a94384a1a381a081 8 10 (-35333929003348) box17503_15_gram2218 box17503_15_gram2219
private theorem box17503_15_gram2217_checked : box17503_15_gram2217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2213_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2217_run box17503_15_gram2217_left_eq box17503_15_gram2217_right_eq box17503_15_gram2218_checked box17503_15_gram2219_checked

def box17503_15_gram2213 : Tree 11 := .split 13 0xa941918393a8a9419183938143819184918384a1a38193818031 1 10 (145841692991968) box17503_15_gram2214 box17503_15_gram2217
private theorem box17503_15_gram2213_checked : box17503_15_gram2213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2209_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2213_run box17503_15_gram2213_left_eq box17503_15_gram2213_right_eq box17503_15_gram2214_checked box17503_15_gram2217_checked

def box17503_15_gram2209 : Tree 11 := .split 3 0x904195a840a1 1 8 (165292165390749) box17503_15_gram2210 box17503_15_gram2213
private theorem box17503_15_gram2209_checked : box17503_15_gram2209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2201_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2209_run box17503_15_gram2209_left_eq box17503_15_gram2209_right_eq box17503_15_gram2210_checked box17503_15_gram2213_checked

def box17503_15_gram2201 : Tree 11 := .split 1 0x91a4 8 10 (-41473249224938) box17503_15_gram2202 box17503_15_gram2209
theorem box17503_15_gram2201_checked : box17503_15_gram2201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2181_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2201_run box17503_15_gram2201_left_eq box17503_15_gram2201_right_eq box17503_15_gram2202_checked box17503_15_gram2209_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
