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
private theorem box17503_15_gram2182_run : box17503_15_gram2181_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2181_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2181_left

private def box17503_15_gram2182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2181_left 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2182_left : Option (Grid 11) := box17503_15_gram2182_leftRows.map Grid.ofRows
private theorem box17503_15_gram2182_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2181_left 0 0 8 10 (-41473249224938) false = box17503_15_gram2182_left := by decide +kernel

private def box17503_15_gram2182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2181_left 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2182_right : Option (Grid 11) := box17503_15_gram2182_rightRows.map Grid.ofRows
private theorem box17503_15_gram2182_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2181_left 0 0 8 10 (-41473249224938) true = box17503_15_gram2182_right := by decide +kernel

private theorem box17503_15_gram2183_run : box17503_15_gram2182_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2182_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2182_left

private def box17503_15_gram2183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2182_left 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2183_left : Option (Grid 11) := box17503_15_gram2183_leftRows.map Grid.ofRows
private theorem box17503_15_gram2183_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2182_left 0 0 1 8 (165292165390749) false = box17503_15_gram2183_left := by decide +kernel

private def box17503_15_gram2183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2182_left 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2183_right : Option (Grid 11) := box17503_15_gram2183_rightRows.map Grid.ofRows
private theorem box17503_15_gram2183_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2182_left 0 0 1 8 (165292165390749) true = box17503_15_gram2183_right := by decide +kernel

private def box17503_15_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2183_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a091839381a25151a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram2184_run0 : Option (Grid 11) := box17503_15_gram2184_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2184_run0_eq : (box17503_15_gram2183_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a091839381a25151a8918484a1a0818031)) = box17503_15_gram2184_run0 := by decide +kernel

private def box17503_15_gram2184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2184_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0))).map Grid.toRows)
private def box17503_15_gram2184_run8 : Option (Grid 11) := box17503_15_gram2184_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2184_run8_eq : (box17503_15_gram2184_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0)) = box17503_15_gram2184_run8 := by decide +kernel

private def box17503_15_gram2184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2184_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2184_run16 : Option (Grid 11) := box17503_15_gram2184_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2184_run16_eq : (box17503_15_gram2184_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_15_gram2184_run16 := by decide +kernel

private theorem box17503_15_gram2184_run : box17503_15_gram2183_left.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a091839381a25151a8918484a1a0818031) = box17503_15_gram2184_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a091839381a25151a8918484a1a0818031 box17503_15_gram2184_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0 box17503_15_gram2184_run8_eq (box17503_15_gram2184_run16_eq))

private def box17503_15_gram2184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2184_run16 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2184_left : Option (Grid 11) := box17503_15_gram2184_leftRows.map Grid.ofRows
private theorem box17503_15_gram2184_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2184_run16 0 0 1 10 (133563052548788) false = box17503_15_gram2184_left := by decide +kernel

private def box17503_15_gram2184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2184_run16 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2184_right : Option (Grid 11) := box17503_15_gram2184_rightRows.map Grid.ofRows
private theorem box17503_15_gram2184_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2184_run16 0 0 1 10 (133563052548788) true = box17503_15_gram2184_right := by decide +kernel

private def box17503_15_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2184_left.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a851a850a8a285918484a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2185_run0 : Option (Grid 11) := box17503_15_gram2185_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2185_run0_eq : (box17503_15_gram2184_left.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a851a850a8a285918484a1a381a08182a0)) = box17503_15_gram2185_run0 := by decide +kernel

private def box17503_15_gram2185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2185_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_15_gram2185_run8 : Option (Grid 11) := box17503_15_gram2185_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2185_run8_eq : (box17503_15_gram2185_run0.bind (run row17503Orientation.signs 8 0xa8408410409890529285954354a193814381408182a053a8)) = box17503_15_gram2185_run8 := by decide +kernel

private def box17503_15_gram2185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2185_run8.bind (run row17503Orientation.signs 4 0xa840841040989052))).map Grid.toRows)
private def box17503_15_gram2185_run16 : Option (Grid 11) := box17503_15_gram2185_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2185_run16_eq : (box17503_15_gram2185_run8.bind (run row17503Orientation.signs 4 0xa840841040989052)) = box17503_15_gram2185_run16 := by decide +kernel

private theorem box17503_15_gram2185_run : box17503_15_gram2184_left.bind (run row17503Orientation.signs 20 0xa8408410409890529285954354a193814381408182a053a851a850a8a285918484a1a381a08182a0) = box17503_15_gram2185_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa8408410409890529285954354a193814381408182a053a851a850a8a285918484a1a381a08182a0 box17503_15_gram2185_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa8408410409890529285954354a193814381408182a053a8 box17503_15_gram2185_run8_eq (box17503_15_gram2185_run16_eq))

def box17503_15_gram2185 : Tree 11 := .close 20 0xa8408410409890529285954354a193814381408182a053a851a850a8a285918484a1a381a08182a0
private theorem box17503_15_gram2185_checked : box17503_15_gram2185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2184_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2185_run (by decide +kernel)

private def box17503_15_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2184_right.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a853a851a850a884a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram2186_run0 : Option (Grid 11) := box17503_15_gram2186_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2186_run0_eq : (box17503_15_gram2184_right.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a853a851a850a884a140a1a981a381a081)) = box17503_15_gram2186_run0 := by decide +kernel

private def box17503_15_gram2186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2186_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a8))).map Grid.toRows)
private def box17503_15_gram2186_run8 : Option (Grid 11) := box17503_15_gram2186_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2186_run8_eq : (box17503_15_gram2186_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a8)) = box17503_15_gram2186_run8 := by decide +kernel

private def box17503_15_gram2186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2186_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298))).map Grid.toRows)
private def box17503_15_gram2186_run16 : Option (Grid 11) := box17503_15_gram2186_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2186_run16_eq : (box17503_15_gram2186_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052324093a84298)) = box17503_15_gram2186_run16 := by decide +kernel

private theorem box17503_15_gram2186_run : box17503_15_gram2184_right.bind (run row17503Orientation.signs 24 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a853a851a850a884a140a1a981a381a081) = box17503_15_gram2186_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a853a851a850a884a140a1a981a381a081 box17503_15_gram2186_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a8 box17503_15_gram2186_run8_eq (box17503_15_gram2186_run16_eq))

def box17503_15_gram2186 : Tree 11 := .close 24 0x4210409821a442939052324093a842989285a943954354a1438182a042a093a853a851a850a884a140a1a981a381a081
private theorem box17503_15_gram2186_checked : box17503_15_gram2186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2184_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2186_run (by decide +kernel)

def box17503_15_gram2184 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a091839381a25151a8918484a1a0818031 1 10 (133563052548788) box17503_15_gram2185 box17503_15_gram2186
private theorem box17503_15_gram2184_checked : box17503_15_gram2184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2183_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2184_run box17503_15_gram2184_left_eq box17503_15_gram2184_right_eq box17503_15_gram2185_checked box17503_15_gram2186_checked

private def box17503_15_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2183_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285918382a0a251903151a89381a0818031))).map Grid.toRows)
private def box17503_15_gram2187_run0 : Option (Grid 11) := box17503_15_gram2187_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2187_run0_eq : (box17503_15_gram2183_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285918382a0a251903151a89381a0818031)) = box17503_15_gram2187_run0 := by decide +kernel

private def box17503_15_gram2187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2187_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2187_run8 : Option (Grid 11) := box17503_15_gram2187_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2187_run8_eq : (box17503_15_gram2187_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_15_gram2187_run8 := by decide +kernel

private theorem box17503_15_gram2187_run : box17503_15_gram2183_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a285918382a0a251903151a89381a0818031) = box17503_15_gram2187_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a285918382a0a251903151a89381a0818031 box17503_15_gram2187_run0_eq (box17503_15_gram2187_run8_eq)

private def box17503_15_gram2187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2187_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2187_left : Option (Grid 11) := box17503_15_gram2187_leftRows.map Grid.ofRows
private theorem box17503_15_gram2187_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2187_run8 0 0 1 10 (133563052548788) false = box17503_15_gram2187_left := by decide +kernel

private def box17503_15_gram2187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2187_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2187_right : Option (Grid 11) := box17503_15_gram2187_rightRows.map Grid.ofRows
private theorem box17503_15_gram2187_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2187_run8 0 0 1 10 (133563052548788) true = box17503_15_gram2187_right := by decide +kernel

private def box17503_15_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2187_left.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2188_run0 : Option (Grid 11) := box17503_15_gram2188_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2188_run0_eq : (box17503_15_gram2187_left.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_15_gram2188_run0 := by decide +kernel

private def box17503_15_gram2188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2188_run0.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8))).map Grid.toRows)
private def box17503_15_gram2188_run8 : Option (Grid 11) := box17503_15_gram2188_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2188_run8_eq : (box17503_15_gram2188_run0.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8)) = box17503_15_gram2188_run8 := by decide +kernel

private def box17503_15_gram2188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2188_run8.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a943))).map Grid.toRows)
private def box17503_15_gram2188_run16 : Option (Grid 11) := box17503_15_gram2188_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2188_run16_eq : (box17503_15_gram2188_run8.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a943)) = box17503_15_gram2188_run16 := by decide +kernel

private def box17503_15_gram2188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2188_run16.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a2859052))).map Grid.toRows)
private def box17503_15_gram2188_run24 : Option (Grid 11) := box17503_15_gram2188_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2188_run24_eq : (box17503_15_gram2188_run16.bind (run row17503Orientation.signs 8 0x908490a2905250a140a1a0418490a9404098a2859052)) = box17503_15_gram2188_run24 := by decide +kernel

private def box17503_15_gram2188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2188_run24.bind (run row17503Orientation.signs 3 0x908490a29052))).map Grid.toRows)
private def box17503_15_gram2188_run32 : Option (Grid 11) := box17503_15_gram2188_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2188_run32_eq : (box17503_15_gram2188_run24.bind (run row17503Orientation.signs 3 0x908490a29052)) = box17503_15_gram2188_run32 := by decide +kernel

private theorem box17503_15_gram2188_run : box17503_15_gram2187_left.bind (run row17503Orientation.signs 35 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_15_gram2188_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_15_gram2188_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8 box17503_15_gram2188_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a943 box17503_15_gram2188_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a2905250a140a1a0418490a9404098a2859052 box17503_15_gram2188_run24_eq (box17503_15_gram2188_run32_eq))))

def box17503_15_gram2188 : Tree 11 := .close 35 0x908490a2905250a140a1a0418490a9404098a285905282a0a2859285954382a093a8a285a94354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_15_gram2188_checked : box17503_15_gram2188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2187_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2188_run (by decide +kernel)

private def box17503_15_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2187_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2189_run0 : Option (Grid 11) := box17503_15_gram2189_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2189_run0_eq : (box17503_15_gram2187_right.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a140a1a381a081)) = box17503_15_gram2189_run0 := by decide +kernel

private def box17503_15_gram2189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2189_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a0))).map Grid.toRows)
private def box17503_15_gram2189_run8 : Option (Grid 11) := box17503_15_gram2189_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2189_run8_eq : (box17503_15_gram2189_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a0)) = box17503_15_gram2189_run8 := by decide +kernel

private def box17503_15_gram2189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2189_run8.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954382a0))).map Grid.toRows)
private def box17503_15_gram2189_run16 : Option (Grid 11) := box17503_15_gram2189_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2189_run16_eq : (box17503_15_gram2189_run8.bind (run row17503Orientation.signs 8 0x84104098905295a89285a943954382a0)) = box17503_15_gram2189_run16 := by decide +kernel

private theorem box17503_15_gram2189_run : box17503_15_gram2187_right.bind (run row17503Orientation.signs 24 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a140a1a381a081) = box17503_15_gram2189_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a140a1a381a081 box17503_15_gram2189_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a0 box17503_15_gram2189_run8_eq (box17503_15_gram2189_run16_eq))

def box17503_15_gram2189 : Tree 11 := .close 24 0x84104098905295a89285a943954382a093a8a285a94354a1a9819381438182a053a851a850a8918484a140a1a381a081
private theorem box17503_15_gram2189_checked : box17503_15_gram2189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2187_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2189_run (by decide +kernel)

def box17503_15_gram2187 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a285918382a0a251903151a89381a0818031 1 10 (133563052548788) box17503_15_gram2188 box17503_15_gram2189
private theorem box17503_15_gram2187_checked : box17503_15_gram2187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2183_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2187_run box17503_15_gram2187_left_eq box17503_15_gram2187_right_eq box17503_15_gram2188_checked box17503_15_gram2189_checked

def box17503_15_gram2183 : Tree 11 := .split 0 0x0 1 8 (165292165390749) box17503_15_gram2184 box17503_15_gram2187
private theorem box17503_15_gram2183_checked : box17503_15_gram2183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2182_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2183_run box17503_15_gram2183_left_eq box17503_15_gram2183_right_eq box17503_15_gram2184_checked box17503_15_gram2187_checked

private def box17503_15_gram2190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2182_right.bind (run row17503Orientation.signs 3 0x904195a840a1))).map Grid.toRows)
private def box17503_15_gram2190_run0 : Option (Grid 11) := box17503_15_gram2190_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2190_run0_eq : (box17503_15_gram2182_right.bind (run row17503Orientation.signs 3 0x904195a840a1)) = box17503_15_gram2190_run0 := by decide +kernel

private theorem box17503_15_gram2190_run : box17503_15_gram2182_right.bind (run row17503Orientation.signs 3 0x904195a840a1) = box17503_15_gram2190_run0 :=
  box17503_15_gram2190_run0_eq

private def box17503_15_gram2190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2190_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2190_left : Option (Grid 11) := box17503_15_gram2190_leftRows.map Grid.ofRows
private theorem box17503_15_gram2190_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2190_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2190_left := by decide +kernel

private def box17503_15_gram2190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2190_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2190_right : Option (Grid 11) := box17503_15_gram2190_rightRows.map Grid.ofRows
private theorem box17503_15_gram2190_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2190_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2190_right := by decide +kernel

private def box17503_15_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2190_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0a25151a887a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2191_run0 : Option (Grid 11) := box17503_15_gram2191_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2191_run0_eq : (box17503_15_gram2190_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0a25151a887a384a1a3819381a0818031)) = box17503_15_gram2191_run0 := by decide +kernel

private def box17503_15_gram2191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2191_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0))).map Grid.toRows)
private def box17503_15_gram2191_run8 : Option (Grid 11) := box17503_15_gram2191_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2191_run8_eq : (box17503_15_gram2191_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0)) = box17503_15_gram2191_run8 := by decide +kernel

private def box17503_15_gram2191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2191_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183))).map Grid.toRows)
private def box17503_15_gram2191_run16 : Option (Grid 11) := box17503_15_gram2191_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2191_run16_eq : (box17503_15_gram2191_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183)) = box17503_15_gram2191_run16 := by decide +kernel

private def box17503_15_gram2191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2191_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2191_run24 : Option (Grid 11) := box17503_15_gram2191_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2191_run24_eq : (box17503_15_gram2191_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram2191_run24 := by decide +kernel

private theorem box17503_15_gram2191_run : box17503_15_gram2190_left.bind (run row17503Orientation.signs 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0a25151a887a384a1a3819381a0818031) = box17503_15_gram2191_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0a25151a887a384a1a3819381a0818031 box17503_15_gram2191_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0 box17503_15_gram2191_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183 box17503_15_gram2191_run16_eq (box17503_15_gram2191_run24_eq)))

private def box17503_15_gram2191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2191_run24 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2191_left : Option (Grid 11) := box17503_15_gram2191_leftRows.map Grid.ofRows
private theorem box17503_15_gram2191_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2191_run24 0 0 1 10 (133563052548788) false = box17503_15_gram2191_left := by decide +kernel

private def box17503_15_gram2191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2191_run24 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2191_right : Option (Grid 11) := box17503_15_gram2191_rightRows.map Grid.ofRows
private theorem box17503_15_gram2191_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2191_run24 0 0 1 10 (133563052548788) true = box17503_15_gram2191_right := by decide +kernel

private def box17503_15_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2191_left.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a870a8a285918487a184a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2192_run0 : Option (Grid 11) := box17503_15_gram2192_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2192_run0_eq : (box17503_15_gram2191_left.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a870a8a285918487a184a1a381a08182a0)) = box17503_15_gram2192_run0 := by decide +kernel

private def box17503_15_gram2192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2192_run0.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a8))).map Grid.toRows)
private def box17503_15_gram2192_run8 : Option (Grid 11) := box17503_15_gram2192_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2192_run8_eq : (box17503_15_gram2192_run0.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a8)) = box17503_15_gram2192_run8 := by decide +kernel

private def box17503_15_gram2192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2192_run8.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1))).map Grid.toRows)
private def box17503_15_gram2192_run16 : Option (Grid 11) := box17503_15_gram2192_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2192_run16_eq : (box17503_15_gram2192_run8.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1)) = box17503_15_gram2192_run16 := by decide +kernel

private def box17503_15_gram2192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2192_run16.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a0))).map Grid.toRows)
private def box17503_15_gram2192_run24 : Option (Grid 11) := box17503_15_gram2192_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2192_run24_eq : (box17503_15_gram2192_run16.bind (run row17503Orientation.signs 8 0x841040989062928595436072725182a0)) = box17503_15_gram2192_run24 := by decide +kernel

private theorem box17503_15_gram2192_run : box17503_15_gram2191_left.bind (run row17503Orientation.signs 32 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a870a8a285918487a184a1a381a08182a0) = box17503_15_gram2192_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a870a8a285918487a184a1a381a08182a0 box17503_15_gram2192_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a8 box17503_15_gram2192_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1 box17503_15_gram2192_run16_eq (box17503_15_gram2192_run24_eq)))

def box17503_15_gram2192 : Tree 11 := .close 32 0x841040989062928595436072725182a021a093a87296a2859285954375a154a1a981978193814381408182a053a851a870a8a285918487a184a1a381a08182a0
private theorem box17503_15_gram2192_checked : box17503_15_gram2192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2191_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2192_run (by decide +kernel)

private def box17503_15_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2191_right.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram2193_run0 : Option (Grid 11) := box17503_15_gram2193_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run0_eq : (box17503_15_gram2191_right.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a081)) = box17503_15_gram2193_run0 := by decide +kernel

private def box17503_15_gram2193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a981938143814081))).map Grid.toRows)
private def box17503_15_gram2193_run8 : Option (Grid 11) := box17503_15_gram2193_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run8_eq : (box17503_15_gram2193_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a981938143814081)) = box17503_15_gram2193_run8 := by decide +kernel

private def box17503_15_gram2193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a8))).map Grid.toRows)
private def box17503_15_gram2193_run16 : Option (Grid 11) := box17503_15_gram2193_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run16_eq : (box17503_15_gram2193_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a8)) = box17503_15_gram2193_run16 := by decide +kernel

private def box17503_15_gram2193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285))).map Grid.toRows)
private def box17503_15_gram2193_run24 : Option (Grid 11) := box17503_15_gram2193_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run24_eq : (box17503_15_gram2193_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285)) = box17503_15_gram2193_run24 := by decide +kernel

private def box17503_15_gram2193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a980))).map Grid.toRows)
private def box17503_15_gram2193_run32 : Option (Grid 11) := box17503_15_gram2193_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run32_eq : (box17503_15_gram2193_run24.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a980)) = box17503_15_gram2193_run32 := by decide +kernel

private def box17503_15_gram2193_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a8))).map Grid.toRows)
private def box17503_15_gram2193_run40 : Option (Grid 11) := box17503_15_gram2193_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run40_eq : (box17503_15_gram2193_run32.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a8)) = box17503_15_gram2193_run40 := by decide +kernel

private def box17503_15_gram2193_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run40.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a8))).map Grid.toRows)
private def box17503_15_gram2193_run48 : Option (Grid 11) := box17503_15_gram2193_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run48_eq : (box17503_15_gram2193_run40.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a8)) = box17503_15_gram2193_run48 := by decide +kernel

private def box17503_15_gram2193_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run48.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a442939052))).map Grid.toRows)
private def box17503_15_gram2193_run56 : Option (Grid 11) := box17503_15_gram2193_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run56_eq : (box17503_15_gram2193_run48.bind (run row17503Orientation.signs 8 0xa941a92191802130321091a891a421a442939052)) = box17503_15_gram2193_run56 := by decide +kernel

private def box17503_15_gram2193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2193_run56.bind (run row17503Orientation.signs 2 0xa941a921))).map Grid.toRows)
private def box17503_15_gram2193_run64 : Option (Grid 11) := box17503_15_gram2193_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2193_run64_eq : (box17503_15_gram2193_run56.bind (run row17503Orientation.signs 2 0xa941a921)) = box17503_15_gram2193_run64 := by decide +kernel

private theorem box17503_15_gram2193_run : box17503_15_gram2191_right.bind (run row17503Orientation.signs 66 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a081) = box17503_15_gram2193_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a081 box17503_15_gram2193_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a981938143814081 box17503_15_gram2193_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a8 box17503_15_gram2193_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285 box17503_15_gram2193_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a980 box17503_15_gram2193_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a8 box17503_15_gram2193_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a8 box17503_15_gram2193_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa941a92191802130321091a891a421a442939052 box17503_15_gram2193_run56_eq (box17503_15_gram2193_run64_eq))))))))

def box17503_15_gram2193 : Tree 11 := .close 66 0xa941a92191802130321091a891a421a4429390524381903121a08490a980324095a893a892a8429891a490529031a980a94095a892a891a49052a980a94095a89052a98095a8a2859285905282a0a980a2859285905282a0a2859285954382a042a093a890a8a285a94354a1a98193814381408182a053a851a850a8918484a1a381a081
private theorem box17503_15_gram2193_checked : box17503_15_gram2193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2191_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2193_run (by decide +kernel)

def box17503_15_gram2191 : Tree 11 := .split 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a2859184918382a0a25151a887a384a1a3819381a0818031 1 10 (133563052548788) box17503_15_gram2192 box17503_15_gram2193
private theorem box17503_15_gram2191_checked : box17503_15_gram2191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2190_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2191_run box17503_15_gram2191_left_eq box17503_15_gram2191_right_eq box17503_15_gram2192_checked box17503_15_gram2193_checked

private def box17503_15_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2190_right.bind (run row17503Orientation.signs 8 0x9381745175a854a151a887a39183a3818031))).map Grid.toRows)
private def box17503_15_gram2194_run0 : Option (Grid 11) := box17503_15_gram2194_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2194_run0_eq : (box17503_15_gram2190_right.bind (run row17503Orientation.signs 8 0x9381745175a854a151a887a39183a3818031)) = box17503_15_gram2194_run0 := by decide +kernel

private def box17503_15_gram2194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2194_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_15_gram2194_run8 : Option (Grid 11) := box17503_15_gram2194_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2194_run8_eq : (box17503_15_gram2194_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_15_gram2194_run8 := by decide +kernel

private theorem box17503_15_gram2194_run : box17503_15_gram2190_right.bind (run row17503Orientation.signs 9 0x9381745175a854a151a887a39183a3818031) = box17503_15_gram2194_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9381745175a854a151a887a39183a3818031 box17503_15_gram2194_run0_eq (box17503_15_gram2194_run8_eq)

private def box17503_15_gram2194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2194_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2194_left : Option (Grid 11) := box17503_15_gram2194_leftRows.map Grid.ofRows
private theorem box17503_15_gram2194_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2194_run8 0 0 1 10 (133563052548788) false = box17503_15_gram2194_left := by decide +kernel

private def box17503_15_gram2194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2194_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2194_right : Option (Grid 11) := box17503_15_gram2194_rightRows.map Grid.ofRows
private theorem box17503_15_gram2194_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2194_run8 0 0 1 10 (133563052548788) true = box17503_15_gram2194_right := by decide +kernel

private def box17503_15_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2194_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a285918382a04381a25151a8918484a174a1a081))).map Grid.toRows)
private def box17503_15_gram2195_run0 : Option (Grid 11) := box17503_15_gram2195_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2195_run0_eq : (box17503_15_gram2194_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a285918382a04381a25151a8918484a174a1a081)) = box17503_15_gram2195_run0 := by decide +kernel

private def box17503_15_gram2195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2195_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a2859183))).map Grid.toRows)
private def box17503_15_gram2195_run8 : Option (Grid 11) := box17503_15_gram2195_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2195_run8_eq : (box17503_15_gram2195_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a2859183)) = box17503_15_gram2195_run8 := by decide +kernel

private def box17503_15_gram2195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2195_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2195_run16 : Option (Grid 11) := box17503_15_gram2195_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2195_run16_eq : (box17503_15_gram2195_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a285)) = box17503_15_gram2195_run16 := by decide +kernel

private def box17503_15_gram2195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2195_run16.bind (run row17503Orientation.signs 5 0x93a8a285a94182a0a285))).map Grid.toRows)
private def box17503_15_gram2195_run24 : Option (Grid 11) := box17503_15_gram2195_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2195_run24_eq : (box17503_15_gram2195_run16.bind (run row17503Orientation.signs 5 0x93a8a285a94182a0a285)) = box17503_15_gram2195_run24 := by decide +kernel

private theorem box17503_15_gram2195_run : box17503_15_gram2194_left.bind (run row17503Orientation.signs 29 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a285918382a04381a25151a8918484a174a1a081) = box17503_15_gram2195_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a285918382a04381a25151a8918484a174a1a081 box17503_15_gram2195_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a2859183 box17503_15_gram2195_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a285 box17503_15_gram2195_run16_eq (box17503_15_gram2195_run24_eq)))

private def box17503_15_gram2195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2195_run24 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2195_left : Option (Grid 11) := box17503_15_gram2195_leftRows.map Grid.ofRows
private theorem box17503_15_gram2195_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2195_run24 0 0 8 10 (-35333929003348) false = box17503_15_gram2195_left := by decide +kernel

private def box17503_15_gram2195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2195_run24 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2195_right : Option (Grid 11) := box17503_15_gram2195_rightRows.map Grid.ofRows
private theorem box17503_15_gram2195_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2195_run24 0 0 8 10 (-35333929003348) true = box17503_15_gram2195_right := by decide +kernel

private def box17503_15_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2195_left.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2196_run0 : Option (Grid 11) := box17503_15_gram2196_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2196_run0_eq : (box17503_15_gram2195_left.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a08182a0)) = box17503_15_gram2196_run0 := by decide +kernel

private def box17503_15_gram2196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2196_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a893a853a851a8))).map Grid.toRows)
private def box17503_15_gram2196_run8 : Option (Grid 11) := box17503_15_gram2196_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2196_run8_eq : (box17503_15_gram2196_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a095a893a853a851a8)) = box17503_15_gram2196_run8 := by decide +kernel

private def box17503_15_gram2196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2196_run8.bind (run row17503Orientation.signs 4 0x4098809490529285))).map Grid.toRows)
private def box17503_15_gram2196_run16 : Option (Grid 11) := box17503_15_gram2196_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2196_run16_eq : (box17503_15_gram2196_run8.bind (run row17503Orientation.signs 4 0x4098809490529285)) = box17503_15_gram2196_run16 := by decide +kernel

private theorem box17503_15_gram2196_run : box17503_15_gram2195_left.bind (run row17503Orientation.signs 20 0x4098809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a08182a0) = box17503_15_gram2196_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4098809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a08182a0 box17503_15_gram2196_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490529285954354a1438182a095a893a853a851a8 box17503_15_gram2196_run8_eq (box17503_15_gram2196_run16_eq))

def box17503_15_gram2196 : Tree 11 := .close 20 0x4098809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a08182a0
private theorem box17503_15_gram2196_checked : box17503_15_gram2196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2195_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2196_run (by decide +kernel)

private def box17503_15_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2195_right.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285908487a3a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2197_run0 : Option (Grid 11) := box17503_15_gram2197_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2197_run0_eq : (box17503_15_gram2195_right.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285908487a3a94384a140a1a381a08182a0)) = box17503_15_gram2197_run0 := by decide +kernel

private def box17503_15_gram2197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2197_run0.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285))).map Grid.toRows)
private def box17503_15_gram2197_run8 : Option (Grid 11) := box17503_15_gram2197_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2197_run8_eq : (box17503_15_gram2197_run0.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285)) = box17503_15_gram2197_run8 := by decide +kernel

private def box17503_15_gram2197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2197_run8.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1))).map Grid.toRows)
private def box17503_15_gram2197_run16 : Option (Grid 11) := box17503_15_gram2197_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2197_run16_eq : (box17503_15_gram2197_run8.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1)) = box17503_15_gram2197_run16 := by decide +kernel

private def box17503_15_gram2197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2197_run16.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052))).map Grid.toRows)
private def box17503_15_gram2197_run24 : Option (Grid 11) := box17503_15_gram2197_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2197_run24_eq : (box17503_15_gram2197_run16.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052)) = box17503_15_gram2197_run24 := by decide +kernel

private def box17503_15_gram2197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2197_run24.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276))).map Grid.toRows)
private def box17503_15_gram2197_run32 : Option (Grid 11) := box17503_15_gram2197_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2197_run32_eq : (box17503_15_gram2197_run24.bind (run row17503Orientation.signs 8 0x21a992a8a29882a721a7a28772969276)) = box17503_15_gram2197_run32 := by decide +kernel

private theorem box17503_15_gram2197_run : box17503_15_gram2195_right.bind (run row17503Orientation.signs 40 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285908487a3a94384a140a1a381a08182a0) = box17503_15_gram2197_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285908487a3a94384a140a1a381a08182a0 box17503_15_gram2197_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285 box17503_15_gram2197_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1 box17503_15_gram2197_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052 box17503_15_gram2197_run24_eq (box17503_15_gram2197_run32_eq))))

def box17503_15_gram2197 : Tree 11 := .close 40 0x21a992a8a29882a721a7a28772969276a28597a491a482a0a980a940a2859052725182a021a0a2859285954375a154a1438182a095a893a853a851a850a8a285908487a3a94384a140a1a381a08182a0
private theorem box17503_15_gram2197_checked : box17503_15_gram2197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2195_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2197_run (by decide +kernel)

def box17503_15_gram2195 : Tree 11 := .split 29 0x93a8a285a94182a0a285918382a0a28582a093a8a28582a0a28582a0a285a94182a0a28582a0a285918382a04381a25151a8918484a174a1a081 8 10 (-35333929003348) box17503_15_gram2196 box17503_15_gram2197
private theorem box17503_15_gram2195_checked : box17503_15_gram2195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2194_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2195_run box17503_15_gram2195_left_eq box17503_15_gram2195_right_eq box17503_15_gram2196_checked box17503_15_gram2197_checked

private def box17503_15_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2194_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a04381a251a94151a89184918384a1a081))).map Grid.toRows)
private def box17503_15_gram2198_run0 : Option (Grid 11) := box17503_15_gram2198_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2198_run0_eq : (box17503_15_gram2194_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a04381a251a94151a89184918384a1a081)) = box17503_15_gram2198_run0 := by decide +kernel

private def box17503_15_gram2198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2198_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0))).map Grid.toRows)
private def box17503_15_gram2198_run8 : Option (Grid 11) := box17503_15_gram2198_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2198_run8_eq : (box17503_15_gram2198_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0)) = box17503_15_gram2198_run8 := by decide +kernel

private def box17503_15_gram2198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2198_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2198_run16 : Option (Grid 11) := box17503_15_gram2198_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2198_run16_eq : (box17503_15_gram2198_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_15_gram2198_run16 := by decide +kernel

private theorem box17503_15_gram2198_run : box17503_15_gram2194_right.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a04381a251a94151a89184918384a1a081) = box17503_15_gram2198_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a04381a251a94151a89184918384a1a081 box17503_15_gram2198_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0 box17503_15_gram2198_run8_eq (box17503_15_gram2198_run16_eq))

private def box17503_15_gram2198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2198_run16 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2198_left : Option (Grid 11) := box17503_15_gram2198_leftRows.map Grid.ofRows
private theorem box17503_15_gram2198_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2198_run16 0 0 8 10 (-35333929003348) false = box17503_15_gram2198_left := by decide +kernel

private def box17503_15_gram2198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2198_run16 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2198_right : Option (Grid 11) := box17503_15_gram2198_rightRows.map Grid.ofRows
private theorem box17503_15_gram2198_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2198_run16 0 0 8 10 (-35333929003348) true = box17503_15_gram2198_right := by decide +kernel

private def box17503_15_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2198_left.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2199_run0 : Option (Grid 11) := box17503_15_gram2199_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2199_run0_eq : (box17503_15_gram2198_left.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081)) = box17503_15_gram2199_run0 := by decide +kernel

private def box17503_15_gram2199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2199_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2199_run8 : Option (Grid 11) := box17503_15_gram2199_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2199_run8_eq : (box17503_15_gram2199_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a8)) = box17503_15_gram2199_run8 := by decide +kernel

private def box17503_15_gram2199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2199_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_15_gram2199_run16 : Option (Grid 11) := box17503_15_gram2199_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2199_run16_eq : (box17503_15_gram2199_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_15_gram2199_run16 := by decide +kernel

private theorem box17503_15_gram2199_run : box17503_15_gram2198_left.bind (run row17503Orientation.signs 18 0x809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081) = box17503_15_gram2199_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081 box17503_15_gram2199_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490529285954354a1438182a095a893a853a8 box17503_15_gram2199_run8_eq (box17503_15_gram2199_run16_eq))

def box17503_15_gram2199 : Tree 11 := .close 18 0x809490529285954354a1438182a095a893a853a851a850a8a285a94384a140a1a381a081
private theorem box17503_15_gram2199_checked : box17503_15_gram2199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2198_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2199_run (by decide +kernel)

private def box17503_15_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2198_right.bind (run row17503Orientation.signs 8 0xa041409890529285954354a182a095a893a853a851a850a8a285a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2200_run0 : Option (Grid 11) := box17503_15_gram2200_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2200_run0_eq : (box17503_15_gram2198_right.bind (run row17503Orientation.signs 8 0xa041409890529285954354a182a095a893a853a851a850a8a285a94384a1a381a08182a0)) = box17503_15_gram2200_run0 := by decide +kernel

private def box17503_15_gram2200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2200_run0.bind (run row17503Orientation.signs 8 0xa041409890529285954354a182a095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2200_run8 : Option (Grid 11) := box17503_15_gram2200_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2200_run8_eq : (box17503_15_gram2200_run0.bind (run row17503Orientation.signs 8 0xa041409890529285954354a182a095a893a853a8)) = box17503_15_gram2200_run8 := by decide +kernel

private def box17503_15_gram2200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2200_run8.bind (run row17503Orientation.signs 2 0xa0414098))).map Grid.toRows)
private def box17503_15_gram2200_run16 : Option (Grid 11) := box17503_15_gram2200_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2200_run16_eq : (box17503_15_gram2200_run8.bind (run row17503Orientation.signs 2 0xa0414098)) = box17503_15_gram2200_run16 := by decide +kernel

private theorem box17503_15_gram2200_run : box17503_15_gram2198_right.bind (run row17503Orientation.signs 18 0xa041409890529285954354a182a095a893a853a851a850a8a285a94384a1a381a08182a0) = box17503_15_gram2200_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa041409890529285954354a182a095a893a853a851a850a8a285a94384a1a381a08182a0 box17503_15_gram2200_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa041409890529285954354a182a095a893a853a8 box17503_15_gram2200_run8_eq (box17503_15_gram2200_run16_eq))

def box17503_15_gram2200 : Tree 11 := .close 18 0xa041409890529285954354a182a095a893a853a851a850a8a285a94384a1a381a08182a0
private theorem box17503_15_gram2200_checked : box17503_15_gram2200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2198_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2200_run (by decide +kernel)

def box17503_15_gram2198 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a04381a251a94151a89184918384a1a081 8 10 (-35333929003348) box17503_15_gram2199 box17503_15_gram2200
private theorem box17503_15_gram2198_checked : box17503_15_gram2198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2194_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2198_run box17503_15_gram2198_left_eq box17503_15_gram2198_right_eq box17503_15_gram2199_checked box17503_15_gram2200_checked

def box17503_15_gram2194 : Tree 11 := .split 9 0x9381745175a854a151a887a39183a3818031 1 10 (133563052548788) box17503_15_gram2195 box17503_15_gram2198
private theorem box17503_15_gram2194_checked : box17503_15_gram2194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2190_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2194_run box17503_15_gram2194_left_eq box17503_15_gram2194_right_eq box17503_15_gram2195_checked box17503_15_gram2198_checked

def box17503_15_gram2190 : Tree 11 := .split 3 0x904195a840a1 1 8 (165292165390749) box17503_15_gram2191 box17503_15_gram2194
private theorem box17503_15_gram2190_checked : box17503_15_gram2190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2182_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2190_run box17503_15_gram2190_left_eq box17503_15_gram2190_right_eq box17503_15_gram2191_checked box17503_15_gram2194_checked

def box17503_15_gram2182 : Tree 11 := .split 0 0x0 8 10 (-41473249224938) box17503_15_gram2183 box17503_15_gram2190
theorem box17503_15_gram2182_checked : box17503_15_gram2182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2181_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2182_run box17503_15_gram2182_left_eq box17503_15_gram2182_right_eq box17503_15_gram2183_checked box17503_15_gram2190_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
