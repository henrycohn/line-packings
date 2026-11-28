module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2238_left.bind (run row17503Orientation.signs 3 0x51a8a0838031))).map Grid.toRows)
private def box17503_13_gram2239_run0 : Option (Grid 11) := box17503_13_gram2239_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2239_run0_eq : (box17503_13_gram2238_left.bind (run row17503Orientation.signs 3 0x51a8a0838031)) = box17503_13_gram2239_run0 := by decide +kernel

private theorem box17503_13_gram2239_run : box17503_13_gram2238_left.bind (run row17503Orientation.signs 3 0x51a8a0838031) = box17503_13_gram2239_run0 :=
  box17503_13_gram2239_run0_eq

private def box17503_13_gram2239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2239_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2239_left : Option (Grid 11) := box17503_13_gram2239_leftRows.map Grid.ofRows
private theorem box17503_13_gram2239_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2239_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2239_left := by decide +kernel

private def box17503_13_gram2239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2239_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2239_right : Option (Grid 11) := box17503_13_gram2239_rightRows.map Grid.ofRows
private theorem box17503_13_gram2239_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2239_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2239_right := by decide +kernel

private def box17503_13_gram2240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2239_left.bind (run row17503Orientation.signs 3 0x84a040a1a081))).map Grid.toRows)
private def box17503_13_gram2240_run0 : Option (Grid 11) := box17503_13_gram2240_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2240_run0_eq : (box17503_13_gram2239_left.bind (run row17503Orientation.signs 3 0x84a040a1a081)) = box17503_13_gram2240_run0 := by decide +kernel

private theorem box17503_13_gram2240_run : box17503_13_gram2239_left.bind (run row17503Orientation.signs 3 0x84a040a1a081) = box17503_13_gram2240_run0 :=
  box17503_13_gram2240_run0_eq

private def box17503_13_gram2240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2240_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2240_left : Option (Grid 11) := box17503_13_gram2240_leftRows.map Grid.ofRows
private theorem box17503_13_gram2240_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2240_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram2240_left := by decide +kernel

private def box17503_13_gram2240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2240_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2240_right : Option (Grid 11) := box17503_13_gram2240_rightRows.map Grid.ofRows
private theorem box17503_13_gram2240_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2240_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram2240_right := by decide +kernel

private def box17503_13_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2240_left.bind (run row17503Orientation.signs 8 0x903191a451a49381a94191a4a94191a891a484a1))).map Grid.toRows)
private def box17503_13_gram2241_run0 : Option (Grid 11) := box17503_13_gram2241_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2241_run0_eq : (box17503_13_gram2240_left.bind (run row17503Orientation.signs 8 0x903191a451a49381a94191a4a94191a891a484a1)) = box17503_13_gram2241_run0 := by decide +kernel

private def box17503_13_gram2241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2241_run0.bind (run row17503Orientation.signs 2 0x903191a4))).map Grid.toRows)
private def box17503_13_gram2241_run8 : Option (Grid 11) := box17503_13_gram2241_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2241_run8_eq : (box17503_13_gram2241_run0.bind (run row17503Orientation.signs 2 0x903191a4)) = box17503_13_gram2241_run8 := by decide +kernel

private theorem box17503_13_gram2241_run : box17503_13_gram2240_left.bind (run row17503Orientation.signs 10 0x903191a451a49381a94191a4a94191a891a484a1) = box17503_13_gram2241_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x903191a451a49381a94191a4a94191a891a484a1 box17503_13_gram2241_run0_eq (box17503_13_gram2241_run8_eq)

private def box17503_13_gram2241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2241_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2241_left : Option (Grid 11) := box17503_13_gram2241_leftRows.map Grid.ofRows
private theorem box17503_13_gram2241_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2241_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2241_left := by decide +kernel

private def box17503_13_gram2241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2241_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2241_right : Option (Grid 11) := box17503_13_gram2241_rightRows.map Grid.ofRows
private theorem box17503_13_gram2241_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2241_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2241_right := by decide +kernel

private def box17503_13_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2241_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2242_run0 : Option (Grid 11) := box17503_13_gram2242_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2242_run0_eq : (box17503_13_gram2241_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_13_gram2242_run0 := by decide +kernel

private def box17503_13_gram2242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2242_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a2512150))).map Grid.toRows)
private def box17503_13_gram2242_run8 : Option (Grid 11) := box17503_13_gram2242_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2242_run8_eq : (box17503_13_gram2242_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a2512150)) = box17503_13_gram2242_run8 := by decide +kernel

private def box17503_13_gram2242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2242_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0))).map Grid.toRows)
private def box17503_13_gram2242_run16 : Option (Grid 11) := box17503_13_gram2242_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2242_run16_eq : (box17503_13_gram2242_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0)) = box17503_13_gram2242_run16 := by decide +kernel

private def box17503_13_gram2242_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2242_run16.bind (run row17503Orientation.signs 7 0xa84084104098905292a8a2859285))).map Grid.toRows)
private def box17503_13_gram2242_run24 : Option (Grid 11) := box17503_13_gram2242_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2242_run24_eq : (box17503_13_gram2242_run16.bind (run row17503Orientation.signs 7 0xa84084104098905292a8a2859285)) = box17503_13_gram2242_run24 := by decide +kernel

private theorem box17503_13_gram2242_run : box17503_13_gram2241_left.bind (run row17503Orientation.signs 31 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_13_gram2242_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031 box17503_13_gram2242_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a2512150 box17503_13_gram2242_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0 box17503_13_gram2242_run16_eq (box17503_13_gram2242_run24_eq)))

def box17503_13_gram2242 : Tree 11 := .close 31 0xa84084104098905292a8a285928582a0a285a943954382a093a8a28582a0a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram2242_checked : box17503_13_gram2242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2241_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2242_run (by decide +kernel)

private def box17503_13_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2241_right.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2243_run0 : Option (Grid 11) := box17503_13_gram2243_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2243_run0_eq : (box17503_13_gram2241_right.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031)) = box17503_13_gram2243_run0 := by decide +kernel

private def box17503_13_gram2243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2243_run0.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a943))).map Grid.toRows)
private def box17503_13_gram2243_run8 : Option (Grid 11) := box17503_13_gram2243_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2243_run8_eq : (box17503_13_gram2243_run0.bind (run row17503Orientation.signs 8 0x93a851a4a943954354a1438193a853a851a8a943)) = box17503_13_gram2243_run8 := by decide +kernel

private def box17503_13_gram2243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2243_run8.bind (run row17503Orientation.signs 2 0x93a851a4))).map Grid.toRows)
private def box17503_13_gram2243_run16 : Option (Grid 11) := box17503_13_gram2243_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2243_run16_eq : (box17503_13_gram2243_run8.bind (run row17503Orientation.signs 2 0x93a851a4)) = box17503_13_gram2243_run16 := by decide +kernel

private theorem box17503_13_gram2243_run : box17503_13_gram2241_right.bind (run row17503Orientation.signs 18 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031) = box17503_13_gram2243_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031 box17503_13_gram2243_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a851a4a943954354a1438193a853a851a8a943 box17503_13_gram2243_run8_eq (box17503_13_gram2243_run16_eq))

private def box17503_13_gram2243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2243_run16 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2243_left : Option (Grid 11) := box17503_13_gram2243_leftRows.map Grid.ofRows
private theorem box17503_13_gram2243_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2243_run16 0 0 1 10 (156913523330730) false = box17503_13_gram2243_left := by decide +kernel

private def box17503_13_gram2243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2243_run16 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2243_right : Option (Grid 11) := box17503_13_gram2243_rightRows.map Grid.ofRows
private theorem box17503_13_gram2243_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2243_run16 0 0 1 10 (156913523330730) true = box17503_13_gram2243_right := by decide +kernel

private def box17503_13_gram2244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2243_left.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a853a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram2244_run0 : Option (Grid 11) := box17503_13_gram2244_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2244_run0_eq : (box17503_13_gram2243_left.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a853a850a8a94384a140a1a381a081a251)) = box17503_13_gram2244_run0 := by decide +kernel

private def box17503_13_gram2244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2244_run0.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a8))).map Grid.toRows)
private def box17503_13_gram2244_run8 : Option (Grid 11) := box17503_13_gram2244_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2244_run8_eq : (box17503_13_gram2244_run0.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a8)) = box17503_13_gram2244_run8 := by decide +kernel

private def box17503_13_gram2244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2244_run8.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a285))).map Grid.toRows)
private def box17503_13_gram2244_run16 : Option (Grid 11) := box17503_13_gram2244_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2244_run16_eq : (box17503_13_gram2244_run8.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a285)) = box17503_13_gram2244_run16 := by decide +kernel

private def box17503_13_gram2244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2244_run16.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295))).map Grid.toRows)
private def box17503_13_gram2244_run24 : Option (Grid 11) := box17503_13_gram2244_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2244_run24_eq : (box17503_13_gram2244_run16.bind (run row17503Orientation.signs 8 0x205442935043509250a140a1a04132404310429840988295)) = box17503_13_gram2244_run24 := by decide +kernel

private def box17503_13_gram2244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2244_run24.bind (run row17503Orientation.signs 4 0x2054429350435092))).map Grid.toRows)
private def box17503_13_gram2244_run32 : Option (Grid 11) := box17503_13_gram2244_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2244_run32_eq : (box17503_13_gram2244_run24.bind (run row17503Orientation.signs 4 0x2054429350435092)) = box17503_13_gram2244_run32 := by decide +kernel

private theorem box17503_13_gram2244_run : box17503_13_gram2243_left.bind (run row17503Orientation.signs 36 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a853a850a8a94384a140a1a381a081a251) = box17503_13_gram2244_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a853a850a8a94384a140a1a381a081a251 box17503_13_gram2244_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a8 box17503_13_gram2244_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a285 box17503_13_gram2244_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x205442935043509250a140a1a04132404310429840988295 box17503_13_gram2244_run24_eq (box17503_13_gram2244_run32_eq))))

def box17503_13_gram2244 : Tree 11 := .close 36 0x205442935043509250a140a1a04132404310429840988295928590439052425182a095a893a8a2859285a94354a1438182a0215095a893a853a850a8a94384a140a1a381a081a251
private theorem box17503_13_gram2244_checked : box17503_13_gram2244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2243_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2244_run (by decide +kernel)

private def box17503_13_gram2245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2243_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram2245_run0 : Option (Grid 11) := box17503_13_gram2245_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2245_run0_eq : (box17503_13_gram2243_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_13_gram2245_run0 := by decide +kernel

private def box17503_13_gram2245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2245_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a8))).map Grid.toRows)
private def box17503_13_gram2245_run8 : Option (Grid 11) := box17503_13_gram2245_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2245_run8_eq : (box17503_13_gram2245_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a8)) = box17503_13_gram2245_run8 := by decide +kernel

private def box17503_13_gram2245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2245_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381))).map Grid.toRows)
private def box17503_13_gram2245_run16 : Option (Grid 11) := box17503_13_gram2245_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2245_run16_eq : (box17503_13_gram2245_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381)) = box17503_13_gram2245_run16 := by decide +kernel

private def box17503_13_gram2245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2245_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a0))).map Grid.toRows)
private def box17503_13_gram2245_run24 : Option (Grid 11) := box17503_13_gram2245_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2245_run24_eq : (box17503_13_gram2245_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a0)) = box17503_13_gram2245_run24 := by decide +kernel

private def box17503_13_gram2245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2245_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298))).map Grid.toRows)
private def box17503_13_gram2245_run32 : Option (Grid 11) := box17503_13_gram2245_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2245_run32_eq : (box17503_13_gram2245_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298)) = box17503_13_gram2245_run32 := by decide +kernel

private def box17503_13_gram2245_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2245_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a1))).map Grid.toRows)
private def box17503_13_gram2245_run40 : Option (Grid 11) := box17503_13_gram2245_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2245_run40_eq : (box17503_13_gram2245_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a2984098a28592859184a943905250a1)) = box17503_13_gram2245_run40 := by decide +kernel

private def box17503_13_gram2245_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2245_run40.bind (run row17503Orientation.signs 5 0x84208410421082a921a9))).map Grid.toRows)
private def box17503_13_gram2245_run48 : Option (Grid 11) := box17503_13_gram2245_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2245_run48_eq : (box17503_13_gram2245_run40.bind (run row17503Orientation.signs 5 0x84208410421082a921a9)) = box17503_13_gram2245_run48 := by decide +kernel

private theorem box17503_13_gram2245_run : box17503_13_gram2243_right.bind (run row17503Orientation.signs 53 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_13_gram2245_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_13_gram2245_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a8 box17503_13_gram2245_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381 box17503_13_gram2245_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a0 box17503_13_gram2245_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298 box17503_13_gram2245_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x84208410421082a921a9a2984098a28592859184a943905250a1 box17503_13_gram2245_run40_eq (box17503_13_gram2245_run48_eq))))))

def box17503_13_gram2245 : Tree 11 := .close 53 0x84208410421082a921a9a2984098a28592859184a943905250a140a143814251a04182a084902150a298a098509840988295a2859285905282a095a893a890a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_13_gram2245_checked : box17503_13_gram2245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2243_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2245_run (by decide +kernel)

def box17503_13_gram2243 : Tree 11 := .split 18 0x93a851a4a943954354a1438193a853a851a8a94384a150a1a981a38193814381a0818031 1 10 (156913523330730) box17503_13_gram2244 box17503_13_gram2245
private theorem box17503_13_gram2243_checked : box17503_13_gram2243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2241_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2243_run box17503_13_gram2243_left_eq box17503_13_gram2243_right_eq box17503_13_gram2244_checked box17503_13_gram2245_checked

def box17503_13_gram2241 : Tree 11 := .split 10 0x903191a451a49381a94191a4a94191a891a484a1 1 8 (164169362333132) box17503_13_gram2242 box17503_13_gram2243
private theorem box17503_13_gram2241_checked : box17503_13_gram2241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2240_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2241_run box17503_13_gram2241_left_eq box17503_13_gram2241_right_eq box17503_13_gram2242_checked box17503_13_gram2243_checked

private def box17503_13_gram2246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2240_right.bind (run row17503Orientation.signs 2 0x51a49041))).map Grid.toRows)
private def box17503_13_gram2246_run0 : Option (Grid 11) := box17503_13_gram2246_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2246_run0_eq : (box17503_13_gram2240_right.bind (run row17503Orientation.signs 2 0x51a49041)) = box17503_13_gram2246_run0 := by decide +kernel

private theorem box17503_13_gram2246_run : box17503_13_gram2240_right.bind (run row17503Orientation.signs 2 0x51a49041) = box17503_13_gram2246_run0 :=
  box17503_13_gram2246_run0_eq

private def box17503_13_gram2246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2246_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2246_left : Option (Grid 11) := box17503_13_gram2246_leftRows.map Grid.ofRows
private theorem box17503_13_gram2246_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2246_run0 0 0 1 8 (164169362333132) false = box17503_13_gram2246_left := by decide +kernel

private def box17503_13_gram2246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2246_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2246_right : Option (Grid 11) := box17503_13_gram2246_rightRows.map Grid.ofRows
private theorem box17503_13_gram2246_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2246_run0 0 0 1 8 (164169362333132) true = box17503_13_gram2246_right := by decide +kernel

private def box17503_13_gram2247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2246_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2247_run0 : Option (Grid 11) := box17503_13_gram2247_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2247_run0_eq : (box17503_13_gram2246_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a381a0818031)) = box17503_13_gram2247_run0 := by decide +kernel

private def box17503_13_gram2247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2247_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a251))).map Grid.toRows)
private def box17503_13_gram2247_run8 : Option (Grid 11) := box17503_13_gram2247_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2247_run8_eq : (box17503_13_gram2247_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a251)) = box17503_13_gram2247_run8 := by decide +kernel

private def box17503_13_gram2247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2247_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram2247_run16 : Option (Grid 11) := box17503_13_gram2247_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2247_run16_eq : (box17503_13_gram2247_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram2247_run16 := by decide +kernel

private def box17503_13_gram2247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2247_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram2247_run24 : Option (Grid 11) := box17503_13_gram2247_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2247_run24_eq : (box17503_13_gram2247_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram2247_run24 := by decide +kernel

private theorem box17503_13_gram2247_run : box17503_13_gram2246_left.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a381a0818031) = box17503_13_gram2247_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a381a0818031 box17503_13_gram2247_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a251 box17503_13_gram2247_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_13_gram2247_run16_eq (box17503_13_gram2247_run24_eq)))

private def box17503_13_gram2247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2247_run24 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram2247_left : Option (Grid 11) := box17503_13_gram2247_leftRows.map Grid.ofRows
private theorem box17503_13_gram2247_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2247_run24 0 0 8 10 (-33135461834859) false = box17503_13_gram2247_left := by decide +kernel

private def box17503_13_gram2247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2247_run24 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram2247_right : Option (Grid 11) := box17503_13_gram2247_rightRows.map Grid.ofRows
private theorem box17503_13_gram2247_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2247_run24 0 0 8 10 (-33135461834859) true = box17503_13_gram2247_right := by decide +kernel

private def box17503_13_gram2248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2247_left.bind (run row17503Orientation.signs 8 0xa840841040989052408195a892a850a8a2859285a94384a1a981a381a08182a0))).map Grid.toRows)
private def box17503_13_gram2248_run0 : Option (Grid 11) := box17503_13_gram2248_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2248_run0_eq : (box17503_13_gram2247_left.bind (run row17503Orientation.signs 8 0xa840841040989052408195a892a850a8a2859285a94384a1a981a381a08182a0)) = box17503_13_gram2248_run0 := by decide +kernel

private def box17503_13_gram2248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2248_run0.bind (run row17503Orientation.signs 8 0xa840841040989052408195a892a850a8))).map Grid.toRows)
private def box17503_13_gram2248_run8 : Option (Grid 11) := box17503_13_gram2248_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2248_run8_eq : (box17503_13_gram2248_run0.bind (run row17503Orientation.signs 8 0xa840841040989052408195a892a850a8)) = box17503_13_gram2248_run8 := by decide +kernel

private theorem box17503_13_gram2248_run : box17503_13_gram2247_left.bind (run row17503Orientation.signs 16 0xa840841040989052408195a892a850a8a2859285a94384a1a981a381a08182a0) = box17503_13_gram2248_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa840841040989052408195a892a850a8a2859285a94384a1a981a381a08182a0 box17503_13_gram2248_run0_eq (box17503_13_gram2248_run8_eq)

def box17503_13_gram2248 : Tree 11 := .close 16 0xa840841040989052408195a892a850a8a2859285a94384a1a981a381a08182a0
private theorem box17503_13_gram2248_checked : box17503_13_gram2248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2247_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2248_run (by decide +kernel)

private def box17503_13_gram2249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2247_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a095a893a853a851a850a8a28584a1a381a081))).map Grid.toRows)
private def box17503_13_gram2249_run0 : Option (Grid 11) := box17503_13_gram2249_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2249_run0_eq : (box17503_13_gram2247_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a095a893a853a851a850a8a28584a1a381a081)) = box17503_13_gram2249_run0 := by decide +kernel

private def box17503_13_gram2249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2249_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a095a8))).map Grid.toRows)
private def box17503_13_gram2249_run8 : Option (Grid 11) := box17503_13_gram2249_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2249_run8_eq : (box17503_13_gram2249_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a095a8)) = box17503_13_gram2249_run8 := by decide +kernel

private def box17503_13_gram2249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2249_run8.bind (run row17503Orientation.signs 5 0x43104098905292a8a285))).map Grid.toRows)
private def box17503_13_gram2249_run16 : Option (Grid 11) := box17503_13_gram2249_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2249_run16_eq : (box17503_13_gram2249_run8.bind (run row17503Orientation.signs 5 0x43104098905292a8a285)) = box17503_13_gram2249_run16 := by decide +kernel

private theorem box17503_13_gram2249_run : box17503_13_gram2247_right.bind (run row17503Orientation.signs 21 0x43104098905292a8a2859285a943954354a14381408182a095a893a853a851a850a8a28584a1a381a081) = box17503_13_gram2249_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x43104098905292a8a2859285a943954354a14381408182a095a893a853a851a850a8a28584a1a381a081 box17503_13_gram2249_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x43104098905292a8a2859285a943954354a14381408182a095a8 box17503_13_gram2249_run8_eq (box17503_13_gram2249_run16_eq))

def box17503_13_gram2249 : Tree 11 := .close 21 0x43104098905292a8a2859285a943954354a14381408182a095a893a853a851a850a8a28584a1a381a081
private theorem box17503_13_gram2249_checked : box17503_13_gram2249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2247_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2249_run (by decide +kernel)

def box17503_13_gram2247 : Tree 11 := .split 25 0xa28582a0a28582a0a28582a0a28582a0a28582a093a8954354a1a98193814381a25153a851a89184918384a1a381a0818031 8 10 (-33135461834859) box17503_13_gram2248 box17503_13_gram2249
private theorem box17503_13_gram2247_checked : box17503_13_gram2247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2246_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2247_run box17503_13_gram2247_left_eq box17503_13_gram2247_right_eq box17503_13_gram2248_checked box17503_13_gram2249_checked

private def box17503_13_gram2250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2246_right.bind (run row17503Orientation.signs 8 0x93814381a251a94191a851a8918484a18031))).map Grid.toRows)
private def box17503_13_gram2250_run0 : Option (Grid 11) := box17503_13_gram2250_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2250_run0_eq : (box17503_13_gram2246_right.bind (run row17503Orientation.signs 8 0x93814381a251a94191a851a8918484a18031)) = box17503_13_gram2250_run0 := by decide +kernel

private def box17503_13_gram2250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2250_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_13_gram2250_run8 : Option (Grid 11) := box17503_13_gram2250_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2250_run8_eq : (box17503_13_gram2250_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_13_gram2250_run8 := by decide +kernel

private theorem box17503_13_gram2250_run : box17503_13_gram2246_right.bind (run row17503Orientation.signs 9 0x93814381a251a94191a851a8918484a18031) = box17503_13_gram2250_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93814381a251a94191a851a8918484a18031 box17503_13_gram2250_run0_eq (box17503_13_gram2250_run8_eq)

private def box17503_13_gram2250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2250_run8 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram2250_left : Option (Grid 11) := box17503_13_gram2250_leftRows.map Grid.ofRows
private theorem box17503_13_gram2250_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2250_run8 0 0 8 10 (-33135461834859) false = box17503_13_gram2250_left := by decide +kernel

private def box17503_13_gram2250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2250_run8 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram2250_right : Option (Grid 11) := box17503_13_gram2250_rightRows.map Grid.ofRows
private theorem box17503_13_gram2250_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2250_run8 0 0 8 10 (-33135461834859) true = box17503_13_gram2250_right := by decide +kernel

private def box17503_13_gram2251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2250_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954354a14381408182a093a853a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram2251_run0 : Option (Grid 11) := box17503_13_gram2251_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2251_run0_eq : (box17503_13_gram2250_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954354a14381408182a093a853a851a850a8a94384a1a381a081)) = box17503_13_gram2251_run0 := by decide +kernel

private def box17503_13_gram2251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2251_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954354a14381408182a0))).map Grid.toRows)
private def box17503_13_gram2251_run8 : Option (Grid 11) := box17503_13_gram2251_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2251_run8_eq : (box17503_13_gram2251_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954354a14381408182a0)) = box17503_13_gram2251_run8 := by decide +kernel

private def box17503_13_gram2251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2251_run8.bind (run row17503Orientation.signs 5 0xa8408410a09840989052))).map Grid.toRows)
private def box17503_13_gram2251_run16 : Option (Grid 11) := box17503_13_gram2251_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2251_run16_eq : (box17503_13_gram2251_run8.bind (run row17503Orientation.signs 5 0xa8408410a09840989052)) = box17503_13_gram2251_run16 := by decide +kernel

private theorem box17503_13_gram2251_run : box17503_13_gram2250_left.bind (run row17503Orientation.signs 21 0xa8408410a0984098905295a89285a943954354a14381408182a093a853a851a850a8a94384a1a381a081) = box17503_13_gram2251_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa8408410a0984098905295a89285a943954354a14381408182a093a853a851a850a8a94384a1a381a081 box17503_13_gram2251_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa8408410a0984098905295a89285a943954354a14381408182a0 box17503_13_gram2251_run8_eq (box17503_13_gram2251_run16_eq))

def box17503_13_gram2251 : Tree 11 := .close 21 0xa8408410a0984098905295a89285a943954354a14381408182a093a853a851a850a8a94384a1a381a081
private theorem box17503_13_gram2251_checked : box17503_13_gram2251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2250_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2251_run (by decide +kernel)

private def box17503_13_gram2252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2250_right.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a853a851a850a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram2252_run0 : Option (Grid 11) := box17503_13_gram2252_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2252_run0_eq : (box17503_13_gram2250_right.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a853a851a850a8a285a94384a1a381a081)) = box17503_13_gram2252_run0 := by decide +kernel

private def box17503_13_gram2252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2252_run0.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a8))).map Grid.toRows)
private def box17503_13_gram2252_run8 : Option (Grid 11) := box17503_13_gram2252_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2252_run8_eq : (box17503_13_gram2252_run0.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a8)) = box17503_13_gram2252_run8 := by decide +kernel

private def box17503_13_gram2252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2252_run8.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943))).map Grid.toRows)
private def box17503_13_gram2252_run16 : Option (Grid 11) := box17503_13_gram2252_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2252_run16_eq : (box17503_13_gram2252_run8.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943)) = box17503_13_gram2252_run16 := by decide +kernel

private def box17503_13_gram2252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2252_run16.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a98092859052))).map Grid.toRows)
private def box17503_13_gram2252_run24 : Option (Grid 11) := box17503_13_gram2252_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2252_run24_eq : (box17503_13_gram2252_run16.bind (run row17503Orientation.signs 8 0xa091a041918090a8409891a4a943905243818490a98092859052)) = box17503_13_gram2252_run24 := by decide +kernel

private def box17503_13_gram2252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2252_run24.bind (run row17503Orientation.signs 5 0xa091a041918090a84098))).map Grid.toRows)
private def box17503_13_gram2252_run32 : Option (Grid 11) := box17503_13_gram2252_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2252_run32_eq : (box17503_13_gram2252_run24.bind (run row17503Orientation.signs 5 0xa091a041918090a84098)) = box17503_13_gram2252_run32 := by decide +kernel

private theorem box17503_13_gram2252_run : box17503_13_gram2250_right.bind (run row17503Orientation.signs 37 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a853a851a850a8a285a94384a1a381a081) = box17503_13_gram2252_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a853a851a850a8a285a94384a1a381a081 box17503_13_gram2252_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a8 box17503_13_gram2252_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943 box17503_13_gram2252_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa091a041918090a8409891a4a943905243818490a98092859052 box17503_13_gram2252_run24_eq (box17503_13_gram2252_run32_eq))))

def box17503_13_gram2252 : Tree 11 := .close 37 0xa091a041918090a8409891a4a943905243818490a9809285905282a0a285928582a0a28582a090a8a943954354a143814081a251215095a893a853a851a850a8a285a94384a1a381a081
private theorem box17503_13_gram2252_checked : box17503_13_gram2252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2250_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2252_run (by decide +kernel)

def box17503_13_gram2250 : Tree 11 := .split 9 0x93814381a251a94191a851a8918484a18031 8 10 (-33135461834859) box17503_13_gram2251 box17503_13_gram2252
private theorem box17503_13_gram2250_checked : box17503_13_gram2250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2246_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2250_run box17503_13_gram2250_left_eq box17503_13_gram2250_right_eq box17503_13_gram2251_checked box17503_13_gram2252_checked

def box17503_13_gram2246 : Tree 11 := .split 2 0x51a49041 1 8 (164169362333132) box17503_13_gram2247 box17503_13_gram2250
private theorem box17503_13_gram2246_checked : box17503_13_gram2246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2240_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2246_run box17503_13_gram2246_left_eq box17503_13_gram2246_right_eq box17503_13_gram2247_checked box17503_13_gram2250_checked

def box17503_13_gram2240 : Tree 11 := .split 3 0x84a040a1a081 8 10 (-39324364909653) box17503_13_gram2241 box17503_13_gram2246
private theorem box17503_13_gram2240_checked : box17503_13_gram2240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2239_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2240_run box17503_13_gram2240_left_eq box17503_13_gram2240_right_eq box17503_13_gram2241_checked box17503_13_gram2246_checked

private def box17503_13_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2239_right.bind (run row17503Orientation.signs 5 0x84a554a151a851a454a1))).map Grid.toRows)
private def box17503_13_gram2253_run0 : Option (Grid 11) := box17503_13_gram2253_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2253_run0_eq : (box17503_13_gram2239_right.bind (run row17503Orientation.signs 5 0x84a554a151a851a454a1)) = box17503_13_gram2253_run0 := by decide +kernel

private theorem box17503_13_gram2253_run : box17503_13_gram2239_right.bind (run row17503Orientation.signs 5 0x84a554a151a851a454a1) = box17503_13_gram2253_run0 :=
  box17503_13_gram2253_run0_eq

private def box17503_13_gram2253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2253_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram2253_left : Option (Grid 11) := box17503_13_gram2253_leftRows.map Grid.ofRows
private theorem box17503_13_gram2253_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2253_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram2253_left := by decide +kernel

private def box17503_13_gram2253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2253_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram2253_right : Option (Grid 11) := box17503_13_gram2253_rightRows.map Grid.ofRows
private theorem box17503_13_gram2253_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2253_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram2253_right := by decide +kernel

private def box17503_13_gram2254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2253_left.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a941903191a451a49381a94191a851a884a1a381))).map Grid.toRows)
private def box17503_13_gram2254_run0 : Option (Grid 11) := box17503_13_gram2254_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2254_run0_eq : (box17503_13_gram2253_left.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a941903191a451a49381a94191a851a884a1a381)) = box17503_13_gram2254_run0 := by decide +kernel

private def box17503_13_gram2254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2254_run0.bind (run row17503Orientation.signs 6 0xa25193a851a454a1a9419031))).map Grid.toRows)
private def box17503_13_gram2254_run8 : Option (Grid 11) := box17503_13_gram2254_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2254_run8_eq : (box17503_13_gram2254_run0.bind (run row17503Orientation.signs 6 0xa25193a851a454a1a9419031)) = box17503_13_gram2254_run8 := by decide +kernel

private theorem box17503_13_gram2254_run : box17503_13_gram2253_left.bind (run row17503Orientation.signs 14 0xa25193a851a454a1a941903191a451a49381a94191a851a884a1a381) = box17503_13_gram2254_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25193a851a454a1a941903191a451a49381a94191a851a884a1a381 box17503_13_gram2254_run0_eq (box17503_13_gram2254_run8_eq)

private def box17503_13_gram2254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2254_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2254_left : Option (Grid 11) := box17503_13_gram2254_leftRows.map Grid.ofRows
private theorem box17503_13_gram2254_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2254_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2254_left := by decide +kernel

private def box17503_13_gram2254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2254_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2254_right : Option (Grid 11) := box17503_13_gram2254_rightRows.map Grid.ofRows
private theorem box17503_13_gram2254_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2254_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2254_right := by decide +kernel

private def box17503_13_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2254_left.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_13_gram2255_run0 : Option (Grid 11) := box17503_13_gram2255_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run0_eq : (box17503_13_gram2254_left.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a850a8a94384a1a3814381a08150818031)) = box17503_13_gram2255_run0 := by decide +kernel

private def box17503_13_gram2255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2255_run0.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a8))).map Grid.toRows)
private def box17503_13_gram2255_run8 : Option (Grid 11) := box17503_13_gram2255_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run8_eq : (box17503_13_gram2255_run0.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a8)) = box17503_13_gram2255_run8 := by decide +kernel

private def box17503_13_gram2255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2255_run8.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8))).map Grid.toRows)
private def box17503_13_gram2255_run16 : Option (Grid 11) := box17503_13_gram2255_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run16_eq : (box17503_13_gram2255_run8.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8)) = box17503_13_gram2255_run16 := by decide +kernel

private def box17503_13_gram2255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2255_run16.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a0))).map Grid.toRows)
private def box17503_13_gram2255_run24 : Option (Grid 11) := box17503_13_gram2255_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run24_eq : (box17503_13_gram2255_run16.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a0)) = box17503_13_gram2255_run24 := by decide +kernel

private def box17503_13_gram2255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2255_run24.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a9439052))).map Grid.toRows)
private def box17503_13_gram2255_run32 : Option (Grid 11) := box17503_13_gram2255_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run32_eq : (box17503_13_gram2255_run24.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a9439052)) = box17503_13_gram2255_run32 := by decide +kernel

private def box17503_13_gram2255_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2255_run32.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a08490))).map Grid.toRows)
private def box17503_13_gram2255_run40 : Option (Grid 11) := box17503_13_gram2255_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run40_eq : (box17503_13_gram2255_run32.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a08490)) = box17503_13_gram2255_run40 := by decide +kernel

private def box17503_13_gram2255_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2255_run40.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198))).map Grid.toRows)
private def box17503_13_gram2255_run48 : Option (Grid 11) := box17503_13_gram2255_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run48_eq : (box17503_13_gram2255_run40.bind (run row17503Orientation.signs 8 0x50a25092a25192a0a290213032a993a890a850a8a2985198)) = box17503_13_gram2255_run48 := by decide +kernel

private def box17503_13_gram2255_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2255_run48.bind (run row17503Orientation.signs 4 0x50a25092a25192a0))).map Grid.toRows)
private def box17503_13_gram2255_run56 : Option (Grid 11) := box17503_13_gram2255_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2255_run56_eq : (box17503_13_gram2255_run48.bind (run row17503Orientation.signs 4 0x50a25092a25192a0)) = box17503_13_gram2255_run56 := by decide +kernel

private theorem box17503_13_gram2255_run : box17503_13_gram2254_left.bind (run row17503Orientation.signs 60 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a850a8a94384a1a3814381a08150818031) = box17503_13_gram2255_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a850a8a94384a1a3814381a08150818031 box17503_13_gram2255_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a8 box17503_13_gram2255_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8 box17503_13_gram2255_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a0 box17503_13_gram2255_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a9439052 box17503_13_gram2255_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a08490 box17503_13_gram2255_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x50a25092a25192a0a290213032a993a890a850a8a2985198 box17503_13_gram2255_run48_eq (box17503_13_gram2255_run56_eq)))))))

def box17503_13_gram2255 : Tree 11 := .close 60 0x50a25092a25192a0a290213032a993a890a850a8a2985198a0988295a285a9439052438182a084909180913095a893a8a2859285a94390524381408182a08490a2859285905282a095a8a2859285a94382a095a893a890a8a285a94395434381408182a093a853a850a8a94384a1a3814381a08150818031
private theorem box17503_13_gram2255_checked : box17503_13_gram2255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2254_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2255_run (by decide +kernel)

private def box17503_13_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2254_right.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8a083a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_13_gram2256_run0 : Option (Grid 11) := box17503_13_gram2256_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run0_eq : (box17503_13_gram2254_right.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8a083a94384a1a3814381a08150818031)) = box17503_13_gram2256_run0 := by decide +kernel

private def box17503_13_gram2256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram2256_run8 : Option (Grid 11) := box17503_13_gram2256_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run8_eq : (box17503_13_gram2256_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8)) = box17503_13_gram2256_run8 := by decide +kernel

private def box17503_13_gram2256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a1))).map Grid.toRows)
private def box17503_13_gram2256_run16 : Option (Grid 11) := box17503_13_gram2256_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run16_eq : (box17503_13_gram2256_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a1)) = box17503_13_gram2256_run16 := by decide +kernel

private def box17503_13_gram2256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run16.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251))).map Grid.toRows)
private def box17503_13_gram2256_run24 : Option (Grid 11) := box17503_13_gram2256_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run24_eq : (box17503_13_gram2256_run16.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251)) = box17503_13_gram2256_run24 := by decide +kernel

private def box17503_13_gram2256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run24.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a8))).map Grid.toRows)
private def box17503_13_gram2256_run32 : Option (Grid 11) := box17503_13_gram2256_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run32_eq : (box17503_13_gram2256_run24.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a8)) = box17503_13_gram2256_run32 := by decide +kernel

private def box17503_13_gram2256_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run32.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295))).map Grid.toRows)
private def box17503_13_gram2256_run40 : Option (Grid 11) := box17503_13_gram2256_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run40_eq : (box17503_13_gram2256_run32.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295)) = box17503_13_gram2256_run40 := by decide +kernel

private def box17503_13_gram2256_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run40.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4))).map Grid.toRows)
private def box17503_13_gram2256_run48 : Option (Grid 11) := box17503_13_gram2256_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run48_eq : (box17503_13_gram2256_run40.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4)) = box17503_13_gram2256_run48 := by decide +kernel

private def box17503_13_gram2256_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run48.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052))).map Grid.toRows)
private def box17503_13_gram2256_run56 : Option (Grid 11) := box17503_13_gram2256_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run56_eq : (box17503_13_gram2256_run48.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052)) = box17503_13_gram2256_run56 := by decide +kernel

private def box17503_13_gram2256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run56.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251))).map Grid.toRows)
private def box17503_13_gram2256_run64 : Option (Grid 11) := box17503_13_gram2256_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run64_eq : (box17503_13_gram2256_run56.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251)) = box17503_13_gram2256_run64 := by decide +kernel

private def box17503_13_gram2256_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run64.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a08490))).map Grid.toRows)
private def box17503_13_gram2256_run72 : Option (Grid 11) := box17503_13_gram2256_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run72_eq : (box17503_13_gram2256_run64.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a08490)) = box17503_13_gram2256_run72 := by decide +kernel

private def box17503_13_gram2256_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run72.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a85098))).map Grid.toRows)
private def box17503_13_gram2256_run80 : Option (Grid 11) := box17503_13_gram2256_run80Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run80_eq : (box17503_13_gram2256_run72.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a85098)) = box17503_13_gram2256_run80 := by decide +kernel

private def box17503_13_gram2256_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run80.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381))).map Grid.toRows)
private def box17503_13_gram2256_run88 : Option (Grid 11) := box17503_13_gram2256_run88Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run88_eq : (box17503_13_gram2256_run80.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381)) = box17503_13_gram2256_run88 := by decide +kernel

private def box17503_13_gram2256_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run88.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a098))).map Grid.toRows)
private def box17503_13_gram2256_run96 : Option (Grid 11) := box17503_13_gram2256_run96Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run96_eq : (box17503_13_gram2256_run88.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a098)) = box17503_13_gram2256_run96 := by decide +kernel

private def box17503_13_gram2256_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run96.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490))).map Grid.toRows)
private def box17503_13_gram2256_run104 : Option (Grid 11) := box17503_13_gram2256_run104Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run104_eq : (box17503_13_gram2256_run96.bind (run row17503Orientation.signs 8 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490)) = box17503_13_gram2256_run104 := by decide +kernel

private def box17503_13_gram2256_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2256_run104.bind (run row17503Orientation.signs 7 0x20a8a298a09882a582a482944293))).map Grid.toRows)
private def box17503_13_gram2256_run112 : Option (Grid 11) := box17503_13_gram2256_run112Rows.map Grid.ofRows
private theorem box17503_13_gram2256_run112_eq : (box17503_13_gram2256_run104.bind (run row17503Orientation.signs 7 0x20a8a298a09882a582a482944293)) = box17503_13_gram2256_run112 := by decide +kernel

private theorem box17503_13_gram2256_run : box17503_13_gram2254_right.bind (run row17503Orientation.signs 119 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8a083a94384a1a3814381a08150818031) = box17503_13_gram2256_run112 :=
  run_from_eq row17503Orientation.signs 8 111 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8a083a94384a1a3814381a08150818031 box17503_13_gram2256_run0_eq (run_from_eq row17503Orientation.signs 8 103 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8 box17503_13_gram2256_run8_eq (run_from_eq row17503Orientation.signs 8 95 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a1 box17503_13_gram2256_run16_eq (run_from_eq row17503Orientation.signs 8 87 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251 box17503_13_gram2256_run24_eq (run_from_eq row17503Orientation.signs 8 79 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a8 box17503_13_gram2256_run32_eq (run_from_eq row17503Orientation.signs 8 71 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295 box17503_13_gram2256_run40_eq (run_from_eq row17503Orientation.signs 8 63 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4 box17503_13_gram2256_run48_eq (run_from_eq row17503Orientation.signs 8 55 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052 box17503_13_gram2256_run56_eq (run_from_eq row17503Orientation.signs 8 47 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251 box17503_13_gram2256_run64_eq (run_from_eq row17503Orientation.signs 8 39 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a08490 box17503_13_gram2256_run72_eq (run_from_eq row17503Orientation.signs 8 31 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a85098 box17503_13_gram2256_run80_eq (run_from_eq row17503Orientation.signs 8 23 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381 box17503_13_gram2256_run88_eq (run_from_eq row17503Orientation.signs 8 15 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a098 box17503_13_gram2256_run96_eq (run_from_eq row17503Orientation.signs 8 7 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490 box17503_13_gram2256_run104_eq (box17503_13_gram2256_run112_eq))))))))))))))

def box17503_13_gram2256 : Tree 11 := .close 119 0x20a8a298a09882a582a482944293a94390a2905292a14381a94121a08490a28042809180a310321093a832a8a09842968295a28591a44093a94390524381a25142518490215064a995a893a8509882959285a94350439052438182a0849095a8a09850989285a94390524381a251903182a0849091802150509892859052a251503182a021505098a285928551a4905254a1a2519031503182a021508295a285928551a454a1a2515031215095a882a58295928591a451a4a94354a1a251503195a893a882a551a4a943954354a140a14381a25193a853a891a851a850a8a083a94384a1a3814381a08150818031
private theorem box17503_13_gram2256_checked : box17503_13_gram2256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2254_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2256_run (by decide +kernel)

def box17503_13_gram2254 : Tree 11 := .split 14 0xa25193a851a454a1a941903191a451a49381a94191a851a884a1a381 1 8 (164169362333132) box17503_13_gram2255 box17503_13_gram2256
private theorem box17503_13_gram2254_checked : box17503_13_gram2254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2253_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2254_run box17503_13_gram2254_left_eq box17503_13_gram2254_right_eq box17503_13_gram2255_checked box17503_13_gram2256_checked

private def box17503_13_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2253_right.bind (run row17503Orientation.signs 8 0x9031a25191a451a454a1938151a495a891a851a8))).map Grid.toRows)
private def box17503_13_gram2257_run0 : Option (Grid 11) := box17503_13_gram2257_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2257_run0_eq : (box17503_13_gram2253_right.bind (run row17503Orientation.signs 8 0x9031a25191a451a454a1938151a495a891a851a8)) = box17503_13_gram2257_run0 := by decide +kernel

private def box17503_13_gram2257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2257_run0.bind (run row17503Orientation.signs 2 0x9031a251))).map Grid.toRows)
private def box17503_13_gram2257_run8 : Option (Grid 11) := box17503_13_gram2257_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2257_run8_eq : (box17503_13_gram2257_run0.bind (run row17503Orientation.signs 2 0x9031a251)) = box17503_13_gram2257_run8 := by decide +kernel

private theorem box17503_13_gram2257_run : box17503_13_gram2253_right.bind (run row17503Orientation.signs 10 0x9031a25191a451a454a1938151a495a891a851a8) = box17503_13_gram2257_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9031a25191a451a454a1938151a495a891a851a8 box17503_13_gram2257_run0_eq (box17503_13_gram2257_run8_eq)

private def box17503_13_gram2257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2257_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2257_left : Option (Grid 11) := box17503_13_gram2257_leftRows.map Grid.ofRows
private theorem box17503_13_gram2257_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2257_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2257_left := by decide +kernel

private def box17503_13_gram2257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2257_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2257_right : Option (Grid 11) := box17503_13_gram2257_rightRows.map Grid.ofRows
private theorem box17503_13_gram2257_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2257_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2257_right := by decide +kernel

private def box17503_13_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2257_left.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a851a850a8918484a1a381a08150818031))).map Grid.toRows)
private def box17503_13_gram2258_run0 : Option (Grid 11) := box17503_13_gram2258_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2258_run0_eq : (box17503_13_gram2257_left.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a851a850a8918484a1a381a08150818031)) = box17503_13_gram2258_run0 := by decide +kernel

private def box17503_13_gram2258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2258_run0.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a8))).map Grid.toRows)
private def box17503_13_gram2258_run8 : Option (Grid 11) := box17503_13_gram2258_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2258_run8_eq : (box17503_13_gram2258_run0.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a8)) = box17503_13_gram2258_run8 := by decide +kernel

private def box17503_13_gram2258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2258_run8.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8))).map Grid.toRows)
private def box17503_13_gram2258_run16 : Option (Grid 11) := box17503_13_gram2258_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2258_run16_eq : (box17503_13_gram2258_run8.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8)) = box17503_13_gram2258_run16 := by decide +kernel

private def box17503_13_gram2258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2258_run16.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a49543))).map Grid.toRows)
private def box17503_13_gram2258_run24 : Option (Grid 11) := box17503_13_gram2258_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2258_run24_eq : (box17503_13_gram2258_run16.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a49543)) = box17503_13_gram2258_run24 := by decide +kernel

private def box17503_13_gram2258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2258_run24.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a2859543))).map Grid.toRows)
private def box17503_13_gram2258_run32 : Option (Grid 11) := box17503_13_gram2258_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2258_run32_eq : (box17503_13_gram2258_run24.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a2859543)) = box17503_13_gram2258_run32 := by decide +kernel

private def box17503_13_gram2258_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2258_run32.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052))).map Grid.toRows)
private def box17503_13_gram2258_run40 : Option (Grid 11) := box17503_13_gram2258_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2258_run40_eq : (box17503_13_gram2258_run32.bind (run row17503Orientation.signs 8 0x8094905295a150a140a1a941a0418490918040989052)) = box17503_13_gram2258_run40 := by decide +kernel

private def box17503_13_gram2258_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2258_run40.bind (run row17503Orientation.signs 3 0x8094905295a1))).map Grid.toRows)
private def box17503_13_gram2258_run48 : Option (Grid 11) := box17503_13_gram2258_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2258_run48_eq : (box17503_13_gram2258_run40.bind (run row17503Orientation.signs 3 0x8094905295a1)) = box17503_13_gram2258_run48 := by decide +kernel

private theorem box17503_13_gram2258_run : box17503_13_gram2257_left.bind (run row17503Orientation.signs 51 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a851a850a8918484a1a381a08150818031) = box17503_13_gram2258_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a851a850a8918484a1a381a08150818031 box17503_13_gram2258_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a8 box17503_13_gram2258_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8 box17503_13_gram2258_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a49543 box17503_13_gram2258_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a2859543 box17503_13_gram2258_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905295a150a140a1a941a0418490918040989052 box17503_13_gram2258_run40_eq (box17503_13_gram2258_run48_eq))))))

def box17503_13_gram2258 : Tree 11 := .close 51 0x8094905295a150a140a1a941a0418490918040989052903195a891a4a980905292a8a285954354a182a0a28582a0a285928551a4954354a182a0a28582a0a285a94382a093a8a285a943a98193814381408182a053a851a850a8918484a1a381a08150818031
private theorem box17503_13_gram2258_checked : box17503_13_gram2258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2257_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2258_run (by decide +kernel)

private def box17503_13_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2257_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a891a484a140a1a981a381a08150818031))).map Grid.toRows)
private def box17503_13_gram2259_run0 : Option (Grid 11) := box17503_13_gram2259_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run0_eq : (box17503_13_gram2257_right.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a891a484a140a1a981a381a08150818031)) = box17503_13_gram2259_run0 := by decide +kernel

private def box17503_13_gram2259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram2259_run8 : Option (Grid 11) := box17503_13_gram2259_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run8_eq : (box17503_13_gram2259_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a8)) = box17503_13_gram2259_run8 := by decide +kernel

private def box17503_13_gram2259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4))).map Grid.toRows)
private def box17503_13_gram2259_run16 : Option (Grid 11) := box17503_13_gram2259_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run16_eq : (box17503_13_gram2259_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4)) = box17503_13_gram2259_run16 := by decide +kernel

private def box17503_13_gram2259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a8))).map Grid.toRows)
private def box17503_13_gram2259_run24 : Option (Grid 11) := box17503_13_gram2259_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run24_eq : (box17503_13_gram2259_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a8)) = box17503_13_gram2259_run24 := by decide +kernel

private def box17503_13_gram2259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a2859285))).map Grid.toRows)
private def box17503_13_gram2259_run32 : Option (Grid 11) := box17503_13_gram2259_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run32_eq : (box17503_13_gram2259_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a2859285)) = box17503_13_gram2259_run32 := by decide +kernel

private def box17503_13_gram2259_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943))).map Grid.toRows)
private def box17503_13_gram2259_run40 : Option (Grid 11) := box17503_13_gram2259_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run40_eq : (box17503_13_gram2259_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943)) = box17503_13_gram2259_run40 := by decide +kernel

private def box17503_13_gram2259_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a0))).map Grid.toRows)
private def box17503_13_gram2259_run48 : Option (Grid 11) := box17503_13_gram2259_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run48_eq : (box17503_13_gram2259_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a0)) = box17503_13_gram2259_run48 := by decide +kernel

private def box17503_13_gram2259_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a0985098))).map Grid.toRows)
private def box17503_13_gram2259_run56 : Option (Grid 11) := box17503_13_gram2259_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run56_eq : (box17503_13_gram2259_run48.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a0985098)) = box17503_13_gram2259_run56 := by decide +kernel

private def box17503_13_gram2259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a980))).map Grid.toRows)
private def box17503_13_gram2259_run64 : Option (Grid 11) := box17503_13_gram2259_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run64_eq : (box17503_13_gram2259_run56.bind (run row17503Orientation.signs 8 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a980)) = box17503_13_gram2259_run64 := by decide +kernel

private def box17503_13_gram2259_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2259_run64.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298))).map Grid.toRows)
private def box17503_13_gram2259_run72 : Option (Grid 11) := box17503_13_gram2259_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2259_run72_eq : (box17503_13_gram2259_run64.bind (run row17503Orientation.signs 6 0x321032a921a993a892a8a298)) = box17503_13_gram2259_run72 := by decide +kernel

private theorem box17503_13_gram2259_run : box17503_13_gram2257_right.bind (run row17503Orientation.signs 78 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a891a484a140a1a981a381a08150818031) = box17503_13_gram2259_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a891a484a140a1a981a381a08150818031 box17503_13_gram2259_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a8 box17503_13_gram2259_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4 box17503_13_gram2259_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a8 box17503_13_gram2259_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a2859285 box17503_13_gram2259_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943 box17503_13_gram2259_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a0 box17503_13_gram2259_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a0985098 box17503_13_gram2259_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a980 box17503_13_gram2259_run64_eq (box17503_13_gram2259_run72_eq)))))))))

def box17503_13_gram2259 : Tree 11 := .close 78 0x321032a921a993a892a8a298928591a4a9434381a25182a08490a98091802150a31093a890a8a298a098509882959285a943905243814081a25182a08490215095a850a8a098928551a4a943905254a14381408182a08490a28592859052503182a082959285a25182a095a851a4a943954354a1a25193a890a851a4a94354a19381438153a891a851a850a891a484a140a1a981a381a08150818031
private theorem box17503_13_gram2259_checked : box17503_13_gram2259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2257_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2259_run (by decide +kernel)

def box17503_13_gram2257 : Tree 11 := .split 10 0x9031a25191a451a454a1938151a495a891a851a8 1 8 (164169362333132) box17503_13_gram2258 box17503_13_gram2259
private theorem box17503_13_gram2257_checked : box17503_13_gram2257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2253_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2257_run box17503_13_gram2257_left_eq box17503_13_gram2257_right_eq box17503_13_gram2258_checked box17503_13_gram2259_checked

def box17503_13_gram2253 : Tree 11 := .split 5 0x84a554a151a851a454a1 8 10 (-39324364909653) box17503_13_gram2254 box17503_13_gram2257
private theorem box17503_13_gram2253_checked : box17503_13_gram2253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2239_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2253_run box17503_13_gram2253_left_eq box17503_13_gram2253_right_eq box17503_13_gram2254_checked box17503_13_gram2257_checked

def box17503_13_gram2239 : Tree 11 := .split 3 0x51a8a0838031 1 10 (163102426405524) box17503_13_gram2240 box17503_13_gram2253
theorem box17503_13_gram2239_checked : box17503_13_gram2239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2238_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2239_run box17503_13_gram2239_left_eq box17503_13_gram2239_right_eq box17503_13_gram2240_checked box17503_13_gram2253_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
