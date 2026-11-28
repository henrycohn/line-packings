module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram1734_run : box17503_14_gram1733_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1733_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1733_left

private def box17503_14_gram1734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1733_left 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram1734_left : Option (Grid 11) := box17503_14_gram1734_leftRows.map Grid.ofRows
private theorem box17503_14_gram1734_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1733_left 0 0 8 10 (-65054350993799) false = box17503_14_gram1734_left := by decide +kernel

private def box17503_14_gram1734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1733_left 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram1734_right : Option (Grid 11) := box17503_14_gram1734_rightRows.map Grid.ofRows
private theorem box17503_14_gram1734_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1733_left 0 0 8 10 (-65054350993799) true = box17503_14_gram1734_right := by decide +kernel

private def box17503_14_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1734_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_14_gram1735_run0 : Option (Grid 11) := box17503_14_gram1735_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1735_run0_eq : (box17503_14_gram1734_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_14_gram1735_run0 := by decide +kernel

private theorem box17503_14_gram1735_run : box17503_14_gram1734_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_14_gram1735_run0 :=
  box17503_14_gram1735_run0_eq

private def box17503_14_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1735_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1735_left : Option (Grid 11) := box17503_14_gram1735_leftRows.map Grid.ofRows
private theorem box17503_14_gram1735_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1735_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1735_left := by decide +kernel

private def box17503_14_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1735_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1735_right : Option (Grid 11) := box17503_14_gram1735_rightRows.map Grid.ofRows
private theorem box17503_14_gram1735_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1735_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1735_right := by decide +kernel

private def box17503_14_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1735_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1736_run0 : Option (Grid 11) := box17503_14_gram1736_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1736_run0_eq : (box17503_14_gram1735_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_14_gram1736_run0 := by decide +kernel

private def box17503_14_gram1736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1736_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_14_gram1736_run8 : Option (Grid 11) := box17503_14_gram1736_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1736_run8_eq : (box17503_14_gram1736_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a0)) = box17503_14_gram1736_run8 := by decide +kernel

private def box17503_14_gram1736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1736_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_14_gram1736_run16 : Option (Grid 11) := box17503_14_gram1736_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1736_run16_eq : (box17503_14_gram1736_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a285)) = box17503_14_gram1736_run16 := by decide +kernel

private def box17503_14_gram1736_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1736_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285))).map Grid.toRows)
private def box17503_14_gram1736_run24 : Option (Grid 11) := box17503_14_gram1736_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1736_run24_eq : (box17503_14_gram1736_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285)) = box17503_14_gram1736_run24 := by decide +kernel

private def box17503_14_gram1736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1736_run24.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a29052))).map Grid.toRows)
private def box17503_14_gram1736_run32 : Option (Grid 11) := box17503_14_gram1736_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1736_run32_eq : (box17503_14_gram1736_run24.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a29052)) = box17503_14_gram1736_run32 := by decide +kernel

private def box17503_14_gram1736_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1736_run32.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084))).map Grid.toRows)
private def box17503_14_gram1736_run40 : Option (Grid 11) := box17503_14_gram1736_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1736_run40_eq : (box17503_14_gram1736_run32.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a940409891849084)) = box17503_14_gram1736_run40 := by decide +kernel

private def box17503_14_gram1736_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1736_run40.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram1736_run48 : Option (Grid 11) := box17503_14_gram1736_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1736_run48_eq : (box17503_14_gram1736_run40.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram1736_run48 := by decide +kernel

private theorem box17503_14_gram1736_run : box17503_14_gram1735_left.bind (run row17503Orientation.signs 49 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_14_gram1736_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_14_gram1736_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a0 box17503_14_gram1736_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a285 box17503_14_gram1736_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285 box17503_14_gram1736_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a29052 box17503_14_gram1736_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490a2905292a1a940409891849084 box17503_14_gram1736_run40_eq (box17503_14_gram1736_run48_eq))))))

def box17503_14_gram1736 : Tree 11 := .close 49 0x4098809490a2905292a1a940409891849084905292a140818490a940918491a2905292a140818490a940905221a0a2859285954382a093a8a285a94382a093a8a2859084a94354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_14_gram1736_checked : box17503_14_gram1736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1735_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1736_run (by decide +kernel)

private def box17503_14_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1735_right.bind (run row17503Orientation.signs 8 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251a94153a891a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1737_run0 : Option (Grid 11) := box17503_14_gram1737_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1737_run0_eq : (box17503_14_gram1735_right.bind (run row17503Orientation.signs 8 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251a94153a891a851a884a1a381a0818031)) = box17503_14_gram1737_run0 := by decide +kernel

private def box17503_14_gram1737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1737_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251))).map Grid.toRows)
private def box17503_14_gram1737_run8 : Option (Grid 11) := box17503_14_gram1737_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1737_run8_eq : (box17503_14_gram1737_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251)) = box17503_14_gram1737_run8 := by decide +kernel

private def box17503_14_gram1737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1737_run8.bind (run row17503Orientation.signs 5 0xa28582a093a8a28582a0))).map Grid.toRows)
private def box17503_14_gram1737_run16 : Option (Grid 11) := box17503_14_gram1737_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1737_run16_eq : (box17503_14_gram1737_run8.bind (run row17503Orientation.signs 5 0xa28582a093a8a28582a0)) = box17503_14_gram1737_run16 := by decide +kernel

private theorem box17503_14_gram1737_run : box17503_14_gram1735_right.bind (run row17503Orientation.signs 21 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251a94153a891a851a884a1a381a0818031) = box17503_14_gram1737_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251a94153a891a851a884a1a381a0818031 box17503_14_gram1737_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251 box17503_14_gram1737_run8_eq (box17503_14_gram1737_run16_eq))

private def box17503_14_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1737_run16 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1737_left : Option (Grid 11) := box17503_14_gram1737_leftRows.map Grid.ofRows
private theorem box17503_14_gram1737_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1737_run16 0 0 1 10 (132860030457040) false = box17503_14_gram1737_left := by decide +kernel

private def box17503_14_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1737_run16 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1737_right : Option (Grid 11) := box17503_14_gram1737_rightRows.map Grid.ofRows
private theorem box17503_14_gram1737_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1737_run16 0 0 1 10 (132860030457040) true = box17503_14_gram1737_right := by decide +kernel

private def box17503_14_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1737_left.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1738_run0 : Option (Grid 11) := box17503_14_gram1738_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1738_run0_eq : (box17503_14_gram1737_left.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a851a850a89184a94384a140a1a381a081)) = box17503_14_gram1738_run0 := by decide +kernel

private def box17503_14_gram1738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1738_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a8))).map Grid.toRows)
private def box17503_14_gram1738_run8 : Option (Grid 11) := box17503_14_gram1738_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1738_run8_eq : (box17503_14_gram1738_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a8)) = box17503_14_gram1738_run8 := by decide +kernel

private def box17503_14_gram1738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1738_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8))).map Grid.toRows)
private def box17503_14_gram1738_run16 : Option (Grid 11) := box17503_14_gram1738_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1738_run16_eq : (box17503_14_gram1738_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8)) = box17503_14_gram1738_run16 := by decide +kernel

private def box17503_14_gram1738_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1738_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381))).map Grid.toRows)
private def box17503_14_gram1738_run24 : Option (Grid 11) := box17503_14_gram1738_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1738_run24_eq : (box17503_14_gram1738_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381)) = box17503_14_gram1738_run24 := by decide +kernel

private def box17503_14_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1738_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a84098))).map Grid.toRows)
private def box17503_14_gram1738_run32 : Option (Grid 11) := box17503_14_gram1738_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1738_run32_eq : (box17503_14_gram1738_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a941a04121a09180a92095a850a84098)) = box17503_14_gram1738_run32 := by decide +kernel

private def box17503_14_gram1738_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1738_run32.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_14_gram1738_run40 : Option (Grid 11) := box17503_14_gram1738_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1738_run40_eq : (box17503_14_gram1738_run32.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_14_gram1738_run40 := by decide +kernel

private theorem box17503_14_gram1738_run : box17503_14_gram1737_left.bind (run row17503Orientation.signs 43 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a851a850a89184a94384a140a1a381a081) = box17503_14_gram1738_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a851a850a89184a94384a140a1a381a081 box17503_14_gram1738_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a8 box17503_14_gram1738_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8 box17503_14_gram1738_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381 box17503_14_gram1738_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a1a941a04121a09180a92095a850a84098 box17503_14_gram1738_run32_eq (box17503_14_gram1738_run40_eq)))))

def box17503_14_gram1738 : Tree 11 := .close 43 0x905292a190a1a941a04121a09180a92095a850a8409891849084a9435043905292a140a14381a04184904098a943905292a121a093a8a285a943504354a1438182a093a853a851a850a89184a94384a140a1a381a081
private theorem box17503_14_gram1738_checked : box17503_14_gram1738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1737_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1738_run (by decide +kernel)

private def box17503_14_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1737_right.bind (run row17503Orientation.signs 8 0x93a8a943438193a8a94384a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram1739_run0 : Option (Grid 11) := box17503_14_gram1739_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1739_run0_eq : (box17503_14_gram1737_right.bind (run row17503Orientation.signs 8 0x93a8a943438193a8a94384a154a1a381a081)) = box17503_14_gram1739_run0 := by decide +kernel

private def box17503_14_gram1739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1739_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_14_gram1739_run8 : Option (Grid 11) := box17503_14_gram1739_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1739_run8_eq : (box17503_14_gram1739_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_14_gram1739_run8 := by decide +kernel

private theorem box17503_14_gram1739_run : box17503_14_gram1737_right.bind (run row17503Orientation.signs 9 0x93a8a943438193a8a94384a154a1a381a081) = box17503_14_gram1739_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a943438193a8a94384a154a1a381a081 box17503_14_gram1739_run0_eq (box17503_14_gram1739_run8_eq)

private def box17503_14_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1739_run8 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1739_left : Option (Grid 11) := box17503_14_gram1739_leftRows.map Grid.ofRows
private theorem box17503_14_gram1739_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1739_run8 0 0 8 10 (-71218503672276) false = box17503_14_gram1739_left := by decide +kernel

private def box17503_14_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1739_run8 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1739_right : Option (Grid 11) := box17503_14_gram1739_rightRows.map Grid.ofRows
private theorem box17503_14_gram1739_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1739_run8 0 0 8 10 (-71218503672276) true = box17503_14_gram1739_right := by decide +kernel

private def box17503_14_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1739_left.bind (run row17503Orientation.signs 8 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a095a893a853a851a8a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1740_run0 : Option (Grid 11) := box17503_14_gram1740_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1740_run0_eq : (box17503_14_gram1739_left.bind (run row17503Orientation.signs 8 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a095a893a853a851a8a94384a1a381a081)) = box17503_14_gram1740_run0 := by decide +kernel

private def box17503_14_gram1740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1740_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a0))).map Grid.toRows)
private def box17503_14_gram1740_run8 : Option (Grid 11) := box17503_14_gram1740_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1740_run8_eq : (box17503_14_gram1740_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a0)) = box17503_14_gram1740_run8 := by decide +kernel

private def box17503_14_gram1740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1740_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a2512130321032a993a84298))).map Grid.toRows)
private def box17503_14_gram1740_run16 : Option (Grid 11) := box17503_14_gram1740_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1740_run16_eq : (box17503_14_gram1740_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a2512130321032a993a84298)) = box17503_14_gram1740_run16 := by decide +kernel

private def box17503_14_gram1740_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1740_run16.bind (run row17503Orientation.signs 2 0x321021a4))).map Grid.toRows)
private def box17503_14_gram1740_run24 : Option (Grid 11) := box17503_14_gram1740_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1740_run24_eq : (box17503_14_gram1740_run16.bind (run row17503Orientation.signs 2 0x321021a4)) = box17503_14_gram1740_run24 := by decide +kernel

private theorem box17503_14_gram1740_run : box17503_14_gram1739_left.bind (run row17503Orientation.signs 26 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a095a893a853a851a8a94384a1a381a081) = box17503_14_gram1740_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a095a893a853a851a8a94384a1a381a081 box17503_14_gram1740_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a0 box17503_14_gram1740_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a432544293a2512130321032a993a84298 box17503_14_gram1740_run16_eq (box17503_14_gram1740_run24_eq)))

def box17503_14_gram1740 : Tree 11 := .close 26 0x321021a432544293a2512130321032a993a842988295a2859285a94354a1438182a021a095a893a853a851a8a94384a1a381a081
private theorem box17503_14_gram1740_checked : box17503_14_gram1740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1739_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1740_run (by decide +kernel)

private def box17503_14_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1739_right.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8a2859184a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1741_run0 : Option (Grid 11) := box17503_14_gram1741_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1741_run0_eq : (box17503_14_gram1739_right.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8a2859184a94384a140a1a381a08182a0)) = box17503_14_gram1741_run0 := by decide +kernel

private def box17503_14_gram1741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1741_run0.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1741_run8 : Option (Grid 11) := box17503_14_gram1741_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1741_run8_eq : (box17503_14_gram1741_run0.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8)) = box17503_14_gram1741_run8 := by decide +kernel

private def box17503_14_gram1741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1741_run8.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285905292a1))).map Grid.toRows)
private def box17503_14_gram1741_run16 : Option (Grid 11) := box17503_14_gram1741_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1741_run16_eq : (box17503_14_gram1741_run8.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285905292a1)) = box17503_14_gram1741_run16 := by decide +kernel

private def box17503_14_gram1741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1741_run16.bind (run row17503Orientation.signs 2 0x84208410))).map Grid.toRows)
private def box17503_14_gram1741_run24 : Option (Grid 11) := box17503_14_gram1741_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1741_run24_eq : (box17503_14_gram1741_run16.bind (run row17503Orientation.signs 2 0x84208410)) = box17503_14_gram1741_run24 := by decide +kernel

private theorem box17503_14_gram1741_run : box17503_14_gram1739_right.bind (run row17503Orientation.signs 26 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8a2859184a94384a140a1a381a08182a0) = box17503_14_gram1741_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8a2859184a94384a140a1a381a08182a0 box17503_14_gram1741_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8 box17503_14_gram1741_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8420841082a9429840988295a2859285905292a1 box17503_14_gram1741_run16_eq (box17503_14_gram1741_run24_eq)))

def box17503_14_gram1741 : Tree 11 := .close 26 0x8420841082a9429840988295a2859285905292a1a251425182a021a095a891a851a850a8a2859184a94384a140a1a381a08182a0
private theorem box17503_14_gram1741_checked : box17503_14_gram1741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1739_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1741_run (by decide +kernel)

def box17503_14_gram1739 : Tree 11 := .split 9 0x93a8a943438193a8a94384a154a1a381a081 8 10 (-71218503672276) box17503_14_gram1740 box17503_14_gram1741
private theorem box17503_14_gram1739_checked : box17503_14_gram1739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1737_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1739_run box17503_14_gram1739_left_eq box17503_14_gram1739_right_eq box17503_14_gram1740_checked box17503_14_gram1741_checked

def box17503_14_gram1737 : Tree 11 := .split 21 0xa28582a093a8a28582a0a28582a0a28582a0954354a14381a251a94153a891a851a884a1a381a0818031 1 10 (132860030457040) box17503_14_gram1738 box17503_14_gram1739
private theorem box17503_14_gram1737_checked : box17503_14_gram1737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1735_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1737_run box17503_14_gram1737_left_eq box17503_14_gram1737_right_eq box17503_14_gram1738_checked box17503_14_gram1739_checked

def box17503_14_gram1735 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (164730420639040) box17503_14_gram1736 box17503_14_gram1737
private theorem box17503_14_gram1735_checked : box17503_14_gram1735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1734_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1735_run box17503_14_gram1735_left_eq box17503_14_gram1735_right_eq box17503_14_gram1736_checked box17503_14_gram1737_checked

private theorem box17503_14_gram1742_run : box17503_14_gram1734_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1734_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1734_right

private def box17503_14_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1734_right 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1742_left : Option (Grid 11) := box17503_14_gram1742_leftRows.map Grid.ofRows
private theorem box17503_14_gram1742_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1734_right 0 0 1 8 (164730420639040) false = box17503_14_gram1742_left := by decide +kernel

private def box17503_14_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1734_right 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1742_right : Option (Grid 11) := box17503_14_gram1742_rightRows.map Grid.ofRows
private theorem box17503_14_gram1742_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1734_right 0 0 1 8 (164730420639040) true = box17503_14_gram1742_right := by decide +kernel

private def box17503_14_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1742_left.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1743_run0 : Option (Grid 11) := box17503_14_gram1743_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1743_run0_eq : (box17503_14_gram1742_left.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a851a850a8918484a1a3819381a0818031)) = box17503_14_gram1743_run0 := by decide +kernel

private def box17503_14_gram1743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1743_run0.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a8))).map Grid.toRows)
private def box17503_14_gram1743_run8 : Option (Grid 11) := box17503_14_gram1743_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1743_run8_eq : (box17503_14_gram1743_run0.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a8)) = box17503_14_gram1743_run8 := by decide +kernel

private def box17503_14_gram1743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1743_run8.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1))).map Grid.toRows)
private def box17503_14_gram1743_run16 : Option (Grid 11) := box17503_14_gram1743_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1743_run16_eq : (box17503_14_gram1743_run8.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1)) = box17503_14_gram1743_run16 := by decide +kernel

private def box17503_14_gram1743_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1743_run16.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a2859285))).map Grid.toRows)
private def box17503_14_gram1743_run24 : Option (Grid 11) := box17503_14_gram1743_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1743_run24_eq : (box17503_14_gram1743_run16.bind (run row17503Orientation.signs 8 0x809490a2a94092a840989052a940a2859285905282a0a2859285)) = box17503_14_gram1743_run24 := by decide +kernel

private def box17503_14_gram1743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1743_run24.bind (run row17503Orientation.signs 5 0x809490a2a94092a84098))).map Grid.toRows)
private def box17503_14_gram1743_run32 : Option (Grid 11) := box17503_14_gram1743_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1743_run32_eq : (box17503_14_gram1743_run24.bind (run row17503Orientation.signs 5 0x809490a2a94092a84098)) = box17503_14_gram1743_run32 := by decide +kernel

private theorem box17503_14_gram1743_run : box17503_14_gram1742_left.bind (run row17503Orientation.signs 37 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a851a850a8918484a1a3819381a0818031) = box17503_14_gram1743_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a851a850a8918484a1a3819381a0818031 box17503_14_gram1743_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a8 box17503_14_gram1743_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1 box17503_14_gram1743_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a94092a840989052a940a2859285905282a0a2859285 box17503_14_gram1743_run24_eq (box17503_14_gram1743_run32_eq))))

def box17503_14_gram1743 : Tree 11 := .close 37 0x809490a2a94092a840989052a940a2859285905282a0a28592859543938182a0a285918382a0908454a1a981938143814081a2519031215053a851a850a8918484a1a3819381a0818031
private theorem box17503_14_gram1743_checked : box17503_14_gram1743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1742_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1743_run (by decide +kernel)

private def box17503_14_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1742_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram1744_run0 : Option (Grid 11) := box17503_14_gram1744_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1744_run0_eq : (box17503_14_gram1742_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a8918484a1a0818031)) = box17503_14_gram1744_run0 := by decide +kernel

private def box17503_14_gram1744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1744_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a09381))).map Grid.toRows)
private def box17503_14_gram1744_run8 : Option (Grid 11) := box17503_14_gram1744_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1744_run8_eq : (box17503_14_gram1744_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a09381)) = box17503_14_gram1744_run8 := by decide +kernel

private def box17503_14_gram1744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1744_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1744_run16 : Option (Grid 11) := box17503_14_gram1744_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1744_run16_eq : (box17503_14_gram1744_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1744_run16 := by decide +kernel

private theorem box17503_14_gram1744_run : box17503_14_gram1742_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a8918484a1a0818031) = box17503_14_gram1744_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a8918484a1a0818031 box17503_14_gram1744_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a09381 box17503_14_gram1744_run8_eq (box17503_14_gram1744_run16_eq))

private def box17503_14_gram1744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1744_run16 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1744_left : Option (Grid 11) := box17503_14_gram1744_leftRows.map Grid.ofRows
private theorem box17503_14_gram1744_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1744_run16 0 0 1 10 (132860030457040) false = box17503_14_gram1744_left := by decide +kernel

private def box17503_14_gram1744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1744_run16 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1744_right : Option (Grid 11) := box17503_14_gram1744_rightRows.map Grid.ofRows
private theorem box17503_14_gram1744_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1744_run16 0 0 1 10 (132860030457040) true = box17503_14_gram1744_right := by decide +kernel

private def box17503_14_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1744_left.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1745_run0 : Option (Grid 11) := box17503_14_gram1745_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1745_run0_eq : (box17503_14_gram1744_left.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081)) = box17503_14_gram1745_run0 := by decide +kernel

private def box17503_14_gram1745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1745_run0.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381438182a0))).map Grid.toRows)
private def box17503_14_gram1745_run8 : Option (Grid 11) := box17503_14_gram1745_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1745_run8_eq : (box17503_14_gram1745_run0.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381438182a0)) = box17503_14_gram1745_run8 := by decide +kernel

private def box17503_14_gram1745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1745_run8.bind (run row17503Orientation.signs 3 0x4098905295a8))).map Grid.toRows)
private def box17503_14_gram1745_run16 : Option (Grid 11) := box17503_14_gram1745_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1745_run16_eq : (box17503_14_gram1745_run8.bind (run row17503Orientation.signs 3 0x4098905295a8)) = box17503_14_gram1745_run16 := by decide +kernel

private theorem box17503_14_gram1745_run : box17503_14_gram1744_left.bind (run row17503Orientation.signs 19 0x4098905295a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081) = box17503_14_gram1745_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4098905295a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081 box17503_14_gram1745_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4098905295a89285a943954354a1a9819381438182a0 box17503_14_gram1745_run8_eq (box17503_14_gram1745_run16_eq))

def box17503_14_gram1745 : Tree 11 := .close 19 0x4098905295a89285a943954354a1a9819381438182a053a851a850a8918484a140a1a381a081
private theorem box17503_14_gram1745_checked : box17503_14_gram1745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1744_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1745_run (by decide +kernel)

private def box17503_14_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1744_right.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1746_run0 : Option (Grid 11) := box17503_14_gram1746_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1746_run0_eq : (box17503_14_gram1744_right.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941)) = box17503_14_gram1746_run0 := by decide +kernel

private def box17503_14_gram1746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1746_run0.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a8))).map Grid.toRows)
private def box17503_14_gram1746_run8 : Option (Grid 11) := box17503_14_gram1746_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1746_run8_eq : (box17503_14_gram1746_run0.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a8)) = box17503_14_gram1746_run8 := by decide +kernel

private def box17503_14_gram1746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1746_run8.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram1746_run16 : Option (Grid 11) := box17503_14_gram1746_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1746_run16_eq : (box17503_14_gram1746_run8.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram1746_run16 := by decide +kernel

private theorem box17503_14_gram1746_run : box17503_14_gram1744_right.bind (run row17503Orientation.signs 17 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941) = box17503_14_gram1746_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941 box17503_14_gram1746_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa041409890529285954354a1438182a093a8 box17503_14_gram1746_run8_eq (box17503_14_gram1746_run16_eq))

def box17503_14_gram1746 : Tree 11 := .close 17 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941
private theorem box17503_14_gram1746_checked : box17503_14_gram1746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1744_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1746_run (by decide +kernel)

def box17503_14_gram1744 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a093814381a25191a851a8918484a1a0818031 1 10 (132860030457040) box17503_14_gram1745 box17503_14_gram1746
private theorem box17503_14_gram1744_checked : box17503_14_gram1744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1742_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1744_run box17503_14_gram1744_left_eq box17503_14_gram1744_right_eq box17503_14_gram1745_checked box17503_14_gram1746_checked

def box17503_14_gram1742 : Tree 11 := .split 0 0x0 1 8 (164730420639040) box17503_14_gram1743 box17503_14_gram1744
private theorem box17503_14_gram1742_checked : box17503_14_gram1742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1734_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1742_run box17503_14_gram1742_left_eq box17503_14_gram1742_right_eq box17503_14_gram1743_checked box17503_14_gram1744_checked

def box17503_14_gram1734 : Tree 11 := .split 0 0x0 8 10 (-65054350993799) box17503_14_gram1735 box17503_14_gram1742
theorem box17503_14_gram1734_checked : box17503_14_gram1734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1733_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1734_run box17503_14_gram1734_left_eq box17503_14_gram1734_right_eq box17503_14_gram1735_checked box17503_14_gram1742_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
