module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1233_run : box17503_9_gram1232_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1232_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1232_left

private def box17503_9_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1232_left 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1233_left : Option (Grid 11) := box17503_9_gram1233_leftRows.map Grid.ofRows
private theorem box17503_9_gram1233_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1232_left 0 0 1 10 (135645544046627) false = box17503_9_gram1233_left := by decide +kernel

private def box17503_9_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1232_left 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1233_right : Option (Grid 11) := box17503_9_gram1233_rightRows.map Grid.ofRows
private theorem box17503_9_gram1233_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1232_left 0 0 1 10 (135645544046627) true = box17503_9_gram1233_right := by decide +kernel

private theorem box17503_9_gram1234_run : box17503_9_gram1233_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1233_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1233_left

private def box17503_9_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1233_left 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1234_left : Option (Grid 11) := box17503_9_gram1234_leftRows.map Grid.ofRows
private theorem box17503_9_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1233_left 0 0 8 10 (-60200535394216) false = box17503_9_gram1234_left := by decide +kernel

private def box17503_9_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1233_left 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1234_right : Option (Grid 11) := box17503_9_gram1234_rightRows.map Grid.ofRows
private theorem box17503_9_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1233_left 0 0 8 10 (-60200535394216) true = box17503_9_gram1234_right := by decide +kernel

private def box17503_9_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1234_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_9_gram1235_run0 : Option (Grid 11) := box17503_9_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1235_run0_eq : (box17503_9_gram1234_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_9_gram1235_run0 := by decide +kernel

private theorem box17503_9_gram1235_run : box17503_9_gram1234_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_9_gram1235_run0 :=
  box17503_9_gram1235_run0_eq

private def box17503_9_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1235_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1235_left : Option (Grid 11) := box17503_9_gram1235_leftRows.map Grid.ofRows
private theorem box17503_9_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1235_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1235_left := by decide +kernel

private def box17503_9_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1235_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1235_right : Option (Grid 11) := box17503_9_gram1235_rightRows.map Grid.ofRows
private theorem box17503_9_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1235_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1235_right := by decide +kernel

private def box17503_9_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1235_left.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a251215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1236_run0 : Option (Grid 11) := box17503_9_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1236_run0_eq : (box17503_9_gram1235_left.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a251215053a851a850a89184918384a1a3819381a0818031)) = box17503_9_gram1236_run0 := by decide +kernel

private def box17503_9_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1236_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a251215053a851a8))).map Grid.toRows)
private def box17503_9_gram1236_run8 : Option (Grid 11) := box17503_9_gram1236_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1236_run8_eq : (box17503_9_gram1236_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0954354a1938143814081a251215053a851a8)) = box17503_9_gram1236_run8 := by decide +kernel

private def box17503_9_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1236_run8.bind (run row17503Orientation.signs 5 0x80949052928582a09543))).map Grid.toRows)
private def box17503_9_gram1236_run16 : Option (Grid 11) := box17503_9_gram1236_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1236_run16_eq : (box17503_9_gram1236_run8.bind (run row17503Orientation.signs 5 0x80949052928582a09543)) = box17503_9_gram1236_run16 := by decide +kernel

private theorem box17503_9_gram1236_run : box17503_9_gram1235_left.bind (run row17503Orientation.signs 21 0x80949052928582a0954354a1938143814081a251215053a851a850a89184918384a1a3819381a0818031) = box17503_9_gram1236_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80949052928582a0954354a1938143814081a251215053a851a850a89184918384a1a3819381a0818031 box17503_9_gram1236_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80949052928582a0954354a1938143814081a251215053a851a8 box17503_9_gram1236_run8_eq (box17503_9_gram1236_run16_eq))

def box17503_9_gram1236 : Tree 11 := .close 21 0x80949052928582a0954354a1938143814081a251215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_9_gram1236_checked : box17503_9_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1235_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1236_run (by decide +kernel)

private def box17503_9_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1235_right.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a890a4918484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1237_run0 : Option (Grid 11) := box17503_9_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1237_run0_eq : (box17503_9_gram1235_right.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a890a4918484a140a1a981a381a0818031)) = box17503_9_gram1237_run0 := by decide +kernel

private def box17503_9_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1237_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram1237_run8 : Option (Grid 11) := box17503_9_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1237_run8_eq : (box17503_9_gram1237_run0.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a8)) = box17503_9_gram1237_run8 := by decide +kernel

private def box17503_9_gram1237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1237_run8.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a981))).map Grid.toRows)
private def box17503_9_gram1237_run16 : Option (Grid 11) := box17503_9_gram1237_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1237_run16_eq : (box17503_9_gram1237_run8.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a981)) = box17503_9_gram1237_run16 := by decide +kernel

private def box17503_9_gram1237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1237_run16.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052))).map Grid.toRows)
private def box17503_9_gram1237_run24 : Option (Grid 11) := box17503_9_gram1237_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1237_run24_eq : (box17503_9_gram1237_run16.bind (run row17503Orientation.signs 8 0x908490a2905292a1a04121a08490a980a9404098a2859052)) = box17503_9_gram1237_run24 := by decide +kernel

private def box17503_9_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1237_run24.bind (run row17503Orientation.signs 4 0x908490a2905292a1))).map Grid.toRows)
private def box17503_9_gram1237_run32 : Option (Grid 11) := box17503_9_gram1237_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1237_run32_eq : (box17503_9_gram1237_run24.bind (run row17503Orientation.signs 4 0x908490a2905292a1)) = box17503_9_gram1237_run32 := by decide +kernel

private theorem box17503_9_gram1237_run : box17503_9_gram1235_right.bind (run row17503Orientation.signs 36 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a890a4918484a140a1a981a381a0818031) = box17503_9_gram1237_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a890a4918484a140a1a981a381a0818031 box17503_9_gram1237_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a8 box17503_9_gram1237_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a981 box17503_9_gram1237_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a2905292a1a04121a08490a980a9404098a2859052 box17503_9_gram1237_run24_eq (box17503_9_gram1237_run32_eq))))

def box17503_9_gram1237 : Tree 11 := .close 36 0x908490a2905292a1a04121a08490a980a9404098a2859052928582a0a2859084954354a190a1a98193814381408182a053a891a851a850a890a4918484a140a1a981a381a0818031
private theorem box17503_9_gram1237_checked : box17503_9_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1235_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1237_run (by decide +kernel)

def box17503_9_gram1235 : Tree 11 := .split 2 0xa25151a8 1 8 (161932018082701) box17503_9_gram1236 box17503_9_gram1237
private theorem box17503_9_gram1235_checked : box17503_9_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1234_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1235_run box17503_9_gram1235_left_eq box17503_9_gram1235_right_eq box17503_9_gram1236_checked box17503_9_gram1237_checked

private def box17503_9_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1234_right.bind (run row17503Orientation.signs 7 0x90414081a25151a884a140a1a081))).map Grid.toRows)
private def box17503_9_gram1238_run0 : Option (Grid 11) := box17503_9_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1238_run0_eq : (box17503_9_gram1234_right.bind (run row17503Orientation.signs 7 0x90414081a25151a884a140a1a081)) = box17503_9_gram1238_run0 := by decide +kernel

private theorem box17503_9_gram1238_run : box17503_9_gram1234_right.bind (run row17503Orientation.signs 7 0x90414081a25151a884a140a1a081) = box17503_9_gram1238_run0 :=
  box17503_9_gram1238_run0_eq

private def box17503_9_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1238_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1238_left : Option (Grid 11) := box17503_9_gram1238_leftRows.map Grid.ofRows
private theorem box17503_9_gram1238_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1238_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1238_left := by decide +kernel

private def box17503_9_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1238_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1238_right : Option (Grid 11) := box17503_9_gram1238_rightRows.map Grid.ofRows
private theorem box17503_9_gram1238_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1238_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1238_right := by decide +kernel

private def box17503_9_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1238_left.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a8918487a3918384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_9_gram1239_run0 : Option (Grid 11) := box17503_9_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1239_run0_eq : (box17503_9_gram1238_left.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a8918487a3918384a1a3819381a08140818031)) = box17503_9_gram1239_run0 := by decide +kernel

private def box17503_9_gram1239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1239_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a89184))).map Grid.toRows)
private def box17503_9_gram1239_run8 : Option (Grid 11) := box17503_9_gram1239_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1239_run8_eq : (box17503_9_gram1239_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a89184)) = box17503_9_gram1239_run8 := by decide +kernel

private def box17503_9_gram1239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1239_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a1))).map Grid.toRows)
private def box17503_9_gram1239_run16 : Option (Grid 11) := box17503_9_gram1239_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1239_run16_eq : (box17503_9_gram1239_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a1)) = box17503_9_gram1239_run16 := by decide +kernel

private def box17503_9_gram1239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1239_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a0))).map Grid.toRows)
private def box17503_9_gram1239_run24 : Option (Grid 11) := box17503_9_gram1239_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1239_run24_eq : (box17503_9_gram1239_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a0)) = box17503_9_gram1239_run24 := by decide +kernel

private def box17503_9_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1239_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052))).map Grid.toRows)
private def box17503_9_gram1239_run32 : Option (Grid 11) := box17503_9_gram1239_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1239_run32_eq : (box17503_9_gram1239_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052)) = box17503_9_gram1239_run32 := by decide +kernel

private def box17503_9_gram1239_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1239_run32.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a7))).map Grid.toRows)
private def box17503_9_gram1239_run40 : Option (Grid 11) := box17503_9_gram1239_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1239_run40_eq : (box17503_9_gram1239_run32.bind (run row17503Orientation.signs 8 0x905292a190a1a041a940a920409821a7)) = box17503_9_gram1239_run40 := by decide +kernel

private theorem box17503_9_gram1239_run : box17503_9_gram1238_left.bind (run row17503Orientation.signs 48 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a8918487a3918384a1a3819381a08140818031) = box17503_9_gram1239_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a8918487a3918384a1a3819381a08140818031 box17503_9_gram1239_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a89184 box17503_9_gram1239_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a1 box17503_9_gram1239_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a0 box17503_9_gram1239_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052 box17503_9_gram1239_run32_eq (box17503_9_gram1239_run40_eq)))))

def box17503_9_gram1239 : Tree 11 := .close 48 0x905292a190a1a041a940a920409821a772969276a28592859084954397629052a981978193814081725184a082a021a07296a28592859183954387a175a154a19381438182a075a853a851a850a8918487a3918384a1a3819381a08140818031
private theorem box17503_9_gram1239_checked : box17503_9_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1238_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1239_run (by decide +kernel)

private def box17503_9_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1238_right.bind (run row17503Orientation.signs 8 0x4098809490529285954382a0a28554a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1240_run0 : Option (Grid 11) := box17503_9_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1240_run0_eq : (box17503_9_gram1238_right.bind (run row17503Orientation.signs 8 0x4098809490529285954382a0a28554a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_9_gram1240_run0 := by decide +kernel

private def box17503_9_gram1240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1240_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954382a0a28554a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_9_gram1240_run8 : Option (Grid 11) := box17503_9_gram1240_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1240_run8_eq : (box17503_9_gram1240_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954382a0a28554a193814381408182a053a851a8)) = box17503_9_gram1240_run8 := by decide +kernel

private def box17503_9_gram1240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1240_run8.bind (run row17503Orientation.signs 6 0x4098809490529285954382a0))).map Grid.toRows)
private def box17503_9_gram1240_run16 : Option (Grid 11) := box17503_9_gram1240_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1240_run16_eq : (box17503_9_gram1240_run8.bind (run row17503Orientation.signs 6 0x4098809490529285954382a0)) = box17503_9_gram1240_run16 := by decide +kernel

private theorem box17503_9_gram1240_run : box17503_9_gram1238_right.bind (run row17503Orientation.signs 22 0x4098809490529285954382a0a28554a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_9_gram1240_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x4098809490529285954382a0a28554a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_9_gram1240_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x4098809490529285954382a0a28554a193814381408182a053a851a8 box17503_9_gram1240_run8_eq (box17503_9_gram1240_run16_eq))

def box17503_9_gram1240 : Tree 11 := .close 22 0x4098809490529285954382a0a28554a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_9_gram1240_checked : box17503_9_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1238_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1240_run (by decide +kernel)

def box17503_9_gram1238 : Tree 11 := .split 7 0x90414081a25151a884a140a1a081 1 8 (161932018082701) box17503_9_gram1239 box17503_9_gram1240
private theorem box17503_9_gram1238_checked : box17503_9_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1234_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1238_run box17503_9_gram1238_left_eq box17503_9_gram1238_right_eq box17503_9_gram1239_checked box17503_9_gram1240_checked

def box17503_9_gram1234 : Tree 11 := .split 0 0x0 8 10 (-60200535394216) box17503_9_gram1235 box17503_9_gram1238
private theorem box17503_9_gram1234_checked : box17503_9_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1233_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1234_run box17503_9_gram1234_left_eq box17503_9_gram1234_right_eq box17503_9_gram1235_checked box17503_9_gram1238_checked

private def box17503_9_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1233_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_9_gram1241_run0 : Option (Grid 11) := box17503_9_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1241_run0_eq : (box17503_9_gram1233_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_9_gram1241_run0 := by decide +kernel

private theorem box17503_9_gram1241_run : box17503_9_gram1233_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_9_gram1241_run0 :=
  box17503_9_gram1241_run0_eq

private def box17503_9_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1241_run0 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1241_left : Option (Grid 11) := box17503_9_gram1241_leftRows.map Grid.ofRows
private theorem box17503_9_gram1241_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1241_run0 0 0 8 10 (-60200535394216) false = box17503_9_gram1241_left := by decide +kernel

private def box17503_9_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1241_run0 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1241_right : Option (Grid 11) := box17503_9_gram1241_rightRows.map Grid.ofRows
private theorem box17503_9_gram1241_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1241_run0 0 0 8 10 (-60200535394216) true = box17503_9_gram1241_right := by decide +kernel

private def box17503_9_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1241_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1))).map Grid.toRows)
private def box17503_9_gram1242_run0 : Option (Grid 11) := box17503_9_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1242_run0_eq : (box17503_9_gram1241_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1)) = box17503_9_gram1242_run0 := by decide +kernel

private theorem box17503_9_gram1242_run : box17503_9_gram1241_left.bind (run row17503Orientation.signs 6 0x90319381a25191a851a884a1) = box17503_9_gram1242_run0 :=
  box17503_9_gram1242_run0_eq

private def box17503_9_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1242_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1242_left : Option (Grid 11) := box17503_9_gram1242_leftRows.map Grid.ofRows
private theorem box17503_9_gram1242_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1242_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1242_left := by decide +kernel

private def box17503_9_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1242_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1242_right : Option (Grid 11) := box17503_9_gram1242_rightRows.map Grid.ofRows
private theorem box17503_9_gram1242_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1242_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1242_right := by decide +kernel

private def box17503_9_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1242_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1243_run0 : Option (Grid 11) := box17503_9_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1243_run0_eq : (box17503_9_gram1242_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_9_gram1243_run0 := by decide +kernel

private def box17503_9_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1243_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_9_gram1243_run8 : Option (Grid 11) := box17503_9_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1243_run8_eq : (box17503_9_gram1243_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a0)) = box17503_9_gram1243_run8 := by decide +kernel

private def box17503_9_gram1243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1243_run8.bind (run row17503Orientation.signs 7 0x809490a29052a2859285a94382a0))).map Grid.toRows)
private def box17503_9_gram1243_run16 : Option (Grid 11) := box17503_9_gram1243_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1243_run16_eq : (box17503_9_gram1243_run8.bind (run row17503Orientation.signs 7 0x809490a29052a2859285a94382a0)) = box17503_9_gram1243_run16 := by decide +kernel

private theorem box17503_9_gram1243_run : box17503_9_gram1242_left.bind (run row17503Orientation.signs 23 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_9_gram1243_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_9_gram1243_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a0 box17503_9_gram1243_run8_eq (box17503_9_gram1243_run16_eq))

def box17503_9_gram1243 : Tree 11 := .close 23 0x809490a29052a2859285a94382a0a285954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_9_gram1243_checked : box17503_9_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1242_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1243_run (by decide +kernel)

private def box17503_9_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1242_right.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1244_run0 : Option (Grid 11) := box17503_9_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run0_eq : (box17503_9_gram1242_right.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031)) = box17503_9_gram1244_run0 := by decide +kernel

private def box17503_9_gram1244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1244_run0.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a943))).map Grid.toRows)
private def box17503_9_gram1244_run8 : Option (Grid 11) := box17503_9_gram1244_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run8_eq : (box17503_9_gram1244_run0.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a943)) = box17503_9_gram1244_run8 := by decide +kernel

private def box17503_9_gram1244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1244_run8.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943))).map Grid.toRows)
private def box17503_9_gram1244_run16 : Option (Grid 11) := box17503_9_gram1244_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run16_eq : (box17503_9_gram1244_run8.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943)) = box17503_9_gram1244_run16 := by decide +kernel

private def box17503_9_gram1244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1244_run16.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8))).map Grid.toRows)
private def box17503_9_gram1244_run24 : Option (Grid 11) := box17503_9_gram1244_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run24_eq : (box17503_9_gram1244_run16.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8)) = box17503_9_gram1244_run24 := by decide +kernel

private def box17503_9_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1244_run24.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081))).map Grid.toRows)
private def box17503_9_gram1244_run32 : Option (Grid 11) := box17503_9_gram1244_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run32_eq : (box17503_9_gram1244_run24.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081)) = box17503_9_gram1244_run32 := by decide +kernel

private def box17503_9_gram1244_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1244_run32.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a9))).map Grid.toRows)
private def box17503_9_gram1244_run40 : Option (Grid 11) := box17503_9_gram1244_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run40_eq : (box17503_9_gram1244_run32.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a9)) = box17503_9_gram1244_run40 := by decide +kernel

private def box17503_9_gram1244_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1244_run40.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251))).map Grid.toRows)
private def box17503_9_gram1244_run48 : Option (Grid 11) := box17503_9_gram1244_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run48_eq : (box17503_9_gram1244_run40.bind (run row17503Orientation.signs 8 0x8490842082a9429840988295905292a142a140a14251)) = box17503_9_gram1244_run48 := by decide +kernel

private def box17503_9_gram1244_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1244_run48.bind (run row17503Orientation.signs 3 0x8490842082a9))).map Grid.toRows)
private def box17503_9_gram1244_run56 : Option (Grid 11) := box17503_9_gram1244_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1244_run56_eq : (box17503_9_gram1244_run48.bind (run row17503Orientation.signs 3 0x8490842082a9)) = box17503_9_gram1244_run56 := by decide +kernel

private theorem box17503_9_gram1244_run : box17503_9_gram1242_right.bind (run row17503Orientation.signs 59 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031) = box17503_9_gram1244_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031 box17503_9_gram1244_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a943 box17503_9_gram1244_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943 box17503_9_gram1244_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8 box17503_9_gram1244_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081 box17503_9_gram1244_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a9 box17503_9_gram1244_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x8490842082a9429840988295905292a142a140a14251 box17503_9_gram1244_run48_eq (box17503_9_gram1244_run56_eq)))))))

def box17503_9_gram1244 : Tree 11 := .close 59 0x8490842082a9429840988295905292a142a140a14251a941a0418490918091302130321032a995a893a890a84098a943905243814081849093a8a2859285905282a021a095a8a2859285a94382a095a893a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031
private theorem box17503_9_gram1244_checked : box17503_9_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1242_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1244_run (by decide +kernel)

def box17503_9_gram1242 : Tree 11 := .split 6 0x90319381a25191a851a884a1 1 8 (161932018082701) box17503_9_gram1243 box17503_9_gram1244
private theorem box17503_9_gram1242_checked : box17503_9_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1241_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1242_run box17503_9_gram1242_left_eq box17503_9_gram1242_right_eq box17503_9_gram1243_checked box17503_9_gram1244_checked

private def box17503_9_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1241_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_9_gram1245_run0 : Option (Grid 11) := box17503_9_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1245_run0_eq : (box17503_9_gram1241_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_9_gram1245_run0 := by decide +kernel

private theorem box17503_9_gram1245_run : box17503_9_gram1241_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_9_gram1245_run0 :=
  box17503_9_gram1245_run0_eq

private def box17503_9_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1245_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1245_left : Option (Grid 11) := box17503_9_gram1245_leftRows.map Grid.ofRows
private theorem box17503_9_gram1245_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1245_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1245_left := by decide +kernel

private def box17503_9_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1245_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1245_right : Option (Grid 11) := box17503_9_gram1245_rightRows.map Grid.ofRows
private theorem box17503_9_gram1245_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1245_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1245_right := by decide +kernel

private def box17503_9_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1245_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1246_run0 : Option (Grid 11) := box17503_9_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1246_run0_eq : (box17503_9_gram1245_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_9_gram1246_run0 := by decide +kernel

private def box17503_9_gram1246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1246_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a0))).map Grid.toRows)
private def box17503_9_gram1246_run8 : Option (Grid 11) := box17503_9_gram1246_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1246_run8_eq : (box17503_9_gram1246_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a193814381408182a0)) = box17503_9_gram1246_run8 := by decide +kernel

private def box17503_9_gram1246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1246_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_9_gram1246_run16 : Option (Grid 11) := box17503_9_gram1246_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1246_run16_eq : (box17503_9_gram1246_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_9_gram1246_run16 := by decide +kernel

private theorem box17503_9_gram1246_run : box17503_9_gram1245_left.bind (run row17503Orientation.signs 19 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_9_gram1246_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_9_gram1246_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052928582a0a285954354a193814381408182a0 box17503_9_gram1246_run8_eq (box17503_9_gram1246_run16_eq))

def box17503_9_gram1246 : Tree 11 := .close 19 0x80949052928582a0a285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_9_gram1246_checked : box17503_9_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1245_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1246_run (by decide +kernel)

private def box17503_9_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1245_right.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1247_run0 : Option (Grid 11) := box17503_9_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1247_run0_eq : (box17503_9_gram1245_right.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031)) = box17503_9_gram1247_run0 := by decide +kernel

private def box17503_9_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1247_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a8))).map Grid.toRows)
private def box17503_9_gram1247_run8 : Option (Grid 11) := box17503_9_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1247_run8_eq : (box17503_9_gram1247_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a8)) = box17503_9_gram1247_run8 := by decide +kernel

private def box17503_9_gram1247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1247_run8.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943))).map Grid.toRows)
private def box17503_9_gram1247_run16 : Option (Grid 11) := box17503_9_gram1247_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1247_run16_eq : (box17503_9_gram1247_run8.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943)) = box17503_9_gram1247_run16 := by decide +kernel

private theorem box17503_9_gram1247_run : box17503_9_gram1245_right.bind (run row17503Orientation.signs 24 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031) = box17503_9_gram1247_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031 box17503_9_gram1247_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a8 box17503_9_gram1247_run8_eq (box17503_9_gram1247_run16_eq))

def box17503_9_gram1247 : Tree 11 := .close 24 0x841040989052928582a095a8a285a943954354a1938143814081a94182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_9_gram1247_checked : box17503_9_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1245_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1247_run (by decide +kernel)

def box17503_9_gram1245 : Tree 11 := .split 2 0xa25151a8 1 8 (161932018082701) box17503_9_gram1246 box17503_9_gram1247
private theorem box17503_9_gram1245_checked : box17503_9_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1241_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1245_run box17503_9_gram1245_left_eq box17503_9_gram1245_right_eq box17503_9_gram1246_checked box17503_9_gram1247_checked

def box17503_9_gram1241 : Tree 11 := .split 1 0x91a4 8 10 (-60200535394216) box17503_9_gram1242 box17503_9_gram1245
private theorem box17503_9_gram1241_checked : box17503_9_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1233_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1241_run box17503_9_gram1241_left_eq box17503_9_gram1241_right_eq box17503_9_gram1242_checked box17503_9_gram1245_checked

def box17503_9_gram1233 : Tree 11 := .split 0 0x0 1 10 (135645544046627) box17503_9_gram1234 box17503_9_gram1241
theorem box17503_9_gram1233_checked : box17503_9_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1232_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1233_run box17503_9_gram1233_left_eq box17503_9_gram1233_right_eq box17503_9_gram1234_checked box17503_9_gram1241_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
