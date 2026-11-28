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
private def box17503_10_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1806_left.bind (run row17503Orientation.signs 2 0x51a451a8))).map Grid.toRows)
private def box17503_10_gram1807_run0 : Option (Grid 11) := box17503_10_gram1807_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1807_run0_eq : (box17503_10_gram1806_left.bind (run row17503Orientation.signs 2 0x51a451a8)) = box17503_10_gram1807_run0 := by decide +kernel

private theorem box17503_10_gram1807_run : box17503_10_gram1806_left.bind (run row17503Orientation.signs 2 0x51a451a8) = box17503_10_gram1807_run0 :=
  box17503_10_gram1807_run0_eq

private def box17503_10_gram1807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1807_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1807_left : Option (Grid 11) := box17503_10_gram1807_leftRows.map Grid.ofRows
private theorem box17503_10_gram1807_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1807_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1807_left := by decide +kernel

private def box17503_10_gram1807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1807_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1807_right : Option (Grid 11) := box17503_10_gram1807_rightRows.map Grid.ofRows
private theorem box17503_10_gram1807_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1807_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1807_right := by decide +kernel

private def box17503_10_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1807_left.bind (run row17503Orientation.signs 5 0x904184a591a454a140a1))).map Grid.toRows)
private def box17503_10_gram1808_run0 : Option (Grid 11) := box17503_10_gram1808_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1808_run0_eq : (box17503_10_gram1807_left.bind (run row17503Orientation.signs 5 0x904184a591a454a140a1)) = box17503_10_gram1808_run0 := by decide +kernel

private theorem box17503_10_gram1808_run : box17503_10_gram1807_left.bind (run row17503Orientation.signs 5 0x904184a591a454a140a1) = box17503_10_gram1808_run0 :=
  box17503_10_gram1808_run0_eq

private def box17503_10_gram1808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1808_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1808_left : Option (Grid 11) := box17503_10_gram1808_leftRows.map Grid.ofRows
private theorem box17503_10_gram1808_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1808_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1808_left := by decide +kernel

private def box17503_10_gram1808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1808_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1808_right : Option (Grid 11) := box17503_10_gram1808_rightRows.map Grid.ofRows
private theorem box17503_10_gram1808_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1808_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1808_right := by decide +kernel

private def box17503_10_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1808_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_10_gram1809_run0 : Option (Grid 11) := box17503_10_gram1809_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1809_run0_eq : (box17503_10_gram1808_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_10_gram1809_run0 := by decide +kernel

private theorem box17503_10_gram1809_run : box17503_10_gram1808_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_10_gram1809_run0 :=
  box17503_10_gram1809_run0_eq

private def box17503_10_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1809_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1809_left : Option (Grid 11) := box17503_10_gram1809_leftRows.map Grid.ofRows
private theorem box17503_10_gram1809_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1809_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1809_left := by decide +kernel

private def box17503_10_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1809_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1809_right : Option (Grid 11) := box17503_10_gram1809_rightRows.map Grid.ofRows
private theorem box17503_10_gram1809_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1809_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1809_right := by decide +kernel

private def box17503_10_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1809_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a850a89184918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1810_run0 : Option (Grid 11) := box17503_10_gram1810_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1810_run0_eq : (box17503_10_gram1809_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a850a89184918384a140a1a381a0818031)) = box17503_10_gram1810_run0 := by decide +kernel

private def box17503_10_gram1810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1810_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a8))).map Grid.toRows)
private def box17503_10_gram1810_run8 : Option (Grid 11) := box17503_10_gram1810_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1810_run8_eq : (box17503_10_gram1810_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a8)) = box17503_10_gram1810_run8 := by decide +kernel

private def box17503_10_gram1810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1810_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285))).map Grid.toRows)
private def box17503_10_gram1810_run16 : Option (Grid 11) := box17503_10_gram1810_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1810_run16_eq : (box17503_10_gram1810_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285)) = box17503_10_gram1810_run16 := by decide +kernel

private def box17503_10_gram1810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1810_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a8))).map Grid.toRows)
private def box17503_10_gram1810_run24 : Option (Grid 11) := box17503_10_gram1810_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1810_run24_eq : (box17503_10_gram1810_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892859543905282a093a892a8)) = box17503_10_gram1810_run24 := by decide +kernel

private def box17503_10_gram1810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1810_run24.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041))).map Grid.toRows)
private def box17503_10_gram1810_run32 : Option (Grid 11) := box17503_10_gram1810_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1810_run32_eq : (box17503_10_gram1810_run24.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041)) = box17503_10_gram1810_run32 := by decide +kernel

private theorem box17503_10_gram1810_run : box17503_10_gram1809_left.bind (run row17503Orientation.signs 37 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a850a89184918384a140a1a381a0818031) = box17503_10_gram1810_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a850a89184918384a140a1a381a0818031 box17503_10_gram1810_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a8 box17503_10_gram1810_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285 box17503_10_gram1810_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9084905250a140a1a0418490409892859543905282a093a892a8 box17503_10_gram1810_run24_eq (box17503_10_gram1810_run32_eq))))

def box17503_10_gram1810 : Tree 11 := .close 37 0x9084905250a140a1a0418490409892859543905282a093a892a890a8a2859285a9439543938182a0a285918354a1a9819381438182a053a851a850a89184918384a140a1a381a0818031
private theorem box17503_10_gram1810_checked : box17503_10_gram1810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1809_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1810_run (by decide +kernel)

private def box17503_10_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1809_right.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a851a850a884a150a140a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1811_run0 : Option (Grid 11) := box17503_10_gram1811_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1811_run0_eq : (box17503_10_gram1809_right.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a851a850a884a150a140a1a381a0818031)) = box17503_10_gram1811_run0 := by decide +kernel

private def box17503_10_gram1811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1811_run0.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a8))).map Grid.toRows)
private def box17503_10_gram1811_run8 : Option (Grid 11) := box17503_10_gram1811_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1811_run8_eq : (box17503_10_gram1811_run0.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a8)) = box17503_10_gram1811_run8 := by decide +kernel

private def box17503_10_gram1811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1811_run8.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285))).map Grid.toRows)
private def box17503_10_gram1811_run16 : Option (Grid 11) := box17503_10_gram1811_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1811_run16_eq : (box17503_10_gram1811_run8.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285)) = box17503_10_gram1811_run16 := by decide +kernel

private def box17503_10_gram1811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1811_run16.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a0))).map Grid.toRows)
private def box17503_10_gram1811_run24 : Option (Grid 11) := box17503_10_gram1811_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1811_run24_eq : (box17503_10_gram1811_run16.bind (run row17503Orientation.signs 8 0x8094905250a1a041849040989285905282a0a285928582a0)) = box17503_10_gram1811_run24 := by decide +kernel

private def box17503_10_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1811_run24.bind (run row17503Orientation.signs 4 0x8094905250a1a041))).map Grid.toRows)
private def box17503_10_gram1811_run32 : Option (Grid 11) := box17503_10_gram1811_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1811_run32_eq : (box17503_10_gram1811_run24.bind (run row17503Orientation.signs 4 0x8094905250a1a041)) = box17503_10_gram1811_run32 := by decide +kernel

private theorem box17503_10_gram1811_run : box17503_10_gram1809_right.bind (run row17503Orientation.signs 36 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a851a850a884a150a140a1a381a0818031) = box17503_10_gram1811_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a851a850a884a150a140a1a381a0818031 box17503_10_gram1811_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a8 box17503_10_gram1811_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285 box17503_10_gram1811_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905250a1a041849040989285905282a0a285928582a0 box17503_10_gram1811_run24_eq (box17503_10_gram1811_run32_eq))))

def box17503_10_gram1811 : Tree 11 := .close 36 0x8094905250a1a041849040989285905282a0a285928582a095a8a285a943954382a093a890a8a285a94354a193814381a94182a053a891a851a850a884a150a140a1a381a0818031
private theorem box17503_10_gram1811_checked : box17503_10_gram1811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1809_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1811_run (by decide +kernel)

def box17503_10_gram1809 : Tree 11 := .split 2 0xa25151a8 1 8 (162490318342379) box17503_10_gram1810 box17503_10_gram1811
private theorem box17503_10_gram1809_checked : box17503_10_gram1809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1808_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1809_run box17503_10_gram1809_left_eq box17503_10_gram1809_right_eq box17503_10_gram1810_checked box17503_10_gram1811_checked

private def box17503_10_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1808_right.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_10_gram1812_run0 : Option (Grid 11) := box17503_10_gram1812_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1812_run0_eq : (box17503_10_gram1808_right.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_10_gram1812_run0 := by decide +kernel

private theorem box17503_10_gram1812_run : box17503_10_gram1808_right.bind (run row17503Orientation.signs 1 0x51a8) = box17503_10_gram1812_run0 :=
  box17503_10_gram1812_run0_eq

private def box17503_10_gram1812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1812_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1812_left : Option (Grid 11) := box17503_10_gram1812_leftRows.map Grid.ofRows
private theorem box17503_10_gram1812_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1812_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1812_left := by decide +kernel

private def box17503_10_gram1812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1812_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1812_right : Option (Grid 11) := box17503_10_gram1812_rightRows.map Grid.ofRows
private theorem box17503_10_gram1812_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1812_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1812_right := by decide +kernel

private def box17503_10_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1812_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1813_run0 : Option (Grid 11) := box17503_10_gram1813_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1813_run0_eq : (box17503_10_gram1812_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_10_gram1813_run0 := by decide +kernel

private def box17503_10_gram1813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1813_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a2512150))).map Grid.toRows)
private def box17503_10_gram1813_run8 : Option (Grid 11) := box17503_10_gram1813_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1813_run8_eq : (box17503_10_gram1813_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a2512150)) = box17503_10_gram1813_run8 := by decide +kernel

private def box17503_10_gram1813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1813_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a8a285a941))).map Grid.toRows)
private def box17503_10_gram1813_run16 : Option (Grid 11) := box17503_10_gram1813_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1813_run16_eq : (box17503_10_gram1813_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a8a2859285a943954382a093a8a285a941)) = box17503_10_gram1813_run16 := by decide +kernel

private def box17503_10_gram1813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1813_run16.bind (run row17503Orientation.signs 5 0xa84084104098905292a8))).map Grid.toRows)
private def box17503_10_gram1813_run24 : Option (Grid 11) := box17503_10_gram1813_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1813_run24_eq : (box17503_10_gram1813_run16.bind (run row17503Orientation.signs 5 0xa84084104098905292a8)) = box17503_10_gram1813_run24 := by decide +kernel

private theorem box17503_10_gram1813_run : box17503_10_gram1812_left.bind (run row17503Orientation.signs 29 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_10_gram1813_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a251215053a851a850a8918484a1a381a0818031 box17503_10_gram1813_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a2512150 box17503_10_gram1813_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa84084104098905292a8a2859285a943954382a093a8a285a941 box17503_10_gram1813_run16_eq (box17503_10_gram1813_run24_eq)))

def box17503_10_gram1813 : Tree 11 := .close 29 0xa84084104098905292a8a2859285a943954382a093a8a285a94182a0918354a1938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1813_checked : box17503_10_gram1813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1812_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1813_run (by decide +kernel)

private def box17503_10_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1812_right.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a89184918384a1a3819381a08150818031))).map Grid.toRows)
private def box17503_10_gram1814_run0 : Option (Grid 11) := box17503_10_gram1814_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1814_run0_eq : (box17503_10_gram1812_right.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a89184918384a1a3819381a08150818031)) = box17503_10_gram1814_run0 := by decide +kernel

private def box17503_10_gram1814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1814_run0.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a8))).map Grid.toRows)
private def box17503_10_gram1814_run8 : Option (Grid 11) := box17503_10_gram1814_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1814_run8_eq : (box17503_10_gram1814_run0.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a8)) = box17503_10_gram1814_run8 := by decide +kernel

private def box17503_10_gram1814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1814_run8.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a943))).map Grid.toRows)
private def box17503_10_gram1814_run16 : Option (Grid 11) := box17503_10_gram1814_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1814_run16_eq : (box17503_10_gram1814_run8.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a943)) = box17503_10_gram1814_run16 := by decide +kernel

private def box17503_10_gram1814_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1814_run16.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a0))).map Grid.toRows)
private def box17503_10_gram1814_run24 : Option (Grid 11) := box17503_10_gram1814_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1814_run24_eq : (box17503_10_gram1814_run16.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a0)) = box17503_10_gram1814_run24 := by decide +kernel

private def box17503_10_gram1814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1814_run24.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a2859285))).map Grid.toRows)
private def box17503_10_gram1814_run32 : Option (Grid 11) := box17503_10_gram1814_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1814_run32_eq : (box17503_10_gram1814_run24.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a2859285)) = box17503_10_gram1814_run32 := by decide +kernel

private def box17503_10_gram1814_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1814_run32.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052))).map Grid.toRows)
private def box17503_10_gram1814_run40 : Option (Grid 11) := box17503_10_gram1814_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1814_run40_eq : (box17503_10_gram1814_run32.bind (run row17503Orientation.signs 8 0xa091a941a041a98091309310409891a49052)) = box17503_10_gram1814_run40 := by decide +kernel

private def box17503_10_gram1814_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1814_run40.bind (run row17503Orientation.signs 1 0xa091))).map Grid.toRows)
private def box17503_10_gram1814_run48 : Option (Grid 11) := box17503_10_gram1814_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1814_run48_eq : (box17503_10_gram1814_run40.bind (run row17503Orientation.signs 1 0xa091)) = box17503_10_gram1814_run48 := by decide +kernel

private theorem box17503_10_gram1814_run : box17503_10_gram1812_right.bind (run row17503Orientation.signs 49 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a89184918384a1a3819381a08150818031) = box17503_10_gram1814_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a89184918384a1a3819381a08150818031 box17503_10_gram1814_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a8 box17503_10_gram1814_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a943 box17503_10_gram1814_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a0 box17503_10_gram1814_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a2859285 box17503_10_gram1814_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa091a941a041a98091309310409891a49052 box17503_10_gram1814_run40_eq (box17503_10_gram1814_run48_eq))))))

def box17503_10_gram1814 : Tree 11 := .close 49 0xa091a941a041a98091309310409891a49052a98092a8a285905282a092a8a285928582a0a28582a0a28582a0a285918382a093a890a8a285a943954382a093a8a94354a193814381a251a94153a851a850a89184918384a1a3819381a08150818031
private theorem box17503_10_gram1814_checked : box17503_10_gram1814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1812_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1814_run (by decide +kernel)

def box17503_10_gram1812 : Tree 11 := .split 1 0x51a8 1 8 (162490318342379) box17503_10_gram1813 box17503_10_gram1814
private theorem box17503_10_gram1812_checked : box17503_10_gram1812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1808_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1812_run box17503_10_gram1812_left_eq box17503_10_gram1812_right_eq box17503_10_gram1813_checked box17503_10_gram1814_checked

def box17503_10_gram1808 : Tree 11 := .split 5 0x904184a591a454a140a1 8 10 (-36117040247765) box17503_10_gram1809 box17503_10_gram1812
private theorem box17503_10_gram1808_checked : box17503_10_gram1808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1807_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1808_run box17503_10_gram1808_left_eq box17503_10_gram1808_right_eq box17503_10_gram1809_checked box17503_10_gram1812_checked

private def box17503_10_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1807_right.bind (run row17503Orientation.signs 4 0x938184a591a454a1))).map Grid.toRows)
private def box17503_10_gram1815_run0 : Option (Grid 11) := box17503_10_gram1815_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1815_run0_eq : (box17503_10_gram1807_right.bind (run row17503Orientation.signs 4 0x938184a591a454a1)) = box17503_10_gram1815_run0 := by decide +kernel

private theorem box17503_10_gram1815_run : box17503_10_gram1807_right.bind (run row17503Orientation.signs 4 0x938184a591a454a1) = box17503_10_gram1815_run0 :=
  box17503_10_gram1815_run0_eq

private def box17503_10_gram1815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1815_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1815_left : Option (Grid 11) := box17503_10_gram1815_leftRows.map Grid.ofRows
private theorem box17503_10_gram1815_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1815_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1815_left := by decide +kernel

private def box17503_10_gram1815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1815_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1815_right : Option (Grid 11) := box17503_10_gram1815_rightRows.map Grid.ofRows
private theorem box17503_10_gram1815_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1815_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1815_right := by decide +kernel

private def box17503_10_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1815_left.bind (run row17503Orientation.signs 8 0xa251a941903191a451a454a1a94151a491a851a8))).map Grid.toRows)
private def box17503_10_gram1816_run0 : Option (Grid 11) := box17503_10_gram1816_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1816_run0_eq : (box17503_10_gram1815_left.bind (run row17503Orientation.signs 8 0xa251a941903191a451a454a1a94151a491a851a8)) = box17503_10_gram1816_run0 := by decide +kernel

private def box17503_10_gram1816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1816_run0.bind (run row17503Orientation.signs 2 0xa251a941))).map Grid.toRows)
private def box17503_10_gram1816_run8 : Option (Grid 11) := box17503_10_gram1816_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1816_run8_eq : (box17503_10_gram1816_run0.bind (run row17503Orientation.signs 2 0xa251a941)) = box17503_10_gram1816_run8 := by decide +kernel

private theorem box17503_10_gram1816_run : box17503_10_gram1815_left.bind (run row17503Orientation.signs 10 0xa251a941903191a451a454a1a94151a491a851a8) = box17503_10_gram1816_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa251a941903191a451a454a1a94151a491a851a8 box17503_10_gram1816_run0_eq (box17503_10_gram1816_run8_eq)

private def box17503_10_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1816_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1816_left : Option (Grid 11) := box17503_10_gram1816_leftRows.map Grid.ofRows
private theorem box17503_10_gram1816_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1816_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1816_left := by decide +kernel

private def box17503_10_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1816_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1816_right : Option (Grid 11) := box17503_10_gram1816_rightRows.map Grid.ofRows
private theorem box17503_10_gram1816_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1816_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1816_right := by decide +kernel

private def box17503_10_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1816_left.bind (run row17503Orientation.signs 8 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a94384a150a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1817_run0 : Option (Grid 11) := box17503_10_gram1817_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1817_run0_eq : (box17503_10_gram1816_left.bind (run row17503Orientation.signs 8 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a94384a150a140a1a38193814381a0818031)) = box17503_10_gram1817_run0 := by decide +kernel

private def box17503_10_gram1817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1817_run0.bind (run row17503Orientation.signs 8 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a943))).map Grid.toRows)
private def box17503_10_gram1817_run8 : Option (Grid 11) := box17503_10_gram1817_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1817_run8_eq : (box17503_10_gram1817_run0.bind (run row17503Orientation.signs 8 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a943)) = box17503_10_gram1817_run8 := by decide +kernel

private def box17503_10_gram1817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1817_run8.bind (run row17503Orientation.signs 8 0x80949052408184909285905282a095a890a8a2859285a943))).map Grid.toRows)
private def box17503_10_gram1817_run16 : Option (Grid 11) := box17503_10_gram1817_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1817_run16_eq : (box17503_10_gram1817_run8.bind (run row17503Orientation.signs 8 0x80949052408184909285905282a095a890a8a2859285a943)) = box17503_10_gram1817_run16 := by decide +kernel

private def box17503_10_gram1817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1817_run16.bind (run row17503Orientation.signs 4 0x8094905240818490))).map Grid.toRows)
private def box17503_10_gram1817_run24 : Option (Grid 11) := box17503_10_gram1817_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1817_run24_eq : (box17503_10_gram1817_run16.bind (run row17503Orientation.signs 4 0x8094905240818490)) = box17503_10_gram1817_run24 := by decide +kernel

private theorem box17503_10_gram1817_run : box17503_10_gram1816_left.bind (run row17503Orientation.signs 28 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a94384a150a140a1a38193814381a0818031) = box17503_10_gram1817_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a94384a150a140a1a38193814381a0818031 box17503_10_gram1817_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a943 box17503_10_gram1817_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x80949052408184909285905282a095a890a8a2859285a943 box17503_10_gram1817_run16_eq (box17503_10_gram1817_run24_eq)))

def box17503_10_gram1817 : Tree 11 := .close 28 0x80949052408184909285905282a095a890a8a2859285a943954354a1438182a093a853a850a8a94384a150a140a1a38193814381a0818031
private theorem box17503_10_gram1817_checked : box17503_10_gram1817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1816_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1817_run (by decide +kernel)

private def box17503_10_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1816_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1818_run0 : Option (Grid 11) := box17503_10_gram1818_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run0_eq : (box17503_10_gram1816_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031)) = box17503_10_gram1818_run0 := by decide +kernel

private def box17503_10_gram1818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1818_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a1))).map Grid.toRows)
private def box17503_10_gram1818_run8 : Option (Grid 11) := box17503_10_gram1818_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run8_eq : (box17503_10_gram1818_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a1)) = box17503_10_gram1818_run8 := by decide +kernel

private def box17503_10_gram1818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1818_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a1))).map Grid.toRows)
private def box17503_10_gram1818_run16 : Option (Grid 11) := box17503_10_gram1818_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run16_eq : (box17503_10_gram1818_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a1)) = box17503_10_gram1818_run16 := by decide +kernel

private def box17503_10_gram1818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1818_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043))).map Grid.toRows)
private def box17503_10_gram1818_run24 : Option (Grid 11) := box17503_10_gram1818_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run24_eq : (box17503_10_gram1818_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043)) = box17503_10_gram1818_run24 := by decide +kernel

private def box17503_10_gram1818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1818_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a2518490215050988295))).map Grid.toRows)
private def box17503_10_gram1818_run32 : Option (Grid 11) := box17503_10_gram1818_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run32_eq : (box17503_10_gram1818_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a2518490215050988295)) = box17503_10_gram1818_run32 := by decide +kernel

private def box17503_10_gram1818_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1818_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043))).map Grid.toRows)
private def box17503_10_gram1818_run40 : Option (Grid 11) := box17503_10_gram1818_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run40_eq : (box17503_10_gram1818_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043)) = box17503_10_gram1818_run40 := by decide +kernel

private def box17503_10_gram1818_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1818_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150))).map Grid.toRows)
private def box17503_10_gram1818_run48 : Option (Grid 11) := box17503_10_gram1818_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run48_eq : (box17503_10_gram1818_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150)) = box17503_10_gram1818_run48 := by decide +kernel

private def box17503_10_gram1818_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1818_run48.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a29821a5))).map Grid.toRows)
private def box17503_10_gram1818_run56 : Option (Grid 11) := box17503_10_gram1818_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1818_run56_eq : (box17503_10_gram1818_run48.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a29821a5)) = box17503_10_gram1818_run56 := by decide +kernel

private theorem box17503_10_gram1818_run : box17503_10_gram1816_right.bind (run row17503Orientation.signs 63 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031) = box17503_10_gram1818_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031 box17503_10_gram1818_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a1 box17503_10_gram1818_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a1 box17503_10_gram1818_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043 box17503_10_gram1818_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a2518490215050988295 box17503_10_gram1818_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043 box17503_10_gram1818_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150 box17503_10_gram1818_run48_eq (box17503_10_gram1818_run56_eq)))))))

def box17503_10_gram1818 : Tree 11 := .close 63 0x321032a921a993a891a8a29821a5a28592a3a293a943438182a084902150a310321093a850a8a098a285a9435043905243814081a25184902150509882959285905282a095a893a89285a9439043a25182a095a893a851a4a943954354a14381a25193a853a851a850a8a94384a150a140a1a981a38193814381a0818031
private theorem box17503_10_gram1818_checked : box17503_10_gram1818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1816_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1818_run (by decide +kernel)

def box17503_10_gram1816 : Tree 11 := .split 10 0xa251a941903191a451a454a1a94151a491a851a8 1 8 (162490318342379) box17503_10_gram1817 box17503_10_gram1818
private theorem box17503_10_gram1816_checked : box17503_10_gram1816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1815_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1816_run box17503_10_gram1816_left_eq box17503_10_gram1816_right_eq box17503_10_gram1817_checked box17503_10_gram1818_checked

private def box17503_10_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1815_right.bind (run row17503Orientation.signs 4 0xa25151a451a89031))).map Grid.toRows)
private def box17503_10_gram1819_run0 : Option (Grid 11) := box17503_10_gram1819_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1819_run0_eq : (box17503_10_gram1815_right.bind (run row17503Orientation.signs 4 0xa25151a451a89031)) = box17503_10_gram1819_run0 := by decide +kernel

private theorem box17503_10_gram1819_run : box17503_10_gram1815_right.bind (run row17503Orientation.signs 4 0xa25151a451a89031) = box17503_10_gram1819_run0 :=
  box17503_10_gram1819_run0_eq

private def box17503_10_gram1819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1819_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1819_left : Option (Grid 11) := box17503_10_gram1819_leftRows.map Grid.ofRows
private theorem box17503_10_gram1819_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1819_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1819_left := by decide +kernel

private def box17503_10_gram1819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1819_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1819_right : Option (Grid 11) := box17503_10_gram1819_rightRows.map Grid.ofRows
private theorem box17503_10_gram1819_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1819_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1819_right := by decide +kernel

private def box17503_10_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1819_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a89184918384a1a381a08150818031))).map Grid.toRows)
private def box17503_10_gram1820_run0 : Option (Grid 11) := box17503_10_gram1820_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1820_run0_eq : (box17503_10_gram1819_left.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a89184918384a1a381a08150818031)) = box17503_10_gram1820_run0 := by decide +kernel

private def box17503_10_gram1820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1820_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_10_gram1820_run8 : Option (Grid 11) := box17503_10_gram1820_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1820_run8_eq : (box17503_10_gram1820_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a8)) = box17503_10_gram1820_run8 := by decide +kernel

private def box17503_10_gram1820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1820_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a285))).map Grid.toRows)
private def box17503_10_gram1820_run16 : Option (Grid 11) := box17503_10_gram1820_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1820_run16_eq : (box17503_10_gram1820_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a285928582a0a285a943954382a093a8a285)) = box17503_10_gram1820_run16 := by decide +kernel

private def box17503_10_gram1820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1820_run16.bind (run row17503Orientation.signs 5 0x84104098905292a8a285))).map Grid.toRows)
private def box17503_10_gram1820_run24 : Option (Grid 11) := box17503_10_gram1820_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1820_run24_eq : (box17503_10_gram1820_run16.bind (run row17503Orientation.signs 5 0x84104098905292a8a285)) = box17503_10_gram1820_run24 := by decide +kernel

private theorem box17503_10_gram1820_run : box17503_10_gram1819_left.bind (run row17503Orientation.signs 29 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a89184918384a1a381a08150818031) = box17503_10_gram1820_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a89184918384a1a381a08150818031 box17503_10_gram1820_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a8 box17503_10_gram1820_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098905292a8a285928582a0a285a943954382a093a8a285 box17503_10_gram1820_run16_eq (box17503_10_gram1820_run24_eq)))

def box17503_10_gram1820 : Tree 11 := .close 29 0x84104098905292a8a285928582a0a285a943954382a093a8a285a94354a1a98193814381408182a053a850a89184918384a1a381a08150818031
private theorem box17503_10_gram1820_checked : box17503_10_gram1820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1819_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1820_run (by decide +kernel)

private def box17503_10_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1819_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a94153a891a851a884a1a381a08150818031))).map Grid.toRows)
private def box17503_10_gram1821_run0 : Option (Grid 11) := box17503_10_gram1821_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1821_run0_eq : (box17503_10_gram1819_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a94153a891a851a884a1a381a08150818031)) = box17503_10_gram1821_run0 := by decide +kernel

private def box17503_10_gram1821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1821_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a941))).map Grid.toRows)
private def box17503_10_gram1821_run8 : Option (Grid 11) := box17503_10_gram1821_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1821_run8_eq : (box17503_10_gram1821_run0.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a941)) = box17503_10_gram1821_run8 := by decide +kernel

private def box17503_10_gram1821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1821_run8.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1821_run16 : Option (Grid 11) := box17503_10_gram1821_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1821_run16_eq : (box17503_10_gram1821_run8.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_10_gram1821_run16 := by decide +kernel

private def box17503_10_gram1821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1821_run16.bind (run row17503Orientation.signs 7 0x82a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1821_run24 : Option (Grid 11) := box17503_10_gram1821_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1821_run24_eq : (box17503_10_gram1821_run16.bind (run row17503Orientation.signs 7 0x82a0a28582a0a28582a0a28582a0)) = box17503_10_gram1821_run24 := by decide +kernel

private theorem box17503_10_gram1821_run : box17503_10_gram1819_right.bind (run row17503Orientation.signs 31 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a94153a891a851a884a1a381a08150818031) = box17503_10_gram1821_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a94153a891a851a884a1a381a08150818031 box17503_10_gram1821_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a941 box17503_10_gram1821_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_10_gram1821_run16_eq (box17503_10_gram1821_run24_eq)))

private def box17503_10_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1821_run24 0 0 1 10 (167632940154657) false).map Grid.toRows)
private def box17503_10_gram1821_left : Option (Grid 11) := box17503_10_gram1821_leftRows.map Grid.ofRows
private theorem box17503_10_gram1821_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1821_run24 0 0 1 10 (167632940154657) false = box17503_10_gram1821_left := by decide +kernel

private def box17503_10_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1821_run24 0 0 1 10 (167632940154657) true).map Grid.toRows)
private def box17503_10_gram1821_right : Option (Grid 11) := box17503_10_gram1821_rightRows.map Grid.ofRows
private theorem box17503_10_gram1821_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1821_run24 0 0 1 10 (167632940154657) true = box17503_10_gram1821_right := by decide +kernel

private def box17503_10_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1821_left.bind (run row17503Orientation.signs 8 0x40988094905295a850a89285a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1822_run0 : Option (Grid 11) := box17503_10_gram1822_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1822_run0_eq : (box17503_10_gram1821_left.bind (run row17503Orientation.signs 8 0x40988094905295a850a89285a943954384a154a140a1a381a081)) = box17503_10_gram1822_run0 := by decide +kernel

private def box17503_10_gram1822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1822_run0.bind (run row17503Orientation.signs 5 0x40988094905295a850a8))).map Grid.toRows)
private def box17503_10_gram1822_run8 : Option (Grid 11) := box17503_10_gram1822_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1822_run8_eq : (box17503_10_gram1822_run0.bind (run row17503Orientation.signs 5 0x40988094905295a850a8)) = box17503_10_gram1822_run8 := by decide +kernel

private theorem box17503_10_gram1822_run : box17503_10_gram1821_left.bind (run row17503Orientation.signs 13 0x40988094905295a850a89285a943954384a154a140a1a381a081) = box17503_10_gram1822_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x40988094905295a850a89285a943954384a154a140a1a381a081 box17503_10_gram1822_run0_eq (box17503_10_gram1822_run8_eq)

def box17503_10_gram1822 : Tree 11 := .close 13 0x40988094905295a850a89285a943954384a154a140a1a381a081
private theorem box17503_10_gram1822_checked : box17503_10_gram1822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1821_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1822_run (by decide +kernel)

private def box17503_10_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1821_right.bind (run row17503Orientation.signs 8 0x84104098905295a850a89285a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1823_run0 : Option (Grid 11) := box17503_10_gram1823_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1823_run0_eq : (box17503_10_gram1821_right.bind (run row17503Orientation.signs 8 0x84104098905295a850a89285a943954384a154a140a1a381a081)) = box17503_10_gram1823_run0 := by decide +kernel

private def box17503_10_gram1823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1823_run0.bind (run row17503Orientation.signs 5 0x84104098905295a850a8))).map Grid.toRows)
private def box17503_10_gram1823_run8 : Option (Grid 11) := box17503_10_gram1823_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1823_run8_eq : (box17503_10_gram1823_run0.bind (run row17503Orientation.signs 5 0x84104098905295a850a8)) = box17503_10_gram1823_run8 := by decide +kernel

private theorem box17503_10_gram1823_run : box17503_10_gram1821_right.bind (run row17503Orientation.signs 13 0x84104098905295a850a89285a943954384a154a140a1a381a081) = box17503_10_gram1823_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x84104098905295a850a89285a943954384a154a140a1a381a081 box17503_10_gram1823_run0_eq (box17503_10_gram1823_run8_eq)

def box17503_10_gram1823 : Tree 11 := .close 13 0x84104098905295a850a89285a943954384a154a140a1a381a081
private theorem box17503_10_gram1823_checked : box17503_10_gram1823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1821_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1823_run (by decide +kernel)

def box17503_10_gram1821 : Tree 11 := .split 31 0x82a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25193a851a4a94354a193814381a94153a891a851a884a1a381a08150818031 1 10 (167632940154657) box17503_10_gram1822 box17503_10_gram1823
private theorem box17503_10_gram1821_checked : box17503_10_gram1821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1819_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1821_run box17503_10_gram1821_left_eq box17503_10_gram1821_right_eq box17503_10_gram1822_checked box17503_10_gram1823_checked

def box17503_10_gram1819 : Tree 11 := .split 4 0xa25151a451a89031 1 8 (162490318342379) box17503_10_gram1820 box17503_10_gram1821
private theorem box17503_10_gram1819_checked : box17503_10_gram1819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1815_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1819_run box17503_10_gram1819_left_eq box17503_10_gram1819_right_eq box17503_10_gram1820_checked box17503_10_gram1821_checked

def box17503_10_gram1815 : Tree 11 := .split 4 0x938184a591a454a1 8 10 (-36117040247765) box17503_10_gram1816 box17503_10_gram1819
private theorem box17503_10_gram1815_checked : box17503_10_gram1815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1807_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1815_run box17503_10_gram1815_left_eq box17503_10_gram1815_right_eq box17503_10_gram1816_checked box17503_10_gram1819_checked

def box17503_10_gram1807 : Tree 11 := .split 2 0x51a451a8 1 10 (161370278254329) box17503_10_gram1808 box17503_10_gram1815
theorem box17503_10_gram1807_checked : box17503_10_gram1807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1806_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1807_run box17503_10_gram1807_left_eq box17503_10_gram1807_right_eq box17503_10_gram1808_checked box17503_10_gram1815_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
