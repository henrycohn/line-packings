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
private theorem box17503_8_gram367_run : box17503_8_gram366_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram366_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram366_left

private def box17503_8_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram366_left 0 0 8 10 (-71858036567558) false).map Grid.toRows)
private def box17503_8_gram367_left : Option (Grid 11) := box17503_8_gram367_leftRows.map Grid.ofRows
private theorem box17503_8_gram367_left_eq : splitChild? row17503Orientation.signs box17503_8_gram366_left 0 0 8 10 (-71858036567558) false = box17503_8_gram367_left := by decide +kernel

private def box17503_8_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram366_left 0 0 8 10 (-71858036567558) true).map Grid.toRows)
private def box17503_8_gram367_right : Option (Grid 11) := box17503_8_gram367_rightRows.map Grid.ofRows
private theorem box17503_8_gram367_right_eq : splitChild? row17503Orientation.signs box17503_8_gram366_left 0 0 8 10 (-71858036567558) true = box17503_8_gram367_right := by decide +kernel

private def box17503_8_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram367_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_8_gram368_run0 : Option (Grid 11) := box17503_8_gram368_run0Rows.map Grid.ofRows
private theorem box17503_8_gram368_run0_eq : (box17503_8_gram367_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_8_gram368_run0 := by decide +kernel

private theorem box17503_8_gram368_run : box17503_8_gram367_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_8_gram368_run0 :=
  box17503_8_gram368_run0_eq

private def box17503_8_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram368_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram368_left : Option (Grid 11) := box17503_8_gram368_leftRows.map Grid.ofRows
private theorem box17503_8_gram368_left_eq : splitChild? row17503Orientation.signs box17503_8_gram368_run0 0 0 1 8 (173611780115567) false = box17503_8_gram368_left := by decide +kernel

private def box17503_8_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram368_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram368_right : Option (Grid 11) := box17503_8_gram368_rightRows.map Grid.ofRows
private theorem box17503_8_gram368_right_eq : splitChild? row17503Orientation.signs box17503_8_gram368_run0 0 0 1 8 (173611780115567) true = box17503_8_gram368_right := by decide +kernel

private def box17503_8_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram368_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1a08175a887a391835183a083a3818031))).map Grid.toRows)
private def box17503_8_gram369_run0 : Option (Grid 11) := box17503_8_gram369_run0Rows.map Grid.ofRows
private theorem box17503_8_gram369_run0_eq : (box17503_8_gram368_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1a08175a887a391835183a083a3818031)) = box17503_8_gram369_run0 := by decide +kernel

private def box17503_8_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram369_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1))).map Grid.toRows)
private def box17503_8_gram369_run8 : Option (Grid 11) := box17503_8_gram369_run8Rows.map Grid.ofRows
private theorem box17503_8_gram369_run8_eq : (box17503_8_gram369_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1)) = box17503_8_gram369_run8 := by decide +kernel

private def box17503_8_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram369_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a8))).map Grid.toRows)
private def box17503_8_gram369_run16 : Option (Grid 11) := box17503_8_gram369_run16Rows.map Grid.ofRows
private theorem box17503_8_gram369_run16_eq : (box17503_8_gram369_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a8)) = box17503_8_gram369_run16 := by decide +kernel

private def box17503_8_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram369_run16.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a974))).map Grid.toRows)
private def box17503_8_gram369_run24 : Option (Grid 11) := box17503_8_gram369_run24Rows.map Grid.ofRows
private theorem box17503_8_gram369_run24_eq : (box17503_8_gram369_run16.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0518791a49184a974)) = box17503_8_gram369_run24 := by decide +kernel

private def box17503_8_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram369_run24.bind (run row17503Orientation.signs 4 0x7296728575a192a1))).map Grid.toRows)
private def box17503_8_gram369_run32 : Option (Grid 11) := box17503_8_gram369_run32Rows.map Grid.ofRows
private theorem box17503_8_gram369_run32_eq : (box17503_8_gram369_run24.bind (run row17503Orientation.signs 4 0x7296728575a192a1)) = box17503_8_gram369_run32 := by decide +kernel

private theorem box17503_8_gram369_run : box17503_8_gram368_left.bind (run row17503Orientation.signs 36 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1a08175a887a391835183a083a3818031) = box17503_8_gram369_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1a08175a887a391835183a083a3818031 box17503_8_gram369_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1 box17503_8_gram369_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a8 box17503_8_gram369_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x7296728575a192a19781a25182a021a0518791a49184a974 box17503_8_gram369_run24_eq (box17503_8_gram369_run32_eq))))

def box17503_8_gram369 : Tree 11 := .close 36 0x7296728575a192a19781a25182a021a0518791a49184a97475a184a174a197817481a25184a071a851a85187a0877183708387a175a140a1a08175a887a391835183a083a3818031
private theorem box17503_8_gram369_checked : box17503_8_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram368_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram369_run (by decide +kernel)

private def box17503_8_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram368_right.bind (run row17503Orientation.signs 7 0x40314381a08384a1a38184318031))).map Grid.toRows)
private def box17503_8_gram370_run0 : Option (Grid 11) := box17503_8_gram370_run0Rows.map Grid.ofRows
private theorem box17503_8_gram370_run0_eq : (box17503_8_gram368_right.bind (run row17503Orientation.signs 7 0x40314381a08384a1a38184318031)) = box17503_8_gram370_run0 := by decide +kernel

private theorem box17503_8_gram370_run : box17503_8_gram368_right.bind (run row17503Orientation.signs 7 0x40314381a08384a1a38184318031) = box17503_8_gram370_run0 :=
  box17503_8_gram370_run0_eq

private def box17503_8_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram370_run0 0 0 1 10 (59235188271882) false).map Grid.toRows)
private def box17503_8_gram370_left : Option (Grid 11) := box17503_8_gram370_leftRows.map Grid.ofRows
private theorem box17503_8_gram370_left_eq : splitChild? row17503Orientation.signs box17503_8_gram370_run0 0 0 1 10 (59235188271882) false = box17503_8_gram370_left := by decide +kernel

private def box17503_8_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram370_run0 0 0 1 10 (59235188271882) true).map Grid.toRows)
private def box17503_8_gram370_right : Option (Grid 11) := box17503_8_gram370_rightRows.map Grid.ofRows
private theorem box17503_8_gram370_right_eq : splitChild? row17503Orientation.signs box17503_8_gram370_run0 0 0 1 10 (59235188271882) true = box17503_8_gram370_right := by decide +kernel

private def box17503_8_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram370_left.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187a087518387a175a887a3a381a081a041))).map Grid.toRows)
private def box17503_8_gram371_run0 : Option (Grid 11) := box17503_8_gram371_run0Rows.map Grid.ofRows
private theorem box17503_8_gram371_run0_eq : (box17503_8_gram370_left.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187a087518387a175a887a3a381a081a041)) = box17503_8_gram371_run0 := by decide +kernel

private def box17503_8_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram371_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187))).map Grid.toRows)
private def box17503_8_gram371_run8 : Option (Grid 11) := box17503_8_gram371_run8Rows.map Grid.ofRows
private theorem box17503_8_gram371_run8_eq : (box17503_8_gram371_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187)) = box17503_8_gram371_run8 := by decide +kernel

private def box17503_8_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram371_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0))).map Grid.toRows)
private def box17503_8_gram371_run16 : Option (Grid 11) := box17503_8_gram371_run16Rows.map Grid.ofRows
private theorem box17503_8_gram371_run16_eq : (box17503_8_gram371_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0)) = box17503_8_gram371_run16 := by decide +kernel

private def box17503_8_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram371_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251))).map Grid.toRows)
private def box17503_8_gram371_run24 : Option (Grid 11) := box17503_8_gram371_run24Rows.map Grid.ofRows
private theorem box17503_8_gram371_run24_eq : (box17503_8_gram371_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a25172514251)) = box17503_8_gram371_run24 := by decide +kernel

private def box17503_8_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram371_run24.bind (run row17503Orientation.signs 2 0x927697a4))).map Grid.toRows)
private def box17503_8_gram371_run32 : Option (Grid 11) := box17503_8_gram371_run32Rows.map Grid.ofRows
private theorem box17503_8_gram371_run32_eq : (box17503_8_gram371_run24.bind (run row17503Orientation.signs 2 0x927697a4)) = box17503_8_gram371_run32 := by decide +kernel

private theorem box17503_8_gram371_run : box17503_8_gram370_left.bind (run row17503Orientation.signs 34 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187a087518387a175a887a3a381a081a041) = box17503_8_gram371_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187a087518387a175a887a3a381a081a041 box17503_8_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187 box17503_8_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0 box17503_8_gram371_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a492a4a974976292a142a1a25172514251 box17503_8_gram371_run24_eq (box17503_8_gram371_run32_eq))))

def box17503_8_gram371 : Tree 11 := .close 34 0x927697a492a4a974976292a142a1a25172514251a92121a09276a97454a1a251725121a0518797a475a174a17481a25151a85187a087518387a175a887a3a381a081a041
private theorem box17503_8_gram371_checked : box17503_8_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram370_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram371_run (by decide +kernel)

private def box17503_8_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram370_right.bind (run row17503Orientation.signs 4 0x518353a8a381a371))).map Grid.toRows)
private def box17503_8_gram372_run0 : Option (Grid 11) := box17503_8_gram372_run0Rows.map Grid.ofRows
private theorem box17503_8_gram372_run0_eq : (box17503_8_gram370_right.bind (run row17503Orientation.signs 4 0x518353a8a381a371)) = box17503_8_gram372_run0 := by decide +kernel

private theorem box17503_8_gram372_run : box17503_8_gram370_right.bind (run row17503Orientation.signs 4 0x518353a8a381a371) = box17503_8_gram372_run0 :=
  box17503_8_gram372_run0_eq

private def box17503_8_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram372_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram372_left : Option (Grid 11) := box17503_8_gram372_leftRows.map Grid.ofRows
private theorem box17503_8_gram372_left_eq : splitChild? row17503Orientation.signs box17503_8_gram372_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram372_left := by decide +kernel

private def box17503_8_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram372_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram372_right : Option (Grid 11) := box17503_8_gram372_rightRows.map Grid.ofRows
private theorem box17503_8_gram372_right_eq : splitChild? row17503Orientation.signs box17503_8_gram372_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram372_right := by decide +kernel

private def box17503_8_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram372_left.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a14381904175a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram373_run0 : Option (Grid 11) := box17503_8_gram373_run0Rows.map Grid.ofRows
private theorem box17503_8_gram373_run0_eq : (box17503_8_gram372_left.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a14381904175a8918487a384a1a381a081)) = box17503_8_gram373_run0 := by decide +kernel

private def box17503_8_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram373_run0.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a1))).map Grid.toRows)
private def box17503_8_gram373_run8 : Option (Grid 11) := box17503_8_gram373_run8Rows.map Grid.ofRows
private theorem box17503_8_gram373_run8_eq : (box17503_8_gram373_run0.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a1)) = box17503_8_gram373_run8 := by decide +kernel

private def box17503_8_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram373_run8.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a1))).map Grid.toRows)
private def box17503_8_gram373_run16 : Option (Grid 11) := box17503_8_gram373_run16Rows.map Grid.ofRows
private theorem box17503_8_gram373_run16_eq : (box17503_8_gram373_run8.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a1)) = box17503_8_gram373_run16 := by decide +kernel

private def box17503_8_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram373_run16.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a251))).map Grid.toRows)
private def box17503_8_gram373_run24 : Option (Grid 11) := box17503_8_gram373_run24Rows.map Grid.ofRows
private theorem box17503_8_gram373_run24_eq : (box17503_8_gram373_run16.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a251)) = box17503_8_gram373_run24 := by decide +kernel

private def box17503_8_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram373_run24.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a0))).map Grid.toRows)
private def box17503_8_gram373_run32 : Option (Grid 11) := box17503_8_gram373_run32Rows.map Grid.ofRows
private theorem box17503_8_gram373_run32_eq : (box17503_8_gram373_run24.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a0)) = box17503_8_gram373_run32 := by decide +kernel

private def box17503_8_gram373_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram373_run32.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a0))).map Grid.toRows)
private def box17503_8_gram373_run40 : Option (Grid 11) := box17503_8_gram373_run40Rows.map Grid.ofRows
private theorem box17503_8_gram373_run40_eq : (box17503_8_gram373_run32.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a0)) = box17503_8_gram373_run40 := by decide +kernel

private def box17503_8_gram373_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram373_run40.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a032104296))).map Grid.toRows)
private def box17503_8_gram373_run48 : Option (Grid 11) := box17503_8_gram373_run48Rows.map Grid.ofRows
private theorem box17503_8_gram373_run48_eq : (box17503_8_gram373_run40.bind (run row17503Orientation.signs 8 0x90848493409390a243929052934292a142a190a19381a94121a032104296)) = box17503_8_gram373_run48 := by decide +kernel

private def box17503_8_gram373_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram373_run48.bind (run row17503Orientation.signs 7 0x90848493409390a2439290529342))).map Grid.toRows)
private def box17503_8_gram373_run56 : Option (Grid 11) := box17503_8_gram373_run56Rows.map Grid.ofRows
private theorem box17503_8_gram373_run56_eq : (box17503_8_gram373_run48.bind (run row17503Orientation.signs 7 0x90848493409390a2439290529342)) = box17503_8_gram373_run56 := by decide +kernel

private theorem box17503_8_gram373_run : box17503_8_gram372_left.bind (run row17503Orientation.signs 63 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a14381904175a8918487a384a1a381a081) = box17503_8_gram373_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a14381904175a8918487a384a1a381a081 box17503_8_gram373_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a1 box17503_8_gram373_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a1 box17503_8_gram373_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a251 box17503_8_gram373_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a0 box17503_8_gram373_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a0 box17503_8_gram373_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x90848493409390a243929052934292a142a190a19381a94121a032104296 box17503_8_gram373_run48_eq (box17503_8_gram373_run56_eq)))))))

def box17503_8_gram373 : Tree 11 := .close 63 0x90848493409390a243929052934292a142a190a19381a94121a0321042969276a28591a292a1a2517251a94182a021a09276a28591a2a251725182a021a09276a2857251425182a021a0a974a25121a064a7518797a475a174a154a140a17481a25151a850a85187a087708387a14381904175a8918487a384a1a381a081
private theorem box17503_8_gram373_checked : box17503_8_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram372_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram373_run (by decide +kernel)

private def box17503_8_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram372_right.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram374_run0 : Option (Grid 11) := box17503_8_gram374_run0Rows.map Grid.ofRows
private theorem box17503_8_gram374_run0_eq : (box17503_8_gram372_right.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a154a1a25151a8918487a384a1a381a081)) = box17503_8_gram374_run0 := by decide +kernel

private def box17503_8_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram374_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a1))).map Grid.toRows)
private def box17503_8_gram374_run8 : Option (Grid 11) := box17503_8_gram374_run8Rows.map Grid.ofRows
private theorem box17503_8_gram374_run8_eq : (box17503_8_gram374_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a1)) = box17503_8_gram374_run8 := by decide +kernel

private def box17503_8_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram374_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a0))).map Grid.toRows)
private def box17503_8_gram374_run16 : Option (Grid 11) := box17503_8_gram374_run16Rows.map Grid.ofRows
private theorem box17503_8_gram374_run16_eq : (box17503_8_gram374_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a0)) = box17503_8_gram374_run16 := by decide +kernel

private def box17503_8_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram374_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276))).map Grid.toRows)
private def box17503_8_gram374_run24 : Option (Grid 11) := box17503_8_gram374_run24Rows.map Grid.ofRows
private theorem box17503_8_gram374_run24_eq : (box17503_8_gram374_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a97442a1a2514251a92121a0518742969276)) = box17503_8_gram374_run24 := by decide +kernel

private def box17503_8_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram374_run24.bind (run row17503Orientation.signs 4 0x927697a492a4a974))).map Grid.toRows)
private def box17503_8_gram374_run32 : Option (Grid 11) := box17503_8_gram374_run32Rows.map Grid.ofRows
private theorem box17503_8_gram374_run32_eq : (box17503_8_gram374_run24.bind (run row17503Orientation.signs 4 0x927697a492a4a974)) = box17503_8_gram374_run32 := by decide +kernel

private theorem box17503_8_gram374_run : box17503_8_gram372_right.bind (run row17503Orientation.signs 36 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a154a1a25151a8918487a384a1a381a081) = box17503_8_gram374_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a154a1a25151a8918487a384a1a381a081 box17503_8_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a1 box17503_8_gram374_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a0 box17503_8_gram374_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a492a4a97442a1a2514251a92121a0518742969276 box17503_8_gram374_run24_eq (box17503_8_gram374_run32_eq))))

def box17503_8_gram374 : Tree 11 := .close 36 0x927697a492a4a97442a1a2514251a92121a0518742969276a28597a4918375a174a17451725182a021a075a871a85187a087708387a175a154a1a25151a8918487a384a1a381a081
private theorem box17503_8_gram374_checked : box17503_8_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram372_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram374_run (by decide +kernel)

def box17503_8_gram372 : Tree 11 := .split 4 0x518353a8a381a371 8 10 (-84480884863233) box17503_8_gram373 box17503_8_gram374
private theorem box17503_8_gram372_checked : box17503_8_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram370_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram372_run box17503_8_gram372_left_eq box17503_8_gram372_right_eq box17503_8_gram373_checked box17503_8_gram374_checked

def box17503_8_gram370 : Tree 11 := .split 7 0x40314381a08384a1a38184318031 1 10 (59235188271882) box17503_8_gram371 box17503_8_gram372
private theorem box17503_8_gram370_checked : box17503_8_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram368_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram370_run box17503_8_gram370_left_eq box17503_8_gram370_right_eq box17503_8_gram371_checked box17503_8_gram372_checked

def box17503_8_gram368 : Tree 11 := .split 2 0x53a8a381 1 8 (173611780115567) box17503_8_gram369 box17503_8_gram370
private theorem box17503_8_gram368_checked : box17503_8_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram368_run box17503_8_gram368_left_eq box17503_8_gram368_right_eq box17503_8_gram369_checked box17503_8_gram370_checked

private theorem box17503_8_gram375_run : box17503_8_gram367_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram367_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram367_right

private def box17503_8_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram367_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram375_left : Option (Grid 11) := box17503_8_gram375_leftRows.map Grid.ofRows
private theorem box17503_8_gram375_left_eq : splitChild? row17503Orientation.signs box17503_8_gram367_right 0 0 1 8 (173611780115567) false = box17503_8_gram375_left := by decide +kernel

private def box17503_8_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram367_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram375_right : Option (Grid 11) := box17503_8_gram375_rightRows.map Grid.ofRows
private theorem box17503_8_gram375_right_eq : splitChild? row17503Orientation.signs box17503_8_gram367_right 0 0 1 8 (173611780115567) true = box17503_8_gram375_right := by decide +kernel

private def box17503_8_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram375_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_8_gram376_run0 : Option (Grid 11) := box17503_8_gram376_run0Rows.map Grid.ofRows
private theorem box17503_8_gram376_run0_eq : (box17503_8_gram375_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_8_gram376_run0 := by decide +kernel

private theorem box17503_8_gram376_run : box17503_8_gram375_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_8_gram376_run0 :=
  box17503_8_gram376_run0_eq

def box17503_8_gram376 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_8_gram376_checked : box17503_8_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram375_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram376_run (by decide +kernel)

private def box17503_8_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram375_right.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a07375a154a151a89183518353a8a083a381))).map Grid.toRows)
private def box17503_8_gram377_run0 : Option (Grid 11) := box17503_8_gram377_run0Rows.map Grid.ofRows
private theorem box17503_8_gram377_run0_eq : (box17503_8_gram375_right.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a07375a154a151a89183518353a8a083a381)) = box17503_8_gram377_run0 := by decide +kernel

private def box17503_8_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram377_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a073))).map Grid.toRows)
private def box17503_8_gram377_run8 : Option (Grid 11) := box17503_8_gram377_run8Rows.map Grid.ofRows
private theorem box17503_8_gram377_run8_eq : (box17503_8_gram377_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a073)) = box17503_8_gram377_run8 := by decide +kernel

private def box17503_8_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram377_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381))).map Grid.toRows)
private def box17503_8_gram377_run16 : Option (Grid 11) := box17503_8_gram377_run16Rows.map Grid.ofRows
private theorem box17503_8_gram377_run16_eq : (box17503_8_gram377_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381)) = box17503_8_gram377_run16 := by decide +kernel

private def box17503_8_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram377_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a8))).map Grid.toRows)
private def box17503_8_gram377_run24 : Option (Grid 11) := box17503_8_gram377_run24Rows.map Grid.ofRows
private theorem box17503_8_gram377_run24_eq : (box17503_8_gram377_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a8)) = box17503_8_gram377_run24 := by decide +kernel

private def box17503_8_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram377_run24.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a1))).map Grid.toRows)
private def box17503_8_gram377_run32 : Option (Grid 11) := box17503_8_gram377_run32Rows.map Grid.ofRows
private theorem box17503_8_gram377_run32_eq : (box17503_8_gram377_run24.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a1)) = box17503_8_gram377_run32 := by decide +kernel

private def box17503_8_gram377_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram377_run32.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a0))).map Grid.toRows)
private def box17503_8_gram377_run40 : Option (Grid 11) := box17503_8_gram377_run40Rows.map Grid.ofRows
private theorem box17503_8_gram377_run40_eq : (box17503_8_gram377_run32.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a19781a25172514251a92121a0)) = box17503_8_gram377_run40 := by decide +kernel

private def box17503_8_gram377_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram377_run40.bind (run row17503Orientation.signs 5 0x927697a492a4a9749762))).map Grid.toRows)
private def box17503_8_gram377_run48 : Option (Grid 11) := box17503_8_gram377_run48Rows.map Grid.ofRows
private theorem box17503_8_gram377_run48_eq : (box17503_8_gram377_run40.bind (run row17503Orientation.signs 5 0x927697a492a4a9749762)) = box17503_8_gram377_run48 := by decide +kernel

private theorem box17503_8_gram377_run : box17503_8_gram375_right.bind (run row17503Orientation.signs 53 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a07375a154a151a89183518353a8a083a381) = box17503_8_gram377_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a07375a154a151a89183518353a8a083a381 box17503_8_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a073 box17503_8_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381 box17503_8_gram377_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a8 box17503_8_gram377_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a1 box17503_8_gram377_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a492a4a974976292a142a19781a25172514251a92121a0 box17503_8_gram377_run40_eq (box17503_8_gram377_run48_eq))))))

def box17503_8_gram377 : Tree 11 := .close 53 0x927697a492a4a974976292a142a19781a25172514251a92121a05187429692767285a9749183a08375a174a197819381a371a25182a021a075a871a85187a0879183a083a07387a19381a3717451a25171a870a8518787a5a07375a154a151a89183518353a8a083a381
private theorem box17503_8_gram377_checked : box17503_8_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram375_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram377_run (by decide +kernel)

def box17503_8_gram375 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram376 box17503_8_gram377
private theorem box17503_8_gram375_checked : box17503_8_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram375_run box17503_8_gram375_left_eq box17503_8_gram375_right_eq box17503_8_gram376_checked box17503_8_gram377_checked

def box17503_8_gram367 : Tree 11 := .split 0 0x0 8 10 (-71858036567558) box17503_8_gram368 box17503_8_gram375
theorem box17503_8_gram367_checked : box17503_8_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram366_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram367_run box17503_8_gram367_left_eq box17503_8_gram367_right_eq box17503_8_gram368_checked box17503_8_gram375_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
