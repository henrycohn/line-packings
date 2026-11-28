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
private def box17503_10_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1843_left.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_10_gram1844_run0 : Option (Grid 11) := box17503_10_gram1844_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1844_run0_eq : (box17503_10_gram1843_left.bind (run row17503Orientation.signs 1 0x9183)) = box17503_10_gram1844_run0 := by decide +kernel

private theorem box17503_10_gram1844_run : box17503_10_gram1843_left.bind (run row17503Orientation.signs 1 0x9183) = box17503_10_gram1844_run0 :=
  box17503_10_gram1844_run0_eq

private def box17503_10_gram1844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1844_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1844_left : Option (Grid 11) := box17503_10_gram1844_leftRows.map Grid.ofRows
private theorem box17503_10_gram1844_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1844_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1844_left := by decide +kernel

private def box17503_10_gram1844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1844_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1844_right : Option (Grid 11) := box17503_10_gram1844_rightRows.map Grid.ofRows
private theorem box17503_10_gram1844_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1844_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1844_right := by decide +kernel

private def box17503_10_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1844_left.bind (run row17503Orientation.signs 2 0x95a8a285))).map Grid.toRows)
private def box17503_10_gram1845_run0 : Option (Grid 11) := box17503_10_gram1845_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1845_run0_eq : (box17503_10_gram1844_left.bind (run row17503Orientation.signs 2 0x95a8a285)) = box17503_10_gram1845_run0 := by decide +kernel

private theorem box17503_10_gram1845_run : box17503_10_gram1844_left.bind (run row17503Orientation.signs 2 0x95a8a285) = box17503_10_gram1845_run0 :=
  box17503_10_gram1845_run0_eq

private def box17503_10_gram1845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1845_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1845_left : Option (Grid 11) := box17503_10_gram1845_leftRows.map Grid.ofRows
private theorem box17503_10_gram1845_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1845_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1845_left := by decide +kernel

private def box17503_10_gram1845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1845_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1845_right : Option (Grid 11) := box17503_10_gram1845_rightRows.map Grid.ofRows
private theorem box17503_10_gram1845_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1845_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1845_right := by decide +kernel

private def box17503_10_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1845_left.bind (run row17503Orientation.signs 4 0x91839381918484a1))).map Grid.toRows)
private def box17503_10_gram1846_run0 : Option (Grid 11) := box17503_10_gram1846_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1846_run0_eq : (box17503_10_gram1845_left.bind (run row17503Orientation.signs 4 0x91839381918484a1)) = box17503_10_gram1846_run0 := by decide +kernel

private theorem box17503_10_gram1846_run : box17503_10_gram1845_left.bind (run row17503Orientation.signs 4 0x91839381918484a1) = box17503_10_gram1846_run0 :=
  box17503_10_gram1846_run0_eq

private def box17503_10_gram1846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1846_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1846_left : Option (Grid 11) := box17503_10_gram1846_leftRows.map Grid.ofRows
private theorem box17503_10_gram1846_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1846_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1846_left := by decide +kernel

private def box17503_10_gram1846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1846_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1846_right : Option (Grid 11) := box17503_10_gram1846_rightRows.map Grid.ofRows
private theorem box17503_10_gram1846_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1846_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1846_right := by decide +kernel

private def box17503_10_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1846_left.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a853a851a8918484a1a381a081a9418031))).map Grid.toRows)
private def box17503_10_gram1847_run0 : Option (Grid 11) := box17503_10_gram1847_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1847_run0_eq : (box17503_10_gram1846_left.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a853a851a8918484a1a381a081a9418031)) = box17503_10_gram1847_run0 := by decide +kernel

private def box17503_10_gram1847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1847_run0.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a8))).map Grid.toRows)
private def box17503_10_gram1847_run8 : Option (Grid 11) := box17503_10_gram1847_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1847_run8_eq : (box17503_10_gram1847_run0.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a8)) = box17503_10_gram1847_run8 := by decide +kernel

private def box17503_10_gram1847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1847_run8.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8))).map Grid.toRows)
private def box17503_10_gram1847_run16 : Option (Grid 11) := box17503_10_gram1847_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1847_run16_eq : (box17503_10_gram1847_run8.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8)) = box17503_10_gram1847_run16 := by decide +kernel

private def box17503_10_gram1847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1847_run16.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0))).map Grid.toRows)
private def box17503_10_gram1847_run24 : Option (Grid 11) := box17503_10_gram1847_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1847_run24_eq : (box17503_10_gram1847_run16.bind (run row17503Orientation.signs 8 0x312021a4429342a0324092a84298a28582a042a0)) = box17503_10_gram1847_run24 := by decide +kernel

private def box17503_10_gram1847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1847_run24.bind (run row17503Orientation.signs 2 0x312021a4))).map Grid.toRows)
private def box17503_10_gram1847_run32 : Option (Grid 11) := box17503_10_gram1847_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1847_run32_eq : (box17503_10_gram1847_run24.bind (run row17503Orientation.signs 2 0x312021a4)) = box17503_10_gram1847_run32 := by decide +kernel

private theorem box17503_10_gram1847_run : box17503_10_gram1846_left.bind (run row17503Orientation.signs 34 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a853a851a8918484a1a381a081a9418031) = box17503_10_gram1847_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a853a851a8918484a1a381a081a9418031 box17503_10_gram1847_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a8 box17503_10_gram1847_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8 box17503_10_gram1847_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a4429342a0324092a84298a28582a042a0 box17503_10_gram1847_run24_eq (box17503_10_gram1847_run32_eq))))

def box17503_10_gram1847 : Tree 11 := .close 34 0x312021a4429342a0324092a84298a28582a042a0a28582a0a285928582a0a28582a093a8a943954354a143814081a251a94193a853a851a8918484a1a381a081a9418031
private theorem box17503_10_gram1847_checked : box17503_10_gram1847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1846_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1847_run (by decide +kernel)

private def box17503_10_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1846_right.bind (run row17503Orientation.signs 8 0x82a051a454a15081a25151a454a193a851a490814081a94151a89184918384a14381a0818031))).map Grid.toRows)
private def box17503_10_gram1848_run0 : Option (Grid 11) := box17503_10_gram1848_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1848_run0_eq : (box17503_10_gram1846_right.bind (run row17503Orientation.signs 8 0x82a051a454a15081a25151a454a193a851a490814081a94151a89184918384a14381a0818031)) = box17503_10_gram1848_run0 := by decide +kernel

private def box17503_10_gram1848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1848_run0.bind (run row17503Orientation.signs 8 0x82a051a454a15081a25151a454a193a851a490814081))).map Grid.toRows)
private def box17503_10_gram1848_run8 : Option (Grid 11) := box17503_10_gram1848_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1848_run8_eq : (box17503_10_gram1848_run0.bind (run row17503Orientation.signs 8 0x82a051a454a15081a25151a454a193a851a490814081)) = box17503_10_gram1848_run8 := by decide +kernel

private def box17503_10_gram1848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1848_run8.bind (run row17503Orientation.signs 3 0x82a051a454a1))).map Grid.toRows)
private def box17503_10_gram1848_run16 : Option (Grid 11) := box17503_10_gram1848_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1848_run16_eq : (box17503_10_gram1848_run8.bind (run row17503Orientation.signs 3 0x82a051a454a1)) = box17503_10_gram1848_run16 := by decide +kernel

private theorem box17503_10_gram1848_run : box17503_10_gram1846_right.bind (run row17503Orientation.signs 19 0x82a051a454a15081a25151a454a193a851a490814081a94151a89184918384a14381a0818031) = box17503_10_gram1848_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a051a454a15081a25151a454a193a851a490814081a94151a89184918384a14381a0818031 box17503_10_gram1848_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a051a454a15081a25151a454a193a851a490814081 box17503_10_gram1848_run8_eq (box17503_10_gram1848_run16_eq))

private def box17503_10_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1848_run16 0 0 8 10 (-17329054546780) false).map Grid.toRows)
private def box17503_10_gram1848_left : Option (Grid 11) := box17503_10_gram1848_leftRows.map Grid.ofRows
private theorem box17503_10_gram1848_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1848_run16 0 0 8 10 (-17329054546780) false = box17503_10_gram1848_left := by decide +kernel

private def box17503_10_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1848_run16 0 0 8 10 (-17329054546780) true).map Grid.toRows)
private def box17503_10_gram1848_right : Option (Grid 11) := box17503_10_gram1848_rightRows.map Grid.ofRows
private theorem box17503_10_gram1848_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1848_run16 0 0 8 10 (-17329054546780) true = box17503_10_gram1848_right := by decide +kernel

private def box17503_10_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1848_left.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a853a851a890a850a8a285a943a381a081))).map Grid.toRows)
private def box17503_10_gram1849_run0 : Option (Grid 11) := box17503_10_gram1849_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1849_run0_eq : (box17503_10_gram1848_left.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a853a851a890a850a8a285a943a381a081)) = box17503_10_gram1849_run0 := by decide +kernel

private def box17503_10_gram1849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1849_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a8))).map Grid.toRows)
private def box17503_10_gram1849_run8 : Option (Grid 11) := box17503_10_gram1849_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1849_run8_eq : (box17503_10_gram1849_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a8)) = box17503_10_gram1849_run8 := by decide +kernel

private def box17503_10_gram1849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1849_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285))).map Grid.toRows)
private def box17503_10_gram1849_run16 : Option (Grid 11) := box17503_10_gram1849_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1849_run16_eq : (box17503_10_gram1849_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285)) = box17503_10_gram1849_run16 := by decide +kernel

private def box17503_10_gram1849_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1849_run16.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a0418490958091809130))).map Grid.toRows)
private def box17503_10_gram1849_run24 : Option (Grid 11) := box17503_10_gram1849_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1849_run24_eq : (box17503_10_gram1849_run16.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a0418490958091809130)) = box17503_10_gram1849_run24 := by decide +kernel

private def box17503_10_gram1849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1849_run24.bind (run row17503Orientation.signs 3 0x9043905250a1))).map Grid.toRows)
private def box17503_10_gram1849_run32 : Option (Grid 11) := box17503_10_gram1849_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1849_run32_eq : (box17503_10_gram1849_run24.bind (run row17503Orientation.signs 3 0x9043905250a1)) = box17503_10_gram1849_run32 := by decide +kernel

private theorem box17503_10_gram1849_run : box17503_10_gram1848_left.bind (run row17503Orientation.signs 35 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a853a851a890a850a8a285a943a381a081) = box17503_10_gram1849_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a853a851a890a850a8a285a943a381a081 box17503_10_gram1849_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a8 box17503_10_gram1849_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285 box17503_10_gram1849_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9043905250a140a143819541a0418490958091809130 box17503_10_gram1849_run24_eq (box17503_10_gram1849_run32_eq))))

def box17503_10_gram1849 : Tree 11 := .close 35 0x9043905250a140a143819541a041849095809180913092a84098a2855092905282a092a8a285928582a0a285954354a182a095a893a853a851a890a850a8a285a943a381a081
private theorem box17503_10_gram1849_checked : box17503_10_gram1849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1848_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1849_run (by decide +kernel)

private def box17503_10_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1848_right.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a851a850a8a2859184a94384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1850_run0 : Option (Grid 11) := box17503_10_gram1850_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run0_eq : (box17503_10_gram1848_right.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a851a850a8a2859184a94384a1a381a081)) = box17503_10_gram1850_run0 := by decide +kernel

private def box17503_10_gram1850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run0.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a8))).map Grid.toRows)
private def box17503_10_gram1850_run8 : Option (Grid 11) := box17503_10_gram1850_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run8_eq : (box17503_10_gram1850_run0.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a8)) = box17503_10_gram1850_run8 := by decide +kernel

private def box17503_10_gram1850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run8.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4))).map Grid.toRows)
private def box17503_10_gram1850_run16 : Option (Grid 11) := box17503_10_gram1850_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run16_eq : (box17503_10_gram1850_run8.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4)) = box17503_10_gram1850_run16 := by decide +kernel

private def box17503_10_gram1850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run16.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183))).map Grid.toRows)
private def box17503_10_gram1850_run24 : Option (Grid 11) := box17503_10_gram1850_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run24_eq : (box17503_10_gram1850_run16.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183)) = box17503_10_gram1850_run24 := by decide +kernel

private def box17503_10_gram1850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run24.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a1))).map Grid.toRows)
private def box17503_10_gram1850_run32 : Option (Grid 11) := box17503_10_gram1850_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run32_eq : (box17503_10_gram1850_run24.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a1)) = box17503_10_gram1850_run32 := by decide +kernel

private def box17503_10_gram1850_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run32.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a8))).map Grid.toRows)
private def box17503_10_gram1850_run40 : Option (Grid 11) := box17503_10_gram1850_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run40_eq : (box17503_10_gram1850_run32.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a8)) = box17503_10_gram1850_run40 := by decide +kernel

private def box17503_10_gram1850_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run40.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0))).map Grid.toRows)
private def box17503_10_gram1850_run48 : Option (Grid 11) := box17503_10_gram1850_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run48_eq : (box17503_10_gram1850_run40.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0)) = box17503_10_gram1850_run48 := by decide +kernel

private def box17503_10_gram1850_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run48.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180))).map Grid.toRows)
private def box17503_10_gram1850_run56 : Option (Grid 11) := box17503_10_gram1850_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run56_eq : (box17503_10_gram1850_run48.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180)) = box17503_10_gram1850_run56 := by decide +kernel

private def box17503_10_gram1850_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run56.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1))).map Grid.toRows)
private def box17503_10_gram1850_run64 : Option (Grid 11) := box17503_10_gram1850_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run64_eq : (box17503_10_gram1850_run56.bind (run row17503Orientation.signs 8 0x421021a992a8a298409882a5a285928591a4a2932193905295a1)) = box17503_10_gram1850_run64 := by decide +kernel

private def box17503_10_gram1850_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1850_run64.bind (run row17503Orientation.signs 5 0x421021a992a8a2984098))).map Grid.toRows)
private def box17503_10_gram1850_run72 : Option (Grid 11) := box17503_10_gram1850_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1850_run72_eq : (box17503_10_gram1850_run64.bind (run row17503Orientation.signs 5 0x421021a992a8a2984098)) = box17503_10_gram1850_run72 := by decide +kernel

private theorem box17503_10_gram1850_run : box17503_10_gram1848_right.bind (run row17503Orientation.signs 77 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a851a850a8a2859184a94384a1a381a081) = box17503_10_gram1850_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a851a850a8a2859184a94384a1a381a081 box17503_10_gram1850_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a8 box17503_10_gram1850_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4 box17503_10_gram1850_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183 box17503_10_gram1850_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a1 box17503_10_gram1850_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a8 box17503_10_gram1850_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0 box17503_10_gram1850_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180 box17503_10_gram1850_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x421021a992a8a298409882a5a285928591a4a2932193905295a1 box17503_10_gram1850_run64_eq (box17503_10_gram1850_run72_eq)))))))))

def box17503_10_gram1850 : Tree 11 := .close 77 0x421021a992a8a298409882a5a285928591a4a2932193905295a1a39192514251a941954182a0a9809180213095a893a8a285328591a4905282a0a98095a892a8a285905282a0a98092a890a8a285905282a092a8a285954354a182a0a285a94182a0a285928551a49183954354a182a093a8a285a94182a051a4918354a14381a251215095a893a853a851a850a8a2859184a94384a1a381a081
private theorem box17503_10_gram1850_checked : box17503_10_gram1850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1848_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1850_run (by decide +kernel)

def box17503_10_gram1848 : Tree 11 := .split 19 0x82a051a454a15081a25151a454a193a851a490814081a94151a89184918384a14381a0818031 8 10 (-17329054546780) box17503_10_gram1849 box17503_10_gram1850
private theorem box17503_10_gram1848_checked : box17503_10_gram1848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1846_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1848_run box17503_10_gram1848_left_eq box17503_10_gram1848_right_eq box17503_10_gram1849_checked box17503_10_gram1850_checked

def box17503_10_gram1846 : Tree 11 := .split 4 0x91839381918484a1 1 8 (162490318342379) box17503_10_gram1847 box17503_10_gram1848
private theorem box17503_10_gram1846_checked : box17503_10_gram1846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1845_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1846_run box17503_10_gram1846_left_eq box17503_10_gram1846_right_eq box17503_10_gram1847_checked box17503_10_gram1848_checked

private def box17503_10_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1845_right.bind (run row17503Orientation.signs 8 0xa25151a4918354a19381904151a851a4918484a154a1a041))).map Grid.toRows)
private def box17503_10_gram1851_run0 : Option (Grid 11) := box17503_10_gram1851_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1851_run0_eq : (box17503_10_gram1845_right.bind (run row17503Orientation.signs 8 0xa25151a4918354a19381904151a851a4918484a154a1a041)) = box17503_10_gram1851_run0 := by decide +kernel

private def box17503_10_gram1851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1851_run0.bind (run row17503Orientation.signs 4 0xa25151a4918354a1))).map Grid.toRows)
private def box17503_10_gram1851_run8 : Option (Grid 11) := box17503_10_gram1851_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1851_run8_eq : (box17503_10_gram1851_run0.bind (run row17503Orientation.signs 4 0xa25151a4918354a1)) = box17503_10_gram1851_run8 := by decide +kernel

private theorem box17503_10_gram1851_run : box17503_10_gram1845_right.bind (run row17503Orientation.signs 12 0xa25151a4918354a19381904151a851a4918484a154a1a041) = box17503_10_gram1851_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25151a4918354a19381904151a851a4918484a154a1a041 box17503_10_gram1851_run0_eq (box17503_10_gram1851_run8_eq)

private def box17503_10_gram1851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1851_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1851_left : Option (Grid 11) := box17503_10_gram1851_leftRows.map Grid.ofRows
private theorem box17503_10_gram1851_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1851_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1851_left := by decide +kernel

private def box17503_10_gram1851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1851_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1851_right : Option (Grid 11) := box17503_10_gram1851_rightRows.map Grid.ofRows
private theorem box17503_10_gram1851_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1851_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1851_right := by decide +kernel

private def box17503_10_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1851_left.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a851a850a884a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_10_gram1852_run0 : Option (Grid 11) := box17503_10_gram1852_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1852_run0_eq : (box17503_10_gram1851_left.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a851a850a884a1a381a0815081a9418031)) = box17503_10_gram1852_run0 := by decide +kernel

private def box17503_10_gram1852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1852_run0.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a8))).map Grid.toRows)
private def box17503_10_gram1852_run8 : Option (Grid 11) := box17503_10_gram1852_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1852_run8_eq : (box17503_10_gram1852_run0.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a8)) = box17503_10_gram1852_run8 := by decide +kernel

private def box17503_10_gram1852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1852_run8.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a8))).map Grid.toRows)
private def box17503_10_gram1852_run16 : Option (Grid 11) := box17503_10_gram1852_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1852_run16_eq : (box17503_10_gram1852_run8.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a8)) = box17503_10_gram1852_run16 := by decide +kernel

private def box17503_10_gram1852_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1852_run16.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8))).map Grid.toRows)
private def box17503_10_gram1852_run24 : Option (Grid 11) := box17503_10_gram1852_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1852_run24_eq : (box17503_10_gram1852_run16.bind (run row17503Orientation.signs 8 0x8094409390524081954195809180913092a8a2855092905282a092a8)) = box17503_10_gram1852_run24 := by decide +kernel

private def box17503_10_gram1852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1852_run24.bind (run row17503Orientation.signs 6 0x809440939052408195419580))).map Grid.toRows)
private def box17503_10_gram1852_run32 : Option (Grid 11) := box17503_10_gram1852_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1852_run32_eq : (box17503_10_gram1852_run24.bind (run row17503Orientation.signs 6 0x809440939052408195419580)) = box17503_10_gram1852_run32 := by decide +kernel

private theorem box17503_10_gram1852_run : box17503_10_gram1851_left.bind (run row17503Orientation.signs 38 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a851a850a884a1a381a0815081a9418031) = box17503_10_gram1852_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a851a850a884a1a381a0815081a9418031 box17503_10_gram1852_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a8 box17503_10_gram1852_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a8 box17503_10_gram1852_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8094409390524081954195809180913092a8a2855092905282a092a8 box17503_10_gram1852_run24_eq (box17503_10_gram1852_run32_eq))))

def box17503_10_gram1852 : Tree 11 := .close 38 0x8094409390524081954195809180913092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a285a9439543438182a093a853a851a850a884a1a381a0815081a9418031
private theorem box17503_10_gram1852_checked : box17503_10_gram1852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1851_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1852_run (by decide +kernel)

private def box17503_10_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1851_right.bind (run row17503Orientation.signs 7 0x93a851a8a38143815081a9418031))).map Grid.toRows)
private def box17503_10_gram1853_run0 : Option (Grid 11) := box17503_10_gram1853_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1853_run0_eq : (box17503_10_gram1851_right.bind (run row17503Orientation.signs 7 0x93a851a8a38143815081a9418031)) = box17503_10_gram1853_run0 := by decide +kernel

private theorem box17503_10_gram1853_run : box17503_10_gram1851_right.bind (run row17503Orientation.signs 7 0x93a851a8a38143815081a9418031) = box17503_10_gram1853_run0 :=
  box17503_10_gram1853_run0_eq

private def box17503_10_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1853_run0 0 0 1 10 (167632940154657) false).map Grid.toRows)
private def box17503_10_gram1853_left : Option (Grid 11) := box17503_10_gram1853_leftRows.map Grid.ofRows
private theorem box17503_10_gram1853_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1853_run0 0 0 1 10 (167632940154657) false = box17503_10_gram1853_left := by decide +kernel

private def box17503_10_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1853_run0 0 0 1 10 (167632940154657) true).map Grid.toRows)
private def box17503_10_gram1853_right : Option (Grid 11) := box17503_10_gram1853_rightRows.map Grid.ofRows
private theorem box17503_10_gram1853_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1853_run0 0 0 1 10 (167632940154657) true = box17503_10_gram1853_right := by decide +kernel

private def box17503_10_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1853_left.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a850a851a49184a94384a154a1a081a251))).map Grid.toRows)
private def box17503_10_gram1854_run0 : Option (Grid 11) := box17503_10_gram1854_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1854_run0_eq : (box17503_10_gram1853_left.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a850a851a49184a94384a154a1a081a251)) = box17503_10_gram1854_run0 := by decide +kernel

private def box17503_10_gram1854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1854_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a8))).map Grid.toRows)
private def box17503_10_gram1854_run8 : Option (Grid 11) := box17503_10_gram1854_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1854_run8_eq : (box17503_10_gram1854_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a8)) = box17503_10_gram1854_run8 := by decide +kernel

private def box17503_10_gram1854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1854_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98091804098905254a1928551a4))).map Grid.toRows)
private def box17503_10_gram1854_run16 : Option (Grid 11) := box17503_10_gram1854_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1854_run16_eq : (box17503_10_gram1854_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a98091804098905254a1928551a4)) = box17503_10_gram1854_run16 := by decide +kernel

private def box17503_10_gram1854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1854_run16.bind (run row17503Orientation.signs 5 0x905290a150a1a9419541))).map Grid.toRows)
private def box17503_10_gram1854_run24 : Option (Grid 11) := box17503_10_gram1854_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1854_run24_eq : (box17503_10_gram1854_run16.bind (run row17503Orientation.signs 5 0x905290a150a1a9419541)) = box17503_10_gram1854_run24 := by decide +kernel

private theorem box17503_10_gram1854_run : box17503_10_gram1853_left.bind (run row17503Orientation.signs 29 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a850a851a49184a94384a154a1a081a251) = box17503_10_gram1854_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a850a851a49184a94384a154a1a081a251 box17503_10_gram1854_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a8 box17503_10_gram1854_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a150a1a9419541a041a98091804098905254a1928551a4 box17503_10_gram1854_run16_eq (box17503_10_gram1854_run24_eq)))

def box17503_10_gram1854 : Tree 11 := .close 29 0x905290a150a1a9419541a041a98091804098905254a1928551a49183954354a182a093a853a851a890a850a851a49184a94384a154a1a081a251
private theorem box17503_10_gram1854_checked : box17503_10_gram1854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1853_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1854_run (by decide +kernel)

private def box17503_10_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1853_right.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1855_run0 : Option (Grid 11) := box17503_10_gram1855_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1855_run0_eq : (box17503_10_gram1853_right.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_10_gram1855_run0 := by decide +kernel

private def box17503_10_gram1855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1855_run0.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a8))).map Grid.toRows)
private def box17503_10_gram1855_run8 : Option (Grid 11) := box17503_10_gram1855_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1855_run8_eq : (box17503_10_gram1855_run0.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a8)) = box17503_10_gram1855_run8 := by decide +kernel

private def box17503_10_gram1855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1855_run8.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943))).map Grid.toRows)
private def box17503_10_gram1855_run16 : Option (Grid 11) := box17503_10_gram1855_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1855_run16_eq : (box17503_10_gram1855_run8.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943)) = box17503_10_gram1855_run16 := by decide +kernel

private def box17503_10_gram1855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1855_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_10_gram1855_run24 : Option (Grid 11) := box17503_10_gram1855_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1855_run24_eq : (box17503_10_gram1855_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_10_gram1855_run24 := by decide +kernel

private theorem box17503_10_gram1855_run : box17503_10_gram1853_right.bind (run row17503Orientation.signs 26 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4a94384a154a140a1a381a081a251) = box17503_10_gram1855_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4a94384a154a140a1a381a081a251 box17503_10_gram1855_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a8 box17503_10_gram1855_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809440939052508193a890a8928551a4a943 box17503_10_gram1855_run16_eq (box17503_10_gram1855_run24_eq)))

def box17503_10_gram1855 : Tree 11 := .close 26 0x4098809440939052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_10_gram1855_checked : box17503_10_gram1855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1853_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1855_run (by decide +kernel)

def box17503_10_gram1853 : Tree 11 := .split 7 0x93a851a8a38143815081a9418031 1 10 (167632940154657) box17503_10_gram1854 box17503_10_gram1855
private theorem box17503_10_gram1853_checked : box17503_10_gram1853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1851_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1853_run box17503_10_gram1853_left_eq box17503_10_gram1853_right_eq box17503_10_gram1854_checked box17503_10_gram1855_checked

def box17503_10_gram1851 : Tree 11 := .split 12 0xa25151a4918354a19381904151a851a4918484a154a1a041 1 8 (162490318342379) box17503_10_gram1852 box17503_10_gram1853
private theorem box17503_10_gram1851_checked : box17503_10_gram1851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1845_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1851_run box17503_10_gram1851_left_eq box17503_10_gram1851_right_eq box17503_10_gram1852_checked box17503_10_gram1853_checked

def box17503_10_gram1845 : Tree 11 := .split 2 0x95a8a285 1 10 (161370278254329) box17503_10_gram1846 box17503_10_gram1851
private theorem box17503_10_gram1845_checked : box17503_10_gram1845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1844_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1845_run box17503_10_gram1845_left_eq box17503_10_gram1845_right_eq box17503_10_gram1846_checked box17503_10_gram1851_checked

private def box17503_10_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1844_right.bind (run row17503Orientation.signs 6 0x938195a853a8a285918484a1))).map Grid.toRows)
private def box17503_10_gram1856_run0 : Option (Grid 11) := box17503_10_gram1856_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1856_run0_eq : (box17503_10_gram1844_right.bind (run row17503Orientation.signs 6 0x938195a853a8a285918484a1)) = box17503_10_gram1856_run0 := by decide +kernel

private theorem box17503_10_gram1856_run : box17503_10_gram1844_right.bind (run row17503Orientation.signs 6 0x938195a853a8a285918484a1) = box17503_10_gram1856_run0 :=
  box17503_10_gram1856_run0_eq

private def box17503_10_gram1856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1856_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1856_left : Option (Grid 11) := box17503_10_gram1856_leftRows.map Grid.ofRows
private theorem box17503_10_gram1856_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1856_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1856_left := by decide +kernel

private def box17503_10_gram1856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1856_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1856_right : Option (Grid 11) := box17503_10_gram1856_rightRows.map Grid.ofRows
private theorem box17503_10_gram1856_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1856_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1856_right := by decide +kernel

private def box17503_10_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1856_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a94151a4918354a153a851a851a4918484a1a381))).map Grid.toRows)
private def box17503_10_gram1857_run0 : Option (Grid 11) := box17503_10_gram1857_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1857_run0_eq : (box17503_10_gram1856_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a94151a4918354a153a851a851a4918484a1a381)) = box17503_10_gram1857_run0 := by decide +kernel

private def box17503_10_gram1857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1857_run0.bind (run row17503Orientation.signs 5 0x93a851a454a1a94151a4))).map Grid.toRows)
private def box17503_10_gram1857_run8 : Option (Grid 11) := box17503_10_gram1857_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1857_run8_eq : (box17503_10_gram1857_run0.bind (run row17503Orientation.signs 5 0x93a851a454a1a94151a4)) = box17503_10_gram1857_run8 := by decide +kernel

private theorem box17503_10_gram1857_run : box17503_10_gram1856_left.bind (run row17503Orientation.signs 13 0x93a851a454a1a94151a4918354a153a851a851a4918484a1a381) = box17503_10_gram1857_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a851a454a1a94151a4918354a153a851a851a4918484a1a381 box17503_10_gram1857_run0_eq (box17503_10_gram1857_run8_eq)

private def box17503_10_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1857_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1857_left : Option (Grid 11) := box17503_10_gram1857_leftRows.map Grid.ofRows
private theorem box17503_10_gram1857_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1857_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1857_left := by decide +kernel

private def box17503_10_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1857_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1857_right : Option (Grid 11) := box17503_10_gram1857_rightRows.map Grid.ofRows
private theorem box17503_10_gram1857_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1857_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1857_right := by decide +kernel

private def box17503_10_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1857_left.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943a3814381a08190814081a25180316120))).map Grid.toRows)
private def box17503_10_gram1858_run0 : Option (Grid 11) := box17503_10_gram1858_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1858_run0_eq : (box17503_10_gram1857_left.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943a3814381a08190814081a25180316120)) = box17503_10_gram1858_run0 := by decide +kernel

private def box17503_10_gram1858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1858_run0.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943))).map Grid.toRows)
private def box17503_10_gram1858_run8 : Option (Grid 11) := box17503_10_gram1858_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1858_run8_eq : (box17503_10_gram1858_run0.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943)) = box17503_10_gram1858_run8 := by decide +kernel

private def box17503_10_gram1858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1858_run8.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a0))).map Grid.toRows)
private def box17503_10_gram1858_run16 : Option (Grid 11) := box17503_10_gram1858_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1858_run16_eq : (box17503_10_gram1858_run8.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a0)) = box17503_10_gram1858_run16 := by decide +kernel

private def box17503_10_gram1858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1858_run16.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a06450))).map Grid.toRows)
private def box17503_10_gram1858_run24 : Option (Grid 11) := box17503_10_gram1858_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1858_run24_eq : (box17503_10_gram1858_run16.bind (run row17503Orientation.signs 8 0x9062603232919231213032106394219332a06450)) = box17503_10_gram1858_run24 := by decide +kernel

private def box17503_10_gram1858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1858_run24.bind (run row17503Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box17503_10_gram1858_run32 : Option (Grid 11) := box17503_10_gram1858_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1858_run32_eq : (box17503_10_gram1858_run24.bind (run row17503Orientation.signs 2 0x90626032)) = box17503_10_gram1858_run32 := by decide +kernel

private theorem box17503_10_gram1858_run : box17503_10_gram1857_left.bind (run row17503Orientation.signs 34 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943a3814381a08190814081a25180316120) = box17503_10_gram1858_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943a3814381a08190814081a25180316120 box17503_10_gram1858_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943 box17503_10_gram1858_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a0 box17503_10_gram1858_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9062603232919231213032106394219332a06450 box17503_10_gram1858_run24_eq (box17503_10_gram1858_run32_eq))))

def box17503_10_gram1858 : Tree 11 := .close 34 0x9062603232919231213032106394219332a0645032859184918354a143814081657184a082a075a893a853a851a890a850a8a943a3814381a08190814081a25180316120
private theorem box17503_10_gram1858_checked : box17503_10_gram1858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1857_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1858_run (by decide +kernel)

private def box17503_10_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1857_right.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1a3814381a08150814251903180316120))).map Grid.toRows)
private def box17503_10_gram1859_run0 : Option (Grid 11) := box17503_10_gram1859_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1859_run0_eq : (box17503_10_gram1857_right.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1a3814381a08150814251903180316120)) = box17503_10_gram1859_run0 := by decide +kernel

private def box17503_10_gram1859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1859_run0.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1))).map Grid.toRows)
private def box17503_10_gram1859_run8 : Option (Grid 11) := box17503_10_gram1859_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1859_run8_eq : (box17503_10_gram1859_run0.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1)) = box17503_10_gram1859_run8 := by decide +kernel

private def box17503_10_gram1859_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1859_run8.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a8))).map Grid.toRows)
private def box17503_10_gram1859_run16 : Option (Grid 11) := box17503_10_gram1859_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1859_run16_eq : (box17503_10_gram1859_run8.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a8)) = box17503_10_gram1859_run16 := by decide +kernel

private def box17503_10_gram1859_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1859_run16.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a16571))).map Grid.toRows)
private def box17503_10_gram1859_run24 : Option (Grid 11) := box17503_10_gram1859_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1859_run24_eq : (box17503_10_gram1859_run16.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a16571)) = box17503_10_gram1859_run24 := by decide +kernel

private def box17503_10_gram1859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1859_run24.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a94195419231))).map Grid.toRows)
private def box17503_10_gram1859_run32 : Option (Grid 11) := box17503_10_gram1859_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1859_run32_eq : (box17503_10_gram1859_run24.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a94195419231)) = box17503_10_gram1859_run32 := by decide +kernel

private def box17503_10_gram1859_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1859_run32.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394))).map Grid.toRows)
private def box17503_10_gram1859_run40 : Option (Grid 11) := box17503_10_gram1859_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1859_run40_eq : (box17503_10_gram1859_run32.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192313240213093a842966394)) = box17503_10_gram1859_run40 := by decide +kernel

private def box17503_10_gram1859_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1859_run40.bind (run row17503Orientation.signs 5 0x42104098215442939062))).map Grid.toRows)
private def box17503_10_gram1859_run48 : Option (Grid 11) := box17503_10_gram1859_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1859_run48_eq : (box17503_10_gram1859_run40.bind (run row17503Orientation.signs 5 0x42104098215442939062)) = box17503_10_gram1859_run48 := by decide +kernel

private theorem box17503_10_gram1859_run : box17503_10_gram1857_right.bind (run row17503Orientation.signs 53 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1a3814381a08150814251903180316120) = box17503_10_gram1859_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1a3814381a08150814251903180316120 box17503_10_gram1859_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1 box17503_10_gram1859_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a8 box17503_10_gram1859_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a16571 box17503_10_gram1859_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a94195419231 box17503_10_gram1859_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x421040982154429390626032425192313240213093a842966394 box17503_10_gram1859_run40_eq (box17503_10_gram1859_run48_eq))))))

def box17503_10_gram1859 : Tree 11 := .close 53 0x421040982154429390626032425192313240213093a842966394325454a1925142514051a941954192316450213093a851a43254918354a1657142514051a941213075a893a853a851a850a843989184325487a39183a94384a1a3814381a08150814251903180316120
private theorem box17503_10_gram1859_checked : box17503_10_gram1859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1857_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1859_run (by decide +kernel)

def box17503_10_gram1857 : Tree 11 := .split 13 0x93a851a454a1a94151a4918354a153a851a851a4918484a1a381 1 8 (162490318342379) box17503_10_gram1858 box17503_10_gram1859
private theorem box17503_10_gram1857_checked : box17503_10_gram1857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1856_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1857_run box17503_10_gram1857_left_eq box17503_10_gram1857_right_eq box17503_10_gram1858_checked box17503_10_gram1859_checked

private def box17503_10_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1856_right.bind (run row17503Orientation.signs 8 0x93a851a4325454a14251a941903151a4918354a1438151a851a4918484a1a041))).map Grid.toRows)
private def box17503_10_gram1860_run0 : Option (Grid 11) := box17503_10_gram1860_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1860_run0_eq : (box17503_10_gram1856_right.bind (run row17503Orientation.signs 8 0x93a851a4325454a14251a941903151a4918354a1438151a851a4918484a1a041)) = box17503_10_gram1860_run0 := by decide +kernel

private def box17503_10_gram1860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1860_run0.bind (run row17503Orientation.signs 8 0x93a851a4325454a14251a941903151a4))).map Grid.toRows)
private def box17503_10_gram1860_run8 : Option (Grid 11) := box17503_10_gram1860_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1860_run8_eq : (box17503_10_gram1860_run0.bind (run row17503Orientation.signs 8 0x93a851a4325454a14251a941903151a4)) = box17503_10_gram1860_run8 := by decide +kernel

private theorem box17503_10_gram1860_run : box17503_10_gram1856_right.bind (run row17503Orientation.signs 16 0x93a851a4325454a14251a941903151a4918354a1438151a851a4918484a1a041) = box17503_10_gram1860_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a851a4325454a14251a941903151a4918354a1438151a851a4918484a1a041 box17503_10_gram1860_run0_eq (box17503_10_gram1860_run8_eq)

private def box17503_10_gram1860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1860_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1860_left : Option (Grid 11) := box17503_10_gram1860_leftRows.map Grid.ofRows
private theorem box17503_10_gram1860_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1860_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1860_left := by decide +kernel

private def box17503_10_gram1860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1860_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1860_right : Option (Grid 11) := box17503_10_gram1860_rightRows.map Grid.ofRows
private theorem box17503_10_gram1860_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1860_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1860_right := by decide +kernel

private def box17503_10_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1860_left.bind (run row17503Orientation.signs 8 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254a94384a1a3814381a081a25180312130))).map Grid.toRows)
private def box17503_10_gram1861_run0 : Option (Grid 11) := box17503_10_gram1861_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1861_run0_eq : (box17503_10_gram1860_left.bind (run row17503Orientation.signs 8 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254a94384a1a3814381a081a25180312130)) = box17503_10_gram1861_run0 := by decide +kernel

private def box17503_10_gram1861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1861_run0.bind (run row17503Orientation.signs 8 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254))).map Grid.toRows)
private def box17503_10_gram1861_run8 : Option (Grid 11) := box17503_10_gram1861_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1861_run8_eq : (box17503_10_gram1861_run0.bind (run row17503Orientation.signs 8 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254)) = box17503_10_gram1861_run8 := by decide +kernel

private def box17503_10_gram1861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1861_run8.bind (run row17503Orientation.signs 8 0x321021a432944293425192312130321051a4219354a132a0213032854381))).map Grid.toRows)
private def box17503_10_gram1861_run16 : Option (Grid 11) := box17503_10_gram1861_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1861_run16_eq : (box17503_10_gram1861_run8.bind (run row17503Orientation.signs 8 0x321021a432944293425192312130321051a4219354a132a0213032854381)) = box17503_10_gram1861_run16 := by decide +kernel

private def box17503_10_gram1861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1861_run16.bind (run row17503Orientation.signs 7 0x321021a432944293425192312130))).map Grid.toRows)
private def box17503_10_gram1861_run24 : Option (Grid 11) := box17503_10_gram1861_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1861_run24_eq : (box17503_10_gram1861_run16.bind (run row17503Orientation.signs 7 0x321021a432944293425192312130)) = box17503_10_gram1861_run24 := by decide +kernel

private theorem box17503_10_gram1861_run : box17503_10_gram1860_left.bind (run row17503Orientation.signs 31 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254a94384a1a3814381a081a25180312130) = box17503_10_gram1861_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254a94384a1a3814381a081a25180312130 box17503_10_gram1861_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254 box17503_10_gram1861_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a432944293425192312130321051a4219354a132a0213032854381 box17503_10_gram1861_run16_eq (box17503_10_gram1861_run24_eq)))

def box17503_10_gram1861 : Tree 11 := .close 31 0x321021a432944293425192312130321051a4219354a132a0213032854381a25182a0213093a853a851a891843254a94384a1a3814381a081a25180312130
private theorem box17503_10_gram1861_checked : box17503_10_gram1861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1860_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1861_run (by decide +kernel)

private def box17503_10_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1860_right.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a94384a1a38153814381a0815081a2518031))).map Grid.toRows)
private def box17503_10_gram1862_run0 : Option (Grid 11) := box17503_10_gram1862_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1862_run0_eq : (box17503_10_gram1860_right.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a94384a1a38153814381a0815081a2518031)) = box17503_10_gram1862_run0 := by decide +kernel

private def box17503_10_gram1862_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1862_run0.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a943))).map Grid.toRows)
private def box17503_10_gram1862_run8 : Option (Grid 11) := box17503_10_gram1862_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1862_run8_eq : (box17503_10_gram1862_run0.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a943)) = box17503_10_gram1862_run8 := by decide +kernel

private def box17503_10_gram1862_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1862_run8.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a882a5928551a49183954354a1))).map Grid.toRows)
private def box17503_10_gram1862_run16 : Option (Grid 11) := box17503_10_gram1862_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1862_run16_eq : (box17503_10_gram1862_run8.bind (run row17503Orientation.signs 8 0xa84084104098905250814051954192a882a5928551a49183954354a1)) = box17503_10_gram1862_run16 := by decide +kernel

private def box17503_10_gram1862_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1862_run16.bind (run row17503Orientation.signs 6 0xa84084104098905250814051))).map Grid.toRows)
private def box17503_10_gram1862_run24 : Option (Grid 11) := box17503_10_gram1862_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1862_run24_eq : (box17503_10_gram1862_run16.bind (run row17503Orientation.signs 6 0xa84084104098905250814051)) = box17503_10_gram1862_run24 := by decide +kernel

private theorem box17503_10_gram1862_run : box17503_10_gram1860_right.bind (run row17503Orientation.signs 30 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a94384a1a38153814381a0815081a2518031) = box17503_10_gram1862_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a94384a1a38153814381a0815081a2518031 box17503_10_gram1862_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a943 box17503_10_gram1862_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa84084104098905250814051954192a882a5928551a49183954354a1 box17503_10_gram1862_run16_eq (box17503_10_gram1862_run24_eq)))

def box17503_10_gram1862 : Tree 11 := .close 30 0xa84084104098905250814051954192a882a5928551a49183954354a1a25182a0215093a891a851a850a8a94384a1a38153814381a0815081a2518031
private theorem box17503_10_gram1862_checked : box17503_10_gram1862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1860_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1862_run (by decide +kernel)

def box17503_10_gram1860 : Tree 11 := .split 16 0x93a851a4325454a14251a941903151a4918354a1438151a851a4918484a1a041 1 8 (162490318342379) box17503_10_gram1861 box17503_10_gram1862
private theorem box17503_10_gram1860_checked : box17503_10_gram1860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1856_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1860_run box17503_10_gram1860_left_eq box17503_10_gram1860_right_eq box17503_10_gram1861_checked box17503_10_gram1862_checked

def box17503_10_gram1856 : Tree 11 := .split 6 0x938195a853a8a285918484a1 1 10 (161370278254329) box17503_10_gram1857 box17503_10_gram1860
private theorem box17503_10_gram1856_checked : box17503_10_gram1856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1844_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1856_run box17503_10_gram1856_left_eq box17503_10_gram1856_right_eq box17503_10_gram1857_checked box17503_10_gram1860_checked

def box17503_10_gram1844 : Tree 11 := .split 1 0x9183 8 10 (-11066392646451) box17503_10_gram1845 box17503_10_gram1856
theorem box17503_10_gram1844_checked : box17503_10_gram1844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1843_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1844_run box17503_10_gram1844_left_eq box17503_10_gram1844_right_eq box17503_10_gram1845_checked box17503_10_gram1856_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
