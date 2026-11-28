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
private def box17503_15_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1903_left.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_15_gram1904_run0 : Option (Grid 11) := box17503_15_gram1904_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1904_run0_eq : (box17503_15_gram1903_left.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_15_gram1904_run0 := by decide +kernel

private theorem box17503_15_gram1904_run : box17503_15_gram1903_left.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_15_gram1904_run0 :=
  box17503_15_gram1904_run0_eq

private def box17503_15_gram1904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1904_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1904_left : Option (Grid 11) := box17503_15_gram1904_leftRows.map Grid.ofRows
private theorem box17503_15_gram1904_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1904_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1904_left := by decide +kernel

private def box17503_15_gram1904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1904_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1904_right : Option (Grid 11) := box17503_15_gram1904_rightRows.map Grid.ofRows
private theorem box17503_15_gram1904_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1904_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1904_right := by decide +kernel

private def box17503_15_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1904_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a8a38193818031))).map Grid.toRows)
private def box17503_15_gram1905_run0 : Option (Grid 11) := box17503_15_gram1905_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1905_run0_eq : (box17503_15_gram1904_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a8a38193818031)) = box17503_15_gram1905_run0 := by decide +kernel

private theorem box17503_15_gram1905_run : box17503_15_gram1904_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a8a38193818031) = box17503_15_gram1905_run0 :=
  box17503_15_gram1905_run0_eq

private def box17503_15_gram1905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1905_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1905_left : Option (Grid 11) := box17503_15_gram1905_leftRows.map Grid.ofRows
private theorem box17503_15_gram1905_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1905_run0 0 0 1 10 (133563052548788) false = box17503_15_gram1905_left := by decide +kernel

private def box17503_15_gram1905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1905_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1905_right : Option (Grid 11) := box17503_15_gram1905_rightRows.map Grid.ofRows
private theorem box17503_15_gram1905_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1905_run0 0 0 1 10 (133563052548788) true = box17503_15_gram1905_right := by decide +kernel

private def box17503_15_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1905_left.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_15_gram1906_run0 : Option (Grid 11) := box17503_15_gram1906_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1906_run0_eq : (box17503_15_gram1905_left.bind (run row17503Orientation.signs 1 0xa941)) = box17503_15_gram1906_run0 := by decide +kernel

private theorem box17503_15_gram1906_run : box17503_15_gram1905_left.bind (run row17503Orientation.signs 1 0xa941) = box17503_15_gram1906_run0 :=
  box17503_15_gram1906_run0_eq

private def box17503_15_gram1906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1906_run0 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1906_left : Option (Grid 11) := box17503_15_gram1906_leftRows.map Grid.ofRows
private theorem box17503_15_gram1906_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1906_run0 0 0 8 10 (-72169850332888) false = box17503_15_gram1906_left := by decide +kernel

private def box17503_15_gram1906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1906_run0 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1906_right : Option (Grid 11) := box17503_15_gram1906_rightRows.map Grid.ofRows
private theorem box17503_15_gram1906_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1906_run0 0 0 8 10 (-72169850332888) true = box17503_15_gram1906_right := by decide +kernel

private def box17503_15_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1906_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8a943438193a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1907_run0 : Option (Grid 11) := box17503_15_gram1907_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1907_run0_eq : (box17503_15_gram1906_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8a943438193a891a851a884a1a381a081)) = box17503_15_gram1907_run0 := by decide +kernel

private def box17503_15_gram1907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1907_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8))).map Grid.toRows)
private def box17503_15_gram1907_run8 : Option (Grid 11) := box17503_15_gram1907_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1907_run8_eq : (box17503_15_gram1907_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8)) = box17503_15_gram1907_run8 := by decide +kernel

private def box17503_15_gram1907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1907_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a943))).map Grid.toRows)
private def box17503_15_gram1907_run16 : Option (Grid 11) := box17503_15_gram1907_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1907_run16_eq : (box17503_15_gram1907_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a943)) = box17503_15_gram1907_run16 := by decide +kernel

private def box17503_15_gram1907_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1907_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a251))).map Grid.toRows)
private def box17503_15_gram1907_run24 : Option (Grid 11) := box17503_15_gram1907_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1907_run24_eq : (box17503_15_gram1907_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a251)) = box17503_15_gram1907_run24 := by decide +kernel

private def box17503_15_gram1907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1907_run24.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_15_gram1907_run32 : Option (Grid 11) := box17503_15_gram1907_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1907_run32_eq : (box17503_15_gram1907_run24.bind (run row17503Orientation.signs 1 0xa251)) = box17503_15_gram1907_run32 := by decide +kernel

private theorem box17503_15_gram1907_run : box17503_15_gram1906_left.bind (run row17503Orientation.signs 33 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8a943438193a891a851a884a1a381a081) = box17503_15_gram1907_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8a943438193a891a851a884a1a381a081 box17503_15_gram1907_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8 box17503_15_gram1907_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a943 box17503_15_gram1907_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a285a25121a08295a251 box17503_15_gram1907_run24_eq (box17503_15_gram1907_run32_eq))))

private def box17503_15_gram1907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1907_run32 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1907_left : Option (Grid 11) := box17503_15_gram1907_leftRows.map Grid.ofRows
private theorem box17503_15_gram1907_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1907_run32 0 0 1 8 (183193870188513) false = box17503_15_gram1907_left := by decide +kernel

private def box17503_15_gram1907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1907_run32 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1907_right : Option (Grid 11) := box17503_15_gram1907_rightRows.map Grid.ofRows
private theorem box17503_15_gram1907_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1907_run32 0 0 1 8 (183193870188513) true = box17503_15_gram1907_right := by decide +kernel

private def box17503_15_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1907_left.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a94384a140a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1908_run0 : Option (Grid 11) := box17503_15_gram1908_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1908_run0_eq : (box17503_15_gram1907_left.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a94384a140a1a3814381a081a251803121a0)) = box17503_15_gram1908_run0 := by decide +kernel

private def box17503_15_gram1908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1908_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a943))).map Grid.toRows)
private def box17503_15_gram1908_run8 : Option (Grid 11) := box17503_15_gram1908_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1908_run8_eq : (box17503_15_gram1908_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a943)) = box17503_15_gram1908_run8 := by decide +kernel

private def box17503_15_gram1908_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1908_run8.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a14381a25142513251502121a0))).map Grid.toRows)
private def box17503_15_gram1908_run16 : Option (Grid 11) := box17503_15_gram1908_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1908_run16_eq : (box17503_15_gram1908_run8.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a14381a25142513251502121a0)) = box17503_15_gram1908_run16 := by decide +kernel

private def box17503_15_gram1908_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1908_run16.bind (run row17503Orientation.signs 4 0x20544293509254a1))).map Grid.toRows)
private def box17503_15_gram1908_run24 : Option (Grid 11) := box17503_15_gram1908_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1908_run24_eq : (box17503_15_gram1908_run16.bind (run row17503Orientation.signs 4 0x20544293509254a1)) = box17503_15_gram1908_run24 := by decide +kernel

private theorem box17503_15_gram1908_run : box17503_15_gram1907_left.bind (run row17503Orientation.signs 28 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a94384a140a1a3814381a081a251803121a0) = box17503_15_gram1908_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a94384a140a1a3814381a081a251803121a0 box17503_15_gram1908_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a943 box17503_15_gram1908_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x20544293509254a192a142a14381a25142513251502121a0 box17503_15_gram1908_run16_eq (box17503_15_gram1908_run24_eq)))

def box17503_15_gram1908 : Tree 11 := .close 28 0x20544293509254a192a142a14381a25142513251502121a0321093a853a851a890a850a89184a94384a140a1a3814381a081a251803121a0
private theorem box17503_15_gram1908_checked : box17503_15_gram1908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1907_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1908_run (by decide +kernel)

private def box17503_15_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1907_right.bind (run row17503Orientation.signs 8 0x321021a43254429354a192a14381a25142512130321032a993a8a94384a1a3814381))).map Grid.toRows)
private def box17503_15_gram1909_run0 : Option (Grid 11) := box17503_15_gram1909_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1909_run0_eq : (box17503_15_gram1907_right.bind (run row17503Orientation.signs 8 0x321021a43254429354a192a14381a25142512130321032a993a8a94384a1a3814381)) = box17503_15_gram1909_run0 := by decide +kernel

private def box17503_15_gram1909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1909_run0.bind (run row17503Orientation.signs 8 0x321021a43254429354a192a14381a2514251))).map Grid.toRows)
private def box17503_15_gram1909_run8 : Option (Grid 11) := box17503_15_gram1909_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1909_run8_eq : (box17503_15_gram1909_run0.bind (run row17503Orientation.signs 8 0x321021a43254429354a192a14381a2514251)) = box17503_15_gram1909_run8 := by decide +kernel

private def box17503_15_gram1909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1909_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram1909_run16 : Option (Grid 11) := box17503_15_gram1909_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1909_run16_eq : (box17503_15_gram1909_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram1909_run16 := by decide +kernel

private theorem box17503_15_gram1909_run : box17503_15_gram1907_right.bind (run row17503Orientation.signs 17 0x321021a43254429354a192a14381a25142512130321032a993a8a94384a1a3814381) = box17503_15_gram1909_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321021a43254429354a192a14381a25142512130321032a993a8a94384a1a3814381 box17503_15_gram1909_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43254429354a192a14381a2514251 box17503_15_gram1909_run8_eq (box17503_15_gram1909_run16_eq))

def box17503_15_gram1909 : Tree 11 := .close 17 0x321021a43254429354a192a14381a25142512130321032a993a8a94384a1a3814381
private theorem box17503_15_gram1909_checked : box17503_15_gram1909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1907_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1909_run (by decide +kernel)

def box17503_15_gram1907 : Tree 11 := .split 33 0xa25121a0a25121a0a285a25121a08295a25121a095a893a8a285a94393a88295a94392a1a25121a095a893a8a943a25193a8a943438193a891a851a884a1a381a081 1 8 (183193870188513) box17503_15_gram1908 box17503_15_gram1909
private theorem box17503_15_gram1907_checked : box17503_15_gram1907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1906_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1907_run box17503_15_gram1907_left_eq box17503_15_gram1907_right_eq box17503_15_gram1908_checked box17503_15_gram1909_checked

private def box17503_15_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1906_right.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a853a851a850a884a190a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1910_run0 : Option (Grid 11) := box17503_15_gram1910_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1910_run0_eq : (box17503_15_gram1906_right.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a853a851a850a884a190a140a1a381a081)) = box17503_15_gram1910_run0 := by decide +kernel

private def box17503_15_gram1910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1910_run0.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a8))).map Grid.toRows)
private def box17503_15_gram1910_run8 : Option (Grid 11) := box17503_15_gram1910_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1910_run8_eq : (box17503_15_gram1910_run0.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a8)) = box17503_15_gram1910_run8 := by decide +kernel

private def box17503_15_gram1910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1910_run8.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a251))).map Grid.toRows)
private def box17503_15_gram1910_run16 : Option (Grid 11) := box17503_15_gram1910_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1910_run16_eq : (box17503_15_gram1910_run8.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a251)) = box17503_15_gram1910_run16 := by decide +kernel

private def box17503_15_gram1910_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1910_run16.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a943))).map Grid.toRows)
private def box17503_15_gram1910_run24 : Option (Grid 11) := box17503_15_gram1910_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1910_run24_eq : (box17503_15_gram1910_run16.bind (run row17503Orientation.signs 8 0x9052a25121a0a2859285a25121a095a882a58295a943)) = box17503_15_gram1910_run24 := by decide +kernel

private def box17503_15_gram1910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1910_run24.bind (run row17503Orientation.signs 3 0x9052a25121a0))).map Grid.toRows)
private def box17503_15_gram1910_run32 : Option (Grid 11) := box17503_15_gram1910_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1910_run32_eq : (box17503_15_gram1910_run24.bind (run row17503Orientation.signs 3 0x9052a25121a0)) = box17503_15_gram1910_run32 := by decide +kernel

private theorem box17503_15_gram1910_run : box17503_15_gram1906_right.bind (run row17503Orientation.signs 35 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a853a851a850a884a190a140a1a381a081) = box17503_15_gram1910_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a853a851a850a884a190a140a1a381a081 box17503_15_gram1910_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a8 box17503_15_gram1910_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a251 box17503_15_gram1910_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9052a25121a0a2859285a25121a095a882a58295a943 box17503_15_gram1910_run24_eq (box17503_15_gram1910_run32_eq))))

private def box17503_15_gram1910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1910_run32 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1910_left : Option (Grid 11) := box17503_15_gram1910_leftRows.map Grid.ofRows
private theorem box17503_15_gram1910_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1910_run32 0 0 1 8 (183193870188513) false = box17503_15_gram1910_left := by decide +kernel

private def box17503_15_gram1910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1910_run32 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1910_right : Option (Grid 11) := box17503_15_gram1910_rightRows.map Grid.ofRows
private theorem box17503_15_gram1910_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1910_run32 0 0 1 8 (183193870188513) true = box17503_15_gram1910_right := by decide +kernel

private def box17503_15_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1910_left.bind (run row17503Orientation.signs 8 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1a3814381a081a251a941803121a09180))).map Grid.toRows)
private def box17503_15_gram1911_run0 : Option (Grid 11) := box17503_15_gram1911_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1911_run0_eq : (box17503_15_gram1910_left.bind (run row17503Orientation.signs 8 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1a3814381a081a251a941803121a09180)) = box17503_15_gram1911_run0 := by decide +kernel

private def box17503_15_gram1911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1911_run0.bind (run row17503Orientation.signs 8 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1))).map Grid.toRows)
private def box17503_15_gram1911_run8 : Option (Grid 11) := box17503_15_gram1911_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1911_run8_eq : (box17503_15_gram1911_run0.bind (run row17503Orientation.signs 8 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1)) = box17503_15_gram1911_run8 := by decide +kernel

private def box17503_15_gram1911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1911_run8.bind (run row17503Orientation.signs 8 0x953292a1a251a290329092302130321032a9))).map Grid.toRows)
private def box17503_15_gram1911_run16 : Option (Grid 11) := box17503_15_gram1911_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1911_run16_eq : (box17503_15_gram1911_run8.bind (run row17503Orientation.signs 8 0x953292a1a251a290329092302130321032a9)) = box17503_15_gram1911_run16 := by decide +kernel

private def box17503_15_gram1911_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1911_run16.bind (run row17503Orientation.signs 1 0x9532))).map Grid.toRows)
private def box17503_15_gram1911_run24 : Option (Grid 11) := box17503_15_gram1911_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1911_run24_eq : (box17503_15_gram1911_run16.bind (run row17503Orientation.signs 1 0x9532)) = box17503_15_gram1911_run24 := by decide +kernel

private theorem box17503_15_gram1911_run : box17503_15_gram1910_left.bind (run row17503Orientation.signs 25 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1a3814381a081a251a941803121a09180) = box17503_15_gram1911_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1a3814381a081a251a941803121a09180 box17503_15_gram1911_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1 box17503_15_gram1911_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x953292a1a251a290329092302130321032a9 box17503_15_gram1911_run16_eq (box17503_15_gram1911_run24_eq)))

def box17503_15_gram1911 : Tree 11 := .close 25 0x953292a1a251a290329092302130321032a993a853a890a89184a943905284a192a1a3814381a081a251a941803121a09180
private theorem box17503_15_gram1911_checked : box17503_15_gram1911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1910_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1911_run (by decide +kernel)

private def box17503_15_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1910_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a850a89184a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1912_run0 : Option (Grid 11) := box17503_15_gram1912_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1912_run0_eq : (box17503_15_gram1910_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a850a89184a94384a1a3814381a0818031)) = box17503_15_gram1912_run0 := by decide +kernel

private def box17503_15_gram1912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1912_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a8))).map Grid.toRows)
private def box17503_15_gram1912_run8 : Option (Grid 11) := box17503_15_gram1912_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1912_run8_eq : (box17503_15_gram1912_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a8)) = box17503_15_gram1912_run8 := by decide +kernel

private def box17503_15_gram1912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1912_run8.bind (run row17503Orientation.signs 4 0x9043905292a14381))).map Grid.toRows)
private def box17503_15_gram1912_run16 : Option (Grid 11) := box17503_15_gram1912_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1912_run16_eq : (box17503_15_gram1912_run8.bind (run row17503Orientation.signs 4 0x9043905292a14381)) = box17503_15_gram1912_run16 := by decide +kernel

private theorem box17503_15_gram1912_run : box17503_15_gram1910_right.bind (run row17503Orientation.signs 20 0x9043905292a14381a251502191802130321032a993a851a850a89184a94384a1a3814381a0818031) = box17503_15_gram1912_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9043905292a14381a251502191802130321032a993a851a850a89184a94384a1a3814381a0818031 box17503_15_gram1912_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9043905292a14381a251502191802130321032a993a851a8 box17503_15_gram1912_run8_eq (box17503_15_gram1912_run16_eq))

def box17503_15_gram1912 : Tree 11 := .close 20 0x9043905292a14381a251502191802130321032a993a851a850a89184a94384a1a3814381a0818031
private theorem box17503_15_gram1912_checked : box17503_15_gram1912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1910_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1912_run (by decide +kernel)

def box17503_15_gram1910 : Tree 11 := .split 35 0x9052a25121a0a2859285a25121a095a882a58295a9439043a25121a095a893a8a94392a1a25121a093a8a943504354a14381a25193a853a851a850a884a190a140a1a381a081 1 8 (183193870188513) box17503_15_gram1911 box17503_15_gram1912
private theorem box17503_15_gram1910_checked : box17503_15_gram1910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1906_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1910_run box17503_15_gram1910_left_eq box17503_15_gram1910_right_eq box17503_15_gram1911_checked box17503_15_gram1912_checked

def box17503_15_gram1906 : Tree 11 := .split 1 0xa941 8 10 (-72169850332888) box17503_15_gram1907 box17503_15_gram1910
private theorem box17503_15_gram1906_checked : box17503_15_gram1906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1905_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1906_run box17503_15_gram1906_left_eq box17503_15_gram1906_right_eq box17503_15_gram1907_checked box17503_15_gram1910_checked

private def box17503_15_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1905_right.bind (run row17503Orientation.signs 7 0x93a8438191a451a484a1a941a031))).map Grid.toRows)
private def box17503_15_gram1913_run0 : Option (Grid 11) := box17503_15_gram1913_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1913_run0_eq : (box17503_15_gram1905_right.bind (run row17503Orientation.signs 7 0x93a8438191a451a484a1a941a031)) = box17503_15_gram1913_run0 := by decide +kernel

private theorem box17503_15_gram1913_run : box17503_15_gram1905_right.bind (run row17503Orientation.signs 7 0x93a8438191a451a484a1a941a031) = box17503_15_gram1913_run0 :=
  box17503_15_gram1913_run0_eq

private def box17503_15_gram1913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1913_run0 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1913_left : Option (Grid 11) := box17503_15_gram1913_leftRows.map Grid.ofRows
private theorem box17503_15_gram1913_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1913_run0 0 0 8 10 (-72169850332888) false = box17503_15_gram1913_left := by decide +kernel

private def box17503_15_gram1913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1913_run0 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1913_right : Option (Grid 11) := box17503_15_gram1913_rightRows.map Grid.ofRows
private theorem box17503_15_gram1913_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1913_run0 0 0 8 10 (-72169850332888) true = box17503_15_gram1913_right := by decide +kernel

private def box17503_15_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1913_left.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a94153a891a851a890a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1914_run0 : Option (Grid 11) := box17503_15_gram1914_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1914_run0_eq : (box17503_15_gram1913_left.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a94153a891a851a890a884a140a1a381a081)) = box17503_15_gram1914_run0 := by decide +kernel

private def box17503_15_gram1914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1914_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a941))).map Grid.toRows)
private def box17503_15_gram1914_run8 : Option (Grid 11) := box17503_15_gram1914_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1914_run8_eq : (box17503_15_gram1914_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a941)) = box17503_15_gram1914_run8 := by decide +kernel

private def box17503_15_gram1914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1914_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a0))).map Grid.toRows)
private def box17503_15_gram1914_run16 : Option (Grid 11) := box17503_15_gram1914_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1914_run16_eq : (box17503_15_gram1914_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a0)) = box17503_15_gram1914_run16 := by decide +kernel

private def box17503_15_gram1914_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1914_run16.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a251))).map Grid.toRows)
private def box17503_15_gram1914_run24 : Option (Grid 11) := box17503_15_gram1914_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1914_run24_eq : (box17503_15_gram1914_run16.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a251)) = box17503_15_gram1914_run24 := by decide +kernel

private def box17503_15_gram1914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1914_run24.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a251))).map Grid.toRows)
private def box17503_15_gram1914_run32 : Option (Grid 11) := box17503_15_gram1914_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1914_run32_eq : (box17503_15_gram1914_run24.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a251)) = box17503_15_gram1914_run32 := by decide +kernel

private def box17503_15_gram1914_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1914_run32.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a251))).map Grid.toRows)
private def box17503_15_gram1914_run40 : Option (Grid 11) := box17503_15_gram1914_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1914_run40_eq : (box17503_15_gram1914_run32.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a285a251)) = box17503_15_gram1914_run40 := by decide +kernel

private theorem box17503_15_gram1914_run : box17503_15_gram1913_left.bind (run row17503Orientation.signs 48 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a94153a891a851a890a884a140a1a381a081) = box17503_15_gram1914_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a94153a891a851a890a884a140a1a381a081 box17503_15_gram1914_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a941 box17503_15_gram1914_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a0 box17503_15_gram1914_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a251 box17503_15_gram1914_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a251 box17503_15_gram1914_run32_eq (box17503_15_gram1914_run40_eq)))))

private def box17503_15_gram1914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1914_run40 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram1914_left : Option (Grid 11) := box17503_15_gram1914_leftRows.map Grid.ofRows
private theorem box17503_15_gram1914_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1914_run40 0 0 1 8 (183193870188513) false = box17503_15_gram1914_left := by decide +kernel

private def box17503_15_gram1914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1914_run40 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram1914_right : Option (Grid 11) := box17503_15_gram1914_rightRows.map Grid.ofRows
private theorem box17503_15_gram1914_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1914_run40 0 0 1 8 (183193870188513) true = box17503_15_gram1914_right := by decide +kernel

private def box17503_15_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1914_left.bind (run row17503Orientation.signs 8 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a850a8a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram1915_run0 : Option (Grid 11) := box17503_15_gram1915_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1915_run0_eq : (box17503_15_gram1914_left.bind (run row17503Orientation.signs 8 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a850a8a94384a140a1a3814381a0818031)) = box17503_15_gram1915_run0 := by decide +kernel

private def box17503_15_gram1915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1915_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a8))).map Grid.toRows)
private def box17503_15_gram1915_run8 : Option (Grid 11) := box17503_15_gram1915_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1915_run8_eq : (box17503_15_gram1915_run0.bind (run row17503Orientation.signs 8 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a8)) = box17503_15_gram1915_run8 := by decide +kernel

private def box17503_15_gram1915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1915_run8.bind (run row17503Orientation.signs 7 0x9320321032a993a8a94390439052))).map Grid.toRows)
private def box17503_15_gram1915_run16 : Option (Grid 11) := box17503_15_gram1915_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1915_run16_eq : (box17503_15_gram1915_run8.bind (run row17503Orientation.signs 7 0x9320321032a993a8a94390439052)) = box17503_15_gram1915_run16 := by decide +kernel

private theorem box17503_15_gram1915_run : box17503_15_gram1914_left.bind (run row17503Orientation.signs 23 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a850a8a94384a140a1a3814381a0818031) = box17503_15_gram1915_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a850a8a94384a140a1a3814381a0818031 box17503_15_gram1915_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a8 box17503_15_gram1915_run8_eq (box17503_15_gram1915_run16_eq))

def box17503_15_gram1915 : Tree 11 := .close 23 0x9320321032a993a8a9439043905292a14381a251502121a095a893a851a850a8a94384a140a1a3814381a0818031
private theorem box17503_15_gram1915_checked : box17503_15_gram1915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1914_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1915_run (by decide +kernel)

private def box17503_15_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1914_right.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a882a5a943a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1916_run0 : Option (Grid 11) := box17503_15_gram1916_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1916_run0_eq : (box17503_15_gram1914_right.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a882a5a943a3814381a081a251803121a0)) = box17503_15_gram1916_run0 := by decide +kernel

private def box17503_15_gram1916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1916_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1916_run8 : Option (Grid 11) := box17503_15_gram1916_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1916_run8_eq : (box17503_15_gram1916_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a8)) = box17503_15_gram1916_run8 := by decide +kernel

private def box17503_15_gram1916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1916_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a251502121303210))).map Grid.toRows)
private def box17503_15_gram1916_run16 : Option (Grid 11) := box17503_15_gram1916_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1916_run16_eq : (box17503_15_gram1916_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a251502121303210)) = box17503_15_gram1916_run16 := by decide +kernel

private def box17503_15_gram1916_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1916_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943))).map Grid.toRows)
private def box17503_15_gram1916_run24 : Option (Grid 11) := box17503_15_gram1916_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1916_run24_eq : (box17503_15_gram1916_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943)) = box17503_15_gram1916_run24 := by decide +kernel

private def box17503_15_gram1916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1916_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130))).map Grid.toRows)
private def box17503_15_gram1916_run32 : Option (Grid 11) := box17503_15_gram1916_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1916_run32_eq : (box17503_15_gram1916_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a291a251a9213290a280918092302130)) = box17503_15_gram1916_run32 := by decide +kernel

private def box17503_15_gram1916_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1916_run32.bind (run row17503Orientation.signs 3 0x943292a142a1))).map Grid.toRows)
private def box17503_15_gram1916_run40 : Option (Grid 11) := box17503_15_gram1916_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1916_run40_eq : (box17503_15_gram1916_run32.bind (run row17503Orientation.signs 3 0x943292a142a1)) = box17503_15_gram1916_run40 := by decide +kernel

private theorem box17503_15_gram1916_run : box17503_15_gram1914_right.bind (run row17503Orientation.signs 43 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a882a5a943a3814381a081a251803121a0) = box17503_15_gram1916_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a882a5a943a3814381a081a251803121a0 box17503_15_gram1916_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a8 box17503_15_gram1916_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a251502121303210 box17503_15_gram1916_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943 box17503_15_gram1916_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x943292a142a1a291a251a9213290a280918092302130 box17503_15_gram1916_run32_eq (box17503_15_gram1916_run40_eq)))))

def box17503_15_gram1916 : Tree 11 := .close 43 0x943292a142a1a291a251a9213290a280918092302130321082a993a832a8429682a58295a943905292a190814351a25150212130321064a995a893a853a832a891a851a850a882a5a943a3814381a081a251803121a0
private theorem box17503_15_gram1916_checked : box17503_15_gram1916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1914_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1916_run (by decide +kernel)

def box17503_15_gram1914 : Tree 11 := .split 48 0xa25121a0a285a25121a08295a285a25121a095a893a88295a285a94392a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a94392a1a25121a04351a251215095a893a8504354a1a94153a891a851a890a884a140a1a381a081 1 8 (183193870188513) box17503_15_gram1915 box17503_15_gram1916
private theorem box17503_15_gram1914_checked : box17503_15_gram1914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1913_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1914_run box17503_15_gram1914_left_eq box17503_15_gram1914_right_eq box17503_15_gram1915_checked box17503_15_gram1916_checked

private def box17503_15_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1913_right.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a851a890a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1917_run0 : Option (Grid 11) := box17503_15_gram1917_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run0_eq : (box17503_15_gram1913_right.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a851a890a850a8a94384a140a1a381a081)) = box17503_15_gram1917_run0 := by decide +kernel

private def box17503_15_gram1917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram1917_run8 : Option (Grid 11) := box17503_15_gram1917_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run8_eq : (box17503_15_gram1917_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a8)) = box17503_15_gram1917_run8 := by decide +kernel

private def box17503_15_gram1917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a1))).map Grid.toRows)
private def box17503_15_gram1917_run16 : Option (Grid 11) := box17503_15_gram1917_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run16_eq : (box17503_15_gram1917_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a1)) = box17503_15_gram1917_run16 := by decide +kernel

private def box17503_15_gram1917_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a943))).map Grid.toRows)
private def box17503_15_gram1917_run24 : Option (Grid 11) := box17503_15_gram1917_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run24_eq : (box17503_15_gram1917_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a943)) = box17503_15_gram1917_run24 := by decide +kernel

private def box17503_15_gram1917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285))).map Grid.toRows)
private def box17503_15_gram1917_run32 : Option (Grid 11) := box17503_15_gram1917_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run32_eq : (box17503_15_gram1917_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285)) = box17503_15_gram1917_run32 := by decide +kernel

private def box17503_15_gram1917_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0))).map Grid.toRows)
private def box17503_15_gram1917_run40 : Option (Grid 11) := box17503_15_gram1917_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run40_eq : (box17503_15_gram1917_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0)) = box17503_15_gram1917_run40 := by decide +kernel

private def box17503_15_gram1917_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5))).map Grid.toRows)
private def box17503_15_gram1917_run48 : Option (Grid 11) := box17503_15_gram1917_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run48_eq : (box17503_15_gram1917_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5)) = box17503_15_gram1917_run48 := by decide +kernel

private def box17503_15_gram1917_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run48.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a251502121303210))).map Grid.toRows)
private def box17503_15_gram1917_run56 : Option (Grid 11) := box17503_15_gram1917_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run56_eq : (box17503_15_gram1917_run48.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a251502121303210)) = box17503_15_gram1917_run56 := by decide +kernel

private def box17503_15_gram1917_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run56.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a5))).map Grid.toRows)
private def box17503_15_gram1917_run64 : Option (Grid 11) := box17503_15_gram1917_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run64_eq : (box17503_15_gram1917_run56.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a5)) = box17503_15_gram1917_run64 := by decide +kernel

private def box17503_15_gram1917_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run64.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251))).map Grid.toRows)
private def box17503_15_gram1917_run72 : Option (Grid 11) := box17503_15_gram1917_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run72_eq : (box17503_15_gram1917_run64.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251)) = box17503_15_gram1917_run72 := by decide +kernel

private def box17503_15_gram1917_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run72.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130))).map Grid.toRows)
private def box17503_15_gram1917_run80 : Option (Grid 11) := box17503_15_gram1917_run80Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run80_eq : (box17503_15_gram1917_run72.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184902130)) = box17503_15_gram1917_run80 := by decide +kernel

private def box17503_15_gram1917_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1917_run80.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram1917_run88 : Option (Grid 11) := box17503_15_gram1917_run88Rows.map Grid.ofRows
private theorem box17503_15_gram1917_run88_eq : (box17503_15_gram1917_run80.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram1917_run88 := by decide +kernel

private theorem box17503_15_gram1917_run : box17503_15_gram1913_right.bind (run row17503Orientation.signs 89 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a851a890a850a8a94384a140a1a381a081) = box17503_15_gram1917_run88 :=
  run_from_eq row17503Orientation.signs 8 81 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a851a890a850a8a94384a140a1a381a081 box17503_15_gram1917_run0_eq (run_from_eq row17503Orientation.signs 8 73 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a8 box17503_15_gram1917_run8_eq (run_from_eq row17503Orientation.signs 8 65 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a1 box17503_15_gram1917_run16_eq (run_from_eq row17503Orientation.signs 8 57 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a943 box17503_15_gram1917_run24_eq (run_from_eq row17503Orientation.signs 8 49 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285 box17503_15_gram1917_run32_eq (run_from_eq row17503Orientation.signs 8 41 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0 box17503_15_gram1917_run40_eq (run_from_eq row17503Orientation.signs 8 33 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5 box17503_15_gram1917_run48_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a251502121303210 box17503_15_gram1917_run56_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a5 box17503_15_gram1917_run64_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251 box17503_15_gram1917_run72_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43254429392a14381a25184902130 box17503_15_gram1917_run80_eq (box17503_15_gram1917_run88_eq)))))))))))

def box17503_15_gram1917 : Tree 11 := .close 89 0x321021a43254429392a14381a25184902130321093a832a8429882a5905292a1a251a941502191802130321032a8509882a582959043905292a1a25150212130321095a832a882a5a2512130321032a882a5a2512130321032a882a58295a25121a0a285a943a25121a095a893a88295a285a943a25121a095a893a88295a285a94392a1a25121a095a893a88295a94354a192a14381a251215095a893a853a891a851a890a850a8a94384a140a1a381a081
private theorem box17503_15_gram1917_checked : box17503_15_gram1917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1913_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1917_run (by decide +kernel)

def box17503_15_gram1913 : Tree 11 := .split 7 0x93a8438191a451a484a1a941a031 8 10 (-72169850332888) box17503_15_gram1914 box17503_15_gram1917
private theorem box17503_15_gram1913_checked : box17503_15_gram1913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1905_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1913_run box17503_15_gram1913_left_eq box17503_15_gram1913_right_eq box17503_15_gram1914_checked box17503_15_gram1917_checked

def box17503_15_gram1905 : Tree 11 := .split 8 0x954354a1438153a851a8a38193818031 1 10 (133563052548788) box17503_15_gram1906 box17503_15_gram1913
private theorem box17503_15_gram1905_checked : box17503_15_gram1905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1904_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1905_run box17503_15_gram1905_left_eq box17503_15_gram1905_right_eq box17503_15_gram1906_checked box17503_15_gram1913_checked

private def box17503_15_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1904_right.bind (run row17503Orientation.signs 6 0x95a1a941903191a851a8a081))).map Grid.toRows)
private def box17503_15_gram1918_run0 : Option (Grid 11) := box17503_15_gram1918_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1918_run0_eq : (box17503_15_gram1904_right.bind (run row17503Orientation.signs 6 0x95a1a941903191a851a8a081)) = box17503_15_gram1918_run0 := by decide +kernel

private theorem box17503_15_gram1918_run : box17503_15_gram1904_right.bind (run row17503Orientation.signs 6 0x95a1a941903191a851a8a081) = box17503_15_gram1918_run0 :=
  box17503_15_gram1918_run0_eq

private def box17503_15_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1918_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1918_left : Option (Grid 11) := box17503_15_gram1918_leftRows.map Grid.ofRows
private theorem box17503_15_gram1918_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1918_run0 0 0 1 10 (133563052548788) false = box17503_15_gram1918_left := by decide +kernel

private def box17503_15_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1918_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1918_right : Option (Grid 11) := box17503_15_gram1918_rightRows.map Grid.ofRows
private theorem box17503_15_gram1918_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1918_run0 0 0 1 10 (133563052548788) true = box17503_15_gram1918_right := by decide +kernel

private def box17503_15_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1918_left.bind (run row17503Orientation.signs 4 0x503153a8a381a031))).map Grid.toRows)
private def box17503_15_gram1919_run0 : Option (Grid 11) := box17503_15_gram1919_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1919_run0_eq : (box17503_15_gram1918_left.bind (run row17503Orientation.signs 4 0x503153a8a381a031)) = box17503_15_gram1919_run0 := by decide +kernel

private theorem box17503_15_gram1919_run : box17503_15_gram1918_left.bind (run row17503Orientation.signs 4 0x503153a8a381a031) = box17503_15_gram1919_run0 :=
  box17503_15_gram1919_run0_eq

private def box17503_15_gram1919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1919_run0 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1919_left : Option (Grid 11) := box17503_15_gram1919_leftRows.map Grid.ofRows
private theorem box17503_15_gram1919_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1919_run0 0 0 8 10 (-72169850332888) false = box17503_15_gram1919_left := by decide +kernel

private def box17503_15_gram1919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1919_run0 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1919_right : Option (Grid 11) := box17503_15_gram1919_rightRows.map Grid.ofRows
private theorem box17503_15_gram1919_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1919_run0 0 0 8 10 (-72169850332888) true = box17503_15_gram1919_right := by decide +kernel

private def box17503_15_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1919_left.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251a941215053a891a851a850a8a381a081))).map Grid.toRows)
private def box17503_15_gram1920_run0 : Option (Grid 11) := box17503_15_gram1920_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1920_run0_eq : (box17503_15_gram1919_left.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251a941215053a891a851a850a8a381a081)) = box17503_15_gram1920_run0 := by decide +kernel

private def box17503_15_gram1920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1920_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251))).map Grid.toRows)
private def box17503_15_gram1920_run8 : Option (Grid 11) := box17503_15_gram1920_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1920_run8_eq : (box17503_15_gram1920_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251)) = box17503_15_gram1920_run8 := by decide +kernel

private def box17503_15_gram1920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1920_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a943))).map Grid.toRows)
private def box17503_15_gram1920_run16 : Option (Grid 11) := box17503_15_gram1920_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1920_run16_eq : (box17503_15_gram1920_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a943)) = box17503_15_gram1920_run16 := by decide +kernel

private def box17503_15_gram1920_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1920_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285))).map Grid.toRows)
private def box17503_15_gram1920_run24 : Option (Grid 11) := box17503_15_gram1920_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1920_run24_eq : (box17503_15_gram1920_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a1a25142512130321093a832a882a58295a285)) = box17503_15_gram1920_run24 := by decide +kernel

private def box17503_15_gram1920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1920_run24.bind (run row17503Orientation.signs 7 0x321032942194429392a142a1a251))).map Grid.toRows)
private def box17503_15_gram1920_run32 : Option (Grid 11) := box17503_15_gram1920_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1920_run32_eq : (box17503_15_gram1920_run24.bind (run row17503Orientation.signs 7 0x321032942194429392a142a1a251)) = box17503_15_gram1920_run32 := by decide +kernel

private theorem box17503_15_gram1920_run : box17503_15_gram1919_left.bind (run row17503Orientation.signs 39 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251a941215053a891a851a850a8a381a081) = box17503_15_gram1920_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251a941215053a891a851a850a8a381a081 box17503_15_gram1920_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251 box17503_15_gram1920_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a943 box17503_15_gram1920_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032942194429392a142a1a25142512130321093a832a882a58295a285 box17503_15_gram1920_run24_eq (box17503_15_gram1920_run32_eq))))

def box17503_15_gram1920 : Tree 11 := .close 39 0x321032942194429392a142a1a25142512130321093a832a882a58295a285a2512130321095a832a882a58295a94392a14351a25121a095a893a854a1a251a941215053a891a851a850a8a381a081
private theorem box17503_15_gram1920_checked : box17503_15_gram1920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1919_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1920_run (by decide +kernel)

private def box17503_15_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1919_right.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031215095a853a891a851a890a850a8a381))).map Grid.toRows)
private def box17503_15_gram1921_run0 : Option (Grid 11) := box17503_15_gram1921_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1921_run0_eq : (box17503_15_gram1919_right.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031215095a853a891a851a890a850a8a381)) = box17503_15_gram1921_run0 := by decide +kernel

private def box17503_15_gram1921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1921_run0.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031))).map Grid.toRows)
private def box17503_15_gram1921_run8 : Option (Grid 11) := box17503_15_gram1921_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1921_run8_eq : (box17503_15_gram1921_run0.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031)) = box17503_15_gram1921_run8 := by decide +kernel

private def box17503_15_gram1921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1921_run8.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a25142512150))).map Grid.toRows)
private def box17503_15_gram1921_run16 : Option (Grid 11) := box17503_15_gram1921_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1921_run16_eq : (box17503_15_gram1921_run8.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a25142512150)) = box17503_15_gram1921_run16 := by decide +kernel

private def box17503_15_gram1921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1921_run16.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a8))).map Grid.toRows)
private def box17503_15_gram1921_run24 : Option (Grid 11) := box17503_15_gram1921_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1921_run24_eq : (box17503_15_gram1921_run16.bind (run row17503Orientation.signs 8 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a8)) = box17503_15_gram1921_run24 := by decide +kernel

private def box17503_15_gram1921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1921_run24.bind (run row17503Orientation.signs 5 0x82a5a25121a0a285a251))).map Grid.toRows)
private def box17503_15_gram1921_run32 : Option (Grid 11) := box17503_15_gram1921_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1921_run32_eq : (box17503_15_gram1921_run24.bind (run row17503Orientation.signs 5 0x82a5a25121a0a285a251)) = box17503_15_gram1921_run32 := by decide +kernel

private theorem box17503_15_gram1921_run : box17503_15_gram1919_right.bind (run row17503Orientation.signs 37 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031215095a853a891a851a890a850a8a381) = box17503_15_gram1921_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031215095a853a891a851a890a850a8a381 box17503_15_gram1921_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031 box17503_15_gram1921_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a25142512150 box17503_15_gram1921_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a8 box17503_15_gram1921_run24_eq (box17503_15_gram1921_run32_eq))))

private def box17503_15_gram1921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1921_run32 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1921_left : Option (Grid 11) := box17503_15_gram1921_leftRows.map Grid.ofRows
private theorem box17503_15_gram1921_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1921_run32 0 0 1 8 (195128340053689) false = box17503_15_gram1921_left := by decide +kernel

private def box17503_15_gram1921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1921_run32 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1921_right : Option (Grid 11) := box17503_15_gram1921_rightRows.map Grid.ofRows
private theorem box17503_15_gram1921_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1921_run32 0 0 1 8 (195128340053689) true = box17503_15_gram1921_right := by decide +kernel

private def box17503_15_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1921_left.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a25121a0321093a853a851a842969285a943a381a0818031))).map Grid.toRows)
private def box17503_15_gram1922_run0 : Option (Grid 11) := box17503_15_gram1922_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1922_run0_eq : (box17503_15_gram1921_left.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a25121a0321093a853a851a842969285a943a381a0818031)) = box17503_15_gram1922_run0 := by decide +kernel

private def box17503_15_gram1922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1922_run0.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a25121a0321093a8))).map Grid.toRows)
private def box17503_15_gram1922_run8 : Option (Grid 11) := box17503_15_gram1922_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1922_run8_eq : (box17503_15_gram1922_run0.bind (run row17503Orientation.signs 8 0x312032542154429354a192a14351a25121a0321093a8)) = box17503_15_gram1922_run8 := by decide +kernel

private def box17503_15_gram1922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1922_run8.bind (run row17503Orientation.signs 3 0x312032542154))).map Grid.toRows)
private def box17503_15_gram1922_run16 : Option (Grid 11) := box17503_15_gram1922_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1922_run16_eq : (box17503_15_gram1922_run8.bind (run row17503Orientation.signs 3 0x312032542154)) = box17503_15_gram1922_run16 := by decide +kernel

private theorem box17503_15_gram1922_run : box17503_15_gram1921_left.bind (run row17503Orientation.signs 19 0x312032542154429354a192a14351a25121a0321093a853a851a842969285a943a381a0818031) = box17503_15_gram1922_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032542154429354a192a14351a25121a0321093a853a851a842969285a943a381a0818031 box17503_15_gram1922_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032542154429354a192a14351a25121a0321093a8 box17503_15_gram1922_run8_eq (box17503_15_gram1922_run16_eq))

def box17503_15_gram1922 : Tree 11 := .close 19 0x312032542154429354a192a14351a25121a0321093a853a851a842969285a943a381a0818031
private theorem box17503_15_gram1922_checked : box17503_15_gram1922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1921_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1922_run (by decide +kernel)

private def box17503_15_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1921_right.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a851a882a5a943a381a081a251803121a0))).map Grid.toRows)
private def box17503_15_gram1923_run0 : Option (Grid 11) := box17503_15_gram1923_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1923_run0_eq : (box17503_15_gram1921_right.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a851a882a5a943a381a081a251803121a0)) = box17503_15_gram1923_run0 := by decide +kernel

private def box17503_15_gram1923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1923_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a8))).map Grid.toRows)
private def box17503_15_gram1923_run8 : Option (Grid 11) := box17503_15_gram1923_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1923_run8_eq : (box17503_15_gram1923_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a8)) = box17503_15_gram1923_run8 := by decide +kernel

private def box17503_15_gram1923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1923_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a251425132515031))).map Grid.toRows)
private def box17503_15_gram1923_run16 : Option (Grid 11) := box17503_15_gram1923_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1923_run16_eq : (box17503_15_gram1923_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a251425132515031)) = box17503_15_gram1923_run16 := by decide +kernel

private def box17503_15_gram1923_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1923_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a9439052))).map Grid.toRows)
private def box17503_15_gram1923_run24 : Option (Grid 11) := box17503_15_gram1923_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1923_run24_eq : (box17503_15_gram1923_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130a210321082a9a09832544293a9439052)) = box17503_15_gram1923_run24 := by decide +kernel

private def box17503_15_gram1923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1923_run24.bind (run row17503Orientation.signs 4 0xa921a28091802130))).map Grid.toRows)
private def box17503_15_gram1923_run32 : Option (Grid 11) := box17503_15_gram1923_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1923_run32_eq : (box17503_15_gram1923_run24.bind (run row17503Orientation.signs 4 0xa921a28091802130)) = box17503_15_gram1923_run32 := by decide +kernel

private theorem box17503_15_gram1923_run : box17503_15_gram1921_right.bind (run row17503Orientation.signs 36 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a851a882a5a943a381a081a251803121a0) = box17503_15_gram1923_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a851a882a5a943a381a081a251803121a0 box17503_15_gram1923_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a8 box17503_15_gram1923_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a251425132515031 box17503_15_gram1923_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa921a28091802130a210321082a9a09832544293a9439052 box17503_15_gram1923_run24_eq (box17503_15_gram1923_run32_eq))))

def box17503_15_gram1923 : Tree 11 := .close 36 0xa921a28091802130a210321082a9a09832544293a943905254a192a190814351a25142513251503150212130321095a893a853a832a891a851a882a5a943a381a081a251803121a0
private theorem box17503_15_gram1923_checked : box17503_15_gram1923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1921_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1923_run (by decide +kernel)

def box17503_15_gram1921 : Tree 11 := .split 37 0x82a5a25121a0a285a25121a08295a285a25121a064a995a893a88295a285a94392434351a2514251215095a893a8829554a192a1a251a9415031215095a853a891a851a890a850a8a381 1 8 (195128340053689) box17503_15_gram1922 box17503_15_gram1923
private theorem box17503_15_gram1921_checked : box17503_15_gram1921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1919_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1921_run box17503_15_gram1921_left_eq box17503_15_gram1921_right_eq box17503_15_gram1922_checked box17503_15_gram1923_checked

def box17503_15_gram1919 : Tree 11 := .split 4 0x503153a8a381a031 8 10 (-72169850332888) box17503_15_gram1920 box17503_15_gram1921
private theorem box17503_15_gram1919_checked : box17503_15_gram1919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1918_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1919_run box17503_15_gram1919_left_eq box17503_15_gram1919_right_eq box17503_15_gram1920_checked box17503_15_gram1921_checked

private def box17503_15_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1918_right.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a861a851a891a451a4a381a081a251a031))).map Grid.toRows)
private def box17503_15_gram1924_run0 : Option (Grid 11) := box17503_15_gram1924_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1924_run0_eq : (box17503_15_gram1918_right.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a861a851a891a451a4a381a081a251a031)) = box17503_15_gram1924_run0 := by decide +kernel

private def box17503_15_gram1924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1924_run0.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a8))).map Grid.toRows)
private def box17503_15_gram1924_run8 : Option (Grid 11) := box17503_15_gram1924_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1924_run8_eq : (box17503_15_gram1924_run0.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a8)) = box17503_15_gram1924_run8 := by decide +kernel

private def box17503_15_gram1924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1924_run8.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a9))).map Grid.toRows)
private def box17503_15_gram1924_run16 : Option (Grid 11) := box17503_15_gram1924_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1924_run16_eq : (box17503_15_gram1924_run8.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a9)) = box17503_15_gram1924_run16 := by decide +kernel

private def box17503_15_gram1924_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1924_run16.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8))).map Grid.toRows)
private def box17503_15_gram1924_run24 : Option (Grid 11) := box17503_15_gram1924_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1924_run24_eq : (box17503_15_gram1924_run16.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8)) = box17503_15_gram1924_run24 := by decide +kernel

private def box17503_15_gram1924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1924_run24.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1))).map Grid.toRows)
private def box17503_15_gram1924_run32 : Option (Grid 11) := box17503_15_gram1924_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1924_run32_eq : (box17503_15_gram1924_run24.bind (run row17503Orientation.signs 8 0x4296649292a142a16451a251a24165212130321061943254429392a1)) = box17503_15_gram1924_run32 := by decide +kernel

private def box17503_15_gram1924_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1924_run32.bind (run row17503Orientation.signs 6 0x4296649292a142a16451a251))).map Grid.toRows)
private def box17503_15_gram1924_run40 : Option (Grid 11) := box17503_15_gram1924_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1924_run40_eq : (box17503_15_gram1924_run32.bind (run row17503Orientation.signs 6 0x4296649292a142a16451a251)) = box17503_15_gram1924_run40 := by decide +kernel

private theorem box17503_15_gram1924_run : box17503_15_gram1918_right.bind (run row17503Orientation.signs 46 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a861a851a891a451a4a381a081a251a031) = box17503_15_gram1924_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a861a851a891a451a4a381a081a251a031 box17503_15_gram1924_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a8 box17503_15_gram1924_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a9 box17503_15_gram1924_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8 box17503_15_gram1924_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x4296649292a142a16451a251a24165212130321061943254429392a1 box17503_15_gram1924_run32_eq (box17503_15_gram1924_run40_eq)))))

def box17503_15_gram1924 : Tree 11 := .close 46 0x4296649292a142a16451a251a24165212130321061943254429392a1a2512130321032a8a2512130321032a8429682a5829592a14351a25121a064a995a893a854a1a251a94121a053a891a861a851a891a451a4a381a081a251a031
private theorem box17503_15_gram1924_checked : box17503_15_gram1924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1918_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1924_run (by decide +kernel)

def box17503_15_gram1918 : Tree 11 := .split 6 0x95a1a941903191a851a8a081 1 10 (133563052548788) box17503_15_gram1919 box17503_15_gram1924
private theorem box17503_15_gram1918_checked : box17503_15_gram1918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1904_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1918_run box17503_15_gram1918_left_eq box17503_15_gram1918_right_eq box17503_15_gram1919_checked box17503_15_gram1924_checked

def box17503_15_gram1904 : Tree 11 := .split 2 0x903191a8 1 8 (189161105121101) box17503_15_gram1905 box17503_15_gram1918
theorem box17503_15_gram1904_checked : box17503_15_gram1904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1903_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1904_run box17503_15_gram1904_left_eq box17503_15_gram1904_right_eq box17503_15_gram1905_checked box17503_15_gram1918_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
