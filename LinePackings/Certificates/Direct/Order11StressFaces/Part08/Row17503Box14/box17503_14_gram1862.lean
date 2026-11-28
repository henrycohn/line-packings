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
private def box17503_14_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1842_right.bind (run row17503Orientation.signs 7 0x904184a040a1a0819184a08384a1))).map Grid.toRows)
private def box17503_14_gram1862_run0 : Option (Grid 11) := box17503_14_gram1862_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1862_run0_eq : (box17503_14_gram1842_right.bind (run row17503Orientation.signs 7 0x904184a040a1a0819184a08384a1)) = box17503_14_gram1862_run0 := by decide +kernel

private theorem box17503_14_gram1862_run : box17503_14_gram1842_right.bind (run row17503Orientation.signs 7 0x904184a040a1a0819184a08384a1) = box17503_14_gram1862_run0 :=
  box17503_14_gram1862_run0_eq

private def box17503_14_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1862_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1862_left : Option (Grid 11) := box17503_14_gram1862_leftRows.map Grid.ofRows
private theorem box17503_14_gram1862_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1862_run0 0 0 1 8 (128795131357800) false = box17503_14_gram1862_left := by decide +kernel

private def box17503_14_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1862_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1862_right : Option (Grid 11) := box17503_14_gram1862_rightRows.map Grid.ofRows
private theorem box17503_14_gram1862_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1862_run0 0 0 1 8 (128795131357800) true = box17503_14_gram1862_right := by decide +kernel

private def box17503_14_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1862_left.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a851a850a891a4a9814381a08140818031))).map Grid.toRows)
private def box17503_14_gram1863_run0 : Option (Grid 11) := box17503_14_gram1863_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1863_run0_eq : (box17503_14_gram1862_left.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a851a850a891a4a9814381a08140818031)) = box17503_14_gram1863_run0 := by decide +kernel

private def box17503_14_gram1863_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1863_run0.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a8))).map Grid.toRows)
private def box17503_14_gram1863_run8 : Option (Grid 11) := box17503_14_gram1863_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1863_run8_eq : (box17503_14_gram1863_run0.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a8)) = box17503_14_gram1863_run8 := by decide +kernel

private def box17503_14_gram1863_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1863_run8.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310))).map Grid.toRows)
private def box17503_14_gram1863_run16 : Option (Grid 11) := box17503_14_gram1863_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1863_run16_eq : (box17503_14_gram1863_run8.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310)) = box17503_14_gram1863_run16 := by decide +kernel

private def box17503_14_gram1863_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1863_run16.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210))).map Grid.toRows)
private def box17503_14_gram1863_run24 : Option (Grid 11) := box17503_14_gram1863_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1863_run24_eq : (box17503_14_gram1863_run16.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210)) = box17503_14_gram1863_run24 := by decide +kernel

private def box17503_14_gram1863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1863_run24.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231))).map Grid.toRows)
private def box17503_14_gram1863_run32 : Option (Grid 11) := box17503_14_gram1863_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1863_run32_eq : (box17503_14_gram1863_run24.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231)) = box17503_14_gram1863_run32 := by decide +kernel

private def box17503_14_gram1863_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1863_run32.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a3418431))).map Grid.toRows)
private def box17503_14_gram1863_run40 : Option (Grid 11) := box17503_14_gram1863_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1863_run40_eq : (box17503_14_gram1863_run32.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8619872968694918487a32193a3418431)) = box17503_14_gram1863_run40 := by decide +kernel

private def box17503_14_gram1863_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1863_run40.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8))).map Grid.toRows)
private def box17503_14_gram1863_run48 : Option (Grid 11) := box17503_14_gram1863_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1863_run48_eq : (box17503_14_gram1863_run40.bind (run row17503Orientation.signs 8 0x729197819761726121306120321060a8)) = box17503_14_gram1863_run48 := by decide +kernel

private theorem box17503_14_gram1863_run : box17503_14_gram1862_left.bind (run row17503Orientation.signs 56 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a851a850a891a4a9814381a08140818031) = box17503_14_gram1863_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a851a850a891a4a9814381a08140818031 box17503_14_gram1863_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a8 box17503_14_gram1863_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310 box17503_14_gram1863_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210 box17503_14_gram1863_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231 box17503_14_gram1863_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x729197819761726121306120321060a8619872968694918487a32193a3418431 box17503_14_gram1863_run40_eq (box17503_14_gram1863_run48_eq))))))

def box17503_14_gram1863 : Tree 11 := .close 56 0x729197819761726121306120321060a8619872968694918487a32193a341843184a06450324043106592438192314231403184a054a042a09580213043103210438142519031403184a054a021304310321093814381403184a021a0431095a851a850a891a4a9814381a08140818031
private theorem box17503_14_gram1863_checked : box17503_14_gram1863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1862_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1863_run (by decide +kernel)

private def box17503_14_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1862_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram1864_run0 : Option (Grid 11) := box17503_14_gram1864_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1864_run0_eq : (box17503_14_gram1862_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1864_run0 := by decide +kernel

private theorem box17503_14_gram1864_run : box17503_14_gram1862_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1864_run0 :=
  box17503_14_gram1864_run0_eq

private def box17503_14_gram1864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1864_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1864_left : Option (Grid 11) := box17503_14_gram1864_leftRows.map Grid.ofRows
private theorem box17503_14_gram1864_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1864_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1864_left := by decide +kernel

private def box17503_14_gram1864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1864_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1864_right : Option (Grid 11) := box17503_14_gram1864_rightRows.map Grid.ofRows
private theorem box17503_14_gram1864_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1864_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1864_right := by decide +kernel

private def box17503_14_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1864_left.bind (run row17503Orientation.signs 2 0x40a1a081))).map Grid.toRows)
private def box17503_14_gram1865_run0 : Option (Grid 11) := box17503_14_gram1865_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1865_run0_eq : (box17503_14_gram1864_left.bind (run row17503Orientation.signs 2 0x40a1a081)) = box17503_14_gram1865_run0 := by decide +kernel

private theorem box17503_14_gram1865_run : box17503_14_gram1864_left.bind (run row17503Orientation.signs 2 0x40a1a081) = box17503_14_gram1865_run0 :=
  box17503_14_gram1865_run0_eq

private def box17503_14_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1865_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram1865_left : Option (Grid 11) := box17503_14_gram1865_leftRows.map Grid.ofRows
private theorem box17503_14_gram1865_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1865_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram1865_left := by decide +kernel

private def box17503_14_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1865_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram1865_right : Option (Grid 11) := box17503_14_gram1865_rightRows.map Grid.ofRows
private theorem box17503_14_gram1865_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1865_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram1865_right := by decide +kernel

private def box17503_14_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1865_left.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a0a25151a8518375a853a8a28591849084a38184a0))).map Grid.toRows)
private def box17503_14_gram1866_run0 : Option (Grid 11) := box17503_14_gram1866_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1866_run0_eq : (box17503_14_gram1865_left.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a0a25151a8518375a853a8a28591849084a38184a0)) = box17503_14_gram1866_run0 := by decide +kernel

private def box17503_14_gram1866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1866_run0.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a0a25151a8))).map Grid.toRows)
private def box17503_14_gram1866_run8 : Option (Grid 11) := box17503_14_gram1866_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1866_run8_eq : (box17503_14_gram1866_run0.bind (run row17503Orientation.signs 8 0x328582a0a2512130328582a0a2512130328582a0a25151a8)) = box17503_14_gram1866_run8 := by decide +kernel

private def box17503_14_gram1866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1866_run8.bind (run row17503Orientation.signs 4 0x328582a0a2512130))).map Grid.toRows)
private def box17503_14_gram1866_run16 : Option (Grid 11) := box17503_14_gram1866_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1866_run16_eq : (box17503_14_gram1866_run8.bind (run row17503Orientation.signs 4 0x328582a0a2512130)) = box17503_14_gram1866_run16 := by decide +kernel

private theorem box17503_14_gram1866_run : box17503_14_gram1865_left.bind (run row17503Orientation.signs 20 0x328582a0a2512130328582a0a2512130328582a0a25151a8518375a853a8a28591849084a38184a0) = box17503_14_gram1866_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x328582a0a2512130328582a0a2512130328582a0a25151a8518375a853a8a28591849084a38184a0 box17503_14_gram1866_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x328582a0a2512130328582a0a2512130328582a0a25151a8 box17503_14_gram1866_run8_eq (box17503_14_gram1866_run16_eq))

private def box17503_14_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1866_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1866_left : Option (Grid 11) := box17503_14_gram1866_leftRows.map Grid.ofRows
private theorem box17503_14_gram1866_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1866_run16 0 0 1 8 (140773561118213) false = box17503_14_gram1866_left := by decide +kernel

private def box17503_14_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1866_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1866_right : Option (Grid 11) := box17503_14_gram1866_rightRows.map Grid.ofRows
private theorem box17503_14_gram1866_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1866_run16 0 0 1 8 (140773561118213) true = box17503_14_gram1866_right := by decide +kernel

private def box17503_14_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1866_left.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981a38193814381a0819081725187318031))).map Grid.toRows)
private def box17503_14_gram1867_run0 : Option (Grid 11) := box17503_14_gram1867_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1867_run0_eq : (box17503_14_gram1866_left.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981a38193814381a0819081725187318031)) = box17503_14_gram1867_run0 := by decide +kernel

private def box17503_14_gram1867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1867_run0.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981))).map Grid.toRows)
private def box17503_14_gram1867_run8 : Option (Grid 11) := box17503_14_gram1867_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1867_run8_eq : (box17503_14_gram1867_run0.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981)) = box17503_14_gram1867_run8 := by decide +kernel

private def box17503_14_gram1867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1867_run8.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a8))).map Grid.toRows)
private def box17503_14_gram1867_run16 : Option (Grid 11) := box17503_14_gram1867_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1867_run16_eq : (box17503_14_gram1867_run8.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a8)) = box17503_14_gram1867_run16 := by decide +kernel

private def box17503_14_gram1867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1867_run16.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251))).map Grid.toRows)
private def box17503_14_gram1867_run24 : Option (Grid 11) := box17503_14_gram1867_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1867_run24_eq : (box17503_14_gram1867_run16.bind (run row17503Orientation.signs 8 0x923193212130321021977296927697a49184718387a174a1748193819251)) = box17503_14_gram1867_run24 := by decide +kernel

private def box17503_14_gram1867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1867_run24.bind (run row17503Orientation.signs 7 0x9231932121303210219772969276))).map Grid.toRows)
private def box17503_14_gram1867_run32 : Option (Grid 11) := box17503_14_gram1867_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1867_run32_eq : (box17503_14_gram1867_run24.bind (run row17503Orientation.signs 7 0x9231932121303210219772969276)) = box17503_14_gram1867_run32 := by decide +kernel

private theorem box17503_14_gram1867_run : box17503_14_gram1866_left.bind (run row17503Orientation.signs 39 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981a38193814381a0819081725187318031) = box17503_14_gram1867_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981a38193814381a0819081725187318031 box17503_14_gram1867_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981 box17503_14_gram1867_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a8 box17503_14_gram1867_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x923193212130321021977296927697a49184718387a174a1748193819251 box17503_14_gram1867_run24_eq (box17503_14_gram1867_run32_eq))))

def box17503_14_gram1867 : Tree 11 := .close 39 0x923193212130321021977296927697a49184718387a174a1748193819251923184a021a0958032707430723095a871a851a870a850a891a487a340a1a981a38193814381a0819081725187318031
private theorem box17503_14_gram1867_checked : box17503_14_gram1867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1866_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1867_run (by decide +kernel)

private def box17503_14_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1866_right.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a051a887a3a3819381a081408180312130))).map Grid.toRows)
private def box17503_14_gram1868_run0 : Option (Grid 11) := box17503_14_gram1868_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1868_run0_eq : (box17503_14_gram1866_right.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a051a887a3a3819381a081408180312130)) = box17503_14_gram1868_run0 := by decide +kernel

private def box17503_14_gram1868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1868_run0.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a0))).map Grid.toRows)
private def box17503_14_gram1868_run8 : Option (Grid 11) := box17503_14_gram1868_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1868_run8_eq : (box17503_14_gram1868_run0.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a0)) = box17503_14_gram1868_run8 := by decide +kernel

private def box17503_14_gram1868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1868_run8.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8))).map Grid.toRows)
private def box17503_14_gram1868_run16 : Option (Grid 11) := box17503_14_gram1868_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1868_run16_eq : (box17503_14_gram1868_run8.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8)) = box17503_14_gram1868_run16 := by decide +kernel

private def box17503_14_gram1868_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1868_run16.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a28772969276918497814381425192314031))).map Grid.toRows)
private def box17503_14_gram1868_run24 : Option (Grid 11) := box17503_14_gram1868_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1868_run24_eq : (box17503_14_gram1868_run16.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a28772969276918497814381425192314031)) = box17503_14_gram1868_run24 := by decide +kernel

private def box17503_14_gram1868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1868_run24.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a287))).map Grid.toRows)
private def box17503_14_gram1868_run32 : Option (Grid 11) := box17503_14_gram1868_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1868_run32_eq : (box17503_14_gram1868_run24.bind (run row17503Orientation.signs 8 0x9062603232919381923121a0324021304298a287)) = box17503_14_gram1868_run32 := by decide +kernel

private def box17503_14_gram1868_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1868_run32.bind (run row17503Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box17503_14_gram1868_run40 : Option (Grid 11) := box17503_14_gram1868_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1868_run40_eq : (box17503_14_gram1868_run32.bind (run row17503Orientation.signs 2 0x90626032)) = box17503_14_gram1868_run40 := by decide +kernel

private theorem box17503_14_gram1868_run : box17503_14_gram1866_right.bind (run row17503Orientation.signs 42 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a051a887a3a3819381a081408180312130) = box17503_14_gram1868_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a051a887a3a3819381a081408180312130 box17503_14_gram1868_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a0 box17503_14_gram1868_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8 box17503_14_gram1868_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9062603232919381923121a0324021304298a28772969276918497814381425192314031 box17503_14_gram1868_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9062603232919381923121a0324021304298a287 box17503_14_gram1868_run32_eq (box17503_14_gram1868_run40_eq)))))

def box17503_14_gram1868 : Tree 11 := .close 42 0x9062603232919381923121a0324021304298a2877296927691849781438142519231403184a082a032a072302130321071a870a8918487a154a143814081a25184a021a051a887a3a3819381a081408180312130
private theorem box17503_14_gram1868_checked : box17503_14_gram1868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1866_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1868_run (by decide +kernel)

def box17503_14_gram1866 : Tree 11 := .split 20 0x328582a0a2512130328582a0a2512130328582a0a25151a8518375a853a8a28591849084a38184a0 1 8 (140773561118213) box17503_14_gram1867 box17503_14_gram1868
private theorem box17503_14_gram1866_checked : box17503_14_gram1866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1865_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1866_run box17503_14_gram1866_left_eq box17503_14_gram1866_right_eq box17503_14_gram1867_checked box17503_14_gram1868_checked

private def box17503_14_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1865_right.bind (run row17503Orientation.signs 8 0x4098809490626032923121303210219321303210938121303210918484a021a0a28540a1a081))).map Grid.toRows)
private def box17503_14_gram1869_run0 : Option (Grid 11) := box17503_14_gram1869_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1869_run0_eq : (box17503_14_gram1865_right.bind (run row17503Orientation.signs 8 0x4098809490626032923121303210219321303210938121303210918484a021a0a28540a1a081)) = box17503_14_gram1869_run0 := by decide +kernel

private def box17503_14_gram1869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1869_run0.bind (run row17503Orientation.signs 8 0x40988094906260329231213032102193213032109381))).map Grid.toRows)
private def box17503_14_gram1869_run8 : Option (Grid 11) := box17503_14_gram1869_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1869_run8_eq : (box17503_14_gram1869_run0.bind (run row17503Orientation.signs 8 0x40988094906260329231213032102193213032109381)) = box17503_14_gram1869_run8 := by decide +kernel

private def box17503_14_gram1869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1869_run8.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_14_gram1869_run16 : Option (Grid 11) := box17503_14_gram1869_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1869_run16_eq : (box17503_14_gram1869_run8.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_14_gram1869_run16 := by decide +kernel

private theorem box17503_14_gram1869_run : box17503_14_gram1865_right.bind (run row17503Orientation.signs 19 0x4098809490626032923121303210219321303210938121303210918484a021a0a28540a1a081) = box17503_14_gram1869_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4098809490626032923121303210219321303210938121303210918484a021a0a28540a1a081 box17503_14_gram1869_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094906260329231213032102193213032109381 box17503_14_gram1869_run8_eq (box17503_14_gram1869_run16_eq))

def box17503_14_gram1869 : Tree 11 := .close 19 0x4098809490626032923121303210219321303210938121303210918484a021a0a28540a1a081
private theorem box17503_14_gram1869_checked : box17503_14_gram1869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1865_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1869_run (by decide +kernel)

def box17503_14_gram1865 : Tree 11 := .split 2 0x40a1a081 8 10 (-15741129565987) box17503_14_gram1866 box17503_14_gram1869
private theorem box17503_14_gram1865_checked : box17503_14_gram1865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1864_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1865_run box17503_14_gram1865_left_eq box17503_14_gram1865_right_eq box17503_14_gram1866_checked box17503_14_gram1869_checked

private def box17503_14_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1864_right.bind (run row17503Orientation.signs 5 0x918484a051a440a1a041))).map Grid.toRows)
private def box17503_14_gram1870_run0 : Option (Grid 11) := box17503_14_gram1870_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1870_run0_eq : (box17503_14_gram1864_right.bind (run row17503Orientation.signs 5 0x918484a051a440a1a041)) = box17503_14_gram1870_run0 := by decide +kernel

private theorem box17503_14_gram1870_run : box17503_14_gram1864_right.bind (run row17503Orientation.signs 5 0x918484a051a440a1a041) = box17503_14_gram1870_run0 :=
  box17503_14_gram1870_run0_eq

private def box17503_14_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1870_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram1870_left : Option (Grid 11) := box17503_14_gram1870_leftRows.map Grid.ofRows
private theorem box17503_14_gram1870_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1870_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram1870_left := by decide +kernel

private def box17503_14_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1870_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram1870_right : Option (Grid 11) := box17503_14_gram1870_rightRows.map Grid.ofRows
private theorem box17503_14_gram1870_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1870_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram1870_right := by decide +kernel

private def box17503_14_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1870_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1871_run0 : Option (Grid 11) := box17503_14_gram1871_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1871_run0_eq : (box17503_14_gram1870_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1871_run0 := by decide +kernel

private theorem box17503_14_gram1871_run : box17503_14_gram1870_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_14_gram1871_run0 :=
  box17503_14_gram1871_run0_eq

private def box17503_14_gram1871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1871_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1871_left : Option (Grid 11) := box17503_14_gram1871_leftRows.map Grid.ofRows
private theorem box17503_14_gram1871_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1871_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1871_left := by decide +kernel

private def box17503_14_gram1871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1871_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1871_right : Option (Grid 11) := box17503_14_gram1871_rightRows.map Grid.ofRows
private theorem box17503_14_gram1871_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1871_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1871_right := by decide +kernel

private def box17503_14_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1871_left.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a891a487a340a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1872_run0 : Option (Grid 11) := box17503_14_gram1872_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1872_run0_eq : (box17503_14_gram1871_left.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a891a487a340a1a981a3819381a0818031)) = box17503_14_gram1872_run0 := by decide +kernel

private def box17503_14_gram1872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1872_run0.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a8))).map Grid.toRows)
private def box17503_14_gram1872_run8 : Option (Grid 11) := box17503_14_gram1872_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1872_run8_eq : (box17503_14_gram1872_run0.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a8)) = box17503_14_gram1872_run8 := by decide +kernel

private def box17503_14_gram1872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1872_run8.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0213070a87296a285918487a197819381))).map Grid.toRows)
private def box17503_14_gram1872_run16 : Option (Grid 11) := box17503_14_gram1872_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1872_run16_eq : (box17503_14_gram1872_run8.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0213070a87296a285918487a197819381)) = box17503_14_gram1872_run16 := by decide +kernel

private def box17503_14_gram1872_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1872_run16.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0))).map Grid.toRows)
private def box17503_14_gram1872_run24 : Option (Grid 11) := box17503_14_gram1872_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1872_run24_eq : (box17503_14_gram1872_run16.bind (run row17503Orientation.signs 8 0x409890766073639292314031972132a0)) = box17503_14_gram1872_run24 := by decide +kernel

private theorem box17503_14_gram1872_run : box17503_14_gram1871_left.bind (run row17503Orientation.signs 32 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a891a487a340a1a981a3819381a0818031) = box17503_14_gram1872_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a891a487a340a1a981a3819381a0818031 box17503_14_gram1872_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a8 box17503_14_gram1872_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x409890766073639292314031972132a0213070a87296a285918487a197819381 box17503_14_gram1872_run16_eq (box17503_14_gram1872_run24_eq)))

def box17503_14_gram1872 : Tree 11 := .close 32 0x409890766073639292314031972132a0213070a87296a285918487a1978193814381923184a082a032a021a0a25050a891a487a340a1a981a3819381a0818031
private theorem box17503_14_gram1872_checked : box17503_14_gram1872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1871_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1872_run (by decide +kernel)

private def box17503_14_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1871_right.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0a28582a0a25151a8a381a08140818031))).map Grid.toRows)
private def box17503_14_gram1873_run0 : Option (Grid 11) := box17503_14_gram1873_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1873_run0_eq : (box17503_14_gram1871_right.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0a28582a0a25151a8a381a08140818031)) = box17503_14_gram1873_run0 := by decide +kernel

private def box17503_14_gram1873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1873_run0.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1873_run8 : Option (Grid 11) := box17503_14_gram1873_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1873_run8_eq : (box17503_14_gram1873_run0.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0)) = box17503_14_gram1873_run8 := by decide +kernel

private def box17503_14_gram1873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1873_run8.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a0))).map Grid.toRows)
private def box17503_14_gram1873_run16 : Option (Grid 11) := box17503_14_gram1873_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1873_run16_eq : (box17503_14_gram1873_run8.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a0)) = box17503_14_gram1873_run16 := by decide +kernel

private def box17503_14_gram1873_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1873_run16.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a28591849381))).map Grid.toRows)
private def box17503_14_gram1873_run24 : Option (Grid 11) := box17503_14_gram1873_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1873_run24_eq : (box17503_14_gram1873_run16.bind (run row17503Orientation.signs 8 0x809490626032324042934381923132402130429882a042a0a28591849381)) = box17503_14_gram1873_run24 := by decide +kernel

private def box17503_14_gram1873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1873_run24.bind (run row17503Orientation.signs 7 0x8094906260323240429343819231))).map Grid.toRows)
private def box17503_14_gram1873_run32 : Option (Grid 11) := box17503_14_gram1873_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1873_run32_eq : (box17503_14_gram1873_run24.bind (run row17503Orientation.signs 7 0x8094906260323240429343819231)) = box17503_14_gram1873_run32 := by decide +kernel

private theorem box17503_14_gram1873_run : box17503_14_gram1871_right.bind (run row17503Orientation.signs 39 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0a28582a0a25151a8a381a08140818031) = box17503_14_gram1873_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0a28582a0a25151a8a381a08140818031 box17503_14_gram1873_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0 box17503_14_gram1873_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a0 box17503_14_gram1873_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x809490626032324042934381923132402130429882a042a0a28591849381 box17503_14_gram1873_run24_eq (box17503_14_gram1873_run32_eq))))

def box17503_14_gram1873 : Tree 11 := .close 39 0x809490626032324042934381923132402130429882a042a0a2859184938184a082a032a0a28591849231403182a032a0a2859381438184a082a0a28582a0a28582a0a25151a8a381a08140818031
private theorem box17503_14_gram1873_checked : box17503_14_gram1873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1871_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1873_run (by decide +kernel)

def box17503_14_gram1871 : Tree 11 := .split 1 0xa285 1 8 (140773561118213) box17503_14_gram1872 box17503_14_gram1873
private theorem box17503_14_gram1871_checked : box17503_14_gram1871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1870_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1871_run box17503_14_gram1871_left_eq box17503_14_gram1871_right_eq box17503_14_gram1872_checked box17503_14_gram1873_checked

private def box17503_14_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1870_right.bind (run row17503Orientation.signs 8 0x2130321091846571a25161202130321021a075a851a850a8a285908487a340a1a08184a0))).map Grid.toRows)
private def box17503_14_gram1874_run0 : Option (Grid 11) := box17503_14_gram1874_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1874_run0_eq : (box17503_14_gram1870_right.bind (run row17503Orientation.signs 8 0x2130321091846571a25161202130321021a075a851a850a8a285908487a340a1a08184a0)) = box17503_14_gram1874_run0 := by decide +kernel

private def box17503_14_gram1874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1874_run0.bind (run row17503Orientation.signs 8 0x2130321091846571a25161202130321021a075a8))).map Grid.toRows)
private def box17503_14_gram1874_run8 : Option (Grid 11) := box17503_14_gram1874_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1874_run8_eq : (box17503_14_gram1874_run0.bind (run row17503Orientation.signs 8 0x2130321091846571a25161202130321021a075a8)) = box17503_14_gram1874_run8 := by decide +kernel

private def box17503_14_gram1874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1874_run8.bind (run row17503Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box17503_14_gram1874_run16 : Option (Grid 11) := box17503_14_gram1874_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1874_run16_eq : (box17503_14_gram1874_run8.bind (run row17503Orientation.signs 2 0x21303210)) = box17503_14_gram1874_run16 := by decide +kernel

private theorem box17503_14_gram1874_run : box17503_14_gram1870_right.bind (run row17503Orientation.signs 18 0x2130321091846571a25161202130321021a075a851a850a8a285908487a340a1a08184a0) = box17503_14_gram1874_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x2130321091846571a25161202130321021a075a851a850a8a285908487a340a1a08184a0 box17503_14_gram1874_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x2130321091846571a25161202130321021a075a8 box17503_14_gram1874_run8_eq (box17503_14_gram1874_run16_eq))

private def box17503_14_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1874_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1874_left : Option (Grid 11) := box17503_14_gram1874_leftRows.map Grid.ofRows
private theorem box17503_14_gram1874_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1874_run16 0 0 1 8 (140773561118213) false = box17503_14_gram1874_left := by decide +kernel

private def box17503_14_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1874_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1874_right : Option (Grid 11) := box17503_14_gram1874_rightRows.map Grid.ofRows
private theorem box17503_14_gram1874_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1874_run16 0 0 1 8 (140773561118213) true = box17503_14_gram1874_right := by decide +kernel

private def box17503_14_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1874_left.bind (run row17503Orientation.signs 8 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1a981a38193814381a0819081803184a0))).map Grid.toRows)
private def box17503_14_gram1875_run0 : Option (Grid 11) := box17503_14_gram1875_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1875_run0_eq : (box17503_14_gram1874_left.bind (run row17503Orientation.signs 8 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1a981a38193814381a0819081803184a0)) = box17503_14_gram1875_run0 := by decide +kernel

private def box17503_14_gram1875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1875_run0.bind (run row17503Orientation.signs 8 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1))).map Grid.toRows)
private def box17503_14_gram1875_run8 : Option (Grid 11) := box17503_14_gram1875_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1875_run8_eq : (box17503_14_gram1875_run0.bind (run row17503Orientation.signs 8 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1)) = box17503_14_gram1875_run8 := by decide +kernel

private def box17503_14_gram1875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1875_run8.bind (run row17503Orientation.signs 8 0x409890766054659297819231403184a054a032a021a0))).map Grid.toRows)
private def box17503_14_gram1875_run16 : Option (Grid 11) := box17503_14_gram1875_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1875_run16_eq : (box17503_14_gram1875_run8.bind (run row17503Orientation.signs 8 0x409890766054659297819231403184a054a032a021a0)) = box17503_14_gram1875_run16 := by decide +kernel

private def box17503_14_gram1875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1875_run16.bind (run row17503Orientation.signs 3 0x409890766054))).map Grid.toRows)
private def box17503_14_gram1875_run24 : Option (Grid 11) := box17503_14_gram1875_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1875_run24_eq : (box17503_14_gram1875_run16.bind (run row17503Orientation.signs 3 0x409890766054)) = box17503_14_gram1875_run24 := by decide +kernel

private theorem box17503_14_gram1875_run : box17503_14_gram1874_left.bind (run row17503Orientation.signs 27 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1a981a38193814381a0819081803184a0) = box17503_14_gram1875_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1a981a38193814381a0819081803184a0 box17503_14_gram1875_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1 box17503_14_gram1875_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x409890766054659297819231403184a054a032a021a0 box17503_14_gram1875_run16_eq (box17503_14_gram1875_run24_eq)))

def box17503_14_gram1875 : Tree 11 := .close 27 0x409890766054659297819231403184a054a032a021a09580431095a870a850a891a487a340a1a981a38193814381a0819081803184a0
private theorem box17503_14_gram1875_checked : box17503_14_gram1875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1874_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1875_run (by decide +kernel)

private def box17503_14_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1874_right.bind (run row17503Orientation.signs 8 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a8918487a3a3814381a0814081803184a054a0))).map Grid.toRows)
private def box17503_14_gram1876_run0 : Option (Grid 11) := box17503_14_gram1876_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1876_run0_eq : (box17503_14_gram1874_right.bind (run row17503Orientation.signs 8 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a8918487a3a3814381a0814081803184a054a0)) = box17503_14_gram1876_run0 := by decide +kernel

private def box17503_14_gram1876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1876_run0.bind (run row17503Orientation.signs 8 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a89184))).map Grid.toRows)
private def box17503_14_gram1876_run8 : Option (Grid 11) := box17503_14_gram1876_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1876_run8_eq : (box17503_14_gram1876_run0.bind (run row17503Orientation.signs 8 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a89184)) = box17503_14_gram1876_run8 := by decide +kernel

private def box17503_14_gram1876_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1876_run8.bind (run row17503Orientation.signs 8 0x90626051923121306120321061988694918490846054219393816571403184a054a0))).map Grid.toRows)
private def box17503_14_gram1876_run16 : Option (Grid 11) := box17503_14_gram1876_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1876_run16_eq : (box17503_14_gram1876_run8.bind (run row17503Orientation.signs 8 0x90626051923121306120321061988694918490846054219393816571403184a054a0)) = box17503_14_gram1876_run16 := by decide +kernel

private def box17503_14_gram1876_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1876_run16.bind (run row17503Orientation.signs 8 0x906260519231213061203210619886949184))).map Grid.toRows)
private def box17503_14_gram1876_run24 : Option (Grid 11) := box17503_14_gram1876_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1876_run24_eq : (box17503_14_gram1876_run16.bind (run row17503Orientation.signs 8 0x906260519231213061203210619886949184)) = box17503_14_gram1876_run24 := by decide +kernel

private def box17503_14_gram1876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1876_run24.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_14_gram1876_run32 : Option (Grid 11) := box17503_14_gram1876_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1876_run32_eq : (box17503_14_gram1876_run24.bind (run row17503Orientation.signs 1 0x9062)) = box17503_14_gram1876_run32 := by decide +kernel

private theorem box17503_14_gram1876_run : box17503_14_gram1874_right.bind (run row17503Orientation.signs 33 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a8918487a3a3814381a0814081803184a054a0) = box17503_14_gram1876_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a8918487a3a3814381a0814081803184a054a0 box17503_14_gram1876_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a89184 box17503_14_gram1876_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90626051923121306120321061988694918490846054219393816571403184a054a0 box17503_14_gram1876_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x906260519231213061203210619886949184 box17503_14_gram1876_run24_eq (box17503_14_gram1876_run32_eq))))

def box17503_14_gram1876 : Tree 11 := .close 33 0x90626051923121306120321061988694918490846054219393816571403184a054a032a021a0a380645075a851a850a8918487a3a3814381a0814081803184a054a0
private theorem box17503_14_gram1876_checked : box17503_14_gram1876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1874_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1876_run (by decide +kernel)

def box17503_14_gram1874 : Tree 11 := .split 18 0x2130321091846571a25161202130321021a075a851a850a8a285908487a340a1a08184a0 1 8 (140773561118213) box17503_14_gram1875 box17503_14_gram1876
private theorem box17503_14_gram1874_checked : box17503_14_gram1874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1870_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1874_run box17503_14_gram1874_left_eq box17503_14_gram1874_right_eq box17503_14_gram1875_checked box17503_14_gram1876_checked

def box17503_14_gram1870 : Tree 11 := .split 5 0x918484a051a440a1a041 8 10 (-15741129565987) box17503_14_gram1871 box17503_14_gram1874
private theorem box17503_14_gram1870_checked : box17503_14_gram1870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1864_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1870_run box17503_14_gram1870_left_eq box17503_14_gram1870_right_eq box17503_14_gram1871_checked box17503_14_gram1874_checked

def box17503_14_gram1864 : Tree 11 := .split 1 0x8031 1 10 (139024183135517) box17503_14_gram1865 box17503_14_gram1870
private theorem box17503_14_gram1864_checked : box17503_14_gram1864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1862_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1864_run box17503_14_gram1864_left_eq box17503_14_gram1864_right_eq box17503_14_gram1865_checked box17503_14_gram1870_checked

def box17503_14_gram1862 : Tree 11 := .split 7 0x904184a040a1a0819184a08384a1 1 8 (128795131357800) box17503_14_gram1863 box17503_14_gram1864
theorem box17503_14_gram1862_checked : box17503_14_gram1862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1842_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1862_run box17503_14_gram1862_left_eq box17503_14_gram1862_right_eq box17503_14_gram1863_checked box17503_14_gram1864_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
