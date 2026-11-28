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
private def box17503_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram226_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5))).map Grid.toRows)
private def box17503_15_gram242_run0 : Option (Grid 11) := box17503_15_gram242_run0Rows.map Grid.ofRows
private theorem box17503_15_gram242_run0_eq : (box17503_15_gram226_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5)) = box17503_15_gram242_run0 := by decide +kernel

private theorem box17503_15_gram242_run : box17503_15_gram226_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5) = box17503_15_gram242_run0 :=
  box17503_15_gram242_run0_eq

private def box17503_15_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram242_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram242_left : Option (Grid 11) := box17503_15_gram242_leftRows.map Grid.ofRows
private theorem box17503_15_gram242_left_eq : splitChild? row17503Orientation.signs box17503_15_gram242_run0 0 0 1 8 (129488755795221) false = box17503_15_gram242_left := by decide +kernel

private def box17503_15_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram242_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram242_right : Option (Grid 11) := box17503_15_gram242_rightRows.map Grid.ofRows
private theorem box17503_15_gram242_right_eq : splitChild? row17503Orientation.signs box17503_15_gram242_run0 0 0 1 8 (129488755795221) true = box17503_15_gram242_right := by decide +kernel

private def box17503_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram242_left.bind (run row17503Orientation.signs 4 0xa041904140818031))).map Grid.toRows)
private def box17503_15_gram243_run0 : Option (Grid 11) := box17503_15_gram243_run0Rows.map Grid.ofRows
private theorem box17503_15_gram243_run0_eq : (box17503_15_gram242_left.bind (run row17503Orientation.signs 4 0xa041904140818031)) = box17503_15_gram243_run0 := by decide +kernel

private theorem box17503_15_gram243_run : box17503_15_gram242_left.bind (run row17503Orientation.signs 4 0xa041904140818031) = box17503_15_gram243_run0 :=
  box17503_15_gram243_run0_eq

private def box17503_15_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram243_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram243_left : Option (Grid 11) := box17503_15_gram243_leftRows.map Grid.ofRows
private theorem box17503_15_gram243_left_eq : splitChild? row17503Orientation.signs box17503_15_gram243_run0 0 0 1 10 (90587810997658) false = box17503_15_gram243_left := by decide +kernel

private def box17503_15_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram243_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram243_right : Option (Grid 11) := box17503_15_gram243_rightRows.map Grid.ofRows
private theorem box17503_15_gram243_right_eq : splitChild? row17503Orientation.signs box17503_15_gram243_run0 0 0 1 10 (90587810997658) true = box17503_15_gram243_right := by decide +kernel

private def box17503_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram243_left.bind (run row17503Orientation.signs 7 0x518353a8a310918484a1a081a371))).map Grid.toRows)
private def box17503_15_gram244_run0 : Option (Grid 11) := box17503_15_gram244_run0Rows.map Grid.ofRows
private theorem box17503_15_gram244_run0_eq : (box17503_15_gram243_left.bind (run row17503Orientation.signs 7 0x518353a8a310918484a1a081a371)) = box17503_15_gram244_run0 := by decide +kernel

private theorem box17503_15_gram244_run : box17503_15_gram243_left.bind (run row17503Orientation.signs 7 0x518353a8a310918484a1a081a371) = box17503_15_gram244_run0 :=
  box17503_15_gram244_run0_eq

private def box17503_15_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram244_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram244_left : Option (Grid 11) := box17503_15_gram244_leftRows.map Grid.ofRows
private theorem box17503_15_gram244_left_eq : splitChild? row17503Orientation.signs box17503_15_gram244_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram244_left := by decide +kernel

private def box17503_15_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram244_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram244_right : Option (Grid 11) := box17503_15_gram244_rightRows.map Grid.ofRows
private theorem box17503_15_gram244_right_eq : splitChild? row17503Orientation.signs box17503_15_gram244_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram244_right := by decide +kernel

private def box17503_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram244_left.bind (run row17503Orientation.signs 6 0x97a1a98095a890a1a081a980))).map Grid.toRows)
private def box17503_15_gram245_run0 : Option (Grid 11) := box17503_15_gram245_run0Rows.map Grid.ofRows
private theorem box17503_15_gram245_run0_eq : (box17503_15_gram244_left.bind (run row17503Orientation.signs 6 0x97a1a98095a890a1a081a980)) = box17503_15_gram245_run0 := by decide +kernel

private theorem box17503_15_gram245_run : box17503_15_gram244_left.bind (run row17503Orientation.signs 6 0x97a1a98095a890a1a081a980) = box17503_15_gram245_run0 :=
  box17503_15_gram245_run0_eq

private def box17503_15_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram245_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram245_left : Option (Grid 11) := box17503_15_gram245_leftRows.map Grid.ofRows
private theorem box17503_15_gram245_left_eq : splitChild? row17503Orientation.signs box17503_15_gram245_run0 0 0 1 8 (117554285930045) false = box17503_15_gram245_left := by decide +kernel

private def box17503_15_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram245_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram245_right : Option (Grid 11) := box17503_15_gram245_rightRows.map Grid.ofRows
private theorem box17503_15_gram245_right_eq : splitChild? row17503Orientation.signs box17503_15_gram245_run0 0 0 1 8 (117554285930045) true = box17503_15_gram245_right := by decide +kernel

private def box17503_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram245_left.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980218051a8918484a1a081908140818031))).map Grid.toRows)
private def box17503_15_gram246_run0 : Option (Grid 11) := box17503_15_gram246_run0Rows.map Grid.ofRows
private theorem box17503_15_gram246_run0_eq : (box17503_15_gram245_left.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980218051a8918484a1a081908140818031)) = box17503_15_gram246_run0 := by decide +kernel

private def box17503_15_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram246_run0.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980))).map Grid.toRows)
private def box17503_15_gram246_run8 : Option (Grid 11) := box17503_15_gram246_run8Rows.map Grid.ofRows
private theorem box17503_15_gram246_run8_eq : (box17503_15_gram246_run0.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980)) = box17503_15_gram246_run8 := by decide +kernel

private def box17503_15_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram246_run8.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184))).map Grid.toRows)
private def box17503_15_gram246_run16 : Option (Grid 11) := box17503_15_gram246_run16Rows.map Grid.ofRows
private theorem box17503_15_gram246_run16_eq : (box17503_15_gram246_run8.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184)) = box17503_15_gram246_run16 := by decide +kernel

private def box17503_15_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram246_run16.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a0))).map Grid.toRows)
private def box17503_15_gram246_run24 : Option (Grid 11) := box17503_15_gram246_run24Rows.map Grid.ofRows
private theorem box17503_15_gram246_run24_eq : (box17503_15_gram246_run16.bind (run row17503Orientation.signs 8 0x806486926492648260828672607292a172a1872182a0)) = box17503_15_gram246_run24 := by decide +kernel

private def box17503_15_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram246_run24.bind (run row17503Orientation.signs 3 0x806486926492))).map Grid.toRows)
private def box17503_15_gram246_run32 : Option (Grid 11) := box17503_15_gram246_run32Rows.map Grid.ofRows
private theorem box17503_15_gram246_run32_eq : (box17503_15_gram246_run24.bind (run row17503Orientation.signs 3 0x806486926492)) = box17503_15_gram246_run32 := by decide +kernel

private theorem box17503_15_gram246_run : box17503_15_gram245_left.bind (run row17503Orientation.signs 35 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980218051a8918484a1a081908140818031) = box17503_15_gram246_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980218051a8918484a1a081908140818031 box17503_15_gram246_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980 box17503_15_gram246_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184 box17503_15_gram246_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x806486926492648260828672607292a172a1872182a0 box17503_15_gram246_run24_eq (box17503_15_gram246_run32_eq))))

def box17503_15_gram246 : Tree 11 := .close 35 0x806486926492648260828672607292a172a1872182a021a0a280428064a9729682a5a2859184a08292a182a142a1a25184a042a0a980218051a8918484a1a081908140818031
private theorem box17503_15_gram246_checked : box17503_15_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram245_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram246_run (by decide +kernel)

private def box17503_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram245_right.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a98053a851a8918484a1a381a08190818031))).map Grid.toRows)
private def box17503_15_gram247_run0 : Option (Grid 11) := box17503_15_gram247_run0Rows.map Grid.ofRows
private theorem box17503_15_gram247_run0_eq : (box17503_15_gram245_right.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a98053a851a8918484a1a381a08190818031)) = box17503_15_gram247_run0 := by decide +kernel

private def box17503_15_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram247_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a980))).map Grid.toRows)
private def box17503_15_gram247_run8 : Option (Grid 11) := box17503_15_gram247_run8Rows.map Grid.ofRows
private theorem box17503_15_gram247_run8_eq : (box17503_15_gram247_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a980)) = box17503_15_gram247_run8 := by decide +kernel

private def box17503_15_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram247_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a02180))).map Grid.toRows)
private def box17503_15_gram247_run16 : Option (Grid 11) := box17503_15_gram247_run16Rows.map Grid.ofRows
private theorem box17503_15_gram247_run16_eq : (box17503_15_gram247_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a02180)) = box17503_15_gram247_run16 := by decide +kernel

private def box17503_15_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram247_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5))).map Grid.toRows)
private def box17503_15_gram247_run24 : Option (Grid 11) := box17503_15_gram247_run24Rows.map Grid.ofRows
private theorem box17503_15_gram247_run24_eq : (box17503_15_gram247_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5)) = box17503_15_gram247_run24 := by decide +kernel

private def box17503_15_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram247_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a132818721))).map Grid.toRows)
private def box17503_15_gram247_run32 : Option (Grid 11) := box17503_15_gram247_run32Rows.map Grid.ofRows
private theorem box17503_15_gram247_run32_eq : (box17503_15_gram247_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a254a265929582637292a172a132818721)) = box17503_15_gram247_run32 := by decide +kernel

private def box17503_15_gram247_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram247_run32.bind (run row17503Orientation.signs 5 0x217661947183645387a2))).map Grid.toRows)
private def box17503_15_gram247_run40 : Option (Grid 11) := box17503_15_gram247_run40Rows.map Grid.ofRows
private theorem box17503_15_gram247_run40_eq : (box17503_15_gram247_run32.bind (run row17503Orientation.signs 5 0x217661947183645387a2)) = box17503_15_gram247_run40 := by decide +kernel

private theorem box17503_15_gram247_run : box17503_15_gram245_right.bind (run row17503Orientation.signs 45 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a98053a851a8918484a1a381a08190818031) = box17503_15_gram247_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a98053a851a8918484a1a381a08190818031 box17503_15_gram247_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a980 box17503_15_gram247_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a02180 box17503_15_gram247_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5 box17503_15_gram247_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x217661947183645387a254a265929582637292a172a132818721 box17503_15_gram247_run32_eq (box17503_15_gram247_run40_eq)))))

def box17503_15_gram247 : Tree 11 := .close 45 0x217661947183645387a254a265929582637292a172a13281872182a042809180218032107296927682a5a28590a292a172a142a1a25182a0218082a5438190814081a25142a021a0a98053a851a8918484a1a381a08190818031
private theorem box17503_15_gram247_checked : box17503_15_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram245_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram247_run (by decide +kernel)

def box17503_15_gram245 : Tree 11 := .split 6 0x97a1a98095a890a1a081a980 1 8 (117554285930045) box17503_15_gram246 box17503_15_gram247
private theorem box17503_15_gram245_checked : box17503_15_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram244_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram245_run box17503_15_gram245_left_eq box17503_15_gram245_right_eq box17503_15_gram246_checked box17503_15_gram247_checked

private def box17503_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram244_right.bind (run row17503Orientation.signs 8 0x90a1a980904182a59184408184a075a8718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram248_run0 : Option (Grid 11) := box17503_15_gram248_run0Rows.map Grid.ofRows
private theorem box17503_15_gram248_run0_eq : (box17503_15_gram244_right.bind (run row17503Orientation.signs 8 0x90a1a980904182a59184408184a075a8718387a184a1a081)) = box17503_15_gram248_run0 := by decide +kernel

private def box17503_15_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram248_run0.bind (run row17503Orientation.signs 4 0x90a1a980904182a5))).map Grid.toRows)
private def box17503_15_gram248_run8 : Option (Grid 11) := box17503_15_gram248_run8Rows.map Grid.ofRows
private theorem box17503_15_gram248_run8_eq : (box17503_15_gram248_run0.bind (run row17503Orientation.signs 4 0x90a1a980904182a5)) = box17503_15_gram248_run8 := by decide +kernel

private theorem box17503_15_gram248_run : box17503_15_gram244_right.bind (run row17503Orientation.signs 12 0x90a1a980904182a59184408184a075a8718387a184a1a081) = box17503_15_gram248_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a1a980904182a59184408184a075a8718387a184a1a081 box17503_15_gram248_run0_eq (box17503_15_gram248_run8_eq)

private def box17503_15_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram248_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram248_left : Option (Grid 11) := box17503_15_gram248_leftRows.map Grid.ofRows
private theorem box17503_15_gram248_left_eq : splitChild? row17503Orientation.signs box17503_15_gram248_run8 0 0 1 8 (117554285930045) false = box17503_15_gram248_left := by decide +kernel

private def box17503_15_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram248_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram248_right : Option (Grid 11) := box17503_15_gram248_rightRows.map Grid.ofRows
private theorem box17503_15_gram248_right_eq : splitChild? row17503Orientation.signs box17503_15_gram248_run8 0 0 1 8 (117554285930045) true = box17503_15_gram248_right := by decide +kernel

private def box17503_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram248_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a1a2817281a251a980218051a89184908484a1a0818031))).map Grid.toRows)
private def box17503_15_gram249_run0 : Option (Grid 11) := box17503_15_gram249_run0Rows.map Grid.ofRows
private theorem box17503_15_gram249_run0_eq : (box17503_15_gram248_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a1a2817281a251a980218051a89184908484a1a0818031)) = box17503_15_gram249_run0 := by decide +kernel

private def box17503_15_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram249_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a1a2817281a251))).map Grid.toRows)
private def box17503_15_gram249_run8 : Option (Grid 11) := box17503_15_gram249_run8Rows.map Grid.ofRows
private theorem box17503_15_gram249_run8_eq : (box17503_15_gram249_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a1a2817281a251)) = box17503_15_gram249_run8 := by decide +kernel

private def box17503_15_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram249_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_15_gram249_run16 : Option (Grid 11) := box17503_15_gram249_run16Rows.map Grid.ofRows
private theorem box17503_15_gram249_run16_eq : (box17503_15_gram249_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_15_gram249_run16 := by decide +kernel

private theorem box17503_15_gram249_run : box17503_15_gram248_left.bind (run row17503Orientation.signs 18 0x21a772969276a28597a192a182a1a2817281a251a980218051a89184908484a1a0818031) = box17503_15_gram249_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a772969276a28597a192a182a1a2817281a251a980218051a89184908484a1a0818031 box17503_15_gram249_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772969276a28597a192a182a1a2817281a251 box17503_15_gram249_run8_eq (box17503_15_gram249_run16_eq))

def box17503_15_gram249 : Tree 11 := .close 18 0x21a772969276a28597a192a182a1a2817281a251a980218051a89184908484a1a0818031
private theorem box17503_15_gram249_checked : box17503_15_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram248_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram249_run (by decide +kernel)

private def box17503_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram248_right.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a9802180215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram250_run0 : Option (Grid 11) := box17503_15_gram250_run0Rows.map Grid.ofRows
private theorem box17503_15_gram250_run0_eq : (box17503_15_gram248_right.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a9802180215053a851a850a8918484a1a381a0818031)) = box17503_15_gram250_run0 := by decide +kernel

private def box17503_15_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram250_run0.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a98021802150))).map Grid.toRows)
private def box17503_15_gram250_run8 : Option (Grid 11) := box17503_15_gram250_run8Rows.map Grid.ofRows
private theorem box17503_15_gram250_run8_eq : (box17503_15_gram250_run0.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a98021802150)) = box17503_15_gram250_run8 := by decide +kernel

private def box17503_15_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram250_run8.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a1))).map Grid.toRows)
private def box17503_15_gram250_run16 : Option (Grid 11) := box17503_15_gram250_run16Rows.map Grid.ofRows
private theorem box17503_15_gram250_run16_eq : (box17503_15_gram250_run8.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a1)) = box17503_15_gram250_run16 := by decide +kernel

private def box17503_15_gram250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram250_run16.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a9804280321072969276))).map Grid.toRows)
private def box17503_15_gram250_run24 : Option (Grid 11) := box17503_15_gram250_run24Rows.map Grid.ofRows
private theorem box17503_15_gram250_run24_eq : (box17503_15_gram250_run16.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a9804280321072969276)) = box17503_15_gram250_run24 := by decide +kernel

private def box17503_15_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram250_run24.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a1438132818721))).map Grid.toRows)
private def box17503_15_gram250_run32 : Option (Grid 11) := box17503_15_gram250_run32Rows.map Grid.ofRows
private theorem box17503_15_gram250_run32_eq : (box17503_15_gram250_run24.bind (run row17503Orientation.signs 8 0x217661947183645354a291a265929582637292a172a142a1438132818721)) = box17503_15_gram250_run32 := by decide +kernel

private def box17503_15_gram250_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram250_run32.bind (run row17503Orientation.signs 7 0x217661947183645354a291a26592))).map Grid.toRows)
private def box17503_15_gram250_run40 : Option (Grid 11) := box17503_15_gram250_run40Rows.map Grid.ofRows
private theorem box17503_15_gram250_run40_eq : (box17503_15_gram250_run32.bind (run row17503Orientation.signs 7 0x217661947183645354a291a26592)) = box17503_15_gram250_run40 := by decide +kernel

private theorem box17503_15_gram250_run : box17503_15_gram248_right.bind (run row17503Orientation.signs 47 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a9802180215053a851a850a8918484a1a381a0818031) = box17503_15_gram250_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a9802180215053a851a850a8918484a1a381a0818031 box17503_15_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a98021802150 box17503_15_gram250_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a1 box17503_15_gram250_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a9804280321072969276 box17503_15_gram250_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x217661947183645354a291a265929582637292a172a142a1438132818721 box17503_15_gram250_run32_eq (box17503_15_gram250_run40_eq)))))

def box17503_15_gram250 : Tree 11 := .close 47 0x217661947183645354a291a265929582637292a172a142a143813281872184a082a021a0a980428032107296927682a572a5a285a08297a175a192a182a142a190814081a25142a0a9802180215053a851a850a8918484a1a381a0818031
private theorem box17503_15_gram250_checked : box17503_15_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram248_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram250_run (by decide +kernel)

def box17503_15_gram248 : Tree 11 := .split 12 0x90a1a980904182a59184408184a075a8718387a184a1a081 1 8 (117554285930045) box17503_15_gram249 box17503_15_gram250
private theorem box17503_15_gram248_checked : box17503_15_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram244_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram248_run box17503_15_gram248_left_eq box17503_15_gram248_right_eq box17503_15_gram249_checked box17503_15_gram250_checked

def box17503_15_gram244 : Tree 11 := .split 7 0x518353a8a310918484a1a081a371 8 10 (-164259653656738) box17503_15_gram245 box17503_15_gram248
private theorem box17503_15_gram244_checked : box17503_15_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram243_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram244_run box17503_15_gram244_left_eq box17503_15_gram244_right_eq box17503_15_gram245_checked box17503_15_gram248_checked

private def box17503_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram243_right.bind (run row17503Orientation.signs 3 0x904191a484a1))).map Grid.toRows)
private def box17503_15_gram251_run0 : Option (Grid 11) := box17503_15_gram251_run0Rows.map Grid.ofRows
private theorem box17503_15_gram251_run0_eq : (box17503_15_gram243_right.bind (run row17503Orientation.signs 3 0x904191a484a1)) = box17503_15_gram251_run0 := by decide +kernel

private theorem box17503_15_gram251_run : box17503_15_gram243_right.bind (run row17503Orientation.signs 3 0x904191a484a1) = box17503_15_gram251_run0 :=
  box17503_15_gram251_run0_eq

private def box17503_15_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram251_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram251_left : Option (Grid 11) := box17503_15_gram251_leftRows.map Grid.ofRows
private theorem box17503_15_gram251_left_eq : splitChild? row17503Orientation.signs box17503_15_gram251_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram251_left := by decide +kernel

private def box17503_15_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram251_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram251_right : Option (Grid 11) := box17503_15_gram251_rightRows.map Grid.ofRows
private theorem box17503_15_gram251_right_eq : splitChild? row17503Orientation.signs box17503_15_gram251_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram251_right := by decide +kernel

private def box17503_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram251_left.bind (run row17503Orientation.signs 8 0x53a8a38574a190a191a8748387a184a1a9814381a081))).map Grid.toRows)
private def box17503_15_gram252_run0 : Option (Grid 11) := box17503_15_gram252_run0Rows.map Grid.ofRows
private theorem box17503_15_gram252_run0_eq : (box17503_15_gram251_left.bind (run row17503Orientation.signs 8 0x53a8a38574a190a191a8748387a184a1a9814381a081)) = box17503_15_gram252_run0 := by decide +kernel

private def box17503_15_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram252_run0.bind (run row17503Orientation.signs 3 0x53a8a38574a1))).map Grid.toRows)
private def box17503_15_gram252_run8 : Option (Grid 11) := box17503_15_gram252_run8Rows.map Grid.ofRows
private theorem box17503_15_gram252_run8_eq : (box17503_15_gram252_run0.bind (run row17503Orientation.signs 3 0x53a8a38574a1)) = box17503_15_gram252_run8 := by decide +kernel

private theorem box17503_15_gram252_run : box17503_15_gram251_left.bind (run row17503Orientation.signs 11 0x53a8a38574a190a191a8748387a184a1a9814381a081) = box17503_15_gram252_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a38574a190a191a8748387a184a1a9814381a081 box17503_15_gram252_run0_eq (box17503_15_gram252_run8_eq)

private def box17503_15_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram252_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram252_left : Option (Grid 11) := box17503_15_gram252_leftRows.map Grid.ofRows
private theorem box17503_15_gram252_left_eq : splitChild? row17503Orientation.signs box17503_15_gram252_run8 0 0 1 8 (117554285930045) false = box17503_15_gram252_left := by decide +kernel

private def box17503_15_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram252_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram252_right : Option (Grid 11) := box17503_15_gram252_rightRows.map Grid.ofRows
private theorem box17503_15_gram252_right_eq : splitChild? row17503Orientation.signs box17503_15_gram252_run8 0 0 1 8 (117554285930045) true = box17503_15_gram252_right := by decide +kernel

private def box17503_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram252_left.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980218051a850a85183a081908140818031))).map Grid.toRows)
private def box17503_15_gram253_run0 : Option (Grid 11) := box17503_15_gram253_run0Rows.map Grid.ofRows
private theorem box17503_15_gram253_run0_eq : (box17503_15_gram252_left.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980218051a850a85183a081908140818031)) = box17503_15_gram253_run0 := by decide +kernel

private def box17503_15_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram253_run0.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980))).map Grid.toRows)
private def box17503_15_gram253_run8 : Option (Grid 11) := box17503_15_gram253_run8Rows.map Grid.ofRows
private theorem box17503_15_gram253_run8_eq : (box17503_15_gram253_run0.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980)) = box17503_15_gram253_run8 := by decide +kernel

private def box17503_15_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram253_run8.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5))).map Grid.toRows)
private def box17503_15_gram253_run16 : Option (Grid 11) := box17503_15_gram253_run16Rows.map Grid.ofRows
private theorem box17503_15_gram253_run16_eq : (box17503_15_gram253_run8.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5)) = box17503_15_gram253_run16 := by decide +kernel

private def box17503_15_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram253_run16.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a082))).map Grid.toRows)
private def box17503_15_gram253_run24 : Option (Grid 11) := box17503_15_gram253_run24Rows.map Grid.ofRows
private theorem box17503_15_gram253_run24_eq : (box17503_15_gram253_run16.bind (run row17503Orientation.signs 8 0x86428490428082408620427682a5a285608490a28692a082)) = box17503_15_gram253_run24 := by decide +kernel

private def box17503_15_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram253_run24.bind (run row17503Orientation.signs 4 0x8642849042808240))).map Grid.toRows)
private def box17503_15_gram253_run32 : Option (Grid 11) := box17503_15_gram253_run32Rows.map Grid.ofRows
private theorem box17503_15_gram253_run32_eq : (box17503_15_gram253_run24.bind (run row17503Orientation.signs 4 0x8642849042808240)) = box17503_15_gram253_run32 := by decide +kernel

private theorem box17503_15_gram253_run : box17503_15_gram252_left.bind (run row17503Orientation.signs 36 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980218051a850a85183a081908140818031) = box17503_15_gram253_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980218051a850a85183a081908140818031 box17503_15_gram253_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980 box17503_15_gram253_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5 box17503_15_gram253_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x86428490428082408620427682a5a285608490a28692a082 box17503_15_gram253_run24_eq (box17503_15_gram253_run32_eq))))

def box17503_15_gram253 : Tree 11 := .close 36 0x86428490428082408620427682a5a285608490a28692a08292a172a182a04280218064a9729682a5a285605292a1a25184a082a042a0a980218051a850a85183a081908140818031
private theorem box17503_15_gram253_checked : box17503_15_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram252_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram253_run (by decide +kernel)

private def box17503_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram252_right.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a89184718387a184a1a081908140818031))).map Grid.toRows)
private def box17503_15_gram254_run0 : Option (Grid 11) := box17503_15_gram254_run0Rows.map Grid.ofRows
private theorem box17503_15_gram254_run0_eq : (box17503_15_gram252_right.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a89184718387a184a1a081908140818031)) = box17503_15_gram254_run0 := by decide +kernel

private def box17503_15_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram254_run0.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a8))).map Grid.toRows)
private def box17503_15_gram254_run8 : Option (Grid 11) := box17503_15_gram254_run8Rows.map Grid.ofRows
private theorem box17503_15_gram254_run8_eq : (box17503_15_gram254_run0.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a8)) = box17503_15_gram254_run8 := by decide +kernel

private def box17503_15_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram254_run8.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5))).map Grid.toRows)
private def box17503_15_gram254_run16 : Option (Grid 11) := box17503_15_gram254_run16Rows.map Grid.ofRows
private theorem box17503_15_gram254_run16_eq : (box17503_15_gram254_run8.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5)) = box17503_15_gram254_run16 := by decide +kernel

private def box17503_15_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram254_run16.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a285))).map Grid.toRows)
private def box17503_15_gram254_run24 : Option (Grid 11) := box17503_15_gram254_run24Rows.map Grid.ofRows
private theorem box17503_15_gram254_run24_eq : (box17503_15_gram254_run16.bind (run row17503Orientation.signs 8 0x8420427682a572a1a27172512180729682a5a285)) = box17503_15_gram254_run24 := by decide +kernel

private def box17503_15_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram254_run24.bind (run row17503Orientation.signs 2 0x84204276))).map Grid.toRows)
private def box17503_15_gram254_run32 : Option (Grid 11) := box17503_15_gram254_run32Rows.map Grid.ofRows
private theorem box17503_15_gram254_run32_eq : (box17503_15_gram254_run24.bind (run row17503Orientation.signs 2 0x84204276)) = box17503_15_gram254_run32 := by decide +kernel

private theorem box17503_15_gram254_run : box17503_15_gram252_right.bind (run row17503Orientation.signs 34 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a89184718387a184a1a081908140818031) = box17503_15_gram254_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a89184718387a184a1a081908140818031 box17503_15_gram254_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a8 box17503_15_gram254_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5 box17503_15_gram254_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8420427682a572a1a27172512180729682a5a285 box17503_15_gram254_run24_eq (box17503_15_gram254_run32_eq))))

def box17503_15_gram254 : Tree 11 := .close 34 0x8420427682a572a1a27172512180729682a5a28575a192a1a25182a0218064a951a882a5a28597a182a042a021a0a980512050a89184718387a184a1a081908140818031
private theorem box17503_15_gram254_checked : box17503_15_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram252_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram254_run (by decide +kernel)

def box17503_15_gram252 : Tree 11 := .split 11 0x53a8a38574a190a191a8748387a184a1a9814381a081 1 8 (117554285930045) box17503_15_gram253 box17503_15_gram254
private theorem box17503_15_gram252_checked : box17503_15_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram251_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram252_run box17503_15_gram252_left_eq box17503_15_gram252_right_eq box17503_15_gram253_checked box17503_15_gram254_checked

private def box17503_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram251_right.bind (run row17503Orientation.signs 4 0x90a1a9809184a081))).map Grid.toRows)
private def box17503_15_gram255_run0 : Option (Grid 11) := box17503_15_gram255_run0Rows.map Grid.ofRows
private theorem box17503_15_gram255_run0_eq : (box17503_15_gram251_right.bind (run row17503Orientation.signs 4 0x90a1a9809184a081)) = box17503_15_gram255_run0 := by decide +kernel

private theorem box17503_15_gram255_run : box17503_15_gram251_right.bind (run row17503Orientation.signs 4 0x90a1a9809184a081) = box17503_15_gram255_run0 :=
  box17503_15_gram255_run0_eq

private def box17503_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram255_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram255_left : Option (Grid 11) := box17503_15_gram255_leftRows.map Grid.ofRows
private theorem box17503_15_gram255_left_eq : splitChild? row17503Orientation.signs box17503_15_gram255_run0 0 0 1 8 (117554285930045) false = box17503_15_gram255_left := by decide +kernel

private def box17503_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram255_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram255_right : Option (Grid 11) := box17503_15_gram255_rightRows.map Grid.ofRows
private theorem box17503_15_gram255_right_eq : splitChild? row17503Orientation.signs box17503_15_gram255_run0 0 0 1 8 (117554285930045) true = box17503_15_gram255_right := by decide +kernel

private def box17503_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram255_left.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a182a064804280218082a5a2856052408184a082a042a050a8a08140818031))).map Grid.toRows)
private def box17503_15_gram256_run0 : Option (Grid 11) := box17503_15_gram256_run0Rows.map Grid.ofRows
private theorem box17503_15_gram256_run0_eq : (box17503_15_gram255_left.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a182a064804280218082a5a2856052408184a082a042a050a8a08140818031)) = box17503_15_gram256_run0 := by decide +kernel

private def box17503_15_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram256_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a182a064804280218082a5a2856052))).map Grid.toRows)
private def box17503_15_gram256_run8 : Option (Grid 11) := box17503_15_gram256_run8Rows.map Grid.ofRows
private theorem box17503_15_gram256_run8_eq : (box17503_15_gram256_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a182a064804280218082a5a2856052)) = box17503_15_gram256_run8 := by decide +kernel

private def box17503_15_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram256_run8.bind (run row17503Orientation.signs 5 0x2176619491a2648272a1))).map Grid.toRows)
private def box17503_15_gram256_run16 : Option (Grid 11) := box17503_15_gram256_run16Rows.map Grid.ofRows
private theorem box17503_15_gram256_run16_eq : (box17503_15_gram256_run8.bind (run row17503Orientation.signs 5 0x2176619491a2648272a1)) = box17503_15_gram256_run16 := by decide +kernel

private theorem box17503_15_gram256_run : box17503_15_gram255_left.bind (run row17503Orientation.signs 21 0x2176619491a2648272a142a182a064804280218082a5a2856052408184a082a042a050a8a08140818031) = box17503_15_gram256_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x2176619491a2648272a142a182a064804280218082a5a2856052408184a082a042a050a8a08140818031 box17503_15_gram256_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619491a2648272a142a182a064804280218082a5a2856052 box17503_15_gram256_run8_eq (box17503_15_gram256_run16_eq))

def box17503_15_gram256 : Tree 11 := .close 21 0x2176619491a2648272a142a182a064804280218082a5a2856052408184a082a042a050a8a08140818031
private theorem box17503_15_gram256_checked : box17503_15_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram255_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram256_run (by decide +kernel)

private def box17503_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram255_right.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a090a850a8918440a1a381a08190818031))).map Grid.toRows)
private def box17503_15_gram257_run0 : Option (Grid 11) := box17503_15_gram257_run0Rows.map Grid.ofRows
private theorem box17503_15_gram257_run0_eq : (box17503_15_gram255_right.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a090a850a8918440a1a381a08190818031)) = box17503_15_gram257_run0 := by decide +kernel

private def box17503_15_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram257_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a0))).map Grid.toRows)
private def box17503_15_gram257_run8 : Option (Grid 11) := box17503_15_gram257_run8Rows.map Grid.ofRows
private theorem box17503_15_gram257_run8_eq : (box17503_15_gram257_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a0)) = box17503_15_gram257_run8 := by decide +kernel

private def box17503_15_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram257_run8.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0))).map Grid.toRows)
private def box17503_15_gram257_run16 : Option (Grid 11) := box17503_15_gram257_run16Rows.map Grid.ofRows
private theorem box17503_15_gram257_run16_eq : (box17503_15_gram257_run8.bind (run row17503Orientation.signs 8 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0)) = box17503_15_gram257_run16 := by decide +kernel

private def box17503_15_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram257_run16.bind (run row17503Orientation.signs 7 0x2176619491a2648272a142a121a0))).map Grid.toRows)
private def box17503_15_gram257_run24 : Option (Grid 11) := box17503_15_gram257_run24Rows.map Grid.ofRows
private theorem box17503_15_gram257_run24_eq : (box17503_15_gram257_run16.bind (run row17503Orientation.signs 7 0x2176619491a2648272a142a121a0)) = box17503_15_gram257_run24 := by decide +kernel

private theorem box17503_15_gram257_run : box17503_15_gram255_right.bind (run row17503Orientation.signs 31 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a090a850a8918440a1a381a08190818031) = box17503_15_gram257_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a090a850a8918440a1a381a08190818031 box17503_15_gram257_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a0 box17503_15_gram257_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0 box17503_15_gram257_run16_eq (box17503_15_gram257_run24_eq)))

def box17503_15_gram257 : Tree 11 := .close 31 0x2176619491a2648272a142a121a08490648082a5a28590a2869292a182a0a9802180213032a8a285605282a042a090a850a8918440a1a381a08190818031
private theorem box17503_15_gram257_checked : box17503_15_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram255_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram257_run (by decide +kernel)

def box17503_15_gram255 : Tree 11 := .split 4 0x90a1a9809184a081 1 8 (117554285930045) box17503_15_gram256 box17503_15_gram257
private theorem box17503_15_gram255_checked : box17503_15_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram251_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram255_run box17503_15_gram255_left_eq box17503_15_gram255_right_eq box17503_15_gram256_checked box17503_15_gram257_checked

def box17503_15_gram251 : Tree 11 := .split 3 0x904191a484a1 8 10 (-164259653656738) box17503_15_gram252 box17503_15_gram255
private theorem box17503_15_gram251_checked : box17503_15_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram243_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram251_run box17503_15_gram251_left_eq box17503_15_gram251_right_eq box17503_15_gram252_checked box17503_15_gram255_checked

def box17503_15_gram243 : Tree 11 := .split 4 0xa041904140818031 1 10 (90587810997658) box17503_15_gram244 box17503_15_gram251
private theorem box17503_15_gram243_checked : box17503_15_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram242_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram243_run box17503_15_gram243_left_eq box17503_15_gram243_right_eq box17503_15_gram244_checked box17503_15_gram251_checked

private def box17503_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram242_right.bind (run row17503Orientation.signs 5 0x43819041403184a14381))).map Grid.toRows)
private def box17503_15_gram258_run0 : Option (Grid 11) := box17503_15_gram258_run0Rows.map Grid.ofRows
private theorem box17503_15_gram258_run0_eq : (box17503_15_gram242_right.bind (run row17503Orientation.signs 5 0x43819041403184a14381)) = box17503_15_gram258_run0 := by decide +kernel

private theorem box17503_15_gram258_run : box17503_15_gram242_right.bind (run row17503Orientation.signs 5 0x43819041403184a14381) = box17503_15_gram258_run0 :=
  box17503_15_gram258_run0_eq

private def box17503_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram258_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram258_left : Option (Grid 11) := box17503_15_gram258_leftRows.map Grid.ofRows
private theorem box17503_15_gram258_left_eq : splitChild? row17503Orientation.signs box17503_15_gram258_run0 0 0 1 10 (90587810997658) false = box17503_15_gram258_left := by decide +kernel

private def box17503_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram258_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram258_right : Option (Grid 11) := box17503_15_gram258_rightRows.map Grid.ofRows
private theorem box17503_15_gram258_right_eq : splitChild? row17503Orientation.signs box17503_15_gram258_run0 0 0 1 10 (90587810997658) true = box17503_15_gram258_right := by decide +kernel

private def box17503_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram258_left.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_15_gram259_run0 : Option (Grid 11) := box17503_15_gram259_run0Rows.map Grid.ofRows
private theorem box17503_15_gram259_run0_eq : (box17503_15_gram258_left.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_15_gram259_run0 := by decide +kernel

private theorem box17503_15_gram259_run : box17503_15_gram258_left.bind (run row17503Orientation.signs 2 0xa0414031) = box17503_15_gram259_run0 :=
  box17503_15_gram259_run0_eq

private def box17503_15_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram259_run0 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram259_left : Option (Grid 11) := box17503_15_gram259_leftRows.map Grid.ofRows
private theorem box17503_15_gram259_left_eq : splitChild? row17503Orientation.signs box17503_15_gram259_run0 0 0 8 10 (-164259653656738) false = box17503_15_gram259_left := by decide +kernel

private def box17503_15_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram259_run0 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram259_right : Option (Grid 11) := box17503_15_gram259_rightRows.map Grid.ofRows
private theorem box17503_15_gram259_right_eq : splitChild? row17503Orientation.signs box17503_15_gram259_run0 0 0 8 10 (-164259653656738) true = box17503_15_gram259_right := by decide +kernel

private def box17503_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram259_left.bind (run row17503Orientation.signs 8 0xa38590a1a041403153a897a143819184718387a184a1a981a081))).map Grid.toRows)
private def box17503_15_gram260_run0 : Option (Grid 11) := box17503_15_gram260_run0Rows.map Grid.ofRows
private theorem box17503_15_gram260_run0_eq : (box17503_15_gram259_left.bind (run row17503Orientation.signs 8 0xa38590a1a041403153a897a143819184718387a184a1a981a081)) = box17503_15_gram260_run0 := by decide +kernel

private def box17503_15_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram260_run0.bind (run row17503Orientation.signs 5 0xa38590a1a041403153a8))).map Grid.toRows)
private def box17503_15_gram260_run8 : Option (Grid 11) := box17503_15_gram260_run8Rows.map Grid.ofRows
private theorem box17503_15_gram260_run8_eq : (box17503_15_gram260_run0.bind (run row17503Orientation.signs 5 0xa38590a1a041403153a8)) = box17503_15_gram260_run8 := by decide +kernel

private theorem box17503_15_gram260_run : box17503_15_gram259_left.bind (run row17503Orientation.signs 13 0xa38590a1a041403153a897a143819184718387a184a1a981a081) = box17503_15_gram260_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa38590a1a041403153a897a143819184718387a184a1a981a081 box17503_15_gram260_run0_eq (box17503_15_gram260_run8_eq)

private def box17503_15_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram260_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram260_left : Option (Grid 11) := box17503_15_gram260_leftRows.map Grid.ofRows
private theorem box17503_15_gram260_left_eq : splitChild? row17503Orientation.signs box17503_15_gram260_run8 0 0 1 8 (141423225660397) false = box17503_15_gram260_left := by decide +kernel

private def box17503_15_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram260_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram260_right : Option (Grid 11) := box17503_15_gram260_rightRows.map Grid.ofRows
private theorem box17503_15_gram260_right_eq : splitChild? row17503Orientation.signs box17503_15_gram260_run8 0 0 1 8 (141423225660397) true = box17503_15_gram260_right := by decide +kernel

private def box17503_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram260_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081a031a98053a884a1a381a08190818031))).map Grid.toRows)
private def box17503_15_gram261_run0 : Option (Grid 11) := box17503_15_gram261_run0Rows.map Grid.ofRows
private theorem box17503_15_gram261_run0_eq : (box17503_15_gram260_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081a031a98053a884a1a381a08190818031)) = box17503_15_gram261_run0 := by decide +kernel

private def box17503_15_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram261_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081))).map Grid.toRows)
private def box17503_15_gram261_run8 : Option (Grid 11) := box17503_15_gram261_run8Rows.map Grid.ofRows
private theorem box17503_15_gram261_run8_eq : (box17503_15_gram261_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081)) = box17503_15_gram261_run8 := by decide +kernel

private def box17503_15_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram261_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1))).map Grid.toRows)
private def box17503_15_gram261_run16 : Option (Grid 11) := box17503_15_gram261_run16Rows.map Grid.ofRows
private theorem box17503_15_gram261_run16_eq : (box17503_15_gram261_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1)) = box17503_15_gram261_run16 := by decide +kernel

private def box17503_15_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram261_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180))).map Grid.toRows)
private def box17503_15_gram261_run24 : Option (Grid 11) := box17503_15_gram261_run24Rows.map Grid.ofRows
private theorem box17503_15_gram261_run24_eq : (box17503_15_gram261_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a1a251725142a02180)) = box17503_15_gram261_run24 := by decide +kernel

private def box17503_15_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram261_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_15_gram261_run32 : Option (Grid 11) := box17503_15_gram261_run32Rows.map Grid.ofRows
private theorem box17503_15_gram261_run32_eq : (box17503_15_gram261_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_15_gram261_run32 := by decide +kernel

private theorem box17503_15_gram261_run : box17503_15_gram260_left.bind (run row17503Orientation.signs 36 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081a031a98053a884a1a381a08190818031) = box17503_15_gram261_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081a031a98053a884a1a381a08190818031 box17503_15_gram261_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081 box17503_15_gram261_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1 box17503_15_gram261_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a2858243976292a1a251725142a02180 box17503_15_gram261_run24_eq (box17503_15_gram261_run32_eq))))

def box17503_15_gram261 : Tree 11 := .close 36 0x21a7219772969276a2858243976292a1a251725142a02180321072964296927682a575a192a172a1a25121a0a98064a951a851834381a081a031a98053a884a1a381a08190818031
private theorem box17503_15_gram261_checked : box17503_15_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram260_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram261_run (by decide +kernel)

private def box17503_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram260_right.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8718387a184a140a14381a08190818031))).map Grid.toRows)
private def box17503_15_gram262_run0 : Option (Grid 11) := box17503_15_gram262_run0Rows.map Grid.ofRows
private theorem box17503_15_gram262_run0_eq : (box17503_15_gram260_right.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8718387a184a140a14381a08190818031)) = box17503_15_gram262_run0 := by decide +kernel

private def box17503_15_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram262_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8))).map Grid.toRows)
private def box17503_15_gram262_run8 : Option (Grid 11) := box17503_15_gram262_run8Rows.map Grid.ofRows
private theorem box17503_15_gram262_run8_eq : (box17503_15_gram262_run0.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8)) = box17503_15_gram262_run8 := by decide +kernel

private def box17503_15_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram262_run8.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285824392a142a1a27142a0218032107296))).map Grid.toRows)
private def box17503_15_gram262_run16 : Option (Grid 11) := box17503_15_gram262_run16Rows.map Grid.ofRows
private theorem box17503_15_gram262_run16_eq : (box17503_15_gram262_run8.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285824392a142a1a27142a0218032107296)) = box17503_15_gram262_run16 := by decide +kernel

private def box17503_15_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram262_run16.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285))).map Grid.toRows)
private def box17503_15_gram262_run24 : Option (Grid 11) := box17503_15_gram262_run24Rows.map Grid.ofRows
private theorem box17503_15_gram262_run24_eq : (box17503_15_gram262_run16.bind (run row17503Orientation.signs 8 0x832132802130321032a821a7729682a5a285)) = box17503_15_gram262_run24 := by decide +kernel

private def box17503_15_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram262_run24.bind (run row17503Orientation.signs 1 0x8321))).map Grid.toRows)
private def box17503_15_gram262_run32 : Option (Grid 11) := box17503_15_gram262_run32Rows.map Grid.ofRows
private theorem box17503_15_gram262_run32_eq : (box17503_15_gram262_run24.bind (run row17503Orientation.signs 1 0x8321)) = box17503_15_gram262_run32 := by decide +kernel

private theorem box17503_15_gram262_run : box17503_15_gram260_right.bind (run row17503Orientation.signs 33 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8718387a184a140a14381a08190818031) = box17503_15_gram262_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8718387a184a140a14381a08190818031 box17503_15_gram262_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8 box17503_15_gram262_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x832132802130321032a821a7729682a5a285824392a142a1a27142a0218032107296 box17503_15_gram262_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x832132802130321032a821a7729682a5a285 box17503_15_gram262_run24_eq (box17503_15_gram262_run32_eq))))

def box17503_15_gram262 : Tree 11 := .close 33 0x832132802130321032a821a7729682a5a285824392a142a1a27142a021803210729697a192a14381a041403121a0a98091a8718387a184a140a14381a08190818031
private theorem box17503_15_gram262_checked : box17503_15_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram260_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram262_run (by decide +kernel)

def box17503_15_gram260 : Tree 11 := .split 13 0xa38590a1a041403153a897a143819184718387a184a1a981a081 1 8 (141423225660397) box17503_15_gram261 box17503_15_gram262
private theorem box17503_15_gram260_checked : box17503_15_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram259_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram260_run box17503_15_gram260_left_eq box17503_15_gram260_right_eq box17503_15_gram261_checked box17503_15_gram262_checked

private def box17503_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram259_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram263_run0 : Option (Grid 11) := box17503_15_gram263_run0Rows.map Grid.ofRows
private theorem box17503_15_gram263_run0_eq : (box17503_15_gram259_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram263_run0 := by decide +kernel

private theorem box17503_15_gram263_run : box17503_15_gram259_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram263_run0 :=
  box17503_15_gram263_run0_eq

private def box17503_15_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram263_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram263_left : Option (Grid 11) := box17503_15_gram263_leftRows.map Grid.ofRows
private theorem box17503_15_gram263_left_eq : splitChild? row17503Orientation.signs box17503_15_gram263_run0 0 0 1 8 (141423225660397) false = box17503_15_gram263_left := by decide +kernel

private def box17503_15_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram263_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram263_right : Option (Grid 11) := box17503_15_gram263_rightRows.map Grid.ofRows
private theorem box17503_15_gram263_right_eq : splitChild? row17503Orientation.signs box17503_15_gram263_run0 0 0 1 8 (141423225660397) true = box17503_15_gram263_right := by decide +kernel

private def box17503_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram263_left.bind (run row17503Orientation.signs 8 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1908182a0a98090a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram264_run0 : Option (Grid 11) := box17503_15_gram264_run0Rows.map Grid.ofRows
private theorem box17503_15_gram264_run0_eq : (box17503_15_gram263_left.bind (run row17503Orientation.signs 8 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1908182a0a98090a1a981a381a0818031)) = box17503_15_gram264_run0 := by decide +kernel

private def box17503_15_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram264_run0.bind (run row17503Orientation.signs 8 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1))).map Grid.toRows)
private def box17503_15_gram264_run8 : Option (Grid 11) := box17503_15_gram264_run8Rows.map Grid.ofRows
private theorem box17503_15_gram264_run8_eq : (box17503_15_gram264_run0.bind (run row17503Orientation.signs 8 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1)) = box17503_15_gram264_run8 := by decide +kernel

private def box17503_15_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram264_run8.bind (run row17503Orientation.signs 8 0xa852a271823132a721a772969276a285))).map Grid.toRows)
private def box17503_15_gram264_run16 : Option (Grid 11) := box17503_15_gram264_run16Rows.map Grid.ofRows
private theorem box17503_15_gram264_run16_eq : (box17503_15_gram264_run8.bind (run row17503Orientation.signs 8 0xa852a271823132a721a772969276a285)) = box17503_15_gram264_run16 := by decide +kernel

private theorem box17503_15_gram264_run : box17503_15_gram263_left.bind (run row17503Orientation.signs 24 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1908182a0a98090a1a981a381a0818031) = box17503_15_gram264_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1908182a0a98090a1a981a381a0818031 box17503_15_gram264_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1 box17503_15_gram264_run8_eq (box17503_15_gram264_run16_eq))

def box17503_15_gram264 : Tree 11 := .close 24 0xa852a271823132a721a772969276a28592a172a1a32182a021a0a980a28597a1908182a0a98090a1a981a381a0818031
private theorem box17503_15_gram264_checked : box17503_15_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram263_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram264_run (by decide +kernel)

private def box17503_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram263_right.bind (run row17503Orientation.signs 8 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a89184718387a184a190a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram265_run0 : Option (Grid 11) := box17503_15_gram265_run0Rows.map Grid.ofRows
private theorem box17503_15_gram265_run0_eq : (box17503_15_gram263_right.bind (run row17503Orientation.signs 8 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a89184718387a184a190a1a981a0818031)) = box17503_15_gram265_run0 := by decide +kernel

private def box17503_15_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram265_run0.bind (run row17503Orientation.signs 8 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a8))).map Grid.toRows)
private def box17503_15_gram265_run8 : Option (Grid 11) := box17503_15_gram265_run8Rows.map Grid.ofRows
private theorem box17503_15_gram265_run8_eq : (box17503_15_gram265_run0.bind (run row17503Orientation.signs 8 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a8)) = box17503_15_gram265_run8 := by decide +kernel

private def box17503_15_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram265_run8.bind (run row17503Orientation.signs 8 0x715275a172a1a25121a0512021a97296927692a172a1a251a980))).map Grid.toRows)
private def box17503_15_gram265_run16 : Option (Grid 11) := box17503_15_gram265_run16Rows.map Grid.ofRows
private theorem box17503_15_gram265_run16_eq : (box17503_15_gram265_run8.bind (run row17503Orientation.signs 8 0x715275a172a1a25121a0512021a97296927692a172a1a251a980)) = box17503_15_gram265_run16 := by decide +kernel

private def box17503_15_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram265_run16.bind (run row17503Orientation.signs 5 0x715275a172a1a25121a0))).map Grid.toRows)
private def box17503_15_gram265_run24 : Option (Grid 11) := box17503_15_gram265_run24Rows.map Grid.ofRows
private theorem box17503_15_gram265_run24_eq : (box17503_15_gram265_run16.bind (run row17503Orientation.signs 5 0x715275a172a1a25121a0)) = box17503_15_gram265_run24 := by decide +kernel

private theorem box17503_15_gram265_run : box17503_15_gram263_right.bind (run row17503Orientation.signs 29 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a89184718387a184a190a1a981a0818031) = box17503_15_gram265_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a89184718387a184a190a1a981a0818031 box17503_15_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a8 box17503_15_gram265_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x715275a172a1a25121a0512021a97296927692a172a1a251a980 box17503_15_gram265_run16_eq (box17503_15_gram265_run24_eq)))

def box17503_15_gram265 : Tree 11 := .close 29 0x715275a172a1a25121a0512021a97296927692a172a1a251a980218051a897a1908121a0a980512050a89184718387a184a190a1a981a0818031
private theorem box17503_15_gram265_checked : box17503_15_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram263_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram265_run (by decide +kernel)

def box17503_15_gram263 : Tree 11 := .split 1 0x91a8 1 8 (141423225660397) box17503_15_gram264 box17503_15_gram265
private theorem box17503_15_gram263_checked : box17503_15_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram259_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram263_run box17503_15_gram263_left_eq box17503_15_gram263_right_eq box17503_15_gram264_checked box17503_15_gram265_checked

def box17503_15_gram259 : Tree 11 := .split 2 0xa0414031 8 10 (-164259653656738) box17503_15_gram260 box17503_15_gram263
private theorem box17503_15_gram259_checked : box17503_15_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram258_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram259_run box17503_15_gram259_left_eq box17503_15_gram259_right_eq box17503_15_gram260_checked box17503_15_gram263_checked

private def box17503_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram258_right.bind (run row17503Orientation.signs 8 0x90a1a04197a174a1a94191a891a47483718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram266_run0 : Option (Grid 11) := box17503_15_gram266_run0Rows.map Grid.ofRows
private theorem box17503_15_gram266_run0_eq : (box17503_15_gram258_right.bind (run row17503Orientation.signs 8 0x90a1a04197a174a1a94191a891a47483718387a184a1a081)) = box17503_15_gram266_run0 := by decide +kernel

private def box17503_15_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram266_run0.bind (run row17503Orientation.signs 4 0x90a1a04197a174a1))).map Grid.toRows)
private def box17503_15_gram266_run8 : Option (Grid 11) := box17503_15_gram266_run8Rows.map Grid.ofRows
private theorem box17503_15_gram266_run8_eq : (box17503_15_gram266_run0.bind (run row17503Orientation.signs 4 0x90a1a04197a174a1)) = box17503_15_gram266_run8 := by decide +kernel

private theorem box17503_15_gram266_run : box17503_15_gram258_right.bind (run row17503Orientation.signs 12 0x90a1a04197a174a1a94191a891a47483718387a184a1a081) = box17503_15_gram266_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a1a04197a174a1a94191a891a47483718387a184a1a081 box17503_15_gram266_run0_eq (box17503_15_gram266_run8_eq)

private def box17503_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram266_run8 0 0 8 10 (-164259653656738) false).map Grid.toRows)
private def box17503_15_gram266_left : Option (Grid 11) := box17503_15_gram266_leftRows.map Grid.ofRows
private theorem box17503_15_gram266_left_eq : splitChild? row17503Orientation.signs box17503_15_gram266_run8 0 0 8 10 (-164259653656738) false = box17503_15_gram266_left := by decide +kernel

private def box17503_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram266_run8 0 0 8 10 (-164259653656738) true).map Grid.toRows)
private def box17503_15_gram266_right : Option (Grid 11) := box17503_15_gram266_rightRows.map Grid.ofRows
private theorem box17503_15_gram266_right_eq : splitChild? row17503Orientation.signs box17503_15_gram266_run8 0 0 8 10 (-164259653656738) true = box17503_15_gram266_right := by decide +kernel

private def box17503_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram266_left.bind (run row17503Orientation.signs 8 0x53a897a1a371a94195a891a8718387a1))).map Grid.toRows)
private def box17503_15_gram267_run0 : Option (Grid 11) := box17503_15_gram267_run0Rows.map Grid.ofRows
private theorem box17503_15_gram267_run0_eq : (box17503_15_gram266_left.bind (run row17503Orientation.signs 8 0x53a897a1a371a94195a891a8718387a1)) = box17503_15_gram267_run0 := by decide +kernel

private theorem box17503_15_gram267_run : box17503_15_gram266_left.bind (run row17503Orientation.signs 8 0x53a897a1a371a94195a891a8718387a1) = box17503_15_gram267_run0 :=
  box17503_15_gram267_run0_eq

private def box17503_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram267_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram267_left : Option (Grid 11) := box17503_15_gram267_leftRows.map Grid.ofRows
private theorem box17503_15_gram267_left_eq : splitChild? row17503Orientation.signs box17503_15_gram267_run0 0 0 1 8 (141423225660397) false = box17503_15_gram267_left := by decide +kernel

private def box17503_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram267_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram267_right : Option (Grid 11) := box17503_15_gram267_rightRows.map Grid.ofRows
private theorem box17503_15_gram267_right_eq : splitChild? row17503Orientation.signs box17503_15_gram267_run0 0 0 1 8 (141423225660397) true = box17503_15_gram267_right := by decide +kernel

private def box17503_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram267_left.bind (run row17503Orientation.signs 8 0x321021a992a832a821a7729682a5a28592a1a27182313210729692a1a980218021a0a098a08190818031))).map Grid.toRows)
private def box17503_15_gram268_run0 : Option (Grid 11) := box17503_15_gram268_run0Rows.map Grid.ofRows
private theorem box17503_15_gram268_run0_eq : (box17503_15_gram267_left.bind (run row17503Orientation.signs 8 0x321021a992a832a821a7729682a5a28592a1a27182313210729692a1a980218021a0a098a08190818031)) = box17503_15_gram268_run0 := by decide +kernel

private def box17503_15_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram268_run0.bind (run row17503Orientation.signs 8 0x321021a992a832a821a7729682a5a28592a1a271823132107296))).map Grid.toRows)
private def box17503_15_gram268_run8 : Option (Grid 11) := box17503_15_gram268_run8Rows.map Grid.ofRows
private theorem box17503_15_gram268_run8_eq : (box17503_15_gram268_run0.bind (run row17503Orientation.signs 8 0x321021a992a832a821a7729682a5a28592a1a271823132107296)) = box17503_15_gram268_run8 := by decide +kernel

private def box17503_15_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram268_run8.bind (run row17503Orientation.signs 5 0x321021a992a832a821a7))).map Grid.toRows)
private def box17503_15_gram268_run16 : Option (Grid 11) := box17503_15_gram268_run16Rows.map Grid.ofRows
private theorem box17503_15_gram268_run16_eq : (box17503_15_gram268_run8.bind (run row17503Orientation.signs 5 0x321021a992a832a821a7)) = box17503_15_gram268_run16 := by decide +kernel

private theorem box17503_15_gram268_run : box17503_15_gram267_left.bind (run row17503Orientation.signs 21 0x321021a992a832a821a7729682a5a28592a1a27182313210729692a1a980218021a0a098a08190818031) = box17503_15_gram268_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321021a992a832a821a7729682a5a28592a1a27182313210729692a1a980218021a0a098a08190818031 box17503_15_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a992a832a821a7729682a5a28592a1a271823132107296 box17503_15_gram268_run8_eq (box17503_15_gram268_run16_eq))

def box17503_15_gram268 : Tree 11 := .close 21 0x321021a992a832a821a7729682a5a28592a1a27182313210729692a1a980218021a0a098a08190818031
private theorem box17503_15_gram268_checked : box17503_15_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram267_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram268_run (by decide +kernel)

private def box17503_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram267_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a09895a37183a981a3819381a08190818031))).map Grid.toRows)
private def box17503_15_gram269_run0 : Option (Grid 11) := box17503_15_gram269_run0Rows.map Grid.ofRows
private theorem box17503_15_gram269_run0_eq : (box17503_15_gram267_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a09895a37183a981a3819381a08190818031)) = box17503_15_gram269_run0 := by decide +kernel

private def box17503_15_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram269_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a098))).map Grid.toRows)
private def box17503_15_gram269_run8 : Option (Grid 11) := box17503_15_gram269_run8Rows.map Grid.ofRows
private theorem box17503_15_gram269_run8_eq : (box17503_15_gram269_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a098)) = box17503_15_gram269_run8 := by decide +kernel

private def box17503_15_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram269_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a1))).map Grid.toRows)
private def box17503_15_gram269_run16 : Option (Grid 11) := box17503_15_gram269_run16Rows.map Grid.ofRows
private theorem box17503_15_gram269_run16_eq : (box17503_15_gram269_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a1)) = box17503_15_gram269_run16 := by decide +kernel

private def box17503_15_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram269_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a25172518231))).map Grid.toRows)
private def box17503_15_gram269_run24 : Option (Grid 11) := box17503_15_gram269_run24Rows.map Grid.ofRows
private theorem box17503_15_gram269_run24_eq : (box17503_15_gram269_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28592a1a271a25172518231)) = box17503_15_gram269_run24 := by decide +kernel

private def box17503_15_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram269_run24.bind (run row17503Orientation.signs 5 0x321021a932a821a77296))).map Grid.toRows)
private def box17503_15_gram269_run32 : Option (Grid 11) := box17503_15_gram269_run32Rows.map Grid.ofRows
private theorem box17503_15_gram269_run32_eq : (box17503_15_gram269_run24.bind (run row17503Orientation.signs 5 0x321021a932a821a77296)) = box17503_15_gram269_run32 := by decide +kernel

private theorem box17503_15_gram269_run : box17503_15_gram267_right.bind (run row17503Orientation.signs 37 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a09895a37183a981a3819381a08190818031) = box17503_15_gram269_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a09895a37183a981a3819381a08190818031 box17503_15_gram269_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a098 box17503_15_gram269_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a1 box17503_15_gram269_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a821a77296927682a5a28592a1a271a25172518231 box17503_15_gram269_run24_eq (box17503_15_gram269_run32_eq))))

def box17503_15_gram269 : Tree 11 := .close 37 0x321021a932a821a77296927682a5a28592a1a271a2517251823121803210a3985198729695a397a175a192a1938121a0a98091a851a85198a09895a37183a981a3819381a08190818031
private theorem box17503_15_gram269_checked : box17503_15_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram267_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram269_run (by decide +kernel)

def box17503_15_gram267 : Tree 11 := .split 8 0x53a897a1a371a94195a891a8718387a1 1 8 (141423225660397) box17503_15_gram268 box17503_15_gram269
private theorem box17503_15_gram267_checked : box17503_15_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram266_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram267_run box17503_15_gram267_left_eq box17503_15_gram267_right_eq box17503_15_gram268_checked box17503_15_gram269_checked

private def box17503_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram266_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_15_gram270_run0 : Option (Grid 11) := box17503_15_gram270_run0Rows.map Grid.ofRows
private theorem box17503_15_gram270_run0_eq : (box17503_15_gram266_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_15_gram270_run0 := by decide +kernel

private theorem box17503_15_gram270_run : box17503_15_gram266_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_15_gram270_run0 :=
  box17503_15_gram270_run0_eq

private def box17503_15_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram270_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram270_left : Option (Grid 11) := box17503_15_gram270_leftRows.map Grid.ofRows
private theorem box17503_15_gram270_left_eq : splitChild? row17503Orientation.signs box17503_15_gram270_run0 0 0 1 8 (141423225660397) false = box17503_15_gram270_left := by decide +kernel

private def box17503_15_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram270_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram270_right : Option (Grid 11) := box17503_15_gram270_rightRows.map Grid.ofRows
private theorem box17503_15_gram270_right_eq : splitChild? row17503Orientation.signs box17503_15_gram270_run0 0 0 1 8 (141423225660397) true = box17503_15_gram270_right := by decide +kernel

private def box17503_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram270_left.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381a0814081a03153a884a1a38190818031))).map Grid.toRows)
private def box17503_15_gram271_run0 : Option (Grid 11) := box17503_15_gram271_run0Rows.map Grid.ofRows
private theorem box17503_15_gram271_run0_eq : (box17503_15_gram270_left.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381a0814081a03153a884a1a38190818031)) = box17503_15_gram271_run0 := by decide +kernel

private def box17503_15_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram271_run0.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381))).map Grid.toRows)
private def box17503_15_gram271_run8 : Option (Grid 11) := box17503_15_gram271_run8Rows.map Grid.ofRows
private theorem box17503_15_gram271_run8_eq : (box17503_15_gram271_run0.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381)) = box17503_15_gram271_run8 := by decide +kernel

private def box17503_15_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram271_run8.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a1))).map Grid.toRows)
private def box17503_15_gram271_run16 : Option (Grid 11) := box17503_15_gram271_run16Rows.map Grid.ofRows
private theorem box17503_15_gram271_run16_eq : (box17503_15_gram271_run8.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a1)) = box17503_15_gram271_run16 := by decide +kernel

private def box17503_15_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram271_run16.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a251))).map Grid.toRows)
private def box17503_15_gram271_run24 : Option (Grid 11) := box17503_15_gram271_run24Rows.map Grid.ofRows
private theorem box17503_15_gram271_run24_eq : (box17503_15_gram271_run16.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a251)) = box17503_15_gram271_run24 := by decide +kernel

private def box17503_15_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram271_run24.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281))).map Grid.toRows)
private def box17503_15_gram271_run32 : Option (Grid 11) := box17503_15_gram271_run32Rows.map Grid.ofRows
private theorem box17503_15_gram271_run32_eq : (box17503_15_gram271_run24.bind (run row17503Orientation.signs 8 0xa852a27182908240729692764276645390a26592637292a172a13281)) = box17503_15_gram271_run32 := by decide +kernel

private def box17503_15_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram271_run32.bind (run row17503Orientation.signs 6 0xa852a2718290824072969276))).map Grid.toRows)
private def box17503_15_gram271_run40 : Option (Grid 11) := box17503_15_gram271_run40Rows.map Grid.ofRows
private theorem box17503_15_gram271_run40_eq : (box17503_15_gram271_run32.bind (run row17503Orientation.signs 6 0xa852a2718290824072969276)) = box17503_15_gram271_run40 := by decide +kernel

private theorem box17503_15_gram271_run : box17503_15_gram270_left.bind (run row17503Orientation.signs 46 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381a0814081a03153a884a1a38190818031) = box17503_15_gram271_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381a0814081a03153a884a1a38190818031 box17503_15_gram271_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381 box17503_15_gram271_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a1 box17503_15_gram271_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a251 box17503_15_gram271_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a27182908240729692764276645390a26592637292a172a13281 box17503_15_gram271_run32_eq (box17503_15_gram271_run40_eq)))))

def box17503_15_gram271 : Tree 11 := .close 46 0xa852a27182908240729692764276645390a26592637292a172a13281218032107296927682a5a28592a1a2517251425182a0218082a5a28575a154a182a021a0a980958051a850a851834381a0814081a03153a884a1a38190818031
private theorem box17503_15_gram271_checked : box17503_15_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram270_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram271_run (by decide +kernel)

private def box17503_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram270_right.bind (run row17503Orientation.signs 8 0xa0414031438191a8718387a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram272_run0 : Option (Grid 11) := box17503_15_gram272_run0Rows.map Grid.ofRows
private theorem box17503_15_gram272_run0_eq : (box17503_15_gram270_right.bind (run row17503Orientation.signs 8 0xa0414031438191a8718387a184a1a0818031)) = box17503_15_gram272_run0 := by decide +kernel

private def box17503_15_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram272_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram272_run8 : Option (Grid 11) := box17503_15_gram272_run8Rows.map Grid.ofRows
private theorem box17503_15_gram272_run8_eq : (box17503_15_gram272_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram272_run8 := by decide +kernel

private theorem box17503_15_gram272_run : box17503_15_gram270_right.bind (run row17503Orientation.signs 9 0xa0414031438191a8718387a184a1a0818031) = box17503_15_gram272_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031438191a8718387a184a1a0818031 box17503_15_gram272_run0_eq (box17503_15_gram272_run8_eq)

private def box17503_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram272_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram272_left : Option (Grid 11) := box17503_15_gram272_leftRows.map Grid.ofRows
private theorem box17503_15_gram272_left_eq : splitChild? row17503Orientation.signs box17503_15_gram272_run8 0 0 1 10 (96727131219248) false = box17503_15_gram272_left := by decide +kernel

private def box17503_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram272_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram272_right : Option (Grid 11) := box17503_15_gram272_rightRows.map Grid.ofRows
private theorem box17503_15_gram272_right_eq : splitChild? row17503Orientation.signs box17503_15_gram272_run8 0 0 1 10 (96727131219248) true = box17503_15_gram272_right := by decide +kernel

private def box17503_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram272_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a850a8729697a192a1a081a941a04121a0))).map Grid.toRows)
private def box17503_15_gram273_run0 : Option (Grid 11) := box17503_15_gram273_run0Rows.map Grid.ofRows
private theorem box17503_15_gram273_run0_eq : (box17503_15_gram272_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a850a8729697a192a1a081a941a04121a0)) = box17503_15_gram273_run0 := by decide +kernel

private def box17503_15_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram273_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a8))).map Grid.toRows)
private def box17503_15_gram273_run8 : Option (Grid 11) := box17503_15_gram273_run8Rows.map Grid.ofRows
private theorem box17503_15_gram273_run8_eq : (box17503_15_gram273_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a8)) = box17503_15_gram273_run8 := by decide +kernel

private def box17503_15_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram273_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210))).map Grid.toRows)
private def box17503_15_gram273_run16 : Option (Grid 11) := box17503_15_gram273_run16Rows.map Grid.ofRows
private theorem box17503_15_gram273_run16_eq : (box17503_15_gram273_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a1a271a2517251823121803210)) = box17503_15_gram273_run16 := by decide +kernel

private def box17503_15_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram273_run16.bind (run row17503Orientation.signs 3 0x21a772969276))).map Grid.toRows)
private def box17503_15_gram273_run24 : Option (Grid 11) := box17503_15_gram273_run24Rows.map Grid.ofRows
private theorem box17503_15_gram273_run24_eq : (box17503_15_gram273_run16.bind (run row17503Orientation.signs 3 0x21a772969276)) = box17503_15_gram273_run24 := by decide +kernel

private theorem box17503_15_gram273_run : box17503_15_gram272_left.bind (run row17503Orientation.signs 27 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a850a8729697a192a1a081a941a04121a0) = box17503_15_gram273_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a850a8729697a192a1a081a941a04121a0 box17503_15_gram273_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a8 box17503_15_gram273_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a772969276a28592a1a271a2517251823121803210 box17503_15_gram273_run16_eq (box17503_15_gram273_run24_eq)))

def box17503_15_gram273 : Tree 11 := .close 27 0x21a772969276a28592a1a271a2517251823121803210729682a575a192a1a27121a0512051a850a8729697a192a1a081a941a04121a0
private theorem box17503_15_gram273_checked : box17503_15_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram272_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram273_run (by decide +kernel)

private def box17503_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram272_right.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a891a851a891a451a4718387a1a381a081))).map Grid.toRows)
private def box17503_15_gram274_run0 : Option (Grid 11) := box17503_15_gram274_run0Rows.map Grid.ofRows
private theorem box17503_15_gram274_run0_eq : (box17503_15_gram272_right.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a891a851a891a451a4718387a1a381a081)) = box17503_15_gram274_run0 := by decide +kernel

private def box17503_15_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram274_run0.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a8))).map Grid.toRows)
private def box17503_15_gram274_run8 : Option (Grid 11) := box17503_15_gram274_run8Rows.map Grid.ofRows
private theorem box17503_15_gram274_run8_eq : (box17503_15_gram274_run0.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a8)) = box17503_15_gram274_run8 := by decide +kernel

private def box17503_15_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram274_run8.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a3))).map Grid.toRows)
private def box17503_15_gram274_run16 : Option (Grid 11) := box17503_15_gram274_run16Rows.map Grid.ofRows
private theorem box17503_15_gram274_run16_eq : (box17503_15_gram274_run8.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a3)) = box17503_15_gram274_run16 := by decide +kernel

private def box17503_15_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram274_run16.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271))).map Grid.toRows)
private def box17503_15_gram274_run24 : Option (Grid 11) := box17503_15_gram274_run24Rows.map Grid.ofRows
private theorem box17503_15_gram274_run24_eq : (box17503_15_gram274_run16.bind (run row17503Orientation.signs 8 0x82312130321032a821a77296927682a5a28592a1a271)) = box17503_15_gram274_run24 := by decide +kernel

private def box17503_15_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram274_run24.bind (run row17503Orientation.signs 3 0x823121303210))).map Grid.toRows)
private def box17503_15_gram274_run32 : Option (Grid 11) := box17503_15_gram274_run32Rows.map Grid.ofRows
private theorem box17503_15_gram274_run32_eq : (box17503_15_gram274_run24.bind (run row17503Orientation.signs 3 0x823121303210)) = box17503_15_gram274_run32 := by decide +kernel

private theorem box17503_15_gram274_run : box17503_15_gram272_right.bind (run row17503Orientation.signs 35 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a891a851a891a451a4718387a1a381a081) = box17503_15_gram274_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a891a851a891a451a4718387a1a381a081 box17503_15_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a8 box17503_15_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a3 box17503_15_gram274_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x82312130321032a821a77296927682a5a28592a1a271 box17503_15_gram274_run24_eq (box17503_15_gram274_run32_eq))))

def box17503_15_gram274 : Tree 11 := .close 35 0x82312130321032a821a77296927682a5a28592a1a271a25172518231218032105198729695a397a175a192a19381a371a94121a053a891a851a891a451a4718387a1a381a081
private theorem box17503_15_gram274_checked : box17503_15_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram272_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram274_run (by decide +kernel)

def box17503_15_gram272 : Tree 11 := .split 9 0xa0414031438191a8718387a184a1a0818031 1 10 (96727131219248) box17503_15_gram273 box17503_15_gram274
private theorem box17503_15_gram272_checked : box17503_15_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram270_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram272_run box17503_15_gram272_left_eq box17503_15_gram272_right_eq box17503_15_gram273_checked box17503_15_gram274_checked

def box17503_15_gram270 : Tree 11 := .split 1 0x95a8 1 8 (141423225660397) box17503_15_gram271 box17503_15_gram272
private theorem box17503_15_gram270_checked : box17503_15_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram266_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram270_run box17503_15_gram270_left_eq box17503_15_gram270_right_eq box17503_15_gram271_checked box17503_15_gram272_checked

def box17503_15_gram266 : Tree 11 := .split 12 0x90a1a04197a174a1a94191a891a47483718387a184a1a081 8 10 (-164259653656738) box17503_15_gram267 box17503_15_gram270
private theorem box17503_15_gram266_checked : box17503_15_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram258_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram266_run box17503_15_gram266_left_eq box17503_15_gram266_right_eq box17503_15_gram267_checked box17503_15_gram270_checked

def box17503_15_gram258 : Tree 11 := .split 5 0x43819041403184a14381 1 10 (90587810997658) box17503_15_gram259 box17503_15_gram266
private theorem box17503_15_gram258_checked : box17503_15_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram242_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram258_run box17503_15_gram258_left_eq box17503_15_gram258_right_eq box17503_15_gram259_checked box17503_15_gram266_checked

def box17503_15_gram242 : Tree 11 := .split 4 0xa28582a5a28582a5 1 8 (129488755795221) box17503_15_gram243 box17503_15_gram258
theorem box17503_15_gram242_checked : box17503_15_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram226_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram242_run box17503_15_gram242_left_eq box17503_15_gram242_right_eq box17503_15_gram243_checked box17503_15_gram258_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
