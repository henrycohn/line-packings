module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1940_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
private def box17503_11_gram1941_run0 : Option (Grid 11) := box17503_11_gram1941_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1941_run0_eq : (box17503_11_gram1940_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_11_gram1941_run0 := by decide +kernel

private theorem box17503_11_gram1941_run : box17503_11_gram1940_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_11_gram1941_run0 :=
  box17503_11_gram1941_run0_eq

private def box17503_11_gram1941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1941_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1941_left : Option (Grid 11) := box17503_11_gram1941_leftRows.map Grid.ofRows
private theorem box17503_11_gram1941_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1941_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1941_left := by decide +kernel

private def box17503_11_gram1941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1941_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1941_right : Option (Grid 11) := box17503_11_gram1941_rightRows.map Grid.ofRows
private theorem box17503_11_gram1941_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1941_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1941_right := by decide +kernel

private def box17503_11_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1941_left.bind (run row17503Orientation.signs 5 0x84a091a451a440a1a081))).map Grid.toRows)
private def box17503_11_gram1942_run0 : Option (Grid 11) := box17503_11_gram1942_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1942_run0_eq : (box17503_11_gram1941_left.bind (run row17503Orientation.signs 5 0x84a091a451a440a1a081)) = box17503_11_gram1942_run0 := by decide +kernel

private theorem box17503_11_gram1942_run : box17503_11_gram1941_left.bind (run row17503Orientation.signs 5 0x84a091a451a440a1a081) = box17503_11_gram1942_run0 :=
  box17503_11_gram1942_run0_eq

private def box17503_11_gram1942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1942_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1942_left : Option (Grid 11) := box17503_11_gram1942_leftRows.map Grid.ofRows
private theorem box17503_11_gram1942_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1942_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1942_left := by decide +kernel

private def box17503_11_gram1942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1942_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1942_right : Option (Grid 11) := box17503_11_gram1942_rightRows.map Grid.ofRows
private theorem box17503_11_gram1942_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1942_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1942_right := by decide +kernel

private def box17503_11_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1942_left.bind (run row17503Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box17503_11_gram1943_run0 : Option (Grid 11) := box17503_11_gram1943_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1943_run0_eq : (box17503_11_gram1942_left.bind (run row17503Orientation.signs 2 0x90319381)) = box17503_11_gram1943_run0 := by decide +kernel

private theorem box17503_11_gram1943_run : box17503_11_gram1942_left.bind (run row17503Orientation.signs 2 0x90319381) = box17503_11_gram1943_run0 :=
  box17503_11_gram1943_run0_eq

private def box17503_11_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1943_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1943_left : Option (Grid 11) := box17503_11_gram1943_leftRows.map Grid.ofRows
private theorem box17503_11_gram1943_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1943_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1943_left := by decide +kernel

private def box17503_11_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1943_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1943_right : Option (Grid 11) := box17503_11_gram1943_rightRows.map Grid.ofRows
private theorem box17503_11_gram1943_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1943_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1943_right := by decide +kernel

private def box17503_11_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1943_left.bind (run row17503Orientation.signs 8 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1944_run0 : Option (Grid 11) := box17503_11_gram1944_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1944_run0_eq : (box17503_11_gram1943_left.bind (run row17503Orientation.signs 8 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a89184918384a1a3819381a0818031)) = box17503_11_gram1944_run0 := by decide +kernel

private def box17503_11_gram1944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1944_run0.bind (run row17503Orientation.signs 8 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a8))).map Grid.toRows)
private def box17503_11_gram1944_run8 : Option (Grid 11) := box17503_11_gram1944_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1944_run8_eq : (box17503_11_gram1944_run0.bind (run row17503Orientation.signs 8 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a8)) = box17503_11_gram1944_run8 := by decide +kernel

private def box17503_11_gram1944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1944_run8.bind (run row17503Orientation.signs 8 0x40989052928582a0a285954382a093a8a94354a1))).map Grid.toRows)
private def box17503_11_gram1944_run16 : Option (Grid 11) := box17503_11_gram1944_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1944_run16_eq : (box17503_11_gram1944_run8.bind (run row17503Orientation.signs 8 0x40989052928582a0a285954382a093a8a94354a1)) = box17503_11_gram1944_run16 := by decide +kernel

private def box17503_11_gram1944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1944_run16.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_11_gram1944_run24 : Option (Grid 11) := box17503_11_gram1944_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1944_run24_eq : (box17503_11_gram1944_run16.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_11_gram1944_run24 := by decide +kernel

private theorem box17503_11_gram1944_run : box17503_11_gram1943_left.bind (run row17503Orientation.signs 26 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a89184918384a1a3819381a0818031) = box17503_11_gram1944_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a89184918384a1a3819381a0818031 box17503_11_gram1944_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a8 box17503_11_gram1944_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x40989052928582a0a285954382a093a8a94354a1 box17503_11_gram1944_run16_eq (box17503_11_gram1944_run24_eq)))

def box17503_11_gram1944 : Tree 11 := .close 26 0x40989052928582a0a285954382a093a8a94354a1a981938143814081a251215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_11_gram1944_checked : box17503_11_gram1944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1943_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1944_run (by decide +kernel)

private def box17503_11_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1943_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a850a884a150a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1945_run0 : Option (Grid 11) := box17503_11_gram1945_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run0_eq : (box17503_11_gram1943_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a850a884a150a140a1a981a381a0818031)) = box17503_11_gram1945_run0 := by decide +kernel

private def box17503_11_gram1945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a8))).map Grid.toRows)
private def box17503_11_gram1945_run8 : Option (Grid 11) := box17503_11_gram1945_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run8_eq : (box17503_11_gram1945_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a8)) = box17503_11_gram1945_run8 := by decide +kernel

private def box17503_11_gram1945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8))).map Grid.toRows)
private def box17503_11_gram1945_run16 : Option (Grid 11) := box17503_11_gram1945_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run16_eq : (box17503_11_gram1945_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8)) = box17503_11_gram1945_run16 := by decide +kernel

private def box17503_11_gram1945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a943))).map Grid.toRows)
private def box17503_11_gram1945_run24 : Option (Grid 11) := box17503_11_gram1945_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run24_eq : (box17503_11_gram1945_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a943)) = box17503_11_gram1945_run24 := by decide +kernel

private def box17503_11_gram1945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285))).map Grid.toRows)
private def box17503_11_gram1945_run32 : Option (Grid 11) := box17503_11_gram1945_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run32_eq : (box17503_11_gram1945_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285)) = box17503_11_gram1945_run32 := by decide +kernel

private def box17503_11_gram1945_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285))).map Grid.toRows)
private def box17503_11_gram1945_run40 : Option (Grid 11) := box17503_11_gram1945_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run40_eq : (box17503_11_gram1945_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285)) = box17503_11_gram1945_run40 := by decide +kernel

private def box17503_11_gram1945_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run40.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490))).map Grid.toRows)
private def box17503_11_gram1945_run48 : Option (Grid 11) := box17503_11_gram1945_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run48_eq : (box17503_11_gram1945_run40.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490)) = box17503_11_gram1945_run48 := by decide +kernel

private def box17503_11_gram1945_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run48.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184))).map Grid.toRows)
private def box17503_11_gram1945_run56 : Option (Grid 11) := box17503_11_gram1945_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run56_eq : (box17503_11_gram1945_run48.bind (run row17503Orientation.signs 8 0x84208410421082a921a9a29840988295a28592859184)) = box17503_11_gram1945_run56 := by decide +kernel

private def box17503_11_gram1945_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1945_run56.bind (run row17503Orientation.signs 3 0x842084104210))).map Grid.toRows)
private def box17503_11_gram1945_run64 : Option (Grid 11) := box17503_11_gram1945_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1945_run64_eq : (box17503_11_gram1945_run56.bind (run row17503Orientation.signs 3 0x842084104210)) = box17503_11_gram1945_run64 := by decide +kernel

private theorem box17503_11_gram1945_run : box17503_11_gram1943_right.bind (run row17503Orientation.signs 67 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a850a884a150a140a1a981a381a0818031) = box17503_11_gram1945_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a850a884a150a140a1a981a381a0818031 box17503_11_gram1945_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a8 box17503_11_gram1945_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8 box17503_11_gram1945_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a943 box17503_11_gram1945_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285 box17503_11_gram1945_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285 box17503_11_gram1945_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490 box17503_11_gram1945_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x84208410421082a921a9a29840988295a28592859184 box17503_11_gram1945_run56_eq (box17503_11_gram1945_run64_eq))))))))

def box17503_11_gram1945 : Tree 11 := .close 67 0x84208410421082a921a9a29840988295a28592859184a943905240a14381a04182a042a08490913095a893a850a8a0984098a2859285a94390524381408182a08490a2859285905282a095a893a890a8a2859285a94382a095a893a8a285a943954382a093a8a94354a193814381a25153a891a851a850a884a150a140a1a981a381a0818031
private theorem box17503_11_gram1945_checked : box17503_11_gram1945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1943_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1945_run (by decide +kernel)

def box17503_11_gram1943 : Tree 11 := .split 2 0x90319381 1 8 (163049309957412) box17503_11_gram1944 box17503_11_gram1945
private theorem box17503_11_gram1943_checked : box17503_11_gram1943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1942_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1943_run box17503_11_gram1943_left_eq box17503_11_gram1943_right_eq box17503_11_gram1944_checked box17503_11_gram1945_checked

private def box17503_11_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1942_right.bind (run row17503Orientation.signs 3 0x51a454a19041))).map Grid.toRows)
private def box17503_11_gram1946_run0 : Option (Grid 11) := box17503_11_gram1946_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1946_run0_eq : (box17503_11_gram1942_right.bind (run row17503Orientation.signs 3 0x51a454a19041)) = box17503_11_gram1946_run0 := by decide +kernel

private theorem box17503_11_gram1946_run : box17503_11_gram1942_right.bind (run row17503Orientation.signs 3 0x51a454a19041) = box17503_11_gram1946_run0 :=
  box17503_11_gram1946_run0_eq

private def box17503_11_gram1946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1946_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1946_left : Option (Grid 11) := box17503_11_gram1946_leftRows.map Grid.ofRows
private theorem box17503_11_gram1946_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1946_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1946_left := by decide +kernel

private def box17503_11_gram1946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1946_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1946_right : Option (Grid 11) := box17503_11_gram1946_rightRows.map Grid.ofRows
private theorem box17503_11_gram1946_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1946_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1946_right := by decide +kernel

private def box17503_11_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1946_left.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a850a89184908484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1947_run0 : Option (Grid 11) := box17503_11_gram1947_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1947_run0_eq : (box17503_11_gram1946_left.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a850a89184908484a140a1a381a0818031)) = box17503_11_gram1947_run0 := by decide +kernel

private def box17503_11_gram1947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1947_run0.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a8))).map Grid.toRows)
private def box17503_11_gram1947_run8 : Option (Grid 11) := box17503_11_gram1947_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1947_run8_eq : (box17503_11_gram1947_run0.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a8)) = box17503_11_gram1947_run8 := by decide +kernel

private def box17503_11_gram1947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1947_run8.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1))).map Grid.toRows)
private def box17503_11_gram1947_run16 : Option (Grid 11) := box17503_11_gram1947_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1947_run16_eq : (box17503_11_gram1947_run8.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1)) = box17503_11_gram1947_run16 := by decide +kernel

private def box17503_11_gram1947_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1947_run16.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a2859285))).map Grid.toRows)
private def box17503_11_gram1947_run24 : Option (Grid 11) := box17503_11_gram1947_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1947_run24_eq : (box17503_11_gram1947_run16.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a2859285)) = box17503_11_gram1947_run24 := by decide +kernel

private def box17503_11_gram1947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1947_run24.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a49052))).map Grid.toRows)
private def box17503_11_gram1947_run32 : Option (Grid 11) := box17503_11_gram1947_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1947_run32_eq : (box17503_11_gram1947_run24.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a49052)) = box17503_11_gram1947_run32 := by decide +kernel

private def box17503_11_gram1947_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1947_run32.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a49183))).map Grid.toRows)
private def box17503_11_gram1947_run40 : Option (Grid 11) := box17503_11_gram1947_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1947_run40_eq : (box17503_11_gram1947_run32.bind (run row17503Orientation.signs 8 0x905290a150a19581a041a980a94095a892a8409891a49183)) = box17503_11_gram1947_run40 := by decide +kernel

private def box17503_11_gram1947_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1947_run40.bind (run row17503Orientation.signs 4 0x905290a150a19581))).map Grid.toRows)
private def box17503_11_gram1947_run48 : Option (Grid 11) := box17503_11_gram1947_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1947_run48_eq : (box17503_11_gram1947_run40.bind (run row17503Orientation.signs 4 0x905290a150a19581)) = box17503_11_gram1947_run48 := by decide +kernel

private theorem box17503_11_gram1947_run : box17503_11_gram1946_left.bind (run row17503Orientation.signs 52 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a850a89184908484a140a1a381a0818031) = box17503_11_gram1947_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a850a89184908484a140a1a381a0818031 box17503_11_gram1947_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a8 box17503_11_gram1947_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1 box17503_11_gram1947_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a2859285 box17503_11_gram1947_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a49052 box17503_11_gram1947_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x905290a150a19581a041a980a94095a892a8409891a49183 box17503_11_gram1947_run40_eq (box17503_11_gram1947_run48_eq))))))

def box17503_11_gram1947 : Tree 11 := .close 52 0x905290a150a19581a041a980a94095a892a8409891a491839052a981a98095a8a285928591a4905282a0a980a2859285905282a0a285928582a0a28582a0a285954382a093a854a1a981938143814081a251215053a851a850a89184908484a140a1a381a0818031
private theorem box17503_11_gram1947_checked : box17503_11_gram1947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1946_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1947_run (by decide +kernel)

private def box17503_11_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1946_right.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a89184918384a1a3819381a08150818031))).map Grid.toRows)
private def box17503_11_gram1948_run0 : Option (Grid 11) := box17503_11_gram1948_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1948_run0_eq : (box17503_11_gram1946_right.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a89184918384a1a3819381a08150818031)) = box17503_11_gram1948_run0 := by decide +kernel

private def box17503_11_gram1948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1948_run0.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a8))).map Grid.toRows)
private def box17503_11_gram1948_run8 : Option (Grid 11) := box17503_11_gram1948_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1948_run8_eq : (box17503_11_gram1948_run0.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a8)) = box17503_11_gram1948_run8 := by decide +kernel

private def box17503_11_gram1948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1948_run8.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8))).map Grid.toRows)
private def box17503_11_gram1948_run16 : Option (Grid 11) := box17503_11_gram1948_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1948_run16_eq : (box17503_11_gram1948_run8.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8)) = box17503_11_gram1948_run16 := by decide +kernel

private def box17503_11_gram1948_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1948_run16.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0))).map Grid.toRows)
private def box17503_11_gram1948_run24 : Option (Grid 11) := box17503_11_gram1948_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1948_run24_eq : (box17503_11_gram1948_run16.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0)) = box17503_11_gram1948_run24 := by decide +kernel

private def box17503_11_gram1948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1948_run24.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1948_run32 : Option (Grid 11) := box17503_11_gram1948_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1948_run32_eq : (box17503_11_gram1948_run24.bind (run row17503Orientation.signs 8 0x92a8a28582a0a28582a0a28582a0a28582a0a285)) = box17503_11_gram1948_run32 := by decide +kernel

private def box17503_11_gram1948_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1948_run32.bind (run row17503Orientation.signs 2 0x92a8a285))).map Grid.toRows)
private def box17503_11_gram1948_run40 : Option (Grid 11) := box17503_11_gram1948_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1948_run40_eq : (box17503_11_gram1948_run32.bind (run row17503Orientation.signs 2 0x92a8a285)) = box17503_11_gram1948_run40 := by decide +kernel

private theorem box17503_11_gram1948_run : box17503_11_gram1946_right.bind (run row17503Orientation.signs 42 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a89184918384a1a3819381a08150818031) = box17503_11_gram1948_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a89184918384a1a3819381a08150818031 box17503_11_gram1948_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a8 box17503_11_gram1948_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8 box17503_11_gram1948_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0 box17503_11_gram1948_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x92a8a28582a0a28582a0a28582a0a28582a0a285 box17503_11_gram1948_run32_eq (box17503_11_gram1948_run40_eq)))))

private def box17503_11_gram1948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1948_run40 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram1948_left : Option (Grid 11) := box17503_11_gram1948_leftRows.map Grid.ofRows
private theorem box17503_11_gram1948_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1948_run40 0 0 1 10 (155709010922258) false = box17503_11_gram1948_left := by decide +kernel

private def box17503_11_gram1948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1948_run40 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram1948_right : Option (Grid 11) := box17503_11_gram1948_rightRows.map Grid.ofRows
private theorem box17503_11_gram1948_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1948_run40 0 0 1 10 (155709010922258) true = box17503_11_gram1948_right := by decide +kernel

private def box17503_11_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1948_left.bind (run row17503Orientation.signs 8 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a892859543905284a154a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1949_run0 : Option (Grid 11) := box17503_11_gram1949_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1949_run0_eq : (box17503_11_gram1948_left.bind (run row17503Orientation.signs 8 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a892859543905284a154a1a381a08182a0)) = box17503_11_gram1949_run0 := by decide +kernel

private def box17503_11_gram1949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1949_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a8))).map Grid.toRows)
private def box17503_11_gram1949_run8 : Option (Grid 11) := box17503_11_gram1949_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1949_run8_eq : (box17503_11_gram1949_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a8)) = box17503_11_gram1949_run8 := by decide +kernel

private def box17503_11_gram1949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1949_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a0414098928591a49183a9439543))).map Grid.toRows)
private def box17503_11_gram1949_run16 : Option (Grid 11) := box17503_11_gram1949_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1949_run16_eq : (box17503_11_gram1949_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a0414098928591a49183a9439543)) = box17503_11_gram1949_run16 := by decide +kernel

private def box17503_11_gram1949_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1949_run16.bind (run row17503Orientation.signs 2 0x905290a1))).map Grid.toRows)
private def box17503_11_gram1949_run24 : Option (Grid 11) := box17503_11_gram1949_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1949_run24_eq : (box17503_11_gram1949_run16.bind (run row17503Orientation.signs 2 0x905290a1)) = box17503_11_gram1949_run24 := by decide +kernel

private theorem box17503_11_gram1949_run : box17503_11_gram1948_left.bind (run row17503Orientation.signs 26 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a892859543905284a154a1a381a08182a0) = box17503_11_gram1949_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a892859543905284a154a1a381a08182a0 box17503_11_gram1949_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a8 box17503_11_gram1949_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905290a150a1a0414098928591a49183a9439543 box17503_11_gram1949_run16_eq (box17503_11_gram1949_run24_eq)))

def box17503_11_gram1949 : Tree 11 := .close 26 0x905290a150a1a0414098928591a49183a9439543905254a1438182a0a98093a851a850a892859543905284a154a1a381a08182a0
private theorem box17503_11_gram1949_checked : box17503_11_gram1949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1948_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1949_run (by decide +kernel)

private def box17503_11_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1948_right.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381849092a890a850a8a285a9439543905284a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1950_run0 : Option (Grid 11) := box17503_11_gram1950_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1950_run0_eq : (box17503_11_gram1948_right.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381849092a890a850a8a285a9439543905284a154a140a1a381a08182a0)) = box17503_11_gram1950_run0 := by decide +kernel

private def box17503_11_gram1950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1950_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381849092a890a850a8a285a943))).map Grid.toRows)
private def box17503_11_gram1950_run8 : Option (Grid 11) := box17503_11_gram1950_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1950_run8_eq : (box17503_11_gram1950_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098a94390524381849092a890a850a8a285a943)) = box17503_11_gram1950_run8 := by decide +kernel

private def box17503_11_gram1950_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1950_run8.bind (run row17503Orientation.signs 5 0xa8408410a0984098a943))).map Grid.toRows)
private def box17503_11_gram1950_run16 : Option (Grid 11) := box17503_11_gram1950_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1950_run16_eq : (box17503_11_gram1950_run8.bind (run row17503Orientation.signs 5 0xa8408410a0984098a943)) = box17503_11_gram1950_run16 := by decide +kernel

private theorem box17503_11_gram1950_run : box17503_11_gram1948_right.bind (run row17503Orientation.signs 21 0xa8408410a0984098a94390524381849092a890a850a8a285a9439543905284a154a140a1a381a08182a0) = box17503_11_gram1950_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa8408410a0984098a94390524381849092a890a850a8a285a9439543905284a154a140a1a381a08182a0 box17503_11_gram1950_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa8408410a0984098a94390524381849092a890a850a8a285a943 box17503_11_gram1950_run8_eq (box17503_11_gram1950_run16_eq))

def box17503_11_gram1950 : Tree 11 := .close 21 0xa8408410a0984098a94390524381849092a890a850a8a285a9439543905284a154a140a1a381a08182a0
private theorem box17503_11_gram1950_checked : box17503_11_gram1950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1948_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1950_run (by decide +kernel)

def box17503_11_gram1948 : Tree 11 := .split 42 0x92a8a28582a0a28582a0a28582a0a28582a0a285928582a0a28582a0a285954354a182a0a28582a0a28582a0a285a94382a093a8a94393814381a251a94153a851a850a89184918384a1a3819381a08150818031 1 10 (155709010922258) box17503_11_gram1949 box17503_11_gram1950
private theorem box17503_11_gram1948_checked : box17503_11_gram1948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1946_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1948_run box17503_11_gram1948_left_eq box17503_11_gram1948_right_eq box17503_11_gram1949_checked box17503_11_gram1950_checked

def box17503_11_gram1946 : Tree 11 := .split 3 0x51a454a19041 1 8 (163049309957412) box17503_11_gram1947 box17503_11_gram1948
private theorem box17503_11_gram1946_checked : box17503_11_gram1946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1942_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1946_run box17503_11_gram1946_left_eq box17503_11_gram1946_right_eq box17503_11_gram1947_checked box17503_11_gram1948_checked

def box17503_11_gram1942 : Tree 11 := .split 5 0x84a091a451a440a1a081 8 10 (-37184014893588) box17503_11_gram1943 box17503_11_gram1946
private theorem box17503_11_gram1942_checked : box17503_11_gram1942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1941_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1942_run box17503_11_gram1942_left_eq box17503_11_gram1942_right_eq box17503_11_gram1943_checked box17503_11_gram1946_checked

private def box17503_11_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1941_right.bind (run row17503Orientation.signs 4 0x84a554a151a851a4))).map Grid.toRows)
private def box17503_11_gram1951_run0 : Option (Grid 11) := box17503_11_gram1951_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1951_run0_eq : (box17503_11_gram1941_right.bind (run row17503Orientation.signs 4 0x84a554a151a851a4)) = box17503_11_gram1951_run0 := by decide +kernel

private theorem box17503_11_gram1951_run : box17503_11_gram1941_right.bind (run row17503Orientation.signs 4 0x84a554a151a851a4) = box17503_11_gram1951_run0 :=
  box17503_11_gram1951_run0_eq

private def box17503_11_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1951_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1951_left : Option (Grid 11) := box17503_11_gram1951_leftRows.map Grid.ofRows
private theorem box17503_11_gram1951_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1951_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1951_left := by decide +kernel

private def box17503_11_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1951_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1951_right : Option (Grid 11) := box17503_11_gram1951_rightRows.map Grid.ofRows
private theorem box17503_11_gram1951_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1951_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1951_right := by decide +kernel

private def box17503_11_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1951_left.bind (run row17503Orientation.signs 8 0x93a8a251a941903191a451a454a1a94191a451a454a19381a94191a851a884a1a381))).map Grid.toRows)
private def box17503_11_gram1952_run0 : Option (Grid 11) := box17503_11_gram1952_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1952_run0_eq : (box17503_11_gram1951_left.bind (run row17503Orientation.signs 8 0x93a8a251a941903191a451a454a1a94191a451a454a19381a94191a851a884a1a381)) = box17503_11_gram1952_run0 := by decide +kernel

private def box17503_11_gram1952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1952_run0.bind (run row17503Orientation.signs 8 0x93a8a251a941903191a451a454a1a94191a4))).map Grid.toRows)
private def box17503_11_gram1952_run8 : Option (Grid 11) := box17503_11_gram1952_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1952_run8_eq : (box17503_11_gram1952_run0.bind (run row17503Orientation.signs 8 0x93a8a251a941903191a451a454a1a94191a4)) = box17503_11_gram1952_run8 := by decide +kernel

private def box17503_11_gram1952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1952_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_11_gram1952_run16 : Option (Grid 11) := box17503_11_gram1952_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1952_run16_eq : (box17503_11_gram1952_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_11_gram1952_run16 := by decide +kernel

private theorem box17503_11_gram1952_run : box17503_11_gram1951_left.bind (run row17503Orientation.signs 17 0x93a8a251a941903191a451a454a1a94191a451a454a19381a94191a851a884a1a381) = box17503_11_gram1952_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a251a941903191a451a454a1a94191a451a454a19381a94191a851a884a1a381 box17503_11_gram1952_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a251a941903191a451a454a1a94191a4 box17503_11_gram1952_run8_eq (box17503_11_gram1952_run16_eq))

private def box17503_11_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1952_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1952_left : Option (Grid 11) := box17503_11_gram1952_leftRows.map Grid.ofRows
private theorem box17503_11_gram1952_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1952_run16 0 0 1 8 (163049309957412) false = box17503_11_gram1952_left := by decide +kernel

private def box17503_11_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1952_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1952_right : Option (Grid 11) := box17503_11_gram1952_rightRows.map Grid.ofRows
private theorem box17503_11_gram1952_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1952_run16 0 0 1 8 (163049309957412) true = box17503_11_gram1952_right := by decide +kernel

private def box17503_11_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1952_left.bind (run row17503Orientation.signs 8 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram1953_run0 : Option (Grid 11) := box17503_11_gram1953_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1953_run0_eq : (box17503_11_gram1952_left.bind (run row17503Orientation.signs 8 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031)) = box17503_11_gram1953_run0 := by decide +kernel

private def box17503_11_gram1953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1953_run0.bind (run row17503Orientation.signs 8 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a8))).map Grid.toRows)
private def box17503_11_gram1953_run8 : Option (Grid 11) := box17503_11_gram1953_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1953_run8_eq : (box17503_11_gram1953_run0.bind (run row17503Orientation.signs 8 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a8)) = box17503_11_gram1953_run8 := by decide +kernel

private def box17503_11_gram1953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1953_run8.bind (run row17503Orientation.signs 8 0xa943a341a9804380431040989052928582a095a893a8))).map Grid.toRows)
private def box17503_11_gram1953_run16 : Option (Grid 11) := box17503_11_gram1953_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1953_run16_eq : (box17503_11_gram1953_run8.bind (run row17503Orientation.signs 8 0xa943a341a9804380431040989052928582a095a893a8)) = box17503_11_gram1953_run16 := by decide +kernel

private def box17503_11_gram1953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1953_run16.bind (run row17503Orientation.signs 3 0xa943a341a980))).map Grid.toRows)
private def box17503_11_gram1953_run24 : Option (Grid 11) := box17503_11_gram1953_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1953_run24_eq : (box17503_11_gram1953_run16.bind (run row17503Orientation.signs 3 0xa943a341a980)) = box17503_11_gram1953_run24 := by decide +kernel

private theorem box17503_11_gram1953_run : box17503_11_gram1952_left.bind (run row17503Orientation.signs 27 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031) = box17503_11_gram1953_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031 box17503_11_gram1953_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a8 box17503_11_gram1953_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa943a341a9804380431040989052928582a095a893a8 box17503_11_gram1953_run16_eq (box17503_11_gram1953_run24_eq)))

def box17503_11_gram1953 : Tree 11 := .close 27 0xa943a341a9804380431040989052928582a095a893a8a285a94395434381408182a093a853a850a8a94384a150a1a3814381a0818031
private theorem box17503_11_gram1953_checked : box17503_11_gram1953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1952_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1953_run (by decide +kernel)

private def box17503_11_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1952_right.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8a94384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram1954_run0 : Option (Grid 11) := box17503_11_gram1954_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run0_eq : (box17503_11_gram1952_right.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8a94384a150a140a1a3814381a0818031)) = box17503_11_gram1954_run0 := by decide +kernel

private def box17503_11_gram1954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8))).map Grid.toRows)
private def box17503_11_gram1954_run8 : Option (Grid 11) := box17503_11_gram1954_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run8_eq : (box17503_11_gram1954_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8)) = box17503_11_gram1954_run8 := by decide +kernel

private def box17503_11_gram1954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943))).map Grid.toRows)
private def box17503_11_gram1954_run16 : Option (Grid 11) := box17503_11_gram1954_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run16_eq : (box17503_11_gram1954_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943)) = box17503_11_gram1954_run16 := by decide +kernel

private def box17503_11_gram1954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run16.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295))).map Grid.toRows)
private def box17503_11_gram1954_run24 : Option (Grid 11) := box17503_11_gram1954_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run24_eq : (box17503_11_gram1954_run16.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295)) = box17503_11_gram1954_run24 := by decide +kernel

private def box17503_11_gram1954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run24.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a2859285))).map Grid.toRows)
private def box17503_11_gram1954_run32 : Option (Grid 11) := box17503_11_gram1954_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run32_eq : (box17503_11_gram1954_run24.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a2859285)) = box17503_11_gram1954_run32 := by decide +kernel

private def box17503_11_gram1954_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run32.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a251))).map Grid.toRows)
private def box17503_11_gram1954_run40 : Option (Grid 11) := box17503_11_gram1954_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run40_eq : (box17503_11_gram1954_run32.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a251)) = box17503_11_gram1954_run40 := by decide +kernel

private def box17503_11_gram1954_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run40.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a08490))).map Grid.toRows)
private def box17503_11_gram1954_run48 : Option (Grid 11) := box17503_11_gram1954_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run48_eq : (box17503_11_gram1954_run40.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a08490)) = box17503_11_gram1954_run48 := by decide +kernel

private def box17503_11_gram1954_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run48.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8))).map Grid.toRows)
private def box17503_11_gram1954_run56 : Option (Grid 11) := box17503_11_gram1954_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run56_eq : (box17503_11_gram1954_run48.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8)) = box17503_11_gram1954_run56 := by decide +kernel

private def box17503_11_gram1954_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run56.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a9439052))).map Grid.toRows)
private def box17503_11_gram1954_run64 : Option (Grid 11) := box17503_11_gram1954_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run64_eq : (box17503_11_gram1954_run56.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a9439052)) = box17503_11_gram1954_run64 := by decide +kernel

private def box17503_11_gram1954_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run64.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a8))).map Grid.toRows)
private def box17503_11_gram1954_run72 : Option (Grid 11) := box17503_11_gram1954_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run72_eq : (box17503_11_gram1954_run64.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381425121a08490a280a310321093a8)) = box17503_11_gram1954_run72 := by decide +kernel

private def box17503_11_gram1954_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1954_run72.bind (run row17503Orientation.signs 5 0x21a4a2934293a94392a1))).map Grid.toRows)
private def box17503_11_gram1954_run80 : Option (Grid 11) := box17503_11_gram1954_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1954_run80_eq : (box17503_11_gram1954_run72.bind (run row17503Orientation.signs 5 0x21a4a2934293a94392a1)) = box17503_11_gram1954_run80 := by decide +kernel

private theorem box17503_11_gram1954_run : box17503_11_gram1952_right.bind (run row17503Orientation.signs 85 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8a94384a150a140a1a3814381a0818031) = box17503_11_gram1954_run80 :=
  run_from_eq row17503Orientation.signs 8 77 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8a94384a150a140a1a3814381a0818031 box17503_11_gram1954_run0_eq (run_from_eq row17503Orientation.signs 8 69 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8 box17503_11_gram1954_run8_eq (run_from_eq row17503Orientation.signs 8 61 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943 box17503_11_gram1954_run16_eq (run_from_eq row17503Orientation.signs 8 53 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295 box17503_11_gram1954_run24_eq (run_from_eq row17503Orientation.signs 8 45 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a2859285 box17503_11_gram1954_run32_eq (run_from_eq row17503Orientation.signs 8 37 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a251 box17503_11_gram1954_run40_eq (run_from_eq row17503Orientation.signs 8 29 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a08490 box17503_11_gram1954_run48_eq (run_from_eq row17503Orientation.signs 8 21 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8 box17503_11_gram1954_run56_eq (run_from_eq row17503Orientation.signs 8 13 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a9439052 box17503_11_gram1954_run64_eq (run_from_eq row17503Orientation.signs 8 5 0x21a4a2934293a94392a14381425121a08490a280a310321093a8 box17503_11_gram1954_run72_eq (box17503_11_gram1954_run80_eq))))))))))

def box17503_11_gram1954 : Tree 11 := .close 85 0x21a4a2934293a94392a14381425121a08490a280a310321093a85198a09842968295a28591a4a943905254a14381a25184909180215095a893a8509882959285a9439052438182a0849064a995a8a2859285a94390524381a25182a084902150913050988295a285928551a49043905254a1a25182a095a88295928551a4a293a94382a095a893a8a943954354a14381a25193a853a851a850a8a94384a150a140a1a3814381a0818031
private theorem box17503_11_gram1954_checked : box17503_11_gram1954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1952_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1954_run (by decide +kernel)

def box17503_11_gram1952 : Tree 11 := .split 17 0x93a8a251a941903191a451a454a1a94191a451a454a19381a94191a851a884a1a381 1 8 (163049309957412) box17503_11_gram1953 box17503_11_gram1954
private theorem box17503_11_gram1952_checked : box17503_11_gram1952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1951_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1952_run box17503_11_gram1952_left_eq box17503_11_gram1952_right_eq box17503_11_gram1953_checked box17503_11_gram1954_checked

private def box17503_11_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1951_right.bind (run row17503Orientation.signs 5 0xa25151a454a151a451a8))).map Grid.toRows)
private def box17503_11_gram1955_run0 : Option (Grid 11) := box17503_11_gram1955_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1955_run0_eq : (box17503_11_gram1951_right.bind (run row17503Orientation.signs 5 0xa25151a454a151a451a8)) = box17503_11_gram1955_run0 := by decide +kernel

private theorem box17503_11_gram1955_run : box17503_11_gram1951_right.bind (run row17503Orientation.signs 5 0xa25151a454a151a451a8) = box17503_11_gram1955_run0 :=
  box17503_11_gram1955_run0_eq

private def box17503_11_gram1955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1955_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1955_left : Option (Grid 11) := box17503_11_gram1955_leftRows.map Grid.ofRows
private theorem box17503_11_gram1955_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1955_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1955_left := by decide +kernel

private def box17503_11_gram1955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1955_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1955_right : Option (Grid 11) := box17503_11_gram1955_rightRows.map Grid.ofRows
private theorem box17503_11_gram1955_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1955_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1955_right := by decide +kernel

private def box17503_11_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1955_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8918484a140a1a3819381a08150818031))).map Grid.toRows)
private def box17503_11_gram1956_run0 : Option (Grid 11) := box17503_11_gram1956_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1956_run0_eq : (box17503_11_gram1955_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8918484a140a1a3819381a08150818031)) = box17503_11_gram1956_run0 := by decide +kernel

private def box17503_11_gram1956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1956_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8))).map Grid.toRows)
private def box17503_11_gram1956_run8 : Option (Grid 11) := box17503_11_gram1956_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1956_run8_eq : (box17503_11_gram1956_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8)) = box17503_11_gram1956_run8 := by decide +kernel

private def box17503_11_gram1956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1956_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_11_gram1956_run16 : Option (Grid 11) := box17503_11_gram1956_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1956_run16_eq : (box17503_11_gram1956_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a285)) = box17503_11_gram1956_run16 := by decide +kernel

private def box17503_11_gram1956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1956_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943))).map Grid.toRows)
private def box17503_11_gram1956_run24 : Option (Grid 11) := box17503_11_gram1956_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1956_run24_eq : (box17503_11_gram1956_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943)) = box17503_11_gram1956_run24 := by decide +kernel

private def box17503_11_gram1956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1956_run24.bind (run row17503Orientation.signs 7 0x8094905250a140a1a041849092a8))).map Grid.toRows)
private def box17503_11_gram1956_run32 : Option (Grid 11) := box17503_11_gram1956_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1956_run32_eq : (box17503_11_gram1956_run24.bind (run row17503Orientation.signs 7 0x8094905250a140a1a041849092a8)) = box17503_11_gram1956_run32 := by decide +kernel

private theorem box17503_11_gram1956_run : box17503_11_gram1955_left.bind (run row17503Orientation.signs 39 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8918484a140a1a3819381a08150818031) = box17503_11_gram1956_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8918484a140a1a3819381a08150818031 box17503_11_gram1956_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8 box17503_11_gram1956_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a285 box17503_11_gram1956_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943 box17503_11_gram1956_run24_eq (box17503_11_gram1956_run32_eq))))

def box17503_11_gram1956 : Tree 11 := .close 39 0x8094905250a140a1a041849092a84098905282a092a890a8a2859285a943954382a093a8a285a94382a093a8a28554a1a9814381903182a053a851a850a8918484a140a1a3819381a08150818031
private theorem box17503_11_gram1956_checked : box17503_11_gram1956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1955_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1956_run (by decide +kernel)

private def box17503_11_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1955_right.bind (run row17503Orientation.signs 8 0x82a093a851a4a94354a193814381a251a94153a891a851a891a490a484a1a381a081508140818031))).map Grid.toRows)
private def box17503_11_gram1957_run0 : Option (Grid 11) := box17503_11_gram1957_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1957_run0_eq : (box17503_11_gram1955_right.bind (run row17503Orientation.signs 8 0x82a093a851a4a94354a193814381a251a94153a891a851a891a490a484a1a381a081508140818031)) = box17503_11_gram1957_run0 := by decide +kernel

private def box17503_11_gram1957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1957_run0.bind (run row17503Orientation.signs 8 0x82a093a851a4a94354a193814381a251a94153a891a851a8))).map Grid.toRows)
private def box17503_11_gram1957_run8 : Option (Grid 11) := box17503_11_gram1957_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1957_run8_eq : (box17503_11_gram1957_run0.bind (run row17503Orientation.signs 8 0x82a093a851a4a94354a193814381a251a94153a891a851a8)) = box17503_11_gram1957_run8 := by decide +kernel

private def box17503_11_gram1957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1957_run8.bind (run row17503Orientation.signs 4 0x82a093a851a4a943))).map Grid.toRows)
private def box17503_11_gram1957_run16 : Option (Grid 11) := box17503_11_gram1957_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1957_run16_eq : (box17503_11_gram1957_run8.bind (run row17503Orientation.signs 4 0x82a093a851a4a943)) = box17503_11_gram1957_run16 := by decide +kernel

private theorem box17503_11_gram1957_run : box17503_11_gram1955_right.bind (run row17503Orientation.signs 20 0x82a093a851a4a94354a193814381a251a94153a891a851a891a490a484a1a381a081508140818031) = box17503_11_gram1957_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x82a093a851a4a94354a193814381a251a94153a891a851a891a490a484a1a381a081508140818031 box17503_11_gram1957_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x82a093a851a4a94354a193814381a251a94153a891a851a8 box17503_11_gram1957_run8_eq (box17503_11_gram1957_run16_eq))

private def box17503_11_gram1957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1957_run16 0 0 1 10 (168185326293697) false).map Grid.toRows)
private def box17503_11_gram1957_left : Option (Grid 11) := box17503_11_gram1957_leftRows.map Grid.ofRows
private theorem box17503_11_gram1957_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1957_run16 0 0 1 10 (168185326293697) false = box17503_11_gram1957_left := by decide +kernel

private def box17503_11_gram1957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1957_run16 0 0 1 10 (168185326293697) true).map Grid.toRows)
private def box17503_11_gram1957_right : Option (Grid 11) := box17503_11_gram1957_rightRows.map Grid.ofRows
private theorem box17503_11_gram1957_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1957_run16 0 0 1 10 (168185326293697) true = box17503_11_gram1957_right := by decide +kernel

private def box17503_11_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1957_left.bind (run row17503Orientation.signs 8 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a850a89285a943954384a154a1a081a251))).map Grid.toRows)
private def box17503_11_gram1958_run0 : Option (Grid 11) := box17503_11_gram1958_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1958_run0_eq : (box17503_11_gram1957_left.bind (run row17503Orientation.signs 8 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a850a89285a943954384a154a1a081a251)) = box17503_11_gram1958_run0 := by decide +kernel

private def box17503_11_gram1958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1958_run0.bind (run row17503Orientation.signs 8 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a8))).map Grid.toRows)
private def box17503_11_gram1958_run8 : Option (Grid 11) := box17503_11_gram1958_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1958_run8_eq : (box17503_11_gram1958_run0.bind (run row17503Orientation.signs 8 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a8)) = box17503_11_gram1958_run8 := by decide +kernel

private def box17503_11_gram1958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1958_run8.bind (run row17503Orientation.signs 8 0x905250a1a041952095a890a850a8a098))).map Grid.toRows)
private def box17503_11_gram1958_run16 : Option (Grid 11) := box17503_11_gram1958_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1958_run16_eq : (box17503_11_gram1958_run8.bind (run row17503Orientation.signs 8 0x905250a1a041952095a890a850a8a098)) = box17503_11_gram1958_run16 := by decide +kernel

private theorem box17503_11_gram1958_run : box17503_11_gram1957_left.bind (run row17503Orientation.signs 24 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a850a89285a943954384a154a1a081a251) = box17503_11_gram1958_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a850a89285a943954384a154a1a081a251 box17503_11_gram1958_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a8 box17503_11_gram1958_run8_eq (box17503_11_gram1958_run16_eq))

def box17503_11_gram1958 : Tree 11 := .close 24 0x905250a1a041952095a890a850a8a09840989285a9439052438182a095a890a850a89285a943954384a154a1a081a251
private theorem box17503_11_gram1958_checked : box17503_11_gram1958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1957_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1958_run (by decide +kernel)

private def box17503_11_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1957_right.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4a943954384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1959_run0 : Option (Grid 11) := box17503_11_gram1959_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1959_run0_eq : (box17503_11_gram1957_right.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4a943954384a154a140a1a381a081a251)) = box17503_11_gram1959_run0 := by decide +kernel

private def box17503_11_gram1959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1959_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4))).map Grid.toRows)
private def box17503_11_gram1959_run8 : Option (Grid 11) := box17503_11_gram1959_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1959_run8_eq : (box17503_11_gram1959_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4)) = box17503_11_gram1959_run8 := by decide +kernel

private def box17503_11_gram1959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1959_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a143815031))).map Grid.toRows)
private def box17503_11_gram1959_run16 : Option (Grid 11) := box17503_11_gram1959_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1959_run16_eq : (box17503_11_gram1959_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a143815031)) = box17503_11_gram1959_run16 := by decide +kernel

private def box17503_11_gram1959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1959_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a0984098))).map Grid.toRows)
private def box17503_11_gram1959_run24 : Option (Grid 11) := box17503_11_gram1959_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1959_run24_eq : (box17503_11_gram1959_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a0984098)) = box17503_11_gram1959_run24 := by decide +kernel

private def box17503_11_gram1959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1959_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a98021509140))).map Grid.toRows)
private def box17503_11_gram1959_run32 : Option (Grid 11) := box17503_11_gram1959_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1959_run32_eq : (box17503_11_gram1959_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a2515031a290a98021509140)) = box17503_11_gram1959_run32 := by decide +kernel

private def box17503_11_gram1959_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1959_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_11_gram1959_run40 : Option (Grid 11) := box17503_11_gram1959_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1959_run40_eq : (box17503_11_gram1959_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_11_gram1959_run40 := by decide +kernel

private theorem box17503_11_gram1959_run : box17503_11_gram1957_right.bind (run row17503Orientation.signs 41 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4a943954384a154a140a1a381a081a251) = box17503_11_gram1959_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4a943954384a154a140a1a381a081a251 box17503_11_gram1959_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4 box17503_11_gram1959_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a143815031 box17503_11_gram1959_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a0984098 box17503_11_gram1959_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a150a1a2515031a290a98021509140 box17503_11_gram1959_run32_eq (box17503_11_gram1959_run40_eq)))))

def box17503_11_gram1959 : Tree 11 := .close 41 0x905292a150a1a2515031a290a980215091409130952091a890a850a8a298a09840988295928551a4a943905254a14381503182a095a893a851a890a850a8928551a4a943954384a154a140a1a381a081a251
private theorem box17503_11_gram1959_checked : box17503_11_gram1959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1957_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1959_run (by decide +kernel)

def box17503_11_gram1957 : Tree 11 := .split 20 0x82a093a851a4a94354a193814381a251a94153a891a851a891a490a484a1a381a081508140818031 1 10 (168185326293697) box17503_11_gram1958 box17503_11_gram1959
private theorem box17503_11_gram1957_checked : box17503_11_gram1957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1955_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1957_run box17503_11_gram1957_left_eq box17503_11_gram1957_right_eq box17503_11_gram1958_checked box17503_11_gram1959_checked

def box17503_11_gram1955 : Tree 11 := .split 5 0xa25151a454a151a451a8 1 8 (163049309957412) box17503_11_gram1956 box17503_11_gram1957
private theorem box17503_11_gram1955_checked : box17503_11_gram1955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1951_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1955_run box17503_11_gram1955_left_eq box17503_11_gram1955_right_eq box17503_11_gram1956_checked box17503_11_gram1957_checked

def box17503_11_gram1951 : Tree 11 := .split 4 0x84a554a151a851a4 8 10 (-37184014893588) box17503_11_gram1952 box17503_11_gram1955
private theorem box17503_11_gram1951_checked : box17503_11_gram1951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1941_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1951_run box17503_11_gram1951_left_eq box17503_11_gram1951_right_eq box17503_11_gram1952_checked box17503_11_gram1955_checked

def box17503_11_gram1941 : Tree 11 := .split 2 0xa0838031 1 10 (161947168607978) box17503_11_gram1942 box17503_11_gram1951
theorem box17503_11_gram1941_checked : box17503_11_gram1941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1940_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1941_run box17503_11_gram1941_left_eq box17503_11_gram1941_right_eq box17503_11_gram1942_checked box17503_11_gram1951_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
