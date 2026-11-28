module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram753_run : box17503_1_gram752_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram752_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram752_left

private def box17503_1_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram752_left 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram753_left : Option (Grid 11) := box17503_1_gram753_leftRows.map Grid.ofRows
private theorem box17503_1_gram753_left_eq : splitChild? row17503Orientation.signs box17503_1_gram752_left 0 0 8 10 (-65487321938682) false = box17503_1_gram753_left := by decide +kernel

private def box17503_1_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram752_left 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram753_right : Option (Grid 11) := box17503_1_gram753_rightRows.map Grid.ofRows
private theorem box17503_1_gram753_right_eq : splitChild? row17503Orientation.signs box17503_1_gram752_left 0 0 8 10 (-65487321938682) true = box17503_1_gram753_right := by decide +kernel

private theorem box17503_1_gram754_run : box17503_1_gram753_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram753_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram753_left

private def box17503_1_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram753_left 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram754_left : Option (Grid 11) := box17503_1_gram754_leftRows.map Grid.ofRows
private theorem box17503_1_gram754_left_eq : splitChild? row17503Orientation.signs box17503_1_gram753_left 0 0 1 8 (119903842321146) false = box17503_1_gram754_left := by decide +kernel

private def box17503_1_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram753_left 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram754_right : Option (Grid 11) := box17503_1_gram754_rightRows.map Grid.ofRows
private theorem box17503_1_gram754_right_eq : splitChild? row17503Orientation.signs box17503_1_gram753_left 0 0 1 8 (119903842321146) true = box17503_1_gram754_right := by decide +kernel

private def box17503_1_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram754_left.bind (run row17503Orientation.signs 3 0x51a4a0818031))).map Grid.toRows)
private def box17503_1_gram755_run0 : Option (Grid 11) := box17503_1_gram755_run0Rows.map Grid.ofRows
private theorem box17503_1_gram755_run0_eq : (box17503_1_gram754_left.bind (run row17503Orientation.signs 3 0x51a4a0818031)) = box17503_1_gram755_run0 := by decide +kernel

private theorem box17503_1_gram755_run : box17503_1_gram754_left.bind (run row17503Orientation.signs 3 0x51a4a0818031) = box17503_1_gram755_run0 :=
  box17503_1_gram755_run0_eq

private def box17503_1_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram755_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram755_left : Option (Grid 11) := box17503_1_gram755_leftRows.map Grid.ofRows
private theorem box17503_1_gram755_left_eq : splitChild? row17503Orientation.signs box17503_1_gram755_run0 0 0 1 10 (156200421425244) false = box17503_1_gram755_left := by decide +kernel

private def box17503_1_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram755_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram755_right : Option (Grid 11) := box17503_1_gram755_rightRows.map Grid.ofRows
private theorem box17503_1_gram755_right_eq : splitChild? row17503Orientation.signs box17503_1_gram755_run0 0 0 1 10 (156200421425244) true = box17503_1_gram755_right := by decide +kernel

private def box17503_1_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram755_left.bind (run row17503Orientation.signs 7 0x408184a09041918484a140a1a081))).map Grid.toRows)
private def box17503_1_gram756_run0 : Option (Grid 11) := box17503_1_gram756_run0Rows.map Grid.ofRows
private theorem box17503_1_gram756_run0_eq : (box17503_1_gram755_left.bind (run row17503Orientation.signs 7 0x408184a09041918484a140a1a081)) = box17503_1_gram756_run0 := by decide +kernel

private theorem box17503_1_gram756_run : box17503_1_gram755_left.bind (run row17503Orientation.signs 7 0x408184a09041918484a140a1a081) = box17503_1_gram756_run0 :=
  box17503_1_gram756_run0_eq

private def box17503_1_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram756_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram756_left : Option (Grid 11) := box17503_1_gram756_leftRows.map Grid.ofRows
private theorem box17503_1_gram756_left_eq : splitChild? row17503Orientation.signs box17503_1_gram756_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram756_left := by decide +kernel

private def box17503_1_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram756_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram756_right : Option (Grid 11) := box17503_1_gram756_rightRows.map Grid.ofRows
private theorem box17503_1_gram756_right_eq : splitChild? row17503Orientation.signs box17503_1_gram756_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram756_right := by decide +kernel

private def box17503_1_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram756_left.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a250215053a851a850a891849084a381408184a0))).map Grid.toRows)
private def box17503_1_gram757_run0 : Option (Grid 11) := box17503_1_gram757_run0Rows.map Grid.ofRows
private theorem box17503_1_gram757_run0_eq : (box17503_1_gram756_left.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a250215053a851a850a891849084a381408184a0)) = box17503_1_gram757_run0 := by decide +kernel

private def box17503_1_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram757_run0.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a2502150))).map Grid.toRows)
private def box17503_1_gram757_run8 : Option (Grid 11) := box17503_1_gram757_run8Rows.map Grid.ofRows
private theorem box17503_1_gram757_run8_eq : (box17503_1_gram757_run0.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a2502150)) = box17503_1_gram757_run8 := by decide +kernel

private def box17503_1_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram757_run8.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981))).map Grid.toRows)
private def box17503_1_gram757_run16 : Option (Grid 11) := box17503_1_gram757_run16Rows.map Grid.ofRows
private theorem box17503_1_gram757_run16_eq : (box17503_1_gram757_run8.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981)) = box17503_1_gram757_run16 := by decide +kernel

private def box17503_1_gram757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram757_run16.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a285))).map Grid.toRows)
private def box17503_1_gram757_run24 : Option (Grid 11) := box17503_1_gram757_run24Rows.map Grid.ofRows
private theorem box17503_1_gram757_run24_eq : (box17503_1_gram757_run16.bind (run row17503Orientation.signs 8 0x905292a19081a92121a09180a920a285)) = box17503_1_gram757_run24 := by decide +kernel

private theorem box17503_1_gram757_run : box17503_1_gram756_left.bind (run row17503Orientation.signs 32 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a250215053a851a850a891849084a381408184a0) = box17503_1_gram757_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a250215053a851a850a891849084a381408184a0 box17503_1_gram757_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a2502150 box17503_1_gram757_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981 box17503_1_gram757_run16_eq (box17503_1_gram757_run24_eq)))

def box17503_1_gram757 : Tree 11 := .close 32 0x905292a19081a92121a09180a920a2859285918495439062605254a192a1a981938143819081a25184a082a0a250215053a851a850a891849084a381408184a0
private theorem box17503_1_gram757_checked : box17503_1_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram756_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram757_run (by decide +kernel)

private def box17503_1_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram756_right.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a285918490849062605284a082a09580a25050a89084a08184a0))).map Grid.toRows)
private def box17503_1_gram758_run0 : Option (Grid 11) := box17503_1_gram758_run0Rows.map Grid.ofRows
private theorem box17503_1_gram758_run0_eq : (box17503_1_gram756_right.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a285918490849062605284a082a09580a25050a89084a08184a0)) = box17503_1_gram758_run0 := by decide +kernel

private def box17503_1_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram758_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a2859184908490626052))).map Grid.toRows)
private def box17503_1_gram758_run8 : Option (Grid 11) := box17503_1_gram758_run8Rows.map Grid.ofRows
private theorem box17503_1_gram758_run8_eq : (box17503_1_gram758_run0.bind (run row17503Orientation.signs 8 0x905292a19081a94121a09180a2859184908490626052)) = box17503_1_gram758_run8 := by decide +kernel

private def box17503_1_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram758_run8.bind (run row17503Orientation.signs 3 0x905292a19081))).map Grid.toRows)
private def box17503_1_gram758_run16 : Option (Grid 11) := box17503_1_gram758_run16Rows.map Grid.ofRows
private theorem box17503_1_gram758_run16_eq : (box17503_1_gram758_run8.bind (run row17503Orientation.signs 3 0x905292a19081)) = box17503_1_gram758_run16 := by decide +kernel

private theorem box17503_1_gram758_run : box17503_1_gram756_right.bind (run row17503Orientation.signs 19 0x905292a19081a94121a09180a285918490849062605284a082a09580a25050a89084a08184a0) = box17503_1_gram758_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905292a19081a94121a09180a285918490849062605284a082a09580a25050a89084a08184a0 box17503_1_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a19081a94121a09180a2859184908490626052 box17503_1_gram758_run8_eq (box17503_1_gram758_run16_eq))

def box17503_1_gram758 : Tree 11 := .close 19 0x905292a19081a94121a09180a285918490849062605284a082a09580a25050a89084a08184a0
private theorem box17503_1_gram758_checked : box17503_1_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram756_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram758_run (by decide +kernel)

def box17503_1_gram756 : Tree 11 := .split 7 0x408184a09041918484a140a1a081 8 10 (-78446336151048) box17503_1_gram757 box17503_1_gram758
private theorem box17503_1_gram756_checked : box17503_1_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram755_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram756_run box17503_1_gram756_left_eq box17503_1_gram756_right_eq box17503_1_gram757_checked box17503_1_gram758_checked

private def box17503_1_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram755_right.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250431051a850a851a454a140a1a381a041))).map Grid.toRows)
private def box17503_1_gram759_run0 : Option (Grid 11) := box17503_1_gram759_run0Rows.map Grid.ofRows
private theorem box17503_1_gram759_run0_eq : (box17503_1_gram755_right.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250431051a850a851a454a140a1a381a041)) = box17503_1_gram759_run0 := by decide +kernel

private def box17503_1_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram759_run0.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250))).map Grid.toRows)
private def box17503_1_gram759_run8 : Option (Grid 11) := box17503_1_gram759_run8Rows.map Grid.ofRows
private theorem box17503_1_gram759_run8_eq : (box17503_1_gram759_run0.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250)) = box17503_1_gram759_run8 := by decide +kernel

private def box17503_1_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram759_run8.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0))).map Grid.toRows)
private def box17503_1_gram759_run16 : Option (Grid 11) := box17503_1_gram759_run16Rows.map Grid.ofRows
private theorem box17503_1_gram759_run16_eq : (box17503_1_gram759_run8.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0)) = box17503_1_gram759_run16 := by decide +kernel

private def box17503_1_gram759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram759_run16.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1))).map Grid.toRows)
private def box17503_1_gram759_run24 : Option (Grid 11) := box17503_1_gram759_run24Rows.map Grid.ofRows
private theorem box17503_1_gram759_run24_eq : (box17503_1_gram759_run16.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1)) = box17503_1_gram759_run24 := by decide +kernel

private def box17503_1_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram759_run24.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a9803210))).map Grid.toRows)
private def box17503_1_gram759_run32 : Option (Grid 11) := box17503_1_gram759_run32Rows.map Grid.ofRows
private theorem box17503_1_gram759_run32_eq : (box17503_1_gram759_run24.bind (run row17503Orientation.signs 8 0x4293924393a243a242a1a32121a0a9803210)) = box17503_1_gram759_run32 := by decide +kernel

private def box17503_1_gram759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram759_run32.bind (run row17503Orientation.signs 1 0x4293))).map Grid.toRows)
private def box17503_1_gram759_run40 : Option (Grid 11) := box17503_1_gram759_run40Rows.map Grid.ofRows
private theorem box17503_1_gram759_run40_eq : (box17503_1_gram759_run32.bind (run row17503Orientation.signs 1 0x4293)) = box17503_1_gram759_run40 := by decide +kernel

private theorem box17503_1_gram759_run : box17503_1_gram755_right.bind (run row17503Orientation.signs 41 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250431051a850a851a454a140a1a381a041) = box17503_1_gram759_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250431051a850a851a454a140a1a381a041 box17503_1_gram759_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250 box17503_1_gram759_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0 box17503_1_gram759_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1 box17503_1_gram759_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4293924393a243a242a1a32121a0a9803210 box17503_1_gram759_run32_eq (box17503_1_gram759_run40_eq)))))

def box17503_1_gram759 : Tree 11 := .close 41 0x4293924393a243a242a1a32121a0a980321021a4a042429692859543642053a842a1a32142a021a03280a2859381904182a0a2859184605254a1438184a082a0a250431051a850a851a454a140a1a381a041
private theorem box17503_1_gram759_checked : box17503_1_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram755_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram759_run (by decide +kernel)

def box17503_1_gram755 : Tree 11 := .split 3 0x51a4a0818031 1 10 (156200421425244) box17503_1_gram756 box17503_1_gram759
private theorem box17503_1_gram755_checked : box17503_1_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram754_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram755_run box17503_1_gram755_left_eq box17503_1_gram755_right_eq box17503_1_gram756_checked box17503_1_gram759_checked

private def box17503_1_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram754_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram760_run0 : Option (Grid 11) := box17503_1_gram760_run0Rows.map Grid.ofRows
private theorem box17503_1_gram760_run0_eq : (box17503_1_gram754_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram760_run0 := by decide +kernel

private theorem box17503_1_gram760_run : box17503_1_gram754_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram760_run0 :=
  box17503_1_gram760_run0_eq

private def box17503_1_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram760_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram760_left : Option (Grid 11) := box17503_1_gram760_leftRows.map Grid.ofRows
private theorem box17503_1_gram760_left_eq : splitChild? row17503Orientation.signs box17503_1_gram760_run0 0 0 1 10 (156200421425244) false = box17503_1_gram760_left := by decide +kernel

private def box17503_1_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram760_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram760_right : Option (Grid 11) := box17503_1_gram760_rightRows.map Grid.ofRows
private theorem box17503_1_gram760_right_eq : splitChild? row17503Orientation.signs box17503_1_gram760_run0 0 0 1 10 (156200421425244) true = box17503_1_gram760_right := by decide +kernel

private def box17503_1_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram760_left.bind (run row17503Orientation.signs 5 0x91a4a98191a451a4a371))).map Grid.toRows)
private def box17503_1_gram761_run0 : Option (Grid 11) := box17503_1_gram761_run0Rows.map Grid.ofRows
private theorem box17503_1_gram761_run0_eq : (box17503_1_gram760_left.bind (run row17503Orientation.signs 5 0x91a4a98191a451a4a371)) = box17503_1_gram761_run0 := by decide +kernel

private theorem box17503_1_gram761_run : box17503_1_gram760_left.bind (run row17503Orientation.signs 5 0x91a4a98191a451a4a371) = box17503_1_gram761_run0 :=
  box17503_1_gram761_run0_eq

private def box17503_1_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram761_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram761_left : Option (Grid 11) := box17503_1_gram761_leftRows.map Grid.ofRows
private theorem box17503_1_gram761_left_eq : splitChild? row17503Orientation.signs box17503_1_gram761_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram761_left := by decide +kernel

private def box17503_1_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram761_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram761_right : Option (Grid 11) := box17503_1_gram761_rightRows.map Grid.ofRows
private theorem box17503_1_gram761_right_eq : splitChild? row17503Orientation.signs box17503_1_gram761_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram761_right := by decide +kernel

private def box17503_1_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram761_left.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251215053a851a850a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_1_gram762_run0 : Option (Grid 11) := box17503_1_gram762_run0Rows.map Grid.ofRows
private theorem box17503_1_gram762_run0_eq : (box17503_1_gram761_left.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251215053a851a850a891a484a1a981a381a081)) = box17503_1_gram762_run0 := by decide +kernel

private def box17503_1_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram762_run0.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a2512150))).map Grid.toRows)
private def box17503_1_gram762_run8 : Option (Grid 11) := box17503_1_gram762_run8Rows.map Grid.ofRows
private theorem box17503_1_gram762_run8_eq : (box17503_1_gram762_run0.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a2512150)) = box17503_1_gram762_run8 := by decide +kernel

private def box17503_1_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram762_run8.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a985))).map Grid.toRows)
private def box17503_1_gram762_run16 : Option (Grid 11) := box17503_1_gram762_run16Rows.map Grid.ofRows
private theorem box17503_1_gram762_run16_eq : (box17503_1_gram762_run8.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a985)) = box17503_1_gram762_run16 := by decide +kernel

private def box17503_1_gram762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram762_run16.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985))).map Grid.toRows)
private def box17503_1_gram762_run24 : Option (Grid 11) := box17503_1_gram762_run24Rows.map Grid.ofRows
private theorem box17503_1_gram762_run24_eq : (box17503_1_gram762_run16.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985)) = box17503_1_gram762_run24 := by decide +kernel

private def box17503_1_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram762_run24.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a2859285))).map Grid.toRows)
private def box17503_1_gram762_run32 : Option (Grid 11) := box17503_1_gram762_run32Rows.map Grid.ofRows
private theorem box17503_1_gram762_run32_eq : (box17503_1_gram762_run24.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a2859285)) = box17503_1_gram762_run32 := by decide +kernel

private def box17503_1_gram762_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram762_run32.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031))).map Grid.toRows)
private def box17503_1_gram762_run40 : Option (Grid 11) := box17503_1_gram762_run40Rows.map Grid.ofRows
private theorem box17503_1_gram762_run40_eq : (box17503_1_gram762_run32.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a93292a1a981938190819031)) = box17503_1_gram762_run40 := by decide +kernel

private def box17503_1_gram762_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram762_run40.bind (run row17503Orientation.signs 3 0x109393a290a2))).map Grid.toRows)
private def box17503_1_gram762_run48 : Option (Grid 11) := box17503_1_gram762_run48Rows.map Grid.ofRows
private theorem box17503_1_gram762_run48_eq : (box17503_1_gram762_run40.bind (run row17503Orientation.signs 3 0x109393a290a2)) = box17503_1_gram762_run48 := by decide +kernel

private theorem box17503_1_gram762_run : box17503_1_gram761_left.bind (run row17503Orientation.signs 51 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251215053a851a850a891a484a1a981a381a081) = box17503_1_gram762_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251215053a851a850a891a484a1a981a381a081 box17503_1_gram762_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a2512150 box17503_1_gram762_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a985 box17503_1_gram762_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985 box17503_1_gram762_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a2859285 box17503_1_gram762_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x109393a290a2a0929052a93292a1a981938190819031 box17503_1_gram762_run40_eq (box17503_1_gram762_run48_eq))))))

def box17503_1_gram762 : Tree 11 := .close 51 0x109393a290a2a0929052a93292a1a981938190819031a3212130321021a991a8a985a285928591a49543a981938182a021a091a8a985a28591a49543a981938182a091a8a98591a4954354a1a98193814381a251215053a851a850a891a484a1a981a381a081
private theorem box17503_1_gram762_checked : box17503_1_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram761_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram762_run (by decide +kernel)

private def box17503_1_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram761_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381a25153a851a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_1_gram763_run0 : Option (Grid 11) := box17503_1_gram763_run0Rows.map Grid.ofRows
private theorem box17503_1_gram763_run0_eq : (box17503_1_gram761_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381a25153a851a850a8918484a140a1a081)) = box17503_1_gram763_run0 := by decide +kernel

private def box17503_1_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram763_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381))).map Grid.toRows)
private def box17503_1_gram763_run8 : Option (Grid 11) := box17503_1_gram763_run8Rows.map Grid.ofRows
private theorem box17503_1_gram763_run8_eq : (box17503_1_gram763_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381)) = box17503_1_gram763_run8 := by decide +kernel

private def box17503_1_gram763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram763_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a980905221a0a2859285))).map Grid.toRows)
private def box17503_1_gram763_run16 : Option (Grid 11) := box17503_1_gram763_run16Rows.map Grid.ofRows
private theorem box17503_1_gram763_run16_eq : (box17503_1_gram763_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a98191a4a980905221a0a2859285)) = box17503_1_gram763_run16 := by decide +kernel

private def box17503_1_gram763_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram763_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_1_gram763_run24 : Option (Grid 11) := box17503_1_gram763_run24Rows.map Grid.ofRows
private theorem box17503_1_gram763_run24_eq : (box17503_1_gram763_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_1_gram763_run24 := by decide +kernel

private theorem box17503_1_gram763_run : box17503_1_gram761_right.bind (run row17503Orientation.signs 26 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381a25153a851a850a8918484a140a1a081) = box17503_1_gram763_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381a25153a851a850a8918484a140a1a081 box17503_1_gram763_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381 box17503_1_gram763_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a98191a4a980905221a0a2859285 box17503_1_gram763_run16_eq (box17503_1_gram763_run24_eq)))

def box17503_1_gram763 : Tree 11 := .close 26 0x8094905292a1a98191a4a980905221a0a285928582a0a285903182a0954354a193814381a25153a851a850a8918484a140a1a081
private theorem box17503_1_gram763_checked : box17503_1_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram761_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram763_run (by decide +kernel)

def box17503_1_gram761 : Tree 11 := .split 5 0x91a4a98191a451a4a371 8 10 (-78446336151048) box17503_1_gram762 box17503_1_gram763
private theorem box17503_1_gram761_checked : box17503_1_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram760_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram761_run box17503_1_gram761_left_eq box17503_1_gram761_right_eq box17503_1_gram762_checked box17503_1_gram763_checked

private def box17503_1_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram760_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4))).map Grid.toRows)
private def box17503_1_gram764_run0 : Option (Grid 11) := box17503_1_gram764_run0Rows.map Grid.ofRows
private theorem box17503_1_gram764_run0_eq : (box17503_1_gram760_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4)) = box17503_1_gram764_run0 := by decide +kernel

private theorem box17503_1_gram764_run : box17503_1_gram760_right.bind (run row17503Orientation.signs 6 0x91a451a454a1a98191a451a4) = box17503_1_gram764_run0 :=
  box17503_1_gram764_run0_eq

private def box17503_1_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram764_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram764_left : Option (Grid 11) := box17503_1_gram764_leftRows.map Grid.ofRows
private theorem box17503_1_gram764_left_eq : splitChild? row17503Orientation.signs box17503_1_gram764_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram764_left := by decide +kernel

private def box17503_1_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram764_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram764_right : Option (Grid 11) := box17503_1_gram764_rightRows.map Grid.ofRows
private theorem box17503_1_gram764_right_eq : splitChild? row17503Orientation.signs box17503_1_gram764_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram764_right := by decide +kernel

private def box17503_1_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram764_left.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381))).map Grid.toRows)
private def box17503_1_gram765_run0 : Option (Grid 11) := box17503_1_gram765_run0Rows.map Grid.ofRows
private theorem box17503_1_gram765_run0_eq : (box17503_1_gram764_left.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381)) = box17503_1_gram765_run0 := by decide +kernel

private def box17503_1_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram765_run0.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a98193814381))).map Grid.toRows)
private def box17503_1_gram765_run8 : Option (Grid 11) := box17503_1_gram765_run8Rows.map Grid.ofRows
private theorem box17503_1_gram765_run8_eq : (box17503_1_gram765_run0.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a98193814381)) = box17503_1_gram765_run8 := by decide +kernel

private def box17503_1_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram765_run8.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5))).map Grid.toRows)
private def box17503_1_gram765_run16 : Option (Grid 11) := box17503_1_gram765_run16Rows.map Grid.ofRows
private theorem box17503_1_gram765_run16_eq : (box17503_1_gram765_run8.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5)) = box17503_1_gram765_run16 := by decide +kernel

private def box17503_1_gram765_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram765_run16.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a985))).map Grid.toRows)
private def box17503_1_gram765_run24 : Option (Grid 11) := box17503_1_gram765_run24Rows.map Grid.ofRows
private theorem box17503_1_gram765_run24_eq : (box17503_1_gram765_run16.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a985)) = box17503_1_gram765_run24 := by decide +kernel

private def box17503_1_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram765_run24.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a8))).map Grid.toRows)
private def box17503_1_gram765_run32 : Option (Grid 11) := box17503_1_gram765_run32Rows.map Grid.ofRows
private theorem box17503_1_gram765_run32_eq : (box17503_1_gram765_run24.bind (run row17503Orientation.signs 8 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a8)) = box17503_1_gram765_run32 := by decide +kernel

private def box17503_1_gram765_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram765_run32.bind (run row17503Orientation.signs 7 0x3190931091a49052a98193819231))).map Grid.toRows)
private def box17503_1_gram765_run40 : Option (Grid 11) := box17503_1_gram765_run40Rows.map Grid.ofRows
private theorem box17503_1_gram765_run40_eq : (box17503_1_gram765_run32.bind (run row17503Orientation.signs 7 0x3190931091a49052a98193819231)) = box17503_1_gram765_run40 := by decide +kernel

private theorem box17503_1_gram765_run : box17503_1_gram764_left.bind (run row17503Orientation.signs 47 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381) = box17503_1_gram765_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381 box17503_1_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a98193814381 box17503_1_gram765_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5 box17503_1_gram765_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a985 box17503_1_gram765_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a8 box17503_1_gram765_run32_eq (box17503_1_gram765_run40_eq)))))

def box17503_1_gram765 : Tree 11 := .close 47 0x3190931091a49052a98193819231903195a891a8a98591a49381a94195a891a8a98591a49543a98193814381a98591a4954384a19381438191a850a884a5a98591a49543504354a1a9819381438153a891a851a891a484a140a1a981a381
private theorem box17503_1_gram765_checked : box17503_1_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram764_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram765_run (by decide +kernel)

private def box17503_1_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram764_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_1_gram766_run0 : Option (Grid 11) := box17503_1_gram766_run0Rows.map Grid.ofRows
private theorem box17503_1_gram766_run0_eq : (box17503_1_gram764_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_1_gram766_run0 := by decide +kernel

private def box17503_1_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram766_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_1_gram766_run8 : Option (Grid 11) := box17503_1_gram766_run8Rows.map Grid.ofRows
private theorem box17503_1_gram766_run8_eq : (box17503_1_gram766_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_1_gram766_run8 := by decide +kernel

private theorem box17503_1_gram766_run : box17503_1_gram764_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_1_gram766_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a25153a851a884a1a381a081 box17503_1_gram766_run0_eq (box17503_1_gram766_run8_eq)

private def box17503_1_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram766_run8 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram766_left : Option (Grid 11) := box17503_1_gram766_leftRows.map Grid.ofRows
private theorem box17503_1_gram766_left_eq : splitChild? row17503Orientation.signs box17503_1_gram766_run8 0 0 1 8 (132432779278012) false = box17503_1_gram766_left := by decide +kernel

private def box17503_1_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram766_run8 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram766_right : Option (Grid 11) := box17503_1_gram766_rightRows.map Grid.ofRows
private theorem box17503_1_gram766_right_eq : splitChild? row17503Orientation.signs box17503_1_gram766_run8 0 0 1 8 (132432779278012) true = box17503_1_gram766_right := by decide +kernel

private def box17503_1_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram766_left.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a94395439381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram767_run0 : Option (Grid 11) := box17503_1_gram767_run0Rows.map Grid.ofRows
private theorem box17503_1_gram767_run0_eq : (box17503_1_gram766_left.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a94395439381438182a053a8918484a1a381a0818031)) = box17503_1_gram767_run0 := by decide +kernel

private def box17503_1_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram767_run0.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a94395439381))).map Grid.toRows)
private def box17503_1_gram767_run8 : Option (Grid 11) := box17503_1_gram767_run8Rows.map Grid.ofRows
private theorem box17503_1_gram767_run8_eq : (box17503_1_gram767_run0.bind (run row17503Orientation.signs 8 0x82a9a298a985a2859285a94395439381)) = box17503_1_gram767_run8 := by decide +kernel

private theorem box17503_1_gram767_run : box17503_1_gram766_left.bind (run row17503Orientation.signs 16 0x82a9a298a985a2859285a94395439381438182a053a8918484a1a381a0818031) = box17503_1_gram767_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a9a298a985a2859285a94395439381438182a053a8918484a1a381a0818031 box17503_1_gram767_run0_eq (box17503_1_gram767_run8_eq)

def box17503_1_gram767 : Tree 11 := .close 16 0x82a9a298a985a2859285a94395439381438182a053a8918484a1a381a0818031
private theorem box17503_1_gram767_checked : box17503_1_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram766_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram767_run (by decide +kernel)

private def box17503_1_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram766_right.bind (run row17503Orientation.signs 8 0x8094905292a14081213032a995a893a891a850a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram768_run0 : Option (Grid 11) := box17503_1_gram768_run0Rows.map Grid.ofRows
private theorem box17503_1_gram768_run0_eq : (box17503_1_gram766_right.bind (run row17503Orientation.signs 8 0x8094905292a14081213032a995a893a891a850a8a985a943954384a1a981a38193814381a0818031)) = box17503_1_gram768_run0 := by decide +kernel

private def box17503_1_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram768_run0.bind (run row17503Orientation.signs 8 0x8094905292a14081213032a995a893a891a850a8a985a943))).map Grid.toRows)
private def box17503_1_gram768_run8 : Option (Grid 11) := box17503_1_gram768_run8Rows.map Grid.ofRows
private theorem box17503_1_gram768_run8_eq : (box17503_1_gram768_run0.bind (run row17503Orientation.signs 8 0x8094905292a14081213032a995a893a891a850a8a985a943)) = box17503_1_gram768_run8 := by decide +kernel

private def box17503_1_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram768_run8.bind (run row17503Orientation.signs 4 0x8094905292a14081))).map Grid.toRows)
private def box17503_1_gram768_run16 : Option (Grid 11) := box17503_1_gram768_run16Rows.map Grid.ofRows
private theorem box17503_1_gram768_run16_eq : (box17503_1_gram768_run8.bind (run row17503Orientation.signs 4 0x8094905292a14081)) = box17503_1_gram768_run16 := by decide +kernel

private theorem box17503_1_gram768_run : box17503_1_gram766_right.bind (run row17503Orientation.signs 20 0x8094905292a14081213032a995a893a891a850a8a985a943954384a1a981a38193814381a0818031) = box17503_1_gram768_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292a14081213032a995a893a891a850a8a985a943954384a1a981a38193814381a0818031 box17503_1_gram768_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a14081213032a995a893a891a850a8a985a943 box17503_1_gram768_run8_eq (box17503_1_gram768_run16_eq))

def box17503_1_gram768 : Tree 11 := .close 20 0x8094905292a14081213032a995a893a891a850a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_1_gram768_checked : box17503_1_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram766_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram768_run (by decide +kernel)

def box17503_1_gram766 : Tree 11 := .split 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (132432779278012) box17503_1_gram767 box17503_1_gram768
private theorem box17503_1_gram766_checked : box17503_1_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram764_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram766_run box17503_1_gram766_left_eq box17503_1_gram766_right_eq box17503_1_gram767_checked box17503_1_gram768_checked

def box17503_1_gram764 : Tree 11 := .split 6 0x91a451a454a1a98191a451a4 8 10 (-78446336151048) box17503_1_gram765 box17503_1_gram766
private theorem box17503_1_gram764_checked : box17503_1_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram760_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram764_run box17503_1_gram764_left_eq box17503_1_gram764_right_eq box17503_1_gram765_checked box17503_1_gram766_checked

def box17503_1_gram760 : Tree 11 := .split 1 0x8031 1 10 (156200421425244) box17503_1_gram761 box17503_1_gram764
private theorem box17503_1_gram760_checked : box17503_1_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram754_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram760_run box17503_1_gram760_left_eq box17503_1_gram760_right_eq box17503_1_gram761_checked box17503_1_gram764_checked

def box17503_1_gram754 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram755 box17503_1_gram760
private theorem box17503_1_gram754_checked : box17503_1_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram753_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram754_run box17503_1_gram754_left_eq box17503_1_gram754_right_eq box17503_1_gram755_checked box17503_1_gram760_checked

private theorem box17503_1_gram769_run : box17503_1_gram753_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram753_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram753_right

private def box17503_1_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram753_right 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram769_left : Option (Grid 11) := box17503_1_gram769_leftRows.map Grid.ofRows
private theorem box17503_1_gram769_left_eq : splitChild? row17503Orientation.signs box17503_1_gram753_right 0 0 1 8 (119903842321146) false = box17503_1_gram769_left := by decide +kernel

private def box17503_1_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram753_right 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram769_right : Option (Grid 11) := box17503_1_gram769_rightRows.map Grid.ofRows
private theorem box17503_1_gram769_right_eq : splitChild? row17503Orientation.signs box17503_1_gram753_right 0 0 1 8 (119903842321146) true = box17503_1_gram769_right := by decide +kernel

private def box17503_1_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram769_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031))).map Grid.toRows)
private def box17503_1_gram770_run0 : Option (Grid 11) := box17503_1_gram770_run0Rows.map Grid.ofRows
private theorem box17503_1_gram770_run0_eq : (box17503_1_gram769_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031)) = box17503_1_gram770_run0 := by decide +kernel

private theorem box17503_1_gram770_run : box17503_1_gram769_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031) = box17503_1_gram770_run0 :=
  box17503_1_gram770_run0_eq

private def box17503_1_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram770_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram770_left : Option (Grid 11) := box17503_1_gram770_leftRows.map Grid.ofRows
private theorem box17503_1_gram770_left_eq : splitChild? row17503Orientation.signs box17503_1_gram770_run0 0 0 1 10 (156200421425244) false = box17503_1_gram770_left := by decide +kernel

private def box17503_1_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram770_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram770_right : Option (Grid 11) := box17503_1_gram770_rightRows.map Grid.ofRows
private theorem box17503_1_gram770_right_eq : splitChild? row17503Orientation.signs box17503_1_gram770_run0 0 0 1 10 (156200421425244) true = box17503_1_gram770_right := by decide +kernel

private def box17503_1_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram770_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0))).map Grid.toRows)
private def box17503_1_gram771_run0 : Option (Grid 11) := box17503_1_gram771_run0Rows.map Grid.ofRows
private theorem box17503_1_gram771_run0_eq : (box17503_1_gram770_left.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0)) = box17503_1_gram771_run0 := by decide +kernel

private def box17503_1_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram771_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a28591849084938184a0))).map Grid.toRows)
private def box17503_1_gram771_run8 : Option (Grid 11) := box17503_1_gram771_run8Rows.map Grid.ofRows
private theorem box17503_1_gram771_run8_eq : (box17503_1_gram771_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a28591849084938184a0)) = box17503_1_gram771_run8 := by decide +kernel

private def box17503_1_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram771_run8.bind (run row17503Orientation.signs 2 0x90529231))).map Grid.toRows)
private def box17503_1_gram771_run16 : Option (Grid 11) := box17503_1_gram771_run16Rows.map Grid.ofRows
private theorem box17503_1_gram771_run16_eq : (box17503_1_gram771_run8.bind (run row17503Orientation.signs 2 0x90529231)) = box17503_1_gram771_run16 := by decide +kernel

private theorem box17503_1_gram771_run : box17503_1_gram770_left.bind (run row17503Orientation.signs 18 0x9052923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0) = box17503_1_gram771_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9052923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0 box17503_1_gram771_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9052923132a021a09580a28591849084938184a0 box17503_1_gram771_run8_eq (box17503_1_gram771_run16_eq))

def box17503_1_gram771 : Tree 11 := .close 18 0x9052923132a021a09580a28591849084938184a082a0a250a31050a8918440a1a08184a0
private theorem box17503_1_gram771_checked : box17503_1_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram770_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram771_run (by decide +kernel)

private def box17503_1_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram770_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a4918440a1a341a04184a0))).map Grid.toRows)
private def box17503_1_gram772_run0 : Option (Grid 11) := box17503_1_gram772_run0Rows.map Grid.ofRows
private theorem box17503_1_gram772_run0_eq : (box17503_1_gram770_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a4918440a1a341a04184a0)) = box17503_1_gram772_run0 := by decide +kernel

private def box17503_1_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram772_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a310431053a8))).map Grid.toRows)
private def box17503_1_gram772_run8 : Option (Grid 11) := box17503_1_gram772_run8Rows.map Grid.ofRows
private theorem box17503_1_gram772_run8_eq : (box17503_1_gram772_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a285954354a1938182a0a250a310431053a8)) = box17503_1_gram772_run8 := by decide +kernel

private def box17503_1_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram772_run8.bind (run row17503Orientation.signs 6 0x80949052923132a021a0a285))).map Grid.toRows)
private def box17503_1_gram772_run16 : Option (Grid 11) := box17503_1_gram772_run16Rows.map Grid.ofRows
private theorem box17503_1_gram772_run16_eq : (box17503_1_gram772_run8.bind (run row17503Orientation.signs 6 0x80949052923132a021a0a285)) = box17503_1_gram772_run16 := by decide +kernel

private theorem box17503_1_gram772_run : box17503_1_gram770_right.bind (run row17503Orientation.signs 22 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a4918440a1a341a04184a0) = box17503_1_gram772_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a4918440a1a341a04184a0 box17503_1_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80949052923132a021a0a285954354a1938182a0a250a310431053a8 box17503_1_gram772_run8_eq (box17503_1_gram772_run16_eq))

def box17503_1_gram772 : Tree 11 := .close 22 0x80949052923132a021a0a285954354a1938182a0a250a310431053a851a850a851a4918440a1a341a04184a0
private theorem box17503_1_gram772_checked : box17503_1_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram770_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram772_run (by decide +kernel)

def box17503_1_gram770 : Tree 11 := .split 4 0x904140a1a0818031 1 10 (156200421425244) box17503_1_gram771 box17503_1_gram772
private theorem box17503_1_gram770_checked : box17503_1_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram769_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram770_run box17503_1_gram770_left_eq box17503_1_gram770_right_eq box17503_1_gram771_checked box17503_1_gram772_checked

private def box17503_1_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram769_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_1_gram773_run0 : Option (Grid 11) := box17503_1_gram773_run0Rows.map Grid.ofRows
private theorem box17503_1_gram773_run0_eq : (box17503_1_gram769_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_1_gram773_run0 := by decide +kernel

private theorem box17503_1_gram773_run : box17503_1_gram769_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_1_gram773_run0 :=
  box17503_1_gram773_run0_eq

private def box17503_1_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram773_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram773_left : Option (Grid 11) := box17503_1_gram773_leftRows.map Grid.ofRows
private theorem box17503_1_gram773_left_eq : splitChild? row17503Orientation.signs box17503_1_gram773_run0 0 0 1 10 (156200421425244) false = box17503_1_gram773_left := by decide +kernel

private def box17503_1_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram773_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram773_right : Option (Grid 11) := box17503_1_gram773_rightRows.map Grid.ofRows
private theorem box17503_1_gram773_right_eq : splitChild? row17503Orientation.signs box17503_1_gram773_run0 0 0 1 10 (156200421425244) true = box17503_1_gram773_right := by decide +kernel

private def box17503_1_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram773_left.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a851a850a851a4918484a140a1a081a371))).map Grid.toRows)
private def box17503_1_gram774_run0 : Option (Grid 11) := box17503_1_gram774_run0Rows.map Grid.ofRows
private theorem box17503_1_gram774_run0_eq : (box17503_1_gram773_left.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a851a850a851a4918484a140a1a081a371)) = box17503_1_gram774_run0 := by decide +kernel

private def box17503_1_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram774_run0.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a8))).map Grid.toRows)
private def box17503_1_gram774_run8 : Option (Grid 11) := box17503_1_gram774_run8Rows.map Grid.ofRows
private theorem box17503_1_gram774_run8_eq : (box17503_1_gram774_run0.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a8)) = box17503_1_gram774_run8 := by decide +kernel

private def box17503_1_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram774_run8.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a0))).map Grid.toRows)
private def box17503_1_gram774_run16 : Option (Grid 11) := box17503_1_gram774_run16Rows.map Grid.ofRows
private theorem box17503_1_gram774_run16_eq : (box17503_1_gram774_run8.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a0)) = box17503_1_gram774_run16 := by decide +kernel

private def box17503_1_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram774_run16.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a0))).map Grid.toRows)
private def box17503_1_gram774_run24 : Option (Grid 11) := box17503_1_gram774_run24Rows.map Grid.ofRows
private theorem box17503_1_gram774_run24_eq : (box17503_1_gram774_run16.bind (run row17503Orientation.signs 8 0xa140409890a4906260329231321091a421a4a98242a182a0)) = box17503_1_gram774_run24 := by decide +kernel

private def box17503_1_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram774_run24.bind (run row17503Orientation.signs 4 0xa140409890a49062))).map Grid.toRows)
private def box17503_1_gram774_run32 : Option (Grid 11) := box17503_1_gram774_run32Rows.map Grid.ofRows
private theorem box17503_1_gram774_run32_eq : (box17503_1_gram774_run24.bind (run row17503Orientation.signs 4 0xa140409890a49062)) = box17503_1_gram774_run32 := by decide +kernel

private theorem box17503_1_gram774_run : box17503_1_gram773_left.bind (run row17503Orientation.signs 36 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a851a850a851a4918484a140a1a081a371) = box17503_1_gram774_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a851a850a851a4918484a140a1a081a371 box17503_1_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a8 box17503_1_gram774_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a0 box17503_1_gram774_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa140409890a4906260329231321091a421a4a98242a182a0 box17503_1_gram774_run24_eq (box17503_1_gram774_run32_eq))))

def box17503_1_gram774 : Tree 11 := .close 36 0xa140409890a4906260329231321091a421a4a98242a182a042a021a04298a285928582a0a28582a09543605254a1a98193814381a25153a851a850a851a4918484a140a1a081a371
private theorem box17503_1_gram774_checked : box17503_1_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram774_run (by decide +kernel)

private def box17503_1_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram773_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a251904151a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_1_gram775_run0 : Option (Grid 11) := box17503_1_gram775_run0Rows.map Grid.ofRows
private theorem box17503_1_gram775_run0_eq : (box17503_1_gram773_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a251904151a851a4918484a140a1a041)) = box17503_1_gram775_run0 := by decide +kernel

private def box17503_1_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram775_run0.bind (run row17503Orientation.signs 3 0x82a0a28582a0))).map Grid.toRows)
private def box17503_1_gram775_run8 : Option (Grid 11) := box17503_1_gram775_run8Rows.map Grid.ofRows
private theorem box17503_1_gram775_run8_eq : (box17503_1_gram775_run0.bind (run row17503Orientation.signs 3 0x82a0a28582a0)) = box17503_1_gram775_run8 := by decide +kernel

private theorem box17503_1_gram775_run : box17503_1_gram773_right.bind (run row17503Orientation.signs 11 0x82a0a28582a0a251904151a851a4918484a140a1a041) = box17503_1_gram775_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a0a28582a0a251904151a851a4918484a140a1a041 box17503_1_gram775_run0_eq (box17503_1_gram775_run8_eq)

private def box17503_1_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram775_run8 0 0 8 10 (-52528307726316) false).map Grid.toRows)
private def box17503_1_gram775_left : Option (Grid 11) := box17503_1_gram775_leftRows.map Grid.ofRows
private theorem box17503_1_gram775_left_eq : splitChild? row17503Orientation.signs box17503_1_gram775_run8 0 0 8 10 (-52528307726316) false = box17503_1_gram775_left := by decide +kernel

private def box17503_1_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram775_run8 0 0 8 10 (-52528307726316) true).map Grid.toRows)
private def box17503_1_gram775_right : Option (Grid 11) := box17503_1_gram775_rightRows.map Grid.ofRows
private theorem box17503_1_gram775_right_eq : splitChild? row17503Orientation.signs box17503_1_gram775_run8 0 0 8 10 (-52528307726316) true = box17503_1_gram775_right := by decide +kernel

private def box17503_1_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram775_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a381))).map Grid.toRows)
private def box17503_1_gram776_run0 : Option (Grid 11) := box17503_1_gram776_run0Rows.map Grid.ofRows
private theorem box17503_1_gram776_run0_eq : (box17503_1_gram775_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a381)) = box17503_1_gram776_run0 := by decide +kernel

private theorem box17503_1_gram776_run : box17503_1_gram775_left.bind (run row17503Orientation.signs 4 0x54a153a851a8a381) = box17503_1_gram776_run0 :=
  box17503_1_gram776_run0_eq

private def box17503_1_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram776_run0 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram776_left : Option (Grid 11) := box17503_1_gram776_leftRows.map Grid.ofRows
private theorem box17503_1_gram776_left_eq : splitChild? row17503Orientation.signs box17503_1_gram776_run0 0 0 1 8 (132432779278012) false = box17503_1_gram776_left := by decide +kernel

private def box17503_1_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram776_run0 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram776_right : Option (Grid 11) := box17503_1_gram776_rightRows.map Grid.ofRows
private theorem box17503_1_gram776_right_eq : splitChild? row17503Orientation.signs box17503_1_gram776_run0 0 0 1 8 (132432779278012) true = box17503_1_gram776_right := by decide +kernel

private def box17503_1_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram776_left.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a1938143818031))).map Grid.toRows)
private def box17503_1_gram777_run0 : Option (Grid 11) := box17503_1_gram777_run0Rows.map Grid.ofRows
private theorem box17503_1_gram777_run0_eq : (box17503_1_gram776_left.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a1938143818031)) = box17503_1_gram777_run0 := by decide +kernel

private def box17503_1_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram777_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_1_gram777_run8 : Option (Grid 11) := box17503_1_gram777_run8Rows.map Grid.ofRows
private theorem box17503_1_gram777_run8_eq : (box17503_1_gram777_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_1_gram777_run8 := by decide +kernel

private theorem box17503_1_gram777_run : box17503_1_gram776_left.bind (run row17503Orientation.signs 10 0x80949052408150a89285954384a1938143818031) = box17503_1_gram777_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x80949052408150a89285954384a1938143818031 box17503_1_gram777_run0_eq (box17503_1_gram777_run8_eq)

def box17503_1_gram777 : Tree 11 := .close 10 0x80949052408150a89285954384a1938143818031
private theorem box17503_1_gram777_checked : box17503_1_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram776_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram777_run (by decide +kernel)

private def box17503_1_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram776_right.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a1938143818031))).map Grid.toRows)
private def box17503_1_gram778_run0 : Option (Grid 11) := box17503_1_gram778_run0Rows.map Grid.ofRows
private theorem box17503_1_gram778_run0_eq : (box17503_1_gram776_right.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a1938143818031)) = box17503_1_gram778_run0 := by decide +kernel

private def box17503_1_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram778_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_1_gram778_run8 : Option (Grid 11) := box17503_1_gram778_run8Rows.map Grid.ofRows
private theorem box17503_1_gram778_run8_eq : (box17503_1_gram778_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_1_gram778_run8 := by decide +kernel

private theorem box17503_1_gram778_run : box17503_1_gram776_right.bind (run row17503Orientation.signs 10 0x80949052408150a89285954384a1938143818031) = box17503_1_gram778_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x80949052408150a89285954384a1938143818031 box17503_1_gram778_run0_eq (box17503_1_gram778_run8_eq)

def box17503_1_gram778 : Tree 11 := .close 10 0x80949052408150a89285954384a1938143818031
private theorem box17503_1_gram778_checked : box17503_1_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram776_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram778_run (by decide +kernel)

def box17503_1_gram776 : Tree 11 := .split 4 0x54a153a851a8a381 1 8 (132432779278012) box17503_1_gram777 box17503_1_gram778
private theorem box17503_1_gram776_checked : box17503_1_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram775_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram776_run box17503_1_gram776_left_eq box17503_1_gram776_right_eq box17503_1_gram777_checked box17503_1_gram778_checked

private def box17503_1_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram775_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram779_run0 : Option (Grid 11) := box17503_1_gram779_run0Rows.map Grid.ofRows
private theorem box17503_1_gram779_run0_eq : (box17503_1_gram775_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a381a081)) = box17503_1_gram779_run0 := by decide +kernel

private def box17503_1_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram779_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a8))).map Grid.toRows)
private def box17503_1_gram779_run8 : Option (Grid 11) := box17503_1_gram779_run8Rows.map Grid.ofRows
private theorem box17503_1_gram779_run8_eq : (box17503_1_gram779_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a8)) = box17503_1_gram779_run8 := by decide +kernel

private def box17503_1_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram779_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_1_gram779_run16 : Option (Grid 11) := box17503_1_gram779_run16Rows.map Grid.ofRows
private theorem box17503_1_gram779_run16_eq : (box17503_1_gram779_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_1_gram779_run16 := by decide +kernel

private theorem box17503_1_gram779_run : box17503_1_gram775_right.bind (run row17503Orientation.signs 17 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a381a081) = box17503_1_gram779_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a381a081 box17503_1_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a19381438182a053a8 box17503_1_gram779_run8_eq (box17503_1_gram779_run16_eq))

def box17503_1_gram779 : Tree 11 := .close 17 0x809490529285954354a19381438182a053a851a850a8a285918484a140a1a381a081
private theorem box17503_1_gram779_checked : box17503_1_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram775_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram779_run (by decide +kernel)

def box17503_1_gram775 : Tree 11 := .split 11 0x82a0a28582a0a251904151a851a4918484a140a1a041 8 10 (-52528307726316) box17503_1_gram776 box17503_1_gram779
private theorem box17503_1_gram775_checked : box17503_1_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram773_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram775_run box17503_1_gram775_left_eq box17503_1_gram775_right_eq box17503_1_gram776_checked box17503_1_gram779_checked

def box17503_1_gram773 : Tree 11 := .split 2 0xa0818031 1 10 (156200421425244) box17503_1_gram774 box17503_1_gram775
private theorem box17503_1_gram773_checked : box17503_1_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram769_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram773_run box17503_1_gram773_left_eq box17503_1_gram773_right_eq box17503_1_gram774_checked box17503_1_gram775_checked

def box17503_1_gram769 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram770 box17503_1_gram773
private theorem box17503_1_gram769_checked : box17503_1_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram753_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram769_run box17503_1_gram769_left_eq box17503_1_gram769_right_eq box17503_1_gram770_checked box17503_1_gram773_checked

def box17503_1_gram753 : Tree 11 := .split 0 0x0 8 10 (-65487321938682) box17503_1_gram754 box17503_1_gram769
theorem box17503_1_gram753_checked : box17503_1_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram752_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram753_run box17503_1_gram753_left_eq box17503_1_gram753_right_eq box17503_1_gram754_checked box17503_1_gram769_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
