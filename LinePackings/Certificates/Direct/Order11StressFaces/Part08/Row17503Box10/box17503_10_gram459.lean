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
private theorem box17503_10_gram459_run : box17503_10_gram458_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram458_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram458_left

private def box17503_10_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram458_left 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram459_left : Option (Grid 11) := box17503_10_gram459_leftRows.map Grid.ofRows
private theorem box17503_10_gram459_left_eq : splitChild? row17503Orientation.signs box17503_10_gram458_left 0 0 8 10 (-73693011649734) false = box17503_10_gram459_left := by decide +kernel

private def box17503_10_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram458_left 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram459_right : Option (Grid 11) := box17503_10_gram459_rightRows.map Grid.ofRows
private theorem box17503_10_gram459_right_eq : splitChild? row17503Orientation.signs box17503_10_gram458_left 0 0 8 10 (-73693011649734) true = box17503_10_gram459_right := by decide +kernel

private theorem box17503_10_gram460_run : box17503_10_gram459_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram459_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram459_left

private def box17503_10_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram459_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram460_left : Option (Grid 11) := box17503_10_gram460_leftRows.map Grid.ofRows
private theorem box17503_10_gram460_left_eq : splitChild? row17503Orientation.signs box17503_10_gram459_left 0 0 1 8 (174642295447019) false = box17503_10_gram460_left := by decide +kernel

private def box17503_10_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram459_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram460_right : Option (Grid 11) := box17503_10_gram460_rightRows.map Grid.ofRows
private theorem box17503_10_gram460_right_eq : splitChild? row17503Orientation.signs box17503_10_gram459_left 0 0 1 8 (174642295447019) true = box17503_10_gram460_right := by decide +kernel

private def box17503_10_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram460_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a154a151a85183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_10_gram461_run0 : Option (Grid 11) := box17503_10_gram461_run0Rows.map Grid.ofRows
private theorem box17503_10_gram461_run0_eq : (box17503_10_gram460_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a154a151a85183a08153a8a083a3818031)) = box17503_10_gram461_run0 := by decide +kernel

private def box17503_10_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram461_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a1))).map Grid.toRows)
private def box17503_10_gram461_run8 : Option (Grid 11) := box17503_10_gram461_run8Rows.map Grid.ofRows
private theorem box17503_10_gram461_run8_eq : (box17503_10_gram461_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a1)) = box17503_10_gram461_run8 := by decide +kernel

private def box17503_10_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram461_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a1))).map Grid.toRows)
private def box17503_10_gram461_run16 : Option (Grid 11) := box17503_10_gram461_run16Rows.map Grid.ofRows
private theorem box17503_10_gram461_run16_eq : (box17503_10_gram461_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a1)) = box17503_10_gram461_run16 := by decide +kernel

private def box17503_10_gram461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram461_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781))).map Grid.toRows)
private def box17503_10_gram461_run24 : Option (Grid 11) := box17503_10_gram461_run24Rows.map Grid.ofRows
private theorem box17503_10_gram461_run24_eq : (box17503_10_gram461_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781)) = box17503_10_gram461_run24 := by decide +kernel

private def box17503_10_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram461_run24.bind (run row17503Orientation.signs 7 0xa94292a142a1a251a92121a021a9))).map Grid.toRows)
private def box17503_10_gram461_run32 : Option (Grid 11) := box17503_10_gram461_run32Rows.map Grid.ofRows
private theorem box17503_10_gram461_run32_eq : (box17503_10_gram461_run24.bind (run row17503Orientation.signs 7 0xa94292a142a1a251a92121a021a9)) = box17503_10_gram461_run32 := by decide +kernel

private theorem box17503_10_gram461_run : box17503_10_gram460_left.bind (run row17503Orientation.signs 39 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a154a151a85183a08153a8a083a3818031) = box17503_10_gram461_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a154a151a85183a08153a8a083a3818031 box17503_10_gram461_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a1 box17503_10_gram461_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a1 box17503_10_gram461_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781 box17503_10_gram461_run24_eq (box17503_10_gram461_run32_eq))))

def box17503_10_gram461 : Tree 11 := .close 39 0xa94292a142a1a251a92121a021a9518742969276a2857285a97475a19781425182a021a05187a0879183708387a174a193817451a25171a8518787a575a154a151a85183a08153a8a083a3818031
private theorem box17503_10_gram461_checked : box17503_10_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram460_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram461_run (by decide +kernel)

private def box17503_10_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram460_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031))).map Grid.toRows)
private def box17503_10_gram462_run0 : Option (Grid 11) := box17503_10_gram462_run0Rows.map Grid.ofRows
private theorem box17503_10_gram462_run0_eq : (box17503_10_gram460_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031)) = box17503_10_gram462_run0 := by decide +kernel

private theorem box17503_10_gram462_run : box17503_10_gram460_right.bind (run row17503Orientation.signs 5 0x4031438184a184318031) = box17503_10_gram462_run0 :=
  box17503_10_gram462_run0_eq

private def box17503_10_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram462_run0 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram462_left : Option (Grid 11) := box17503_10_gram462_leftRows.map Grid.ofRows
private theorem box17503_10_gram462_left_eq : splitChild? row17503Orientation.signs box17503_10_gram462_run0 0 0 1 10 (61167687849076) false = box17503_10_gram462_left := by decide +kernel

private def box17503_10_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram462_run0 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram462_right : Option (Grid 11) := box17503_10_gram462_rightRows.map Grid.ofRows
private theorem box17503_10_gram462_right_eq : splitChild? row17503Orientation.signs box17503_10_gram462_run0 0 0 1 10 (61167687849076) true = box17503_10_gram462_right := by decide +kernel

private def box17503_10_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram462_left.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a041))).map Grid.toRows)
private def box17503_10_gram463_run0 : Option (Grid 11) := box17503_10_gram463_run0Rows.map Grid.ofRows
private theorem box17503_10_gram463_run0_eq : (box17503_10_gram462_left.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a041)) = box17503_10_gram463_run0 := by decide +kernel

private theorem box17503_10_gram463_run : box17503_10_gram462_left.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a041) = box17503_10_gram463_run0 :=
  box17503_10_gram463_run0_eq

private def box17503_10_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram463_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram463_left : Option (Grid 11) := box17503_10_gram463_leftRows.map Grid.ofRows
private theorem box17503_10_gram463_left_eq : splitChild? row17503Orientation.signs box17503_10_gram463_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram463_left := by decide +kernel

private def box17503_10_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram463_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram463_right : Option (Grid 11) := box17503_10_gram463_rightRows.map Grid.ofRows
private theorem box17503_10_gram463_right_eq : splitChild? row17503Orientation.signs box17503_10_gram463_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram463_right := by decide +kernel

private def box17503_10_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram463_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram464_run0 : Option (Grid 11) := box17503_10_gram464_run0Rows.map Grid.ofRows
private theorem box17503_10_gram464_run0_eq : (box17503_10_gram463_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081)) = box17503_10_gram464_run0 := by decide +kernel

private def box17503_10_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram464_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1))).map Grid.toRows)
private def box17503_10_gram464_run8 : Option (Grid 11) := box17503_10_gram464_run8Rows.map Grid.ofRows
private theorem box17503_10_gram464_run8_eq : (box17503_10_gram464_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1)) = box17503_10_gram464_run8 := by decide +kernel

private def box17503_10_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram464_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451))).map Grid.toRows)
private def box17503_10_gram464_run16 : Option (Grid 11) := box17503_10_gram464_run16Rows.map Grid.ofRows
private theorem box17503_10_gram464_run16_eq : (box17503_10_gram464_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451)) = box17503_10_gram464_run16 := by decide +kernel

private def box17503_10_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram464_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a0))).map Grid.toRows)
private def box17503_10_gram464_run24 : Option (Grid 11) := box17503_10_gram464_run24Rows.map Grid.ofRows
private theorem box17503_10_gram464_run24_eq : (box17503_10_gram464_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a0a28591a2a25182a021a0)) = box17503_10_gram464_run24 := by decide +kernel

private def box17503_10_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram464_run24.bind (run row17503Orientation.signs 4 0x976297a192a17251))).map Grid.toRows)
private def box17503_10_gram464_run32 : Option (Grid 11) := box17503_10_gram464_run32Rows.map Grid.ofRows
private theorem box17503_10_gram464_run32_eq : (box17503_10_gram464_run24.bind (run row17503Orientation.signs 4 0x976297a192a17251)) = box17503_10_gram464_run32 := by decide +kernel

private theorem box17503_10_gram464_run : box17503_10_gram463_left.bind (run row17503Orientation.signs 36 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081) = box17503_10_gram464_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081 box17503_10_gram464_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1 box17503_10_gram464_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451 box17503_10_gram464_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a17251a941a92121a0a28591a2a25182a021a0 box17503_10_gram464_run24_eq (box17503_10_gram464_run32_eq))))

def box17503_10_gram464 : Tree 11 := .close 36 0x976297a192a17251a941a92121a0a28591a2a25182a021a09276a285725182a021a097a474a17451a25121a05187a087708387a175a154a1a25151a8a984918487a384a1a381a081
private theorem box17503_10_gram464_checked : box17503_10_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram463_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram464_run (by decide +kernel)

private def box17503_10_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram463_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a25171a851a89384918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram465_run0 : Option (Grid 11) := box17503_10_gram465_run0Rows.map Grid.ofRows
private theorem box17503_10_gram465_run0_eq : (box17503_10_gram463_right.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a25171a851a89384918487a384a1a381a081)) = box17503_10_gram465_run0 := by decide +kernel

private def box17503_10_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram465_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a251))).map Grid.toRows)
private def box17503_10_gram465_run8 : Option (Grid 11) := box17503_10_gram465_run8Rows.map Grid.ofRows
private theorem box17503_10_gram465_run8_eq : (box17503_10_gram465_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a251)) = box17503_10_gram465_run8 := by decide +kernel

private def box17503_10_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram465_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a8))).map Grid.toRows)
private def box17503_10_gram465_run16 : Option (Grid 11) := box17503_10_gram465_run16Rows.map Grid.ofRows
private theorem box17503_10_gram465_run16_eq : (box17503_10_gram465_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a8)) = box17503_10_gram465_run16 := by decide +kernel

private def box17503_10_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram465_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a1))).map Grid.toRows)
private def box17503_10_gram465_run24 : Option (Grid 11) := box17503_10_gram465_run24Rows.map Grid.ofRows
private theorem box17503_10_gram465_run24_eq : (box17503_10_gram465_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a92121a0512021a9518750879276a97475a1)) = box17503_10_gram465_run24 := by decide +kernel

private def box17503_10_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram465_run24.bind (run row17503Orientation.signs 4 0x92a1a291a251a921))).map Grid.toRows)
private def box17503_10_gram465_run32 : Option (Grid 11) := box17503_10_gram465_run32Rows.map Grid.ofRows
private theorem box17503_10_gram465_run32_eq : (box17503_10_gram465_run24.bind (run row17503Orientation.signs 4 0x92a1a291a251a921)) = box17503_10_gram465_run32 := by decide +kernel

private theorem box17503_10_gram465_run : box17503_10_gram463_right.bind (run row17503Orientation.signs 36 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a25171a851a89384918487a384a1a381a081) = box17503_10_gram465_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a25171a851a89384918487a384a1a381a081 box17503_10_gram465_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a251 box17503_10_gram465_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a8 box17503_10_gram465_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a291a251a92121a0512021a9518750879276a97475a1 box17503_10_gram465_run24_eq (box17503_10_gram465_run32_eq))))

def box17503_10_gram465 : Tree 11 := .close 36 0x92a1a291a251a92121a0512021a9518750879276a97475a174a197817451a251725121a075a871a85187a0879183708387a175a154a1a25171a851a89384918487a384a1a381a081
private theorem box17503_10_gram465_checked : box17503_10_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram463_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram465_run (by decide +kernel)

def box17503_10_gram463 : Tree 11 := .split 6 0x5183438153a884a1a381a041 8 10 (-86218335450391) box17503_10_gram464 box17503_10_gram465
private theorem box17503_10_gram463_checked : box17503_10_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram462_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram463_run box17503_10_gram463_left_eq box17503_10_gram463_right_eq box17503_10_gram464_checked box17503_10_gram465_checked

private def box17503_10_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram462_right.bind (run row17503Orientation.signs 3 0xa083a381a371))).map Grid.toRows)
private def box17503_10_gram466_run0 : Option (Grid 11) := box17503_10_gram466_run0Rows.map Grid.ofRows
private theorem box17503_10_gram466_run0_eq : (box17503_10_gram462_right.bind (run row17503Orientation.signs 3 0xa083a381a371)) = box17503_10_gram466_run0 := by decide +kernel

private theorem box17503_10_gram466_run : box17503_10_gram462_right.bind (run row17503Orientation.signs 3 0xa083a381a371) = box17503_10_gram466_run0 :=
  box17503_10_gram466_run0_eq

private def box17503_10_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram466_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram466_left : Option (Grid 11) := box17503_10_gram466_leftRows.map Grid.ofRows
private theorem box17503_10_gram466_left_eq : splitChild? row17503Orientation.signs box17503_10_gram466_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram466_left := by decide +kernel

private def box17503_10_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram466_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram466_right : Option (Grid 11) := box17503_10_gram466_rightRows.map Grid.ofRows
private theorem box17503_10_gram466_right_eq : splitChild? row17503Orientation.signs box17503_10_gram466_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram466_right := by decide +kernel

private def box17503_10_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram466_left.bind (run row17503Orientation.signs 8 0x87a187a582a575a1a25151a8518353a884a1))).map Grid.toRows)
private def box17503_10_gram467_run0 : Option (Grid 11) := box17503_10_gram467_run0Rows.map Grid.ofRows
private theorem box17503_10_gram467_run0_eq : (box17503_10_gram466_left.bind (run row17503Orientation.signs 8 0x87a187a582a575a1a25151a8518353a884a1)) = box17503_10_gram467_run0 := by decide +kernel

private def box17503_10_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram467_run0.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_10_gram467_run8 : Option (Grid 11) := box17503_10_gram467_run8Rows.map Grid.ofRows
private theorem box17503_10_gram467_run8_eq : (box17503_10_gram467_run0.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_10_gram467_run8 := by decide +kernel

private theorem box17503_10_gram467_run : box17503_10_gram466_left.bind (run row17503Orientation.signs 9 0x87a187a582a575a1a25151a8518353a884a1) = box17503_10_gram467_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a187a582a575a1a25151a8518353a884a1 box17503_10_gram467_run0_eq (box17503_10_gram467_run8_eq)

private def box17503_10_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram467_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram467_left : Option (Grid 11) := box17503_10_gram467_leftRows.map Grid.ofRows
private theorem box17503_10_gram467_left_eq : splitChild? row17503Orientation.signs box17503_10_gram467_run8 0 0 1 8 (186794272551659) false = box17503_10_gram467_left := by decide +kernel

private def box17503_10_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram467_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram467_right : Option (Grid 11) := box17503_10_gram467_rightRows.map Grid.ofRows
private theorem box17503_10_gram467_right_eq : splitChild? row17503Orientation.signs box17503_10_gram467_run8 0 0 1 8 (186794272551659) true = box17503_10_gram467_right := by decide +kernel

private def box17503_10_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram467_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a981a251725182a0215051a850a85187a087918487a184a1a0818031))).map Grid.toRows)
private def box17503_10_gram468_run0 : Option (Grid 11) := box17503_10_gram468_run0Rows.map Grid.ofRows
private theorem box17503_10_gram468_run0_eq : (box17503_10_gram467_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a981a251725182a0215051a850a85187a087918487a184a1a0818031)) = box17503_10_gram468_run0 := by decide +kernel

private def box17503_10_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram468_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a981a251725182a0215051a8))).map Grid.toRows)
private def box17503_10_gram468_run8 : Option (Grid 11) := box17503_10_gram468_run8Rows.map Grid.ofRows
private theorem box17503_10_gram468_run8_eq : (box17503_10_gram468_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a981a251725182a0215051a8)) = box17503_10_gram468_run8 := by decide +kernel

private def box17503_10_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram468_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285))).map Grid.toRows)
private def box17503_10_gram468_run16 : Option (Grid 11) := box17503_10_gram468_run16Rows.map Grid.ofRows
private theorem box17503_10_gram468_run16_eq : (box17503_10_gram468_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285)) = box17503_10_gram468_run16 := by decide +kernel

private theorem box17503_10_gram468_run : box17503_10_gram467_left.bind (run row17503Orientation.signs 21 0x21a921a772969276a28597a192a1a981a251725182a0215051a850a85187a087918487a184a1a0818031) = box17503_10_gram468_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a921a772969276a28597a192a1a981a251725182a0215051a850a85187a087918487a184a1a0818031 box17503_10_gram468_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a772969276a28597a192a1a981a251725182a0215051a8 box17503_10_gram468_run8_eq (box17503_10_gram468_run16_eq))

def box17503_10_gram468 : Tree 11 := .close 21 0x21a921a772969276a28597a192a1a981a251725182a0215051a850a85187a087918487a184a1a0818031
private theorem box17503_10_gram468_checked : box17503_10_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram467_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram468_run (by decide +kernel)

private def box17503_10_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram467_right.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram469_run0 : Option (Grid 11) := box17503_10_gram469_run0Rows.map Grid.ofRows
private theorem box17503_10_gram469_run0_eq : (box17503_10_gram467_right.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031)) = box17503_10_gram469_run0 := by decide +kernel

private def box17503_10_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram469_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a8))).map Grid.toRows)
private def box17503_10_gram469_run8 : Option (Grid 11) := box17503_10_gram469_run8Rows.map Grid.ofRows
private theorem box17503_10_gram469_run8_eq : (box17503_10_gram469_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a8)) = box17503_10_gram469_run8 := by decide +kernel

private def box17503_10_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram469_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a9429892769785a285928593849543))).map Grid.toRows)
private def box17503_10_gram469_run16 : Option (Grid 11) := box17503_10_gram469_run16Rows.map Grid.ofRows
private theorem box17503_10_gram469_run16_eq : (box17503_10_gram469_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425121a0321021a9429892769785a285928593849543)) = box17503_10_gram469_run16 := by decide +kernel

private def box17503_10_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram469_run16.bind (run row17503Orientation.signs 6 0x934242a1a251425121a03210))).map Grid.toRows)
private def box17503_10_gram469_run24 : Option (Grid 11) := box17503_10_gram469_run24Rows.map Grid.ofRows
private theorem box17503_10_gram469_run24_eq : (box17503_10_gram469_run16.bind (run row17503Orientation.signs 6 0x934242a1a251425121a03210)) = box17503_10_gram469_run24 := by decide +kernel

private theorem box17503_10_gram469_run : box17503_10_gram467_right.bind (run row17503Orientation.signs 30 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031) = box17503_10_gram469_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031 box17503_10_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a8 box17503_10_gram469_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x934242a1a251425121a0321021a9429892769785a285928593849543 box17503_10_gram469_run16_eq (box17503_10_gram469_run24_eq)))

def box17503_10_gram469 : Tree 11 := .close 30 0x934242a1a251425121a0321021a9429892769785a28592859384954375a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031
private theorem box17503_10_gram469_checked : box17503_10_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram467_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram469_run (by decide +kernel)

def box17503_10_gram467 : Tree 11 := .split 9 0x87a187a582a575a1a25151a8518353a884a1 1 8 (186794272551659) box17503_10_gram468 box17503_10_gram469
private theorem box17503_10_gram467_checked : box17503_10_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram466_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram467_run box17503_10_gram467_left_eq box17503_10_gram467_right_eq box17503_10_gram468_checked box17503_10_gram469_checked

private def box17503_10_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram466_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1438154a853a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram470_run0 : Option (Grid 11) := box17503_10_gram470_run0Rows.map Grid.ofRows
private theorem box17503_10_gram470_run0_eq : (box17503_10_gram466_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1438154a853a8918487a384a1a381a081)) = box17503_10_gram470_run0 := by decide +kernel

private def box17503_10_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram470_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1))).map Grid.toRows)
private def box17503_10_gram470_run8 : Option (Grid 11) := box17503_10_gram470_run8Rows.map Grid.ofRows
private theorem box17503_10_gram470_run8_eq : (box17503_10_gram470_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1)) = box17503_10_gram470_run8 := by decide +kernel

private def box17503_10_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram470_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451))).map Grid.toRows)
private def box17503_10_gram470_run16 : Option (Grid 11) := box17503_10_gram470_run16Rows.map Grid.ofRows
private theorem box17503_10_gram470_run16_eq : (box17503_10_gram470_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451)) = box17503_10_gram470_run16 := by decide +kernel

private def box17503_10_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram470_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram470_run24 : Option (Grid 11) := box17503_10_gram470_run24Rows.map Grid.ofRows
private theorem box17503_10_gram470_run24_eq : (box17503_10_gram470_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285)) = box17503_10_gram470_run24 := by decide +kernel

private def box17503_10_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram470_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a0))).map Grid.toRows)
private def box17503_10_gram470_run32 : Option (Grid 11) := box17503_10_gram470_run32Rows.map Grid.ofRows
private theorem box17503_10_gram470_run32_eq : (box17503_10_gram470_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a0)) = box17503_10_gram470_run32 := by decide +kernel

private def box17503_10_gram470_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram470_run32.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251))).map Grid.toRows)
private def box17503_10_gram470_run40 : Option (Grid 11) := box17503_10_gram470_run40Rows.map Grid.ofRows
private theorem box17503_10_gram470_run40_eq : (box17503_10_gram470_run32.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276a28591a297817251)) = box17503_10_gram470_run40 := by decide +kernel

private def box17503_10_gram470_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram470_run40.bind (run row17503Orientation.signs 3 0x976297a192a1))).map Grid.toRows)
private def box17503_10_gram470_run48 : Option (Grid 11) := box17503_10_gram470_run48Rows.map Grid.ofRows
private theorem box17503_10_gram470_run48_eq : (box17503_10_gram470_run40.bind (run row17503Orientation.signs 3 0x976297a192a1)) = box17503_10_gram470_run48 := by decide +kernel

private theorem box17503_10_gram470_run : box17503_10_gram466_right.bind (run row17503Orientation.signs 51 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1438154a853a8918487a384a1a381a081) = box17503_10_gram470_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1438154a853a8918487a384a1a381a081 box17503_10_gram470_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1 box17503_10_gram470_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451 box17503_10_gram470_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285 box17503_10_gram470_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a0 box17503_10_gram470_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x976297a192a1a941a92121a09276a28591a297817251 box17503_10_gram470_run40_eq (box17503_10_gram470_run48_eq))))))

def box17503_10_gram470 : Tree 11 := .close 51 0x976297a192a1a941a92121a09276a28591a297817251a94182a091a221a09276a285725182a021a0a28582a0a28582a0a28582a0a285a94182a0518797a4918375a174a17451a25175a851a8a08793845183708387a1438154a853a8918487a384a1a381a081
private theorem box17503_10_gram470_checked : box17503_10_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram466_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram470_run (by decide +kernel)

def box17503_10_gram466 : Tree 11 := .split 3 0xa083a381a371 8 10 (-86218335450391) box17503_10_gram467 box17503_10_gram470
private theorem box17503_10_gram466_checked : box17503_10_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram462_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram466_run box17503_10_gram466_left_eq box17503_10_gram466_right_eq box17503_10_gram467_checked box17503_10_gram470_checked

def box17503_10_gram462 : Tree 11 := .split 5 0x4031438184a184318031 1 10 (61167687849076) box17503_10_gram463 box17503_10_gram466
private theorem box17503_10_gram462_checked : box17503_10_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram460_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram462_run box17503_10_gram462_left_eq box17503_10_gram462_right_eq box17503_10_gram463_checked box17503_10_gram466_checked

def box17503_10_gram460 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram461 box17503_10_gram462
private theorem box17503_10_gram460_checked : box17503_10_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram459_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram460_run box17503_10_gram460_left_eq box17503_10_gram460_right_eq box17503_10_gram461_checked box17503_10_gram462_checked

private theorem box17503_10_gram471_run : box17503_10_gram459_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram459_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram459_right

private def box17503_10_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram459_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram471_left : Option (Grid 11) := box17503_10_gram471_leftRows.map Grid.ofRows
private theorem box17503_10_gram471_left_eq : splitChild? row17503Orientation.signs box17503_10_gram459_right 0 0 1 8 (174642295447019) false = box17503_10_gram471_left := by decide +kernel

private def box17503_10_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram459_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram471_right : Option (Grid 11) := box17503_10_gram471_rightRows.map Grid.ofRows
private theorem box17503_10_gram471_right_eq : splitChild? row17503Orientation.signs box17503_10_gram459_right 0 0 1 8 (174642295447019) true = box17503_10_gram471_right := by decide +kernel

private def box17503_10_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram471_left.bind (run row17503Orientation.signs 8 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a087718370838173807387a1a871873175a871a887a3a3818031))).map Grid.toRows)
private def box17503_10_gram472_run0 : Option (Grid 11) := box17503_10_gram472_run0Rows.map Grid.ofRows
private theorem box17503_10_gram472_run0_eq : (box17503_10_gram471_left.bind (run row17503Orientation.signs 8 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a087718370838173807387a1a871873175a871a887a3a3818031)) = box17503_10_gram472_run0 := by decide +kernel

private def box17503_10_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram472_run0.bind (run row17503Orientation.signs 8 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a0877183708381738073))).map Grid.toRows)
private def box17503_10_gram472_run8 : Option (Grid 11) := box17503_10_gram472_run8Rows.map Grid.ofRows
private theorem box17503_10_gram472_run8_eq : (box17503_10_gram472_run0.bind (run row17503Orientation.signs 8 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a0877183708381738073)) = box17503_10_gram472_run8 := by decide +kernel

private def box17503_10_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram472_run8.bind (run row17503Orientation.signs 8 0x927692857285957474a154a19781748182a0a25075a8))).map Grid.toRows)
private def box17503_10_gram472_run16 : Option (Grid 11) := box17503_10_gram472_run16Rows.map Grid.ofRows
private theorem box17503_10_gram472_run16_eq : (box17503_10_gram472_run8.bind (run row17503Orientation.signs 8 0x927692857285957474a154a19781748182a0a25075a8)) = box17503_10_gram472_run16 := by decide +kernel

private def box17503_10_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram472_run16.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_10_gram472_run24 : Option (Grid 11) := box17503_10_gram472_run24Rows.map Grid.ofRows
private theorem box17503_10_gram472_run24_eq : (box17503_10_gram472_run16.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_10_gram472_run24 := by decide +kernel

private theorem box17503_10_gram472_run : box17503_10_gram471_left.bind (run row17503Orientation.signs 27 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a087718370838173807387a1a871873175a871a887a3a3818031) = box17503_10_gram472_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a087718370838173807387a1a871873175a871a887a3a3818031 box17503_10_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a0877183708381738073 box17503_10_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927692857285957474a154a19781748182a0a25075a8 box17503_10_gram472_run16_eq (box17503_10_gram472_run24_eq)))

def box17503_10_gram472 : Tree 11 := .close 27 0x927692857285957474a154a19781748182a0a25075a850a8a1875187a087718370838173807387a1a871873175a871a887a3a3818031
private theorem box17503_10_gram472_checked : box17503_10_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram471_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram472_run (by decide +kernel)

private def box17503_10_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram471_right.bind (run row17503Orientation.signs 8 0x75a15183a08175a853a851a887a3a083a38184318031))).map Grid.toRows)
private def box17503_10_gram473_run0 : Option (Grid 11) := box17503_10_gram473_run0Rows.map Grid.ofRows
private theorem box17503_10_gram473_run0_eq : (box17503_10_gram471_right.bind (run row17503Orientation.signs 8 0x75a15183a08175a853a851a887a3a083a38184318031)) = box17503_10_gram473_run0 := by decide +kernel

private def box17503_10_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram473_run0.bind (run row17503Orientation.signs 3 0x75a15183a081))).map Grid.toRows)
private def box17503_10_gram473_run8 : Option (Grid 11) := box17503_10_gram473_run8Rows.map Grid.ofRows
private theorem box17503_10_gram473_run8_eq : (box17503_10_gram473_run0.bind (run row17503Orientation.signs 3 0x75a15183a081)) = box17503_10_gram473_run8 := by decide +kernel

private theorem box17503_10_gram473_run : box17503_10_gram471_right.bind (run row17503Orientation.signs 11 0x75a15183a08175a853a851a887a3a083a38184318031) = box17503_10_gram473_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x75a15183a08175a853a851a887a3a083a38184318031 box17503_10_gram473_run0_eq (box17503_10_gram473_run8_eq)

private def box17503_10_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram473_run8 0 0 1 10 (61167687849076) false).map Grid.toRows)
private def box17503_10_gram473_left : Option (Grid 11) := box17503_10_gram473_leftRows.map Grid.ofRows
private theorem box17503_10_gram473_left_eq : splitChild? row17503Orientation.signs box17503_10_gram473_run8 0 0 1 10 (61167687849076) false = box17503_10_gram473_left := by decide +kernel

private def box17503_10_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram473_run8 0 0 1 10 (61167687849076) true).map Grid.toRows)
private def box17503_10_gram473_right : Option (Grid 11) := box17503_10_gram473_rightRows.map Grid.ofRows
private theorem box17503_10_gram473_right_eq : splitChild? row17503Orientation.signs box17503_10_gram473_run8 0 0 1 10 (61167687849076) true = box17503_10_gram473_right := by decide +kernel

private def box17503_10_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram473_left.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a17481a251873171a851a887a39183a381))).map Grid.toRows)
private def box17503_10_gram474_run0 : Option (Grid 11) := box17503_10_gram474_run0Rows.map Grid.ofRows
private theorem box17503_10_gram474_run0_eq : (box17503_10_gram473_left.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a17481a251873171a851a887a39183a381)) = box17503_10_gram474_run0 := by decide +kernel

private def box17503_10_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram474_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a1))).map Grid.toRows)
private def box17503_10_gram474_run8 : Option (Grid 11) := box17503_10_gram474_run8Rows.map Grid.ofRows
private theorem box17503_10_gram474_run8_eq : (box17503_10_gram474_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a1)) = box17503_10_gram474_run8 := by decide +kernel

private def box17503_10_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram474_run8.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97475a184a174a19781a25182a0))).map Grid.toRows)
private def box17503_10_gram474_run16 : Option (Grid 11) := box17503_10_gram474_run16Rows.map Grid.ofRows
private theorem box17503_10_gram474_run16_eq : (box17503_10_gram474_run8.bind (run row17503Orientation.signs 8 0xa21021a9927672859184a97475a184a174a19781a25182a0)) = box17503_10_gram474_run16 := by decide +kernel

private def box17503_10_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram474_run16.bind (run row17503Orientation.signs 4 0xa21021a992767285))).map Grid.toRows)
private def box17503_10_gram474_run24 : Option (Grid 11) := box17503_10_gram474_run24Rows.map Grid.ofRows
private theorem box17503_10_gram474_run24_eq : (box17503_10_gram474_run16.bind (run row17503Orientation.signs 4 0xa21021a992767285)) = box17503_10_gram474_run24 := by decide +kernel

private theorem box17503_10_gram474_run : box17503_10_gram473_left.bind (run row17503Orientation.signs 28 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a17481a251873171a851a887a39183a381) = box17503_10_gram474_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a17481a251873171a851a887a39183a381 box17503_10_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a1 box17503_10_gram474_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a9927672859184a97475a184a174a19781a25182a0 box17503_10_gram474_run16_eq (box17503_10_gram474_run24_eq)))

def box17503_10_gram474 : Tree 11 := .close 28 0xa21021a9927672859184a97475a184a174a19781a25182a021a071a881a75187a087708387a175a17481a251873171a851a887a39183a381
private theorem box17503_10_gram474_checked : box17503_10_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram473_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram474_run (by decide +kernel)

private def box17503_10_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram473_right.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a85187708387a154a187a384a1a381a371))).map Grid.toRows)
private def box17503_10_gram475_run0 : Option (Grid 11) := box17503_10_gram475_run0Rows.map Grid.ofRows
private theorem box17503_10_gram475_run0_eq : (box17503_10_gram473_right.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a85187708387a154a187a384a1a381a371)) = box17503_10_gram475_run0 := by decide +kernel

private def box17503_10_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram475_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a8))).map Grid.toRows)
private def box17503_10_gram475_run8 : Option (Grid 11) := box17503_10_gram475_run8Rows.map Grid.ofRows
private theorem box17503_10_gram475_run8_eq : (box17503_10_gram475_run0.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a8)) = box17503_10_gram475_run8 := by decide +kernel

private def box17503_10_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram475_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a087))).map Grid.toRows)
private def box17503_10_gram475_run16 : Option (Grid 11) := box17503_10_gram475_run16Rows.map Grid.ofRows
private theorem box17503_10_gram475_run16_eq : (box17503_10_gram475_run8.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a087)) = box17503_10_gram475_run16 := by decide +kernel

private def box17503_10_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram475_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184))).map Grid.toRows)
private def box17503_10_gram475_run24 : Option (Grid 11) := box17503_10_gram475_run24Rows.map Grid.ofRows
private theorem box17503_10_gram475_run24_eq : (box17503_10_gram475_run16.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184)) = box17503_10_gram475_run24 := by decide +kernel

private def box17503_10_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram475_run24.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a0))).map Grid.toRows)
private def box17503_10_gram475_run32 : Option (Grid 11) := box17503_10_gram475_run32Rows.map Grid.ofRows
private theorem box17503_10_gram475_run32_eq : (box17503_10_gram475_run24.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a0)) = box17503_10_gram475_run32 := by decide +kernel

private def box17503_10_gram475_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram475_run32.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a05187))).map Grid.toRows)
private def box17503_10_gram475_run40 : Option (Grid 11) := box17503_10_gram475_run40Rows.map Grid.ofRows
private theorem box17503_10_gram475_run40_eq : (box17503_10_gram475_run32.bind (run row17503Orientation.signs 8 0x927697a492a4a974976292a142a1a2517251a92121a05187)) = box17503_10_gram475_run40 := by decide +kernel

private def box17503_10_gram475_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram475_run40.bind (run row17503Orientation.signs 4 0x927697a492a4a974))).map Grid.toRows)
private def box17503_10_gram475_run48 : Option (Grid 11) := box17503_10_gram475_run48Rows.map Grid.ofRows
private theorem box17503_10_gram475_run48_eq : (box17503_10_gram475_run40.bind (run row17503Orientation.signs 4 0x927697a492a4a974)) = box17503_10_gram475_run48 := by decide +kernel

private theorem box17503_10_gram475_run : box17503_10_gram473_right.bind (run row17503Orientation.signs 52 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a85187708387a154a187a384a1a381a371) = box17503_10_gram475_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a85187708387a154a187a384a1a381a371 box17503_10_gram475_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a8 box17503_10_gram475_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a087 box17503_10_gram475_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184 box17503_10_gram475_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a0 box17503_10_gram475_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a492a4a974976292a142a1a2517251a92121a05187 box17503_10_gram475_run40_eq (box17503_10_gram475_run48_eq))))))

def box17503_10_gram475 : Tree 11 := .close 52 0x927697a492a4a974976292a142a1a2517251a92121a0518742969276728575a1a251425182a021a05187918375a1a25121a0518793849184a97475a14381a25121a084a75187a08797a475a174a17451a25175a871a851a85187708387a154a187a384a1a381a371
private theorem box17503_10_gram475_checked : box17503_10_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram473_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram475_run (by decide +kernel)

def box17503_10_gram473 : Tree 11 := .split 11 0x75a15183a08175a853a851a887a3a083a38184318031 1 10 (61167687849076) box17503_10_gram474 box17503_10_gram475
private theorem box17503_10_gram473_checked : box17503_10_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram471_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram473_run box17503_10_gram473_left_eq box17503_10_gram473_right_eq box17503_10_gram474_checked box17503_10_gram475_checked

def box17503_10_gram471 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram472 box17503_10_gram473
private theorem box17503_10_gram471_checked : box17503_10_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram459_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram471_run box17503_10_gram471_left_eq box17503_10_gram471_right_eq box17503_10_gram472_checked box17503_10_gram473_checked

def box17503_10_gram459 : Tree 11 := .split 0 0x0 8 10 (-73693011649734) box17503_10_gram460 box17503_10_gram471
theorem box17503_10_gram459_checked : box17503_10_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram458_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram459_run box17503_10_gram459_left_eq box17503_10_gram459_right_eq box17503_10_gram460_checked box17503_10_gram471_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
