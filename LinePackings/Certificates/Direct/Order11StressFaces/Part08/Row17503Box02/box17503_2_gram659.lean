module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram659_run : box17503_2_gram658_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram658_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram658_left

private def box17503_2_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram658_left 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram659_left : Option (Grid 11) := box17503_2_gram659_leftRows.map Grid.ofRows
private theorem box17503_2_gram659_left_eq : splitChild? row17503Orientation.signs box17503_2_gram658_left 0 0 1 10 (118038431887946) false = box17503_2_gram659_left := by decide +kernel

private def box17503_2_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram658_left 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram659_right : Option (Grid 11) := box17503_2_gram659_rightRows.map Grid.ofRows
private theorem box17503_2_gram659_right_eq : splitChild? row17503Orientation.signs box17503_2_gram658_left 0 0 1 10 (118038431887946) true = box17503_2_gram659_right := by decide +kernel

private def box17503_2_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram659_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram660_run0 : Option (Grid 11) := box17503_2_gram660_run0Rows.map Grid.ofRows
private theorem box17503_2_gram660_run0_eq : (box17503_2_gram659_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram660_run0 := by decide +kernel

private theorem box17503_2_gram660_run : box17503_2_gram659_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram660_run0 :=
  box17503_2_gram660_run0_eq

private def box17503_2_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram660_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram660_left : Option (Grid 11) := box17503_2_gram660_leftRows.map Grid.ofRows
private theorem box17503_2_gram660_left_eq : splitChild? row17503Orientation.signs box17503_2_gram660_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram660_left := by decide +kernel

private def box17503_2_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram660_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram660_right : Option (Grid 11) := box17503_2_gram660_rightRows.map Grid.ofRows
private theorem box17503_2_gram660_right_eq : splitChild? row17503Orientation.signs box17503_2_gram660_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram660_right := by decide +kernel

private def box17503_2_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram660_left.bind (run row17503Orientation.signs 3 0x53a884a1a381))).map Grid.toRows)
private def box17503_2_gram661_run0 : Option (Grid 11) := box17503_2_gram661_run0Rows.map Grid.ofRows
private theorem box17503_2_gram661_run0_eq : (box17503_2_gram660_left.bind (run row17503Orientation.signs 3 0x53a884a1a381)) = box17503_2_gram661_run0 := by decide +kernel

private theorem box17503_2_gram661_run : box17503_2_gram660_left.bind (run row17503Orientation.signs 3 0x53a884a1a381) = box17503_2_gram661_run0 :=
  box17503_2_gram661_run0_eq

private def box17503_2_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram661_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram661_left : Option (Grid 11) := box17503_2_gram661_leftRows.map Grid.ofRows
private theorem box17503_2_gram661_left_eq : splitChild? row17503Orientation.signs box17503_2_gram661_run0 0 0 1 8 (120579426961502) false = box17503_2_gram661_left := by decide +kernel

private def box17503_2_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram661_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram661_right : Option (Grid 11) := box17503_2_gram661_rightRows.map Grid.ofRows
private theorem box17503_2_gram661_right_eq : splitChild? row17503Orientation.signs box17503_2_gram661_run0 0 0 1 8 (120579426961502) true = box17503_2_gram661_right := by decide +kernel

private def box17503_2_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram661_left.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a8918487a3518384a1a381a081408187318031))).map Grid.toRows)
private def box17503_2_gram662_run0 : Option (Grid 11) := box17503_2_gram662_run0Rows.map Grid.ofRows
private theorem box17503_2_gram662_run0_eq : (box17503_2_gram661_left.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a8918487a3518384a1a381a081408187318031)) = box17503_2_gram662_run0 := by decide +kernel

private def box17503_2_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram662_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a89184))).map Grid.toRows)
private def box17503_2_gram662_run8 : Option (Grid 11) := box17503_2_gram662_run8Rows.map Grid.ofRows
private theorem box17503_2_gram662_run8_eq : (box17503_2_gram662_run0.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a89184)) = box17503_2_gram662_run8 := by decide +kernel

private def box17503_2_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram662_run8.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081))).map Grid.toRows)
private def box17503_2_gram662_run16 : Option (Grid 11) := box17503_2_gram662_run16Rows.map Grid.ofRows
private theorem box17503_2_gram662_run16_eq : (box17503_2_gram662_run8.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081)) = box17503_2_gram662_run16 := by decide +kernel

private def box17503_2_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram662_run16.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184))).map Grid.toRows)
private def box17503_2_gram662_run24 : Option (Grid 11) := box17503_2_gram662_run24Rows.map Grid.ofRows
private theorem box17503_2_gram662_run24_eq : (box17503_2_gram662_run16.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184)) = box17503_2_gram662_run24 := by decide +kernel

private def box17503_2_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram662_run24.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a2518031))).map Grid.toRows)
private def box17503_2_gram662_run32 : Option (Grid 11) := box17503_2_gram662_run32Rows.map Grid.ofRows
private theorem box17503_2_gram662_run32_eq : (box17503_2_gram662_run24.bind (run row17503Orientation.signs 8 0x905292a1a9819081a8719571a2518031)) = box17503_2_gram662_run32 := by decide +kernel

private theorem box17503_2_gram662_run : box17503_2_gram661_left.bind (run row17503Orientation.signs 40 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a8918487a3518384a1a381a081408187318031) = box17503_2_gram662_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a8918487a3518384a1a381a081408187318031 box17503_2_gram662_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a89184 box17503_2_gram662_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081 box17503_2_gram662_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184 box17503_2_gram662_run24_eq (box17503_2_gram662_run32_eq))))

def box17503_2_gram662 : Tree 11 := .close 40 0x905292a1a9819081a8719571a251803121a0a25075a850a8a1875187a0879184908471837083817350a287a175a14081a2519041873184a075a871a851a8918487a3518384a1a381a081408187318031
private theorem box17503_2_gram662_checked : box17503_2_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram661_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram662_run (by decide +kernel)

private def box17503_2_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram661_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183a08175a853a887a3a08384a1a3818031))).map Grid.toRows)
private def box17503_2_gram663_run0 : Option (Grid 11) := box17503_2_gram663_run0Rows.map Grid.ofRows
private theorem box17503_2_gram663_run0_eq : (box17503_2_gram661_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183a08175a853a887a3a08384a1a3818031)) = box17503_2_gram663_run0 := by decide +kernel

private def box17503_2_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram663_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183))).map Grid.toRows)
private def box17503_2_gram663_run8 : Option (Grid 11) := box17503_2_gram663_run8Rows.map Grid.ofRows
private theorem box17503_2_gram663_run8_eq : (box17503_2_gram663_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183)) = box17503_2_gram663_run8 := by decide +kernel

private def box17503_2_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram663_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a05187))).map Grid.toRows)
private def box17503_2_gram663_run16 : Option (Grid 11) := box17503_2_gram663_run16Rows.map Grid.ofRows
private theorem box17503_2_gram663_run16_eq : (box17503_2_gram663_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748182a05187)) = box17503_2_gram663_run16 := by decide +kernel

private def box17503_2_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram663_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_2_gram663_run24 : Option (Grid 11) := box17503_2_gram663_run24Rows.map Grid.ofRows
private theorem box17503_2_gram663_run24_eq : (box17503_2_gram663_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_2_gram663_run24 := by decide +kernel

private theorem box17503_2_gram663_run : box17503_2_gram661_right.bind (run row17503Orientation.signs 29 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183a08175a853a887a3a08384a1a3818031) = box17503_2_gram663_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183a08175a853a887a3a08384a1a3818031 box17503_2_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183 box17503_2_gram663_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a28572859184a97475a174a19781748182a05187 box17503_2_gram663_run16_eq (box17503_2_gram663_run24_eq)))

def box17503_2_gram663 : Tree 11 := .close 29 0xa21021a99276a28572859184a97475a174a19781748182a05187a08787a184a087a575a1a25151a85183a08175a853a887a3a08384a1a3818031
private theorem box17503_2_gram663_checked : box17503_2_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram661_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram663_run (by decide +kernel)

def box17503_2_gram661 : Tree 11 := .split 3 0x53a884a1a381 1 8 (120579426961502) box17503_2_gram662 box17503_2_gram663
private theorem box17503_2_gram661_checked : box17503_2_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram660_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram661_run box17503_2_gram661_left_eq box17503_2_gram661_right_eq box17503_2_gram662_checked box17503_2_gram663_checked

private def box17503_2_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram660_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_2_gram664_run0 : Option (Grid 11) := box17503_2_gram664_run0Rows.map Grid.ofRows
private theorem box17503_2_gram664_run0_eq : (box17503_2_gram660_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_2_gram664_run0 := by decide +kernel

private theorem box17503_2_gram664_run : box17503_2_gram660_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_2_gram664_run0 :=
  box17503_2_gram664_run0_eq

private def box17503_2_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram664_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram664_left : Option (Grid 11) := box17503_2_gram664_leftRows.map Grid.ofRows
private theorem box17503_2_gram664_left_eq : splitChild? row17503Orientation.signs box17503_2_gram664_run0 0 0 1 8 (120579426961502) false = box17503_2_gram664_left := by decide +kernel

private def box17503_2_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram664_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram664_right : Option (Grid 11) := box17503_2_gram664_rightRows.map Grid.ofRows
private theorem box17503_2_gram664_right_eq : splitChild? row17503Orientation.signs box17503_2_gram664_run0 0 0 1 8 (120579426961502) true = box17503_2_gram664_right := by decide +kernel

private def box17503_2_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram664_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_2_gram665_run0 : Option (Grid 11) := box17503_2_gram665_run0Rows.map Grid.ofRows
private theorem box17503_2_gram665_run0_eq : (box17503_2_gram664_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_2_gram665_run0 := by decide +kernel

private theorem box17503_2_gram665_run : box17503_2_gram664_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_2_gram665_run0 :=
  box17503_2_gram665_run0_eq

def box17503_2_gram665 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_2_gram665_checked : box17503_2_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram664_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram665_run (by decide +kernel)

private def box17503_2_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram664_right.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a25175a851a8918487a3518384a1a3818031))).map Grid.toRows)
private def box17503_2_gram666_run0 : Option (Grid 11) := box17503_2_gram666_run0Rows.map Grid.ofRows
private theorem box17503_2_gram666_run0_eq : (box17503_2_gram664_right.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a25175a851a8918487a3518384a1a3818031)) = box17503_2_gram666_run0 := by decide +kernel

private def box17503_2_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram666_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a251))).map Grid.toRows)
private def box17503_2_gram666_run8 : Option (Grid 11) := box17503_2_gram666_run8Rows.map Grid.ofRows
private theorem box17503_2_gram666_run8_eq : (box17503_2_gram666_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a251)) = box17503_2_gram666_run8 := by decide +kernel

private def box17503_2_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram666_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182a0a187))).map Grid.toRows)
private def box17503_2_gram666_run16 : Option (Grid 11) := box17503_2_gram666_run16Rows.map Grid.ofRows
private theorem box17503_2_gram666_run16_eq : (box17503_2_gram666_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a1978193814381537182a0a187)) = box17503_2_gram666_run16 := by decide +kernel

private def box17503_2_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram666_run16.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_2_gram666_run24 : Option (Grid 11) := box17503_2_gram666_run24Rows.map Grid.ofRows
private theorem box17503_2_gram666_run24_eq : (box17503_2_gram666_run16.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_2_gram666_run24 := by decide +kernel

private theorem box17503_2_gram666_run : box17503_2_gram664_right.bind (run row17503Orientation.signs 27 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a25175a851a8918487a3518384a1a3818031) = box17503_2_gram666_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a25175a851a8918487a3518384a1a3818031 box17503_2_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a251 box17503_2_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927692857285954354a1978193814381537182a0a187 box17503_2_gram666_run16_eq (box17503_2_gram666_run24_eq)))

def box17503_2_gram666 : Tree 11 := .close 27 0x927692857285954354a1978193814381537182a0a1875187a08771837083817387a175a1a25175a851a8918487a3518384a1a3818031
private theorem box17503_2_gram666_checked : box17503_2_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram664_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram666_run (by decide +kernel)

def box17503_2_gram664 : Tree 11 := .split 2 0x53a8a381 1 8 (120579426961502) box17503_2_gram665 box17503_2_gram666
private theorem box17503_2_gram664_checked : box17503_2_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram660_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram664_run box17503_2_gram664_left_eq box17503_2_gram664_right_eq box17503_2_gram665_checked box17503_2_gram666_checked

def box17503_2_gram660 : Tree 11 := .split 1 0xa371 8 10 (-66392500394355) box17503_2_gram661 box17503_2_gram664
private theorem box17503_2_gram660_checked : box17503_2_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram659_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram660_run box17503_2_gram660_left_eq box17503_2_gram660_right_eq box17503_2_gram661_checked box17503_2_gram664_checked

private def box17503_2_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram659_right.bind (run row17503Orientation.signs 3 0x51a4a371a041))).map Grid.toRows)
private def box17503_2_gram667_run0 : Option (Grid 11) := box17503_2_gram667_run0Rows.map Grid.ofRows
private theorem box17503_2_gram667_run0_eq : (box17503_2_gram659_right.bind (run row17503Orientation.signs 3 0x51a4a371a041)) = box17503_2_gram667_run0 := by decide +kernel

private theorem box17503_2_gram667_run : box17503_2_gram659_right.bind (run row17503Orientation.signs 3 0x51a4a371a041) = box17503_2_gram667_run0 :=
  box17503_2_gram667_run0_eq

private def box17503_2_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram667_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram667_left : Option (Grid 11) := box17503_2_gram667_leftRows.map Grid.ofRows
private theorem box17503_2_gram667_left_eq : splitChild? row17503Orientation.signs box17503_2_gram667_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram667_left := by decide +kernel

private def box17503_2_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram667_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram667_right : Option (Grid 11) := box17503_2_gram667_rightRows.map Grid.ofRows
private theorem box17503_2_gram667_right_eq : splitChild? row17503Orientation.signs box17503_2_gram667_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram667_right := by decide +kernel

private theorem box17503_2_gram668_run : box17503_2_gram667_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram667_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram667_left

private def box17503_2_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram667_left 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram668_left : Option (Grid 11) := box17503_2_gram668_leftRows.map Grid.ofRows
private theorem box17503_2_gram668_left_eq : splitChild? row17503Orientation.signs box17503_2_gram667_left 0 0 1 8 (120579426961502) false = box17503_2_gram668_left := by decide +kernel

private def box17503_2_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram667_left 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram668_right : Option (Grid 11) := box17503_2_gram668_rightRows.map Grid.ofRows
private theorem box17503_2_gram668_right_eq : splitChild? row17503Orientation.signs box17503_2_gram667_left 0 0 1 8 (120579426961502) true = box17503_2_gram668_right := by decide +kernel

private def box17503_2_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram668_left.bind (run row17503Orientation.signs 8 0x408184a04081904184a0a081408187318031))).map Grid.toRows)
private def box17503_2_gram669_run0 : Option (Grid 11) := box17503_2_gram669_run0Rows.map Grid.ofRows
private theorem box17503_2_gram669_run0_eq : (box17503_2_gram668_left.bind (run row17503Orientation.signs 8 0x408184a04081904184a0a081408187318031)) = box17503_2_gram669_run0 := by decide +kernel

private def box17503_2_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram669_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_2_gram669_run8 : Option (Grid 11) := box17503_2_gram669_run8Rows.map Grid.ofRows
private theorem box17503_2_gram669_run8_eq : (box17503_2_gram669_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_2_gram669_run8 := by decide +kernel

private theorem box17503_2_gram669_run : box17503_2_gram668_left.bind (run row17503Orientation.signs 9 0x408184a04081904184a0a081408187318031) = box17503_2_gram669_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x408184a04081904184a0a081408187318031 box17503_2_gram669_run0_eq (box17503_2_gram669_run8_eq)

private def box17503_2_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram669_run8 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram669_left : Option (Grid 11) := box17503_2_gram669_leftRows.map Grid.ofRows
private theorem box17503_2_gram669_left_eq : splitChild? row17503Orientation.signs box17503_2_gram669_run8 0 0 1 10 (130949914761344) false = box17503_2_gram669_left := by decide +kernel

private def box17503_2_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram669_run8 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram669_right : Option (Grid 11) := box17503_2_gram669_rightRows.map Grid.ofRows
private theorem box17503_2_gram669_right_eq : splitChild? row17503Orientation.signs box17503_2_gram669_run8 0 0 1 10 (130949914761344) true = box17503_2_gram669_right := by decide +kernel

private def box17503_2_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram669_left.bind (run row17503Orientation.signs 8 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1408184a075a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_2_gram670_run0 : Option (Grid 11) := box17503_2_gram670_run0Rows.map Grid.ofRows
private theorem box17503_2_gram670_run0_eq : (box17503_2_gram669_left.bind (run row17503Orientation.signs 8 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1408184a075a851a850a887a3a381a081)) = box17503_2_gram670_run0 := by decide +kernel

private def box17503_2_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram670_run0.bind (run row17503Orientation.signs 8 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1))).map Grid.toRows)
private def box17503_2_gram670_run8 : Option (Grid 11) := box17503_2_gram670_run8Rows.map Grid.ofRows
private theorem box17503_2_gram670_run8_eq : (box17503_2_gram670_run0.bind (run row17503Orientation.signs 8 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1)) = box17503_2_gram670_run8 := by decide +kernel

private def box17503_2_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram670_run8.bind (run row17503Orientation.signs 8 0x8094906260524081657184a0612075a850a86198))).map Grid.toRows)
private def box17503_2_gram670_run16 : Option (Grid 11) := box17503_2_gram670_run16Rows.map Grid.ofRows
private theorem box17503_2_gram670_run16_eq : (box17503_2_gram670_run8.bind (run row17503Orientation.signs 8 0x8094906260524081657184a0612075a850a86198)) = box17503_2_gram670_run16 := by decide +kernel

private def box17503_2_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram670_run16.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_2_gram670_run24 : Option (Grid 11) := box17503_2_gram670_run24Rows.map Grid.ofRows
private theorem box17503_2_gram670_run24_eq : (box17503_2_gram670_run16.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_2_gram670_run24 := by decide +kernel

private theorem box17503_2_gram670_run : box17503_2_gram669_left.bind (run row17503Orientation.signs 26 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1408184a075a851a850a887a3a381a081) = box17503_2_gram670_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1408184a075a851a850a887a3a381a081 box17503_2_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1 box17503_2_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094906260524081657184a0612075a850a86198 box17503_2_gram670_run16_eq (box17503_2_gram670_run24_eq)))

def box17503_2_gram670 : Tree 11 := .close 26 0x8094906260524081657184a0612075a850a861985187a087918471837083605287a175a1408184a075a851a850a887a3a381a081
private theorem box17503_2_gram670_checked : box17503_2_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram669_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram670_run (by decide +kernel)

private def box17503_2_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram669_right.bind (run row17503Orientation.signs 3 0x87a3a381a041))).map Grid.toRows)
private def box17503_2_gram671_run0 : Option (Grid 11) := box17503_2_gram671_run0Rows.map Grid.ofRows
private theorem box17503_2_gram671_run0_eq : (box17503_2_gram669_right.bind (run row17503Orientation.signs 3 0x87a3a381a041)) = box17503_2_gram671_run0 := by decide +kernel

private theorem box17503_2_gram671_run : box17503_2_gram669_right.bind (run row17503Orientation.signs 3 0x87a3a381a041) = box17503_2_gram671_run0 :=
  box17503_2_gram671_run0_eq

private def box17503_2_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram671_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram671_left : Option (Grid 11) := box17503_2_gram671_leftRows.map Grid.ofRows
private theorem box17503_2_gram671_left_eq : splitChild? row17503Orientation.signs box17503_2_gram671_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram671_left := by decide +kernel

private def box17503_2_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram671_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram671_right : Option (Grid 11) := box17503_2_gram671_rightRows.map Grid.ofRows
private theorem box17503_2_gram671_right_eq : splitChild? row17503Orientation.signs box17503_2_gram671_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram671_right := by decide +kernel

private def box17503_2_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram671_left.bind (run row17503Orientation.signs 8 0x312021a99276a985a285954354a192a182a1a981978193814381a2517251215075a853a851a850a89184718387a184a0))).map Grid.toRows)
private def box17503_2_gram672_run0 : Option (Grid 11) := box17503_2_gram672_run0Rows.map Grid.ofRows
private theorem box17503_2_gram672_run0_eq : (box17503_2_gram671_left.bind (run row17503Orientation.signs 8 0x312021a99276a985a285954354a192a182a1a981978193814381a2517251215075a853a851a850a89184718387a184a0)) = box17503_2_gram672_run0 := by decide +kernel

private def box17503_2_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram672_run0.bind (run row17503Orientation.signs 8 0x312021a99276a985a285954354a192a182a1a981978193814381a25172512150))).map Grid.toRows)
private def box17503_2_gram672_run8 : Option (Grid 11) := box17503_2_gram672_run8Rows.map Grid.ofRows
private theorem box17503_2_gram672_run8_eq : (box17503_2_gram672_run0.bind (run row17503Orientation.signs 8 0x312021a99276a985a285954354a192a182a1a981978193814381a25172512150)) = box17503_2_gram672_run8 := by decide +kernel

private def box17503_2_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram672_run8.bind (run row17503Orientation.signs 8 0x312021a99276a985a285954354a192a1))).map Grid.toRows)
private def box17503_2_gram672_run16 : Option (Grid 11) := box17503_2_gram672_run16Rows.map Grid.ofRows
private theorem box17503_2_gram672_run16_eq : (box17503_2_gram672_run8.bind (run row17503Orientation.signs 8 0x312021a99276a985a285954354a192a1)) = box17503_2_gram672_run16 := by decide +kernel

private theorem box17503_2_gram672_run : box17503_2_gram671_left.bind (run row17503Orientation.signs 24 0x312021a99276a985a285954354a192a182a1a981978193814381a2517251215075a853a851a850a89184718387a184a0) = box17503_2_gram672_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a99276a985a285954354a192a182a1a981978193814381a2517251215075a853a851a850a89184718387a184a0 box17503_2_gram672_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a99276a985a285954354a192a182a1a981978193814381a25172512150 box17503_2_gram672_run8_eq (box17503_2_gram672_run16_eq))

def box17503_2_gram672 : Tree 11 := .close 24 0x312021a99276a985a285954354a192a182a1a981978193814381a2517251215075a853a851a850a89184718387a184a0
private theorem box17503_2_gram672_checked : box17503_2_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram671_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram672_run (by decide +kernel)

private def box17503_2_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram671_right.bind (run row17503Orientation.signs 8 0x8094906260524081657184a075a851a850a861989184718387a1a08184a0))).map Grid.toRows)
private def box17503_2_gram673_run0 : Option (Grid 11) := box17503_2_gram673_run0Rows.map Grid.ofRows
private theorem box17503_2_gram673_run0_eq : (box17503_2_gram671_right.bind (run row17503Orientation.signs 8 0x8094906260524081657184a075a851a850a861989184718387a1a08184a0)) = box17503_2_gram673_run0 := by decide +kernel

private def box17503_2_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram673_run0.bind (run row17503Orientation.signs 7 0x8094906260524081657184a075a8))).map Grid.toRows)
private def box17503_2_gram673_run8 : Option (Grid 11) := box17503_2_gram673_run8Rows.map Grid.ofRows
private theorem box17503_2_gram673_run8_eq : (box17503_2_gram673_run0.bind (run row17503Orientation.signs 7 0x8094906260524081657184a075a8)) = box17503_2_gram673_run8 := by decide +kernel

private theorem box17503_2_gram673_run : box17503_2_gram671_right.bind (run row17503Orientation.signs 15 0x8094906260524081657184a075a851a850a861989184718387a1a08184a0) = box17503_2_gram673_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094906260524081657184a075a851a850a861989184718387a1a08184a0 box17503_2_gram673_run0_eq (box17503_2_gram673_run8_eq)

def box17503_2_gram673 : Tree 11 := .close 15 0x8094906260524081657184a075a851a850a861989184718387a1a08184a0
private theorem box17503_2_gram673_checked : box17503_2_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram671_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram673_run (by decide +kernel)

def box17503_2_gram671 : Tree 11 := .split 3 0x87a3a381a041 8 10 (-79303983267753) box17503_2_gram672 box17503_2_gram673
private theorem box17503_2_gram671_checked : box17503_2_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram669_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram671_run box17503_2_gram671_left_eq box17503_2_gram671_right_eq box17503_2_gram672_checked box17503_2_gram673_checked

def box17503_2_gram669 : Tree 11 := .split 9 0x408184a04081904184a0a081408187318031 1 10 (130949914761344) box17503_2_gram670 box17503_2_gram671
private theorem box17503_2_gram669_checked : box17503_2_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram668_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram669_run box17503_2_gram669_left_eq box17503_2_gram669_right_eq box17503_2_gram670_checked box17503_2_gram671_checked

private def box17503_2_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram668_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram674_run0 : Option (Grid 11) := box17503_2_gram674_run0Rows.map Grid.ofRows
private theorem box17503_2_gram674_run0_eq : (box17503_2_gram668_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram674_run0 := by decide +kernel

private theorem box17503_2_gram674_run : box17503_2_gram668_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram674_run0 :=
  box17503_2_gram674_run0_eq

private def box17503_2_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram674_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram674_left : Option (Grid 11) := box17503_2_gram674_leftRows.map Grid.ofRows
private theorem box17503_2_gram674_left_eq : splitChild? row17503Orientation.signs box17503_2_gram674_run0 0 0 1 10 (130949914761344) false = box17503_2_gram674_left := by decide +kernel

private def box17503_2_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram674_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram674_right : Option (Grid 11) := box17503_2_gram674_rightRows.map Grid.ofRows
private theorem box17503_2_gram674_right_eq : splitChild? row17503Orientation.signs box17503_2_gram674_run0 0 0 1 10 (130949914761344) true = box17503_2_gram674_right := by decide +kernel

private def box17503_2_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram674_left.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a25175a853a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_2_gram675_run0 : Option (Grid 11) := box17503_2_gram675_run0Rows.map Grid.ofRows
private theorem box17503_2_gram675_run0_eq : (box17503_2_gram674_left.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a25175a853a851a887a384a1a381a081a371)) = box17503_2_gram675_run0 := by decide +kernel

private def box17503_2_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram675_run0.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a251))).map Grid.toRows)
private def box17503_2_gram675_run8 : Option (Grid 11) := box17503_2_gram675_run8Rows.map Grid.ofRows
private theorem box17503_2_gram675_run8_eq : (box17503_2_gram675_run0.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a251)) = box17503_2_gram675_run8 := by decide +kernel

private def box17503_2_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram675_run8.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a285))).map Grid.toRows)
private def box17503_2_gram675_run16 : Option (Grid 11) := box17503_2_gram675_run16Rows.map Grid.ofRows
private theorem box17503_2_gram675_run16_eq : (box17503_2_gram675_run8.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a285)) = box17503_2_gram675_run16 := by decide +kernel

private def box17503_2_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram675_run16.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a9749543))).map Grid.toRows)
private def box17503_2_gram675_run24 : Option (Grid 11) := box17503_2_gram675_run24Rows.map Grid.ofRows
private theorem box17503_2_gram675_run24_eq : (box17503_2_gram675_run16.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a28592857285a9749543)) = box17503_2_gram675_run24 := by decide +kernel

private def box17503_2_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram675_run24.bind (run row17503Orientation.signs 3 0xa24142a021a0))).map Grid.toRows)
private def box17503_2_gram675_run32 : Option (Grid 11) := box17503_2_gram675_run32Rows.map Grid.ofRows
private theorem box17503_2_gram675_run32_eq : (box17503_2_gram675_run24.bind (run row17503Orientation.signs 3 0xa24142a021a0)) = box17503_2_gram675_run32 := by decide +kernel

private theorem box17503_2_gram675_run : box17503_2_gram674_left.bind (run row17503Orientation.signs 35 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a25175a853a851a887a384a1a381a081a371) = box17503_2_gram675_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a25175a853a851a887a384a1a381a081a371 box17503_2_gram675_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a251 box17503_2_gram675_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a285 box17503_2_gram675_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa24142a021a021a942989276a28592857285a9749543 box17503_2_gram675_run24_eq (box17503_2_gram675_run32_eq))))

def box17503_2_gram675 : Tree 11 := .close 35 0xa24142a021a021a942989276a28592857285a974954375a174a154a197819381438182a0a28571a49184748184a082a087a14081a25175a853a851a887a384a1a381a081a371
private theorem box17503_2_gram675_checked : box17503_2_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram674_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram675_run (by decide +kernel)

private def box17503_2_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram674_right.bind (run row17503Orientation.signs 7 0x90319381a25151a891a451a4a041))).map Grid.toRows)
private def box17503_2_gram676_run0 : Option (Grid 11) := box17503_2_gram676_run0Rows.map Grid.ofRows
private theorem box17503_2_gram676_run0_eq : (box17503_2_gram674_right.bind (run row17503Orientation.signs 7 0x90319381a25151a891a451a4a041)) = box17503_2_gram676_run0 := by decide +kernel

private theorem box17503_2_gram676_run : box17503_2_gram674_right.bind (run row17503Orientation.signs 7 0x90319381a25151a891a451a4a041) = box17503_2_gram676_run0 :=
  box17503_2_gram676_run0_eq

private def box17503_2_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram676_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram676_left : Option (Grid 11) := box17503_2_gram676_leftRows.map Grid.ofRows
private theorem box17503_2_gram676_left_eq : splitChild? row17503Orientation.signs box17503_2_gram676_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram676_left := by decide +kernel

private def box17503_2_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram676_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram676_right : Option (Grid 11) := box17503_2_gram676_rightRows.map Grid.ofRows
private theorem box17503_2_gram676_right_eq : splitChild? row17503Orientation.signs box17503_2_gram676_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram676_right := by decide +kernel

private def box17503_2_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram676_left.bind (run row17503Orientation.signs 8 0x90529285954321a053a8a285a37182a0a28582a054a14381a25151a850a882a584a1a381a081))).map Grid.toRows)
private def box17503_2_gram677_run0 : Option (Grid 11) := box17503_2_gram677_run0Rows.map Grid.ofRows
private theorem box17503_2_gram677_run0_eq : (box17503_2_gram676_left.bind (run row17503Orientation.signs 8 0x90529285954321a053a8a285a37182a0a28582a054a14381a25151a850a882a584a1a381a081)) = box17503_2_gram677_run0 := by decide +kernel

private def box17503_2_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram677_run0.bind (run row17503Orientation.signs 8 0x90529285954321a053a8a285a37182a0a28582a054a1))).map Grid.toRows)
private def box17503_2_gram677_run8 : Option (Grid 11) := box17503_2_gram677_run8Rows.map Grid.ofRows
private theorem box17503_2_gram677_run8_eq : (box17503_2_gram677_run0.bind (run row17503Orientation.signs 8 0x90529285954321a053a8a285a37182a0a28582a054a1)) = box17503_2_gram677_run8 := by decide +kernel

private def box17503_2_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram677_run8.bind (run row17503Orientation.signs 3 0x905292859543))).map Grid.toRows)
private def box17503_2_gram677_run16 : Option (Grid 11) := box17503_2_gram677_run16Rows.map Grid.ofRows
private theorem box17503_2_gram677_run16_eq : (box17503_2_gram677_run8.bind (run row17503Orientation.signs 3 0x905292859543)) = box17503_2_gram677_run16 := by decide +kernel

private theorem box17503_2_gram677_run : box17503_2_gram676_left.bind (run row17503Orientation.signs 19 0x90529285954321a053a8a285a37182a0a28582a054a14381a25151a850a882a584a1a381a081) = box17503_2_gram677_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90529285954321a053a8a285a37182a0a28582a054a14381a25151a850a882a584a1a381a081 box17503_2_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90529285954321a053a8a285a37182a0a28582a054a1 box17503_2_gram677_run8_eq (box17503_2_gram677_run16_eq))

private def box17503_2_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram677_run16 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram677_left : Option (Grid 11) := box17503_2_gram677_leftRows.map Grid.ofRows
private theorem box17503_2_gram677_left_eq : splitChild? row17503Orientation.signs box17503_2_gram677_run16 0 0 1 8 (133067410655974) false = box17503_2_gram677_left := by decide +kernel

private def box17503_2_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram677_run16 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram677_right : Option (Grid 11) := box17503_2_gram677_rightRows.map Grid.ofRows
private theorem box17503_2_gram677_right_eq : splitChild? row17503Orientation.signs box17503_2_gram677_run16 0 0 1 8 (133067410655974) true = box17503_2_gram677_right := by decide +kernel

private def box17503_2_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram677_left.bind (run row17503Orientation.signs 8 0xa940a920409892859084954384a1a9819381a08140818031))).map Grid.toRows)
private def box17503_2_gram678_run0 : Option (Grid 11) := box17503_2_gram678_run0Rows.map Grid.ofRows
private theorem box17503_2_gram678_run0_eq : (box17503_2_gram677_left.bind (run row17503Orientation.signs 8 0xa940a920409892859084954384a1a9819381a08140818031)) = box17503_2_gram678_run0 := by decide +kernel

private def box17503_2_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram678_run0.bind (run row17503Orientation.signs 4 0xa940a92040989285))).map Grid.toRows)
private def box17503_2_gram678_run8 : Option (Grid 11) := box17503_2_gram678_run8Rows.map Grid.ofRows
private theorem box17503_2_gram678_run8_eq : (box17503_2_gram678_run0.bind (run row17503Orientation.signs 4 0xa940a92040989285)) = box17503_2_gram678_run8 := by decide +kernel

private theorem box17503_2_gram678_run : box17503_2_gram677_left.bind (run row17503Orientation.signs 12 0xa940a920409892859084954384a1a9819381a08140818031) = box17503_2_gram678_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa940a920409892859084954384a1a9819381a08140818031 box17503_2_gram678_run0_eq (box17503_2_gram678_run8_eq)

def box17503_2_gram678 : Tree 11 := .close 12 0xa940a920409892859084954384a1a9819381a08140818031
private theorem box17503_2_gram678_checked : box17503_2_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram677_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram678_run (by decide +kernel)

private def box17503_2_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram677_right.bind (run row17503Orientation.signs 8 0xa9419180a920908491a284a140a1a981a0818031))).map Grid.toRows)
private def box17503_2_gram679_run0 : Option (Grid 11) := box17503_2_gram679_run0Rows.map Grid.ofRows
private theorem box17503_2_gram679_run0_eq : (box17503_2_gram677_right.bind (run row17503Orientation.signs 8 0xa9419180a920908491a284a140a1a981a0818031)) = box17503_2_gram679_run0 := by decide +kernel

private def box17503_2_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram679_run0.bind (run row17503Orientation.signs 2 0xa9419180))).map Grid.toRows)
private def box17503_2_gram679_run8 : Option (Grid 11) := box17503_2_gram679_run8Rows.map Grid.ofRows
private theorem box17503_2_gram679_run8_eq : (box17503_2_gram679_run0.bind (run row17503Orientation.signs 2 0xa9419180)) = box17503_2_gram679_run8 := by decide +kernel

private theorem box17503_2_gram679_run : box17503_2_gram677_right.bind (run row17503Orientation.signs 10 0xa9419180a920908491a284a140a1a981a0818031) = box17503_2_gram679_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa9419180a920908491a284a140a1a981a0818031 box17503_2_gram679_run0_eq (box17503_2_gram679_run8_eq)

def box17503_2_gram679 : Tree 11 := .close 10 0xa9419180a920908491a284a140a1a981a0818031
private theorem box17503_2_gram679_checked : box17503_2_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram677_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram679_run (by decide +kernel)

def box17503_2_gram677 : Tree 11 := .split 19 0x90529285954321a053a8a285a37182a0a28582a054a14381a25151a850a882a584a1a381a081 1 8 (133067410655974) box17503_2_gram678 box17503_2_gram679
private theorem box17503_2_gram677_checked : box17503_2_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram676_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram677_run box17503_2_gram677_left_eq box17503_2_gram677_right_eq box17503_2_gram678_checked box17503_2_gram679_checked

private def box17503_2_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram676_right.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a075a853a851a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram680_run0 : Option (Grid 11) := box17503_2_gram680_run0Rows.map Grid.ofRows
private theorem box17503_2_gram680_run0_eq : (box17503_2_gram676_right.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a075a853a851a887a384a140a1a381a081)) = box17503_2_gram680_run0 := by decide +kernel

private def box17503_2_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram680_run0.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a0))).map Grid.toRows)
private def box17503_2_gram680_run8 : Option (Grid 11) := box17503_2_gram680_run8Rows.map Grid.ofRows
private theorem box17503_2_gram680_run8_eq : (box17503_2_gram680_run0.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a0)) = box17503_2_gram680_run8 := by decide +kernel

private def box17503_2_gram680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram680_run8.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a285928595439781748193814381725182a042a0))).map Grid.toRows)
private def box17503_2_gram680_run16 : Option (Grid 11) := box17503_2_gram680_run16Rows.map Grid.ofRows
private theorem box17503_2_gram680_run16_eq : (box17503_2_gram680_run8.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a285928595439781748193814381725182a042a0)) = box17503_2_gram680_run16 := by decide +kernel

private def box17503_2_gram680_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram680_run16.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a2859285))).map Grid.toRows)
private def box17503_2_gram680_run24 : Option (Grid 11) := box17503_2_gram680_run24Rows.map Grid.ofRows
private theorem box17503_2_gram680_run24_eq : (box17503_2_gram680_run16.bind (run row17503Orientation.signs 8 0x74a274a1429882a772969276a2859285)) = box17503_2_gram680_run24 := by decide +kernel

private theorem box17503_2_gram680_run : box17503_2_gram676_right.bind (run row17503Orientation.signs 32 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a075a853a851a887a384a140a1a381a081) = box17503_2_gram680_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a075a853a851a887a384a140a1a381a081 box17503_2_gram680_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a0 box17503_2_gram680_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x74a274a1429882a772969276a285928595439781748193814381725182a042a0 box17503_2_gram680_run16_eq (box17503_2_gram680_run24_eq)))

def box17503_2_gram680 : Tree 11 := .close 32 0x74a274a1429882a772969276a285928595439781748193814381725182a042a021a0a285918487a175a154a184a082a075a853a851a887a384a140a1a381a081
private theorem box17503_2_gram680_checked : box17503_2_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram676_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram680_run (by decide +kernel)

def box17503_2_gram676 : Tree 11 := .split 7 0x90319381a25151a891a451a4a041 8 10 (-79303983267753) box17503_2_gram677 box17503_2_gram680
private theorem box17503_2_gram676_checked : box17503_2_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram674_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram676_run box17503_2_gram676_left_eq box17503_2_gram676_right_eq box17503_2_gram677_checked box17503_2_gram680_checked

def box17503_2_gram674 : Tree 11 := .split 1 0x8031 1 10 (130949914761344) box17503_2_gram675 box17503_2_gram676
private theorem box17503_2_gram674_checked : box17503_2_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram668_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram674_run box17503_2_gram674_left_eq box17503_2_gram674_right_eq box17503_2_gram675_checked box17503_2_gram676_checked

def box17503_2_gram668 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram669 box17503_2_gram674
private theorem box17503_2_gram668_checked : box17503_2_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram667_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram668_run box17503_2_gram668_left_eq box17503_2_gram668_right_eq box17503_2_gram669_checked box17503_2_gram674_checked

private theorem box17503_2_gram681_run : box17503_2_gram667_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram667_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram667_right

private def box17503_2_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram667_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram681_left : Option (Grid 11) := box17503_2_gram681_leftRows.map Grid.ofRows
private theorem box17503_2_gram681_left_eq : splitChild? row17503Orientation.signs box17503_2_gram667_right 0 0 1 8 (120579426961502) false = box17503_2_gram681_left := by decide +kernel

private def box17503_2_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram667_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram681_right : Option (Grid 11) := box17503_2_gram681_rightRows.map Grid.ofRows
private theorem box17503_2_gram681_right_eq : splitChild? row17503Orientation.signs box17503_2_gram667_right 0 0 1 8 (120579426961502) true = box17503_2_gram681_right := by decide +kernel

private def box17503_2_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram681_left.bind (run row17503Orientation.signs 8 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381408184a090a440a1a981a08187318031))).map Grid.toRows)
private def box17503_2_gram682_run0 : Option (Grid 11) := box17503_2_gram682_run0Rows.map Grid.ofRows
private theorem box17503_2_gram682_run0_eq : (box17503_2_gram681_left.bind (run row17503Orientation.signs 8 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381408184a090a440a1a981a08187318031)) = box17503_2_gram682_run0 := by decide +kernel

private def box17503_2_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram682_run0.bind (run row17503Orientation.signs 8 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381))).map Grid.toRows)
private def box17503_2_gram682_run8 : Option (Grid 11) := box17503_2_gram682_run8Rows.map Grid.ofRows
private theorem box17503_2_gram682_run8_eq : (box17503_2_gram682_run0.bind (run row17503Orientation.signs 8 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381)) = box17503_2_gram682_run8 := by decide +kernel

private def box17503_2_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram682_run8.bind (run row17503Orientation.signs 8 0x918487a3a34143104381403184a043104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_2_gram682_run16 : Option (Grid 11) := box17503_2_gram682_run16Rows.map Grid.ofRows
private theorem box17503_2_gram682_run16_eq : (box17503_2_gram682_run8.bind (run row17503Orientation.signs 8 0x918487a3a34143104381403184a043104381403184a043104381403184a0)) = box17503_2_gram682_run16 := by decide +kernel

private def box17503_2_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram682_run16.bind (run row17503Orientation.signs 7 0x918487a3a34143104381403184a0))).map Grid.toRows)
private def box17503_2_gram682_run24 : Option (Grid 11) := box17503_2_gram682_run24Rows.map Grid.ofRows
private theorem box17503_2_gram682_run24_eq : (box17503_2_gram682_run16.bind (run row17503Orientation.signs 7 0x918487a3a34143104381403184a0)) = box17503_2_gram682_run24 := by decide +kernel

private theorem box17503_2_gram682_run : box17503_2_gram681_left.bind (run row17503Orientation.signs 31 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381408184a090a440a1a981a08187318031) = box17503_2_gram682_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381408184a090a440a1a981a08187318031 box17503_2_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381 box17503_2_gram682_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x918487a3a34143104381403184a043104381403184a043104381403184a0 box17503_2_gram682_run16_eq (box17503_2_gram682_run24_eq)))

private def box17503_2_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram682_run24 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram682_left : Option (Grid 11) := box17503_2_gram682_leftRows.map Grid.ofRows
private theorem box17503_2_gram682_left_eq : splitChild? row17503Orientation.signs box17503_2_gram682_run24 0 0 1 10 (130949914761344) false = box17503_2_gram682_left := by decide +kernel

private def box17503_2_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram682_run24 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram682_right : Option (Grid 11) := box17503_2_gram682_rightRows.map Grid.ofRows
private theorem box17503_2_gram682_right_eq : splitChild? row17503Orientation.signs box17503_2_gram682_run24 0 0 1 10 (130949914761344) true = box17503_2_gram682_right := by decide +kernel

private def box17503_2_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram682_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_2_gram683_run0 : Option (Grid 11) := box17503_2_gram683_run0Rows.map Grid.ofRows
private theorem box17503_2_gram683_run0_eq : (box17503_2_gram682_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_2_gram683_run0 := by decide +kernel

private theorem box17503_2_gram683_run : box17503_2_gram682_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_2_gram683_run0 :=
  box17503_2_gram683_run0_eq

def box17503_2_gram683 : Tree 11 := .close 2 0x817387a1
private theorem box17503_2_gram683_checked : box17503_2_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram682_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram683_run (by decide +kernel)

private def box17503_2_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram682_right.bind (run row17503Orientation.signs 8 0x9052923132a095803270a2507230a31070a850a8a087908487a19381))).map Grid.toRows)
private def box17503_2_gram684_run0 : Option (Grid 11) := box17503_2_gram684_run0Rows.map Grid.ofRows
private theorem box17503_2_gram684_run0_eq : (box17503_2_gram682_right.bind (run row17503Orientation.signs 8 0x9052923132a095803270a2507230a31070a850a8a087908487a19381)) = box17503_2_gram684_run0 := by decide +kernel

private def box17503_2_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram684_run0.bind (run row17503Orientation.signs 6 0x9052923132a095803270a250))).map Grid.toRows)
private def box17503_2_gram684_run8 : Option (Grid 11) := box17503_2_gram684_run8Rows.map Grid.ofRows
private theorem box17503_2_gram684_run8_eq : (box17503_2_gram684_run0.bind (run row17503Orientation.signs 6 0x9052923132a095803270a250)) = box17503_2_gram684_run8 := by decide +kernel

private theorem box17503_2_gram684_run : box17503_2_gram682_right.bind (run row17503Orientation.signs 14 0x9052923132a095803270a2507230a31070a850a8a087908487a19381) = box17503_2_gram684_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9052923132a095803270a2507230a31070a850a8a087908487a19381 box17503_2_gram684_run0_eq (box17503_2_gram684_run8_eq)

def box17503_2_gram684 : Tree 11 := .close 14 0x9052923132a095803270a2507230a31070a850a8a087908487a19381
private theorem box17503_2_gram684_checked : box17503_2_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram682_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram684_run (by decide +kernel)

def box17503_2_gram682 : Tree 11 := .split 31 0x918487a3a34143104381403184a043104381403184a043104381403184a043104031438184a04310403143104381408184a090a440a1a981a08187318031 1 10 (130949914761344) box17503_2_gram683 box17503_2_gram684
private theorem box17503_2_gram682_checked : box17503_2_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram681_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram682_run box17503_2_gram682_left_eq box17503_2_gram682_right_eq box17503_2_gram683_checked box17503_2_gram684_checked

private def box17503_2_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram681_right.bind (run row17503Orientation.signs 6 0x51a8518353a8a381a0818031))).map Grid.toRows)
private def box17503_2_gram685_run0 : Option (Grid 11) := box17503_2_gram685_run0Rows.map Grid.ofRows
private theorem box17503_2_gram685_run0_eq : (box17503_2_gram681_right.bind (run row17503Orientation.signs 6 0x51a8518353a8a381a0818031)) = box17503_2_gram685_run0 := by decide +kernel

private theorem box17503_2_gram685_run : box17503_2_gram681_right.bind (run row17503Orientation.signs 6 0x51a8518353a8a381a0818031) = box17503_2_gram685_run0 :=
  box17503_2_gram685_run0_eq

private def box17503_2_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram685_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram685_left : Option (Grid 11) := box17503_2_gram685_leftRows.map Grid.ofRows
private theorem box17503_2_gram685_left_eq : splitChild? row17503Orientation.signs box17503_2_gram685_run0 0 0 1 10 (130949914761344) false = box17503_2_gram685_left := by decide +kernel

private def box17503_2_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram685_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram685_right : Option (Grid 11) := box17503_2_gram685_rightRows.map Grid.ofRows
private theorem box17503_2_gram685_right_eq : splitChild? row17503Orientation.signs box17503_2_gram685_run0 0 0 1 10 (130949914761344) true = box17503_2_gram685_right := by decide +kernel

private def box17503_2_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram685_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a075a8918487a384a140a1a381a081a251))).map Grid.toRows)
private def box17503_2_gram686_run0 : Option (Grid 11) := box17503_2_gram686_run0Rows.map Grid.ofRows
private theorem box17503_2_gram686_run0_eq : (box17503_2_gram685_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a075a8918487a384a140a1a381a081a251)) = box17503_2_gram686_run0 := by decide +kernel

private def box17503_2_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram686_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a0))).map Grid.toRows)
private def box17503_2_gram686_run8 : Option (Grid 11) := box17503_2_gram686_run8Rows.map Grid.ofRows
private theorem box17503_2_gram686_run8_eq : (box17503_2_gram686_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a0)) = box17503_2_gram686_run8 := by decide +kernel

private def box17503_2_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram686_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381))).map Grid.toRows)
private def box17503_2_gram686_run16 : Option (Grid 11) := box17503_2_gram686_run16Rows.map Grid.ofRows
private theorem box17503_2_gram686_run16_eq : (box17503_2_gram686_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381)) = box17503_2_gram686_run16 := by decide +kernel

private def box17503_2_gram686_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram686_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_2_gram686_run24 : Option (Grid 11) := box17503_2_gram686_run24Rows.map Grid.ofRows
private theorem box17503_2_gram686_run24_eq : (box17503_2_gram686_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_2_gram686_run24 := by decide +kernel

private theorem box17503_2_gram686_run : box17503_2_gram685_left.bind (run row17503Orientation.signs 25 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a075a8918487a384a140a1a381a081a251) = box17503_2_gram686_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a075a8918487a384a140a1a381a081a251 box17503_2_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a0 box17503_2_gram686_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x927692857285954375a154a1978193814381 box17503_2_gram686_run16_eq (box17503_2_gram686_run24_eq)))

def box17503_2_gram686 : Tree 11 := .close 25 0x927692857285954375a154a197819381438184a082a05187a087a285718387a182a075a8918487a384a140a1a381a081a251
private theorem box17503_2_gram686_checked : box17503_2_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram685_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram686_run (by decide +kernel)

private def box17503_2_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram685_right.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a1438184a082a053a851a840a1a371a251a041))).map Grid.toRows)
private def box17503_2_gram687_run0 : Option (Grid 11) := box17503_2_gram687_run0Rows.map Grid.ofRows
private theorem box17503_2_gram687_run0_eq : (box17503_2_gram685_right.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a1438184a082a053a851a840a1a371a251a041)) = box17503_2_gram687_run0 := by decide +kernel

private def box17503_2_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram687_run0.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a14381))).map Grid.toRows)
private def box17503_2_gram687_run8 : Option (Grid 11) := box17503_2_gram687_run8Rows.map Grid.ofRows
private theorem box17503_2_gram687_run8_eq : (box17503_2_gram687_run0.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a14381)) = box17503_2_gram687_run8 := by decide +kernel

private def box17503_2_gram687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram687_run8.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a2859285))).map Grid.toRows)
private def box17503_2_gram687_run16 : Option (Grid 11) := box17503_2_gram687_run16Rows.map Grid.ofRows
private theorem box17503_2_gram687_run16_eq : (box17503_2_gram687_run8.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a2859285)) = box17503_2_gram687_run16 := by decide +kernel

private def box17503_2_gram687_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram687_run16.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4))).map Grid.toRows)
private def box17503_2_gram687_run24 : Option (Grid 11) := box17503_2_gram687_run24Rows.map Grid.ofRows
private theorem box17503_2_gram687_run24_eq : (box17503_2_gram687_run16.bind (run row17503Orientation.signs 8 0x809490a29062a042603292a1a98121a032104298a28591a421a4)) = box17503_2_gram687_run24 := by decide +kernel

private def box17503_2_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram687_run24.bind (run row17503Orientation.signs 5 0x809490a29062a0426032))).map Grid.toRows)
private def box17503_2_gram687_run32 : Option (Grid 11) := box17503_2_gram687_run32Rows.map Grid.ofRows
private theorem box17503_2_gram687_run32_eq : (box17503_2_gram687_run24.bind (run row17503Orientation.signs 5 0x809490a29062a0426032)) = box17503_2_gram687_run32 := by decide +kernel

private theorem box17503_2_gram687_run : box17503_2_gram685_right.bind (run row17503Orientation.signs 37 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a1438184a082a053a851a840a1a371a251a041) = box17503_2_gram687_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a1438184a082a053a851a840a1a371a251a041 box17503_2_gram687_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a14381 box17503_2_gram687_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a2859285 box17503_2_gram687_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29062a042603292a1a98121a032104298a28591a421a4 box17503_2_gram687_run24_eq (box17503_2_gram687_run32_eq))))

def box17503_2_gram687 : Tree 11 := .close 37 0x809490a29062a042603292a1a98121a032104298a28591a421a4a98292a182a042a021a04298a28592859543a981938182a0a285918454a1438184a082a053a851a840a1a371a251a041
private theorem box17503_2_gram687_checked : box17503_2_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram685_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram687_run (by decide +kernel)

def box17503_2_gram685 : Tree 11 := .split 6 0x51a8518353a8a381a0818031 1 10 (130949914761344) box17503_2_gram686 box17503_2_gram687
private theorem box17503_2_gram685_checked : box17503_2_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram685_run box17503_2_gram685_left_eq box17503_2_gram685_right_eq box17503_2_gram686_checked box17503_2_gram687_checked

def box17503_2_gram681 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram682 box17503_2_gram685
private theorem box17503_2_gram681_checked : box17503_2_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram667_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram681_run box17503_2_gram681_left_eq box17503_2_gram681_right_eq box17503_2_gram682_checked box17503_2_gram685_checked

def box17503_2_gram667 : Tree 11 := .split 3 0x51a4a371a041 8 10 (-66392500394355) box17503_2_gram668 box17503_2_gram681
private theorem box17503_2_gram667_checked : box17503_2_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram659_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram667_run box17503_2_gram667_left_eq box17503_2_gram667_right_eq box17503_2_gram668_checked box17503_2_gram681_checked

def box17503_2_gram659 : Tree 11 := .split 0 0x0 1 10 (118038431887946) box17503_2_gram660 box17503_2_gram667
theorem box17503_2_gram659_checked : box17503_2_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram658_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram659_run box17503_2_gram659_left_eq box17503_2_gram659_right_eq box17503_2_gram660_checked box17503_2_gram667_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
