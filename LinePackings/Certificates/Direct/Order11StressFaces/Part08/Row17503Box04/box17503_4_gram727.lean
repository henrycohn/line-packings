module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram727_run : box17503_4_gram726_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram726_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram726_left

private def box17503_4_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram726_left 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram727_left : Option (Grid 11) := box17503_4_gram727_leftRows.map Grid.ofRows
private theorem box17503_4_gram727_left_eq : splitChild? row17503Orientation.signs box17503_4_gram726_left 0 0 1 10 (119471492268051) false = box17503_4_gram727_left := by decide +kernel

private def box17503_4_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram726_left 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram727_right : Option (Grid 11) := box17503_4_gram727_rightRows.map Grid.ofRows
private theorem box17503_4_gram727_right_eq : splitChild? row17503Orientation.signs box17503_4_gram726_left 0 0 1 10 (119471492268051) true = box17503_4_gram727_right := by decide +kernel

private def box17503_4_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram727_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_4_gram728_run0 : Option (Grid 11) := box17503_4_gram728_run0Rows.map Grid.ofRows
private theorem box17503_4_gram728_run0_eq : (box17503_4_gram727_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram728_run0 := by decide +kernel

private theorem box17503_4_gram728_run : box17503_4_gram727_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram728_run0 :=
  box17503_4_gram728_run0_eq

private def box17503_4_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram728_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram728_left : Option (Grid 11) := box17503_4_gram728_leftRows.map Grid.ofRows
private theorem box17503_4_gram728_left_eq : splitChild? row17503Orientation.signs box17503_4_gram728_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram728_left := by decide +kernel

private def box17503_4_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram728_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram728_right : Option (Grid 11) := box17503_4_gram728_rightRows.map Grid.ofRows
private theorem box17503_4_gram728_right_eq : splitChild? row17503Orientation.signs box17503_4_gram728_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram728_right := by decide +kernel

private def box17503_4_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram728_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_4_gram729_run0 : Option (Grid 11) := box17503_4_gram729_run0Rows.map Grid.ofRows
private theorem box17503_4_gram729_run0_eq : (box17503_4_gram728_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_4_gram729_run0 := by decide +kernel

private theorem box17503_4_gram729_run : box17503_4_gram728_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_4_gram729_run0 :=
  box17503_4_gram729_run0_eq

private def box17503_4_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram729_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram729_left : Option (Grid 11) := box17503_4_gram729_leftRows.map Grid.ofRows
private theorem box17503_4_gram729_left_eq : splitChild? row17503Orientation.signs box17503_4_gram729_run0 0 0 1 8 (121934801418028) false = box17503_4_gram729_left := by decide +kernel

private def box17503_4_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram729_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram729_right : Option (Grid 11) := box17503_4_gram729_rightRows.map Grid.ofRows
private theorem box17503_4_gram729_right_eq : splitChild? row17503Orientation.signs box17503_4_gram729_run0 0 0 1 8 (121934801418028) true = box17503_4_gram729_right := by decide +kernel

private def box17503_4_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram729_left.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a25151a887a3518384a1a381a08187318031))).map Grid.toRows)
private def box17503_4_gram730_run0 : Option (Grid 11) := box17503_4_gram730_run0Rows.map Grid.ofRows
private theorem box17503_4_gram730_run0_eq : (box17503_4_gram729_left.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a25151a887a3518384a1a381a08187318031)) = box17503_4_gram730_run0 := by decide +kernel

private def box17503_4_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram730_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a251))).map Grid.toRows)
private def box17503_4_gram730_run8 : Option (Grid 11) := box17503_4_gram730_run8Rows.map Grid.ofRows
private theorem box17503_4_gram730_run8_eq : (box17503_4_gram730_run0.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a251)) = box17503_4_gram730_run8 := by decide +kernel

private def box17503_4_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram730_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087))).map Grid.toRows)
private def box17503_4_gram730_run16 : Option (Grid 11) := box17503_4_gram730_run16Rows.map Grid.ofRows
private theorem box17503_4_gram730_run16_eq : (box17503_4_gram730_run8.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087)) = box17503_4_gram730_run16 := by decide +kernel

private def box17503_4_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram730_run16.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a0))).map Grid.toRows)
private def box17503_4_gram730_run24 : Option (Grid 11) := box17503_4_gram730_run24Rows.map Grid.ofRows
private theorem box17503_4_gram730_run24_eq : (box17503_4_gram730_run16.bind (run row17503Orientation.signs 8 0x927692857285954354a197819381438184a0)) = box17503_4_gram730_run24 := by decide +kernel

private def box17503_4_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram730_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_4_gram730_run32 : Option (Grid 11) := box17503_4_gram730_run32Rows.map Grid.ofRows
private theorem box17503_4_gram730_run32_eq : (box17503_4_gram730_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_4_gram730_run32 := by decide +kernel

private theorem box17503_4_gram730_run : box17503_4_gram729_left.bind (run row17503Orientation.signs 33 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a25151a887a3518384a1a381a08187318031) = box17503_4_gram730_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a25151a887a3518384a1a381a08187318031 box17503_4_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a251 box17503_4_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087 box17503_4_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x927692857285954354a197819381438184a0 box17503_4_gram730_run24_eq (box17503_4_gram730_run32_eq))))

def box17503_4_gram730 : Tree 11 := .close 33 0x927692857285954354a197819381438184a082a0a25075a853a850a8a3875187a087918471837083817350a287a14081a25151a887a3518384a1a381a08187318031
private theorem box17503_4_gram730_checked : box17503_4_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram729_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram730_run (by decide +kernel)

private def box17503_4_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram729_right.bind (run row17503Orientation.signs 8 0x51a870a85183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_4_gram731_run0 : Option (Grid 11) := box17503_4_gram731_run0Rows.map Grid.ofRows
private theorem box17503_4_gram731_run0_eq : (box17503_4_gram729_right.bind (run row17503Orientation.signs 8 0x51a870a85183a08153a8a083a3818031)) = box17503_4_gram731_run0 := by decide +kernel

private theorem box17503_4_gram731_run : box17503_4_gram729_right.bind (run row17503Orientation.signs 8 0x51a870a85183a08153a8a083a3818031) = box17503_4_gram731_run0 :=
  box17503_4_gram731_run0_eq

private def box17503_4_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram731_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram731_left : Option (Grid 11) := box17503_4_gram731_leftRows.map Grid.ofRows
private theorem box17503_4_gram731_left_eq : splitChild? row17503Orientation.signs box17503_4_gram731_run0 0 0 1 10 (106655564436005) false = box17503_4_gram731_left := by decide +kernel

private def box17503_4_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram731_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram731_right : Option (Grid 11) := box17503_4_gram731_rightRows.map Grid.ofRows
private theorem box17503_4_gram731_right_eq : splitChild? row17503Orientation.signs box17503_4_gram731_run0 0 0 1 10 (106655564436005) true = box17503_4_gram731_right := by decide +kernel

private def box17503_4_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram731_left.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087918487a384a182a1a381a081a371a251))).map Grid.toRows)
private def box17503_4_gram732_run0 : Option (Grid 11) := box17503_4_gram732_run0Rows.map Grid.ofRows
private theorem box17503_4_gram732_run0_eq : (box17503_4_gram731_left.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087918487a384a182a1a381a081a371a251)) = box17503_4_gram732_run0 := by decide +kernel

private def box17503_4_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram732_run0.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087))).map Grid.toRows)
private def box17503_4_gram732_run8 : Option (Grid 11) := box17503_4_gram732_run8Rows.map Grid.ofRows
private theorem box17503_4_gram732_run8_eq : (box17503_4_gram732_run0.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087)) = box17503_4_gram732_run8 := by decide +kernel

private def box17503_4_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram732_run8.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a4))).map Grid.toRows)
private def box17503_4_gram732_run16 : Option (Grid 11) := box17503_4_gram732_run16Rows.map Grid.ofRows
private theorem box17503_4_gram732_run16_eq : (box17503_4_gram732_run8.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a4)) = box17503_4_gram732_run16 := by decide +kernel

private def box17503_4_gram732_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram732_run16.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a2517251))).map Grid.toRows)
private def box17503_4_gram732_run24 : Option (Grid 11) := box17503_4_gram732_run24Rows.map Grid.ofRows
private theorem box17503_4_gram732_run24_eq : (box17503_4_gram732_run16.bind (run row17503Orientation.signs 8 0x9276928572859574976275a154a192a19781a2517251)) = box17503_4_gram732_run24 := by decide +kernel

private def box17503_4_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram732_run24.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_4_gram732_run32 : Option (Grid 11) := box17503_4_gram732_run32Rows.map Grid.ofRows
private theorem box17503_4_gram732_run32_eq : (box17503_4_gram732_run24.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_4_gram732_run32 := by decide +kernel

private theorem box17503_4_gram732_run : box17503_4_gram731_left.bind (run row17503Orientation.signs 35 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087918487a384a182a1a381a081a371a251) = box17503_4_gram732_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087918487a384a182a1a381a081a371a251 box17503_4_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087 box17503_4_gram732_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a4 box17503_4_gram732_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928572859574976275a154a192a19781a2517251 box17503_4_gram732_run24_eq (box17503_4_gram732_run32_eq))))

def box17503_4_gram732 : Tree 11 := .close 35 0x9276928572859574976275a154a192a19781a251725182a021a05187a0879276a285728597a487a175a174a1a981748182a075a8a087918487a384a182a1a381a081a371a251
private theorem box17503_4_gram732_checked : box17503_4_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram732_run (by decide +kernel)

private def box17503_4_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram731_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a8918487a384a1a371))).map Grid.toRows)
private def box17503_4_gram733_run0 : Option (Grid 11) := box17503_4_gram733_run0Rows.map Grid.ofRows
private theorem box17503_4_gram733_run0_eq : (box17503_4_gram731_right.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a8918487a384a1a371)) = box17503_4_gram733_run0 := by decide +kernel

private def box17503_4_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram733_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a1))).map Grid.toRows)
private def box17503_4_gram733_run8 : Option (Grid 11) := box17503_4_gram733_run8Rows.map Grid.ofRows
private theorem box17503_4_gram733_run8_eq : (box17503_4_gram733_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a1)) = box17503_4_gram733_run8 := by decide +kernel

private def box17503_4_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram733_run8.bind (run row17503Orientation.signs 7 0x312021a99276a28572859184a974))).map Grid.toRows)
private def box17503_4_gram733_run16 : Option (Grid 11) := box17503_4_gram733_run16Rows.map Grid.ofRows
private theorem box17503_4_gram733_run16_eq : (box17503_4_gram733_run8.bind (run row17503Orientation.signs 7 0x312021a99276a28572859184a974)) = box17503_4_gram733_run16 := by decide +kernel

private theorem box17503_4_gram733_run : box17503_4_gram731_right.bind (run row17503Orientation.signs 23 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a8918487a384a1a371) = box17503_4_gram733_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a8918487a384a1a371 box17503_4_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a1 box17503_4_gram733_run8_eq (box17503_4_gram733_run16_eq))

def box17503_4_gram733 : Tree 11 := .close 23 0x312021a99276a28572859184a97475a174a19781748184a082a0a08787a14081a25175a851a8918487a384a1a371
private theorem box17503_4_gram733_checked : box17503_4_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram731_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram733_run (by decide +kernel)

def box17503_4_gram731 : Tree 11 := .split 8 0x51a870a85183a08153a8a083a3818031 1 10 (106655564436005) box17503_4_gram732 box17503_4_gram733
private theorem box17503_4_gram731_checked : box17503_4_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram729_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram731_run box17503_4_gram731_left_eq box17503_4_gram731_right_eq box17503_4_gram732_checked box17503_4_gram733_checked

def box17503_4_gram729 : Tree 11 := .split 2 0x53a8a381 1 8 (121934801418028) box17503_4_gram730 box17503_4_gram731
private theorem box17503_4_gram729_checked : box17503_4_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram728_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram729_run box17503_4_gram729_left_eq box17503_4_gram729_right_eq box17503_4_gram730_checked box17503_4_gram731_checked

private def box17503_4_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram728_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_4_gram734_run0 : Option (Grid 11) := box17503_4_gram734_run0Rows.map Grid.ofRows
private theorem box17503_4_gram734_run0_eq : (box17503_4_gram728_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_4_gram734_run0 := by decide +kernel

private theorem box17503_4_gram734_run : box17503_4_gram728_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_4_gram734_run0 :=
  box17503_4_gram734_run0_eq

private def box17503_4_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram734_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram734_left : Option (Grid 11) := box17503_4_gram734_leftRows.map Grid.ofRows
private theorem box17503_4_gram734_left_eq : splitChild? row17503Orientation.signs box17503_4_gram734_run0 0 0 1 8 (121934801418028) false = box17503_4_gram734_left := by decide +kernel

private def box17503_4_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram734_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram734_right : Option (Grid 11) := box17503_4_gram734_rightRows.map Grid.ofRows
private theorem box17503_4_gram734_right_eq : splitChild? row17503Orientation.signs box17503_4_gram734_run0 0 0 1 8 (121934801418028) true = box17503_4_gram734_right := by decide +kernel

private def box17503_4_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram734_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_4_gram735_run0 : Option (Grid 11) := box17503_4_gram735_run0Rows.map Grid.ofRows
private theorem box17503_4_gram735_run0_eq : (box17503_4_gram734_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_4_gram735_run0 := by decide +kernel

private theorem box17503_4_gram735_run : box17503_4_gram734_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_4_gram735_run0 :=
  box17503_4_gram735_run0_eq

def box17503_4_gram735 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_4_gram735_checked : box17503_4_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram734_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram735_run (by decide +kernel)

private def box17503_4_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram734_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183708387a1a25151a887a35183a3818031))).map Grid.toRows)
private def box17503_4_gram736_run0 : Option (Grid 11) := box17503_4_gram736_run0Rows.map Grid.ofRows
private theorem box17503_4_gram736_run0_eq : (box17503_4_gram734_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183708387a1a25151a887a35183a3818031)) = box17503_4_gram736_run0 := by decide +kernel

private def box17503_4_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram736_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183))).map Grid.toRows)
private def box17503_4_gram736_run8 : Option (Grid 11) := box17503_4_gram736_run8Rows.map Grid.ofRows
private theorem box17503_4_gram736_run8_eq : (box17503_4_gram736_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183)) = box17503_4_gram736_run8 := by decide +kernel

private def box17503_4_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram736_run8.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a2857285a974))).map Grid.toRows)
private def box17503_4_gram736_run16 : Option (Grid 11) := box17503_4_gram736_run16Rows.map Grid.ofRows
private theorem box17503_4_gram736_run16_eq : (box17503_4_gram736_run8.bind (run row17503Orientation.signs 7 0xa21021a9a0879276a2857285a974)) = box17503_4_gram736_run16 := by decide +kernel

private theorem box17503_4_gram736_run : box17503_4_gram734_right.bind (run row17503Orientation.signs 23 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183708387a1a25151a887a35183a3818031) = box17503_4_gram736_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183708387a1a25151a887a35183a3818031 box17503_4_gram736_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183 box17503_4_gram736_run8_eq (box17503_4_gram736_run16_eq))

def box17503_4_gram736 : Tree 11 := .close 23 0xa21021a9a0879276a2857285a97474a197817481873182a075a8a0877183708387a1a25151a887a35183a3818031
private theorem box17503_4_gram736_checked : box17503_4_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram734_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram736_run (by decide +kernel)

def box17503_4_gram734 : Tree 11 := .split 2 0x53a8a381 1 8 (121934801418028) box17503_4_gram735 box17503_4_gram736
private theorem box17503_4_gram734_checked : box17503_4_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram728_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram734_run box17503_4_gram734_left_eq box17503_4_gram734_right_eq box17503_4_gram735_checked box17503_4_gram736_checked

def box17503_4_gram728 : Tree 11 := .split 1 0xa371 8 10 (-68207780939867) box17503_4_gram729 box17503_4_gram734
private theorem box17503_4_gram728_checked : box17503_4_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram727_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram728_run box17503_4_gram728_left_eq box17503_4_gram728_right_eq box17503_4_gram729_checked box17503_4_gram734_checked

private def box17503_4_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram727_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_4_gram737_run0 : Option (Grid 11) := box17503_4_gram737_run0Rows.map Grid.ofRows
private theorem box17503_4_gram737_run0_eq : (box17503_4_gram727_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_4_gram737_run0 := by decide +kernel

private theorem box17503_4_gram737_run : box17503_4_gram727_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_4_gram737_run0 :=
  box17503_4_gram737_run0_eq

private def box17503_4_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram737_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram737_left : Option (Grid 11) := box17503_4_gram737_leftRows.map Grid.ofRows
private theorem box17503_4_gram737_left_eq : splitChild? row17503Orientation.signs box17503_4_gram737_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram737_left := by decide +kernel

private def box17503_4_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram737_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram737_right : Option (Grid 11) := box17503_4_gram737_rightRows.map Grid.ofRows
private theorem box17503_4_gram737_right_eq : splitChild? row17503Orientation.signs box17503_4_gram737_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram737_right := by decide +kernel

private theorem box17503_4_gram738_run : box17503_4_gram737_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram737_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram737_left

private def box17503_4_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram737_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram738_left : Option (Grid 11) := box17503_4_gram738_leftRows.map Grid.ofRows
private theorem box17503_4_gram738_left_eq : splitChild? row17503Orientation.signs box17503_4_gram737_left 0 0 1 8 (121934801418028) false = box17503_4_gram738_left := by decide +kernel

private def box17503_4_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram737_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram738_right : Option (Grid 11) := box17503_4_gram738_rightRows.map Grid.ofRows
private theorem box17503_4_gram738_right_eq : splitChild? row17503Orientation.signs box17503_4_gram737_left 0 0 1 8 (121934801418028) true = box17503_4_gram738_right := by decide +kernel

private def box17503_4_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram738_left.bind (run row17503Orientation.signs 7 0x4081904184a0a081408187318031))).map Grid.toRows)
private def box17503_4_gram739_run0 : Option (Grid 11) := box17503_4_gram739_run0Rows.map Grid.ofRows
private theorem box17503_4_gram739_run0_eq : (box17503_4_gram738_left.bind (run row17503Orientation.signs 7 0x4081904184a0a081408187318031)) = box17503_4_gram739_run0 := by decide +kernel

private theorem box17503_4_gram739_run : box17503_4_gram738_left.bind (run row17503Orientation.signs 7 0x4081904184a0a081408187318031) = box17503_4_gram739_run0 :=
  box17503_4_gram739_run0_eq

private def box17503_4_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram739_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram739_left : Option (Grid 11) := box17503_4_gram739_leftRows.map Grid.ofRows
private theorem box17503_4_gram739_left_eq : splitChild? row17503Orientation.signs box17503_4_gram739_run0 0 0 1 10 (132287420100097) false = box17503_4_gram739_left := by decide +kernel

private def box17503_4_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram739_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram739_right : Option (Grid 11) := box17503_4_gram739_rightRows.map Grid.ofRows
private theorem box17503_4_gram739_right_eq : splitChild? row17503Orientation.signs box17503_4_gram739_run0 0 0 1 10 (132287420100097) true = box17503_4_gram739_right := by decide +kernel

private def box17503_4_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram739_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1a25184a051a870a887a3a381a081a371))).map Grid.toRows)
private def box17503_4_gram740_run0 : Option (Grid 11) := box17503_4_gram740_run0Rows.map Grid.ofRows
private theorem box17503_4_gram740_run0_eq : (box17503_4_gram739_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1a25184a051a870a887a3a381a081a371)) = box17503_4_gram740_run0 := by decide +kernel

private def box17503_4_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram740_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1))).map Grid.toRows)
private def box17503_4_gram740_run8 : Option (Grid 11) := box17503_4_gram740_run8Rows.map Grid.ofRows
private theorem box17503_4_gram740_run8_eq : (box17503_4_gram740_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1)) = box17503_4_gram740_run8 := by decide +kernel

private def box17503_4_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram740_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859184a981))).map Grid.toRows)
private def box17503_4_gram740_run16 : Option (Grid 11) := box17503_4_gram740_run16Rows.map Grid.ofRows
private theorem box17503_4_gram740_run16_eq : (box17503_4_gram740_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572859184a981)) = box17503_4_gram740_run16 := by decide +kernel

private theorem box17503_4_gram740_run : box17503_4_gram739_left.bind (run row17503Orientation.signs 24 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1a25184a051a870a887a3a381a081a371) = box17503_4_gram740_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1a25184a051a870a887a3a381a081a371 box17503_4_gram740_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1 box17503_4_gram740_run8_eq (box17503_4_gram740_run16_eq))

def box17503_4_gram740 : Tree 11 := .close 24 0x321032a921a99276a28572859184a9819781938184a082a075a8a087918487a1a25184a051a870a887a3a381a081a371
private theorem box17503_4_gram740_checked : box17503_4_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram739_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram740_run (by decide +kernel)

private def box17503_4_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram739_right.bind (run row17503Orientation.signs 3 0x408184a0a041))).map Grid.toRows)
private def box17503_4_gram741_run0 : Option (Grid 11) := box17503_4_gram741_run0Rows.map Grid.ofRows
private theorem box17503_4_gram741_run0_eq : (box17503_4_gram739_right.bind (run row17503Orientation.signs 3 0x408184a0a041)) = box17503_4_gram741_run0 := by decide +kernel

private theorem box17503_4_gram741_run : box17503_4_gram739_right.bind (run row17503Orientation.signs 3 0x408184a0a041) = box17503_4_gram741_run0 :=
  box17503_4_gram741_run0_eq

private def box17503_4_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram741_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram741_left : Option (Grid 11) := box17503_4_gram741_leftRows.map Grid.ofRows
private theorem box17503_4_gram741_left_eq : splitChild? row17503Orientation.signs box17503_4_gram741_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram741_left := by decide +kernel

private def box17503_4_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram741_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram741_right : Option (Grid 11) := box17503_4_gram741_rightRows.map Grid.ofRows
private theorem box17503_4_gram741_right_eq : splitChild? row17503Orientation.signs box17503_4_gram741_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram741_right := by decide +kernel

private def box17503_4_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram741_left.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954397819381438182a075a882a59184718387a154a1a25184a053a851a887a3a381))).map Grid.toRows)
private def box17503_4_gram742_run0 : Option (Grid 11) := box17503_4_gram742_run0Rows.map Grid.ofRows
private theorem box17503_4_gram742_run0_eq : (box17503_4_gram741_left.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954397819381438182a075a882a59184718387a154a1a25184a053a851a887a3a381)) = box17503_4_gram742_run0 := by decide +kernel

private def box17503_4_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram742_run0.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954397819381438182a075a882a591847183))).map Grid.toRows)
private def box17503_4_gram742_run8 : Option (Grid 11) := box17503_4_gram742_run8Rows.map Grid.ofRows
private theorem box17503_4_gram742_run8_eq : (box17503_4_gram742_run0.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954397819381438182a075a882a591847183)) = box17503_4_gram742_run8 := by decide +kernel

private def box17503_4_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram742_run8.bind (run row17503Orientation.signs 7 0xa28772969276a285928572859543))).map Grid.toRows)
private def box17503_4_gram742_run16 : Option (Grid 11) := box17503_4_gram742_run16Rows.map Grid.ofRows
private theorem box17503_4_gram742_run16_eq : (box17503_4_gram742_run8.bind (run row17503Orientation.signs 7 0xa28772969276a285928572859543)) = box17503_4_gram742_run16 := by decide +kernel

private theorem box17503_4_gram742_run : box17503_4_gram741_left.bind (run row17503Orientation.signs 23 0xa28772969276a28592857285954397819381438182a075a882a59184718387a154a1a25184a053a851a887a3a381) = box17503_4_gram742_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28772969276a28592857285954397819381438182a075a882a59184718387a154a1a25184a053a851a887a3a381 box17503_4_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28772969276a28592857285954397819381438182a075a882a591847183 box17503_4_gram742_run8_eq (box17503_4_gram742_run16_eq))

def box17503_4_gram742 : Tree 11 := .close 23 0xa28772969276a28592857285954397819381438182a075a882a59184718387a154a1a25184a053a851a887a3a381
private theorem box17503_4_gram742_checked : box17503_4_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram741_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram742_run (by decide +kernel)

private def box17503_4_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram741_right.bind (run row17503Orientation.signs 8 0x905292a1a981a28591849084954354a193814381408184a082a0a250215053a851a850a89184a381a081408184a0))).map Grid.toRows)
private def box17503_4_gram743_run0 : Option (Grid 11) := box17503_4_gram743_run0Rows.map Grid.ofRows
private theorem box17503_4_gram743_run0_eq : (box17503_4_gram741_right.bind (run row17503Orientation.signs 8 0x905292a1a981a28591849084954354a193814381408184a082a0a250215053a851a850a89184a381a081408184a0)) = box17503_4_gram743_run0 := by decide +kernel

private def box17503_4_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram743_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a28591849084954354a193814381408184a082a0a2502150))).map Grid.toRows)
private def box17503_4_gram743_run8 : Option (Grid 11) := box17503_4_gram743_run8Rows.map Grid.ofRows
private theorem box17503_4_gram743_run8_eq : (box17503_4_gram743_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a28591849084954354a193814381408184a082a0a2502150)) = box17503_4_gram743_run8 := by decide +kernel

private def box17503_4_gram743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram743_run8.bind (run row17503Orientation.signs 7 0x905292a1a981a285918490849543))).map Grid.toRows)
private def box17503_4_gram743_run16 : Option (Grid 11) := box17503_4_gram743_run16Rows.map Grid.ofRows
private theorem box17503_4_gram743_run16_eq : (box17503_4_gram743_run8.bind (run row17503Orientation.signs 7 0x905292a1a981a285918490849543)) = box17503_4_gram743_run16 := by decide +kernel

private theorem box17503_4_gram743_run : box17503_4_gram741_right.bind (run row17503Orientation.signs 23 0x905292a1a981a28591849084954354a193814381408184a082a0a250215053a851a850a89184a381a081408184a0) = box17503_4_gram743_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a1a981a28591849084954354a193814381408184a082a0a250215053a851a850a89184a381a081408184a0 box17503_4_gram743_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a981a28591849084954354a193814381408184a082a0a2502150 box17503_4_gram743_run8_eq (box17503_4_gram743_run16_eq))

def box17503_4_gram743 : Tree 11 := .close 23 0x905292a1a981a28591849084954354a193814381408184a082a0a250215053a851a850a89184a381a081408184a0
private theorem box17503_4_gram743_checked : box17503_4_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram741_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram743_run (by decide +kernel)

def box17503_4_gram741 : Tree 11 := .split 3 0x408184a0a041 8 10 (-81023708771913) box17503_4_gram742 box17503_4_gram743
private theorem box17503_4_gram741_checked : box17503_4_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram739_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram741_run box17503_4_gram741_left_eq box17503_4_gram741_right_eq box17503_4_gram742_checked box17503_4_gram743_checked

def box17503_4_gram739 : Tree 11 := .split 7 0x4081904184a0a081408187318031 1 10 (132287420100097) box17503_4_gram740 box17503_4_gram741
private theorem box17503_4_gram739_checked : box17503_4_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram738_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram739_run box17503_4_gram739_left_eq box17503_4_gram739_right_eq box17503_4_gram740_checked box17503_4_gram741_checked

private def box17503_4_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram738_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_4_gram744_run0 : Option (Grid 11) := box17503_4_gram744_run0Rows.map Grid.ofRows
private theorem box17503_4_gram744_run0_eq : (box17503_4_gram738_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_4_gram744_run0 := by decide +kernel

private theorem box17503_4_gram744_run : box17503_4_gram738_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_4_gram744_run0 :=
  box17503_4_gram744_run0_eq

private def box17503_4_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram744_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram744_left : Option (Grid 11) := box17503_4_gram744_leftRows.map Grid.ofRows
private theorem box17503_4_gram744_left_eq : splitChild? row17503Orientation.signs box17503_4_gram744_run0 0 0 1 10 (132287420100097) false = box17503_4_gram744_left := by decide +kernel

private def box17503_4_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram744_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram744_right : Option (Grid 11) := box17503_4_gram744_rightRows.map Grid.ofRows
private theorem box17503_4_gram744_right_eq : splitChild? row17503Orientation.signs box17503_4_gram744_run0 0 0 1 10 (132287420100097) true = box17503_4_gram744_right := by decide +kernel

private def box17503_4_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram744_left.bind (run row17503Orientation.signs 4 0xa25151a884a1a081))).map Grid.toRows)
private def box17503_4_gram745_run0 : Option (Grid 11) := box17503_4_gram745_run0Rows.map Grid.ofRows
private theorem box17503_4_gram745_run0_eq : (box17503_4_gram744_left.bind (run row17503Orientation.signs 4 0xa25151a884a1a081)) = box17503_4_gram745_run0 := by decide +kernel

private theorem box17503_4_gram745_run : box17503_4_gram744_left.bind (run row17503Orientation.signs 4 0xa25151a884a1a081) = box17503_4_gram745_run0 :=
  box17503_4_gram745_run0_eq

private def box17503_4_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram745_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram745_left : Option (Grid 11) := box17503_4_gram745_leftRows.map Grid.ofRows
private theorem box17503_4_gram745_left_eq : splitChild? row17503Orientation.signs box17503_4_gram745_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram745_left := by decide +kernel

private def box17503_4_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram745_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram745_right : Option (Grid 11) := box17503_4_gram745_rightRows.map Grid.ofRows
private theorem box17503_4_gram745_right_eq : splitChild? row17503Orientation.signs box17503_4_gram745_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram745_right := by decide +kernel

private def box17503_4_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram745_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a087a154a14081a25153a851a887a3a381))).map Grid.toRows)
private def box17503_4_gram746_run0 : Option (Grid 11) := box17503_4_gram746_run0Rows.map Grid.ofRows
private theorem box17503_4_gram746_run0_eq : (box17503_4_gram745_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a087a154a14081a25153a851a887a3a381)) = box17503_4_gram746_run0 := by decide +kernel

private def box17503_4_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram746_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a0))).map Grid.toRows)
private def box17503_4_gram746_run8 : Option (Grid 11) := box17503_4_gram746_run8Rows.map Grid.ofRows
private theorem box17503_4_gram746_run8_eq : (box17503_4_gram746_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a0)) = box17503_4_gram746_run8 := by decide +kernel

private def box17503_4_gram746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram746_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954372a197819381438182a042a0))).map Grid.toRows)
private def box17503_4_gram746_run16 : Option (Grid 11) := box17503_4_gram746_run16Rows.map Grid.ofRows
private theorem box17503_4_gram746_run16_eq : (box17503_4_gram746_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954372a197819381438182a042a0)) = box17503_4_gram746_run16 := by decide +kernel

private def box17503_4_gram746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram746_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_4_gram746_run24 : Option (Grid 11) := box17503_4_gram746_run24Rows.map Grid.ofRows
private theorem box17503_4_gram746_run24_eq : (box17503_4_gram746_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_4_gram746_run24 := by decide +kernel

private theorem box17503_4_gram746_run : box17503_4_gram745_left.bind (run row17503Orientation.signs 30 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a087a154a14081a25153a851a887a3a381) = box17503_4_gram746_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a087a154a14081a25153a851a887a3a381 box17503_4_gram746_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a0 box17503_4_gram746_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a2859285954372a197819381438182a042a0 box17503_4_gram746_run16_eq (box17503_4_gram746_run24_eq)))

def box17503_4_gram746 : Tree 11 := .close 30 0x429882a742a772969276a2859285954372a197819381438182a042a021a0a28571a4918474a1748184a082a087a154a14081a25153a851a887a3a381
private theorem box17503_4_gram746_checked : box17503_4_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram745_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram746_run (by decide +kernel)

private def box17503_4_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram745_right.bind (run row17503Orientation.signs 8 0x92769285954397819381438182a072a8a285918487a154a184a082a053a851a8a28587a384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_4_gram747_run0 : Option (Grid 11) := box17503_4_gram747_run0Rows.map Grid.ofRows
private theorem box17503_4_gram747_run0_eq : (box17503_4_gram745_right.bind (run row17503Orientation.signs 8 0x92769285954397819381438182a072a8a285918487a154a184a082a053a851a8a28587a384a140a1a381a08182a0)) = box17503_4_gram747_run0 := by decide +kernel

private def box17503_4_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram747_run0.bind (run row17503Orientation.signs 8 0x92769285954397819381438182a072a8a285918487a154a184a082a053a8))).map Grid.toRows)
private def box17503_4_gram747_run8 : Option (Grid 11) := box17503_4_gram747_run8Rows.map Grid.ofRows
private theorem box17503_4_gram747_run8_eq : (box17503_4_gram747_run0.bind (run row17503Orientation.signs 8 0x92769285954397819381438182a072a8a285918487a154a184a082a053a8)) = box17503_4_gram747_run8 := by decide +kernel

private def box17503_4_gram747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram747_run8.bind (run row17503Orientation.signs 7 0x92769285954397819381438182a0))).map Grid.toRows)
private def box17503_4_gram747_run16 : Option (Grid 11) := box17503_4_gram747_run16Rows.map Grid.ofRows
private theorem box17503_4_gram747_run16_eq : (box17503_4_gram747_run8.bind (run row17503Orientation.signs 7 0x92769285954397819381438182a0)) = box17503_4_gram747_run16 := by decide +kernel

private theorem box17503_4_gram747_run : box17503_4_gram745_right.bind (run row17503Orientation.signs 23 0x92769285954397819381438182a072a8a285918487a154a184a082a053a851a8a28587a384a140a1a381a08182a0) = box17503_4_gram747_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92769285954397819381438182a072a8a285918487a154a184a082a053a851a8a28587a384a140a1a381a08182a0 box17503_4_gram747_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92769285954397819381438182a072a8a285918487a154a184a082a053a8 box17503_4_gram747_run8_eq (box17503_4_gram747_run16_eq))

def box17503_4_gram747 : Tree 11 := .close 23 0x92769285954397819381438182a072a8a285918487a154a184a082a053a851a8a28587a384a140a1a381a08182a0
private theorem box17503_4_gram747_checked : box17503_4_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram745_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram747_run (by decide +kernel)

def box17503_4_gram745 : Tree 11 := .split 4 0xa25151a884a1a081 8 10 (-81023708771913) box17503_4_gram746 box17503_4_gram747
private theorem box17503_4_gram745_checked : box17503_4_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram744_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram745_run box17503_4_gram745_left_eq box17503_4_gram745_right_eq box17503_4_gram746_checked box17503_4_gram747_checked

private def box17503_4_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram744_right.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_4_gram748_run0 : Option (Grid 11) := box17503_4_gram748_run0Rows.map Grid.ofRows
private theorem box17503_4_gram748_run0_eq : (box17503_4_gram744_right.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_4_gram748_run0 := by decide +kernel

private theorem box17503_4_gram748_run : box17503_4_gram744_right.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_4_gram748_run0 :=
  box17503_4_gram748_run0_eq

private def box17503_4_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram748_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram748_left : Option (Grid 11) := box17503_4_gram748_leftRows.map Grid.ofRows
private theorem box17503_4_gram748_left_eq : splitChild? row17503Orientation.signs box17503_4_gram748_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram748_left := by decide +kernel

private def box17503_4_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram748_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram748_right : Option (Grid 11) := box17503_4_gram748_rightRows.map Grid.ofRows
private theorem box17503_4_gram748_right_eq : splitChild? row17503Orientation.signs box17503_4_gram748_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram748_right := by decide +kernel

private def box17503_4_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram748_left.bind (run row17503Orientation.signs 8 0x906221a0a28592a182a021a0a28582a0605254a1a25153a851a850a882a584a1a981a381a081))).map Grid.toRows)
private def box17503_4_gram749_run0 : Option (Grid 11) := box17503_4_gram749_run0Rows.map Grid.ofRows
private theorem box17503_4_gram749_run0_eq : (box17503_4_gram748_left.bind (run row17503Orientation.signs 8 0x906221a0a28592a182a021a0a28582a0605254a1a25153a851a850a882a584a1a981a381a081)) = box17503_4_gram749_run0 := by decide +kernel

private def box17503_4_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram749_run0.bind (run row17503Orientation.signs 8 0x906221a0a28592a182a021a0a28582a0605254a1a251))).map Grid.toRows)
private def box17503_4_gram749_run8 : Option (Grid 11) := box17503_4_gram749_run8Rows.map Grid.ofRows
private theorem box17503_4_gram749_run8_eq : (box17503_4_gram749_run0.bind (run row17503Orientation.signs 8 0x906221a0a28592a182a021a0a28582a0605254a1a251)) = box17503_4_gram749_run8 := by decide +kernel

private def box17503_4_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram749_run8.bind (run row17503Orientation.signs 3 0x906221a0a285))).map Grid.toRows)
private def box17503_4_gram749_run16 : Option (Grid 11) := box17503_4_gram749_run16Rows.map Grid.ofRows
private theorem box17503_4_gram749_run16_eq : (box17503_4_gram749_run8.bind (run row17503Orientation.signs 3 0x906221a0a285)) = box17503_4_gram749_run16 := by decide +kernel

private theorem box17503_4_gram749_run : box17503_4_gram748_left.bind (run row17503Orientation.signs 19 0x906221a0a28592a182a021a0a28582a0605254a1a25153a851a850a882a584a1a981a381a081) = box17503_4_gram749_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x906221a0a28592a182a021a0a28582a0605254a1a25153a851a850a882a584a1a981a381a081 box17503_4_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x906221a0a28592a182a021a0a28582a0605254a1a251 box17503_4_gram749_run8_eq (box17503_4_gram749_run16_eq))

private def box17503_4_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram749_run16 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram749_left : Option (Grid 11) := box17503_4_gram749_leftRows.map Grid.ofRows
private theorem box17503_4_gram749_left_eq : splitChild? row17503Orientation.signs box17503_4_gram749_run16 0 0 1 8 (134340177725078) false = box17503_4_gram749_left := by decide +kernel

private def box17503_4_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram749_run16 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram749_right : Option (Grid 11) := box17503_4_gram749_rightRows.map Grid.ofRows
private theorem box17503_4_gram749_right_eq : splitChild? row17503Orientation.signs box17503_4_gram749_run16 0 0 1 8 (134340177725078) true = box17503_4_gram749_right := by decide +kernel

private def box17503_4_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram749_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a920928591849084954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram750_run0 : Option (Grid 11) := box17503_4_gram750_run0Rows.map Grid.ofRows
private theorem box17503_4_gram750_run0_eq : (box17503_4_gram749_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a920928591849084954384a140a193814381a0818031)) = box17503_4_gram750_run0 := by decide +kernel

private def box17503_4_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram750_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a92092859184))).map Grid.toRows)
private def box17503_4_gram750_run8 : Option (Grid 11) := box17503_4_gram750_run8Rows.map Grid.ofRows
private theorem box17503_4_gram750_run8_eq : (box17503_4_gram750_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a9819081a92182a021a0a92092859184)) = box17503_4_gram750_run8 := by decide +kernel

private def box17503_4_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram750_run8.bind (run row17503Orientation.signs 4 0x50929582905292a1))).map Grid.toRows)
private def box17503_4_gram750_run16 : Option (Grid 11) := box17503_4_gram750_run16Rows.map Grid.ofRows
private theorem box17503_4_gram750_run16_eq : (box17503_4_gram750_run8.bind (run row17503Orientation.signs 4 0x50929582905292a1)) = box17503_4_gram750_run16 := by decide +kernel

private theorem box17503_4_gram750_run : box17503_4_gram749_left.bind (run row17503Orientation.signs 20 0x50929582905292a1a9819081a92182a021a0a920928591849084954384a140a193814381a0818031) = box17503_4_gram750_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x50929582905292a1a9819081a92182a021a0a920928591849084954384a140a193814381a0818031 box17503_4_gram750_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x50929582905292a1a9819081a92182a021a0a92092859184 box17503_4_gram750_run8_eq (box17503_4_gram750_run16_eq))

def box17503_4_gram750 : Tree 11 := .close 20 0x50929582905292a1a9819081a92182a021a0a920928591849084954384a140a193814381a0818031
private theorem box17503_4_gram750_checked : box17503_4_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram749_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram750_run (by decide +kernel)

private def box17503_4_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram749_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941a920a985928591849084954391a284a1a98193814381a08140818031))).map Grid.toRows)
private def box17503_4_gram751_run0 : Option (Grid 11) := box17503_4_gram751_run0Rows.map Grid.ofRows
private theorem box17503_4_gram751_run0_eq : (box17503_4_gram749_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941a920a985928591849084954391a284a1a98193814381a08140818031)) = box17503_4_gram751_run0 := by decide +kernel

private def box17503_4_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram751_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941a920a9859285918490849543))).map Grid.toRows)
private def box17503_4_gram751_run8 : Option (Grid 11) := box17503_4_gram751_run8Rows.map Grid.ofRows
private theorem box17503_4_gram751_run8_eq : (box17503_4_gram751_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a941a920a9859285918490849543)) = box17503_4_gram751_run8 := by decide +kernel

private def box17503_4_gram751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram751_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1))).map Grid.toRows)
private def box17503_4_gram751_run16 : Option (Grid 11) := box17503_4_gram751_run16Rows.map Grid.ofRows
private theorem box17503_4_gram751_run16_eq : (box17503_4_gram751_run8.bind (run row17503Orientation.signs 4 0x90a2a092905292a1)) = box17503_4_gram751_run16 := by decide +kernel

private theorem box17503_4_gram751_run : box17503_4_gram749_right.bind (run row17503Orientation.signs 20 0x90a2a092905292a19081a941a920a985928591849084954391a284a1a98193814381a08140818031) = box17503_4_gram751_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2a092905292a19081a941a920a985928591849084954391a284a1a98193814381a08140818031 box17503_4_gram751_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a092905292a19081a941a920a9859285918490849543 box17503_4_gram751_run8_eq (box17503_4_gram751_run16_eq))

def box17503_4_gram751 : Tree 11 := .close 20 0x90a2a092905292a19081a941a920a985928591849084954391a284a1a98193814381a08140818031
private theorem box17503_4_gram751_checked : box17503_4_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram749_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram751_run (by decide +kernel)

def box17503_4_gram749 : Tree 11 := .split 19 0x906221a0a28592a182a021a0a28582a0605254a1a25153a851a850a882a584a1a981a381a081 1 8 (134340177725078) box17503_4_gram750 box17503_4_gram751
private theorem box17503_4_gram749_checked : box17503_4_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram748_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram749_run box17503_4_gram749_left_eq box17503_4_gram749_right_eq box17503_4_gram750_checked box17503_4_gram751_checked

private def box17503_4_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram748_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_4_gram752_run0 : Option (Grid 11) := box17503_4_gram752_run0Rows.map Grid.ofRows
private theorem box17503_4_gram752_run0_eq : (box17503_4_gram748_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a8918484a1a381a081)) = box17503_4_gram752_run0 := by decide +kernel

private def box17503_4_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram752_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_4_gram752_run8 : Option (Grid 11) := box17503_4_gram752_run8Rows.map Grid.ofRows
private theorem box17503_4_gram752_run8_eq : (box17503_4_gram752_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_4_gram752_run8 := by decide +kernel

private theorem box17503_4_gram752_run : box17503_4_gram748_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a054a1a25153a851a8918484a1a381a081) = box17503_4_gram752_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a054a1a25153a851a8918484a1a381a081 box17503_4_gram752_run0_eq (box17503_4_gram752_run8_eq)

private def box17503_4_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram752_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram752_left : Option (Grid 11) := box17503_4_gram752_leftRows.map Grid.ofRows
private theorem box17503_4_gram752_left_eq : splitChild? row17503Orientation.signs box17503_4_gram752_run8 0 0 1 8 (134340177725078) false = box17503_4_gram752_left := by decide +kernel

private def box17503_4_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram752_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram752_right : Option (Grid 11) := box17503_4_gram752_rightRows.map Grid.ofRows
private theorem box17503_4_gram752_right_eq : splitChild? row17503Orientation.signs box17503_4_gram752_run8 0 0 1 8 (134340177725078) true = box17503_4_gram752_right := by decide +kernel

private def box17503_4_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram752_left.bind (run row17503Orientation.signs 8 0x9052504254a192a19081408142a021a051a850a84298928591849084954384a1a98193814381a08140818031))).map Grid.toRows)
private def box17503_4_gram753_run0 : Option (Grid 11) := box17503_4_gram753_run0Rows.map Grid.ofRows
private theorem box17503_4_gram753_run0_eq : (box17503_4_gram752_left.bind (run row17503Orientation.signs 8 0x9052504254a192a19081408142a021a051a850a84298928591849084954384a1a98193814381a08140818031)) = box17503_4_gram753_run0 := by decide +kernel

private def box17503_4_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram753_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081408142a021a051a850a84298928591849084))).map Grid.toRows)
private def box17503_4_gram753_run8 : Option (Grid 11) := box17503_4_gram753_run8Rows.map Grid.ofRows
private theorem box17503_4_gram753_run8_eq : (box17503_4_gram753_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a19081408142a021a051a850a84298928591849084)) = box17503_4_gram753_run8 := by decide +kernel

private def box17503_4_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram753_run8.bind (run row17503Orientation.signs 6 0x9052504254a192a190814081))).map Grid.toRows)
private def box17503_4_gram753_run16 : Option (Grid 11) := box17503_4_gram753_run16Rows.map Grid.ofRows
private theorem box17503_4_gram753_run16_eq : (box17503_4_gram753_run8.bind (run row17503Orientation.signs 6 0x9052504254a192a190814081)) = box17503_4_gram753_run16 := by decide +kernel

private theorem box17503_4_gram753_run : box17503_4_gram752_left.bind (run row17503Orientation.signs 22 0x9052504254a192a19081408142a021a051a850a84298928591849084954384a1a98193814381a08140818031) = box17503_4_gram753_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052504254a192a19081408142a021a051a850a84298928591849084954384a1a98193814381a08140818031 box17503_4_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504254a192a19081408142a021a051a850a84298928591849084 box17503_4_gram753_run8_eq (box17503_4_gram753_run16_eq))

def box17503_4_gram753 : Tree 11 := .close 22 0x9052504254a192a19081408142a021a051a850a84298928591849084954384a1a98193814381a08140818031
private theorem box17503_4_gram753_checked : box17503_4_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram752_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram753_run (by decide +kernel)

private def box17503_4_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram752_right.bind (run row17503Orientation.signs 8 0x9052504254a192a1a981408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram754_run0 : Option (Grid 11) := box17503_4_gram754_run0Rows.map Grid.ofRows
private theorem box17503_4_gram754_run0_eq : (box17503_4_gram752_right.bind (run row17503Orientation.signs 8 0x9052504254a192a1a981408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031)) = box17503_4_gram754_run0 := by decide +kernel

private def box17503_4_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram754_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a981408142a021a0a92051a850a8429892859184))).map Grid.toRows)
private def box17503_4_gram754_run8 : Option (Grid 11) := box17503_4_gram754_run8Rows.map Grid.ofRows
private theorem box17503_4_gram754_run8_eq : (box17503_4_gram754_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a1a981408142a021a0a92051a850a8429892859184)) = box17503_4_gram754_run8 := by decide +kernel

private def box17503_4_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram754_run8.bind (run row17503Orientation.signs 6 0x9052504254a192a1a9814081))).map Grid.toRows)
private def box17503_4_gram754_run16 : Option (Grid 11) := box17503_4_gram754_run16Rows.map Grid.ofRows
private theorem box17503_4_gram754_run16_eq : (box17503_4_gram754_run8.bind (run row17503Orientation.signs 6 0x9052504254a192a1a9814081)) = box17503_4_gram754_run16 := by decide +kernel

private theorem box17503_4_gram754_run : box17503_4_gram752_right.bind (run row17503Orientation.signs 22 0x9052504254a192a1a981408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031) = box17503_4_gram754_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052504254a192a1a981408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031 box17503_4_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504254a192a1a981408142a021a0a92051a850a8429892859184 box17503_4_gram754_run8_eq (box17503_4_gram754_run16_eq))

def box17503_4_gram754 : Tree 11 := .close 22 0x9052504254a192a1a981408142a021a0a92051a850a84298928591849084954384a140a193814381a0818031
private theorem box17503_4_gram754_checked : box17503_4_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram752_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram754_run (by decide +kernel)

def box17503_4_gram752 : Tree 11 := .split 12 0xa28582a0a28582a054a1a25153a851a8918484a1a381a081 1 8 (134340177725078) box17503_4_gram753 box17503_4_gram754
private theorem box17503_4_gram752_checked : box17503_4_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram748_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram752_run box17503_4_gram752_left_eq box17503_4_gram752_right_eq box17503_4_gram753_checked box17503_4_gram754_checked

def box17503_4_gram748 : Tree 11 := .split 3 0x9031938191a4 8 10 (-81023708771913) box17503_4_gram749 box17503_4_gram752
private theorem box17503_4_gram748_checked : box17503_4_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram744_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram748_run box17503_4_gram748_left_eq box17503_4_gram748_right_eq box17503_4_gram749_checked box17503_4_gram752_checked

def box17503_4_gram744 : Tree 11 := .split 3 0xa083a3818031 1 10 (132287420100097) box17503_4_gram745 box17503_4_gram748
private theorem box17503_4_gram744_checked : box17503_4_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram738_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram744_run box17503_4_gram744_left_eq box17503_4_gram744_right_eq box17503_4_gram745_checked box17503_4_gram748_checked

def box17503_4_gram738 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram739 box17503_4_gram744
private theorem box17503_4_gram738_checked : box17503_4_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram737_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram738_run box17503_4_gram738_left_eq box17503_4_gram738_right_eq box17503_4_gram739_checked box17503_4_gram744_checked

private theorem box17503_4_gram755_run : box17503_4_gram737_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram737_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram737_right

private def box17503_4_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram737_right 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram755_left : Option (Grid 11) := box17503_4_gram755_leftRows.map Grid.ofRows
private theorem box17503_4_gram755_left_eq : splitChild? row17503Orientation.signs box17503_4_gram737_right 0 0 1 8 (121934801418028) false = box17503_4_gram755_left := by decide +kernel

private def box17503_4_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram737_right 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram755_right : Option (Grid 11) := box17503_4_gram755_rightRows.map Grid.ofRows
private theorem box17503_4_gram755_right_eq : splitChild? row17503Orientation.signs box17503_4_gram737_right 0 0 1 8 (121934801418028) true = box17503_4_gram755_right := by decide +kernel

private def box17503_4_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram755_left.bind (run row17503Orientation.signs 8 0x918484a04031438184a0431051a890844081904184a051a050a891a440a1a08187318031))).map Grid.toRows)
private def box17503_4_gram756_run0 : Option (Grid 11) := box17503_4_gram756_run0Rows.map Grid.ofRows
private theorem box17503_4_gram756_run0_eq : (box17503_4_gram755_left.bind (run row17503Orientation.signs 8 0x918484a04031438184a0431051a890844081904184a051a050a891a440a1a08187318031)) = box17503_4_gram756_run0 := by decide +kernel

private def box17503_4_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram756_run0.bind (run row17503Orientation.signs 8 0x918484a04031438184a0431051a8908440819041))).map Grid.toRows)
private def box17503_4_gram756_run8 : Option (Grid 11) := box17503_4_gram756_run8Rows.map Grid.ofRows
private theorem box17503_4_gram756_run8_eq : (box17503_4_gram756_run0.bind (run row17503Orientation.signs 8 0x918484a04031438184a0431051a8908440819041)) = box17503_4_gram756_run8 := by decide +kernel

private def box17503_4_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram756_run8.bind (run row17503Orientation.signs 2 0x918484a0))).map Grid.toRows)
private def box17503_4_gram756_run16 : Option (Grid 11) := box17503_4_gram756_run16Rows.map Grid.ofRows
private theorem box17503_4_gram756_run16_eq : (box17503_4_gram756_run8.bind (run row17503Orientation.signs 2 0x918484a0)) = box17503_4_gram756_run16 := by decide +kernel

private theorem box17503_4_gram756_run : box17503_4_gram755_left.bind (run row17503Orientation.signs 18 0x918484a04031438184a0431051a890844081904184a051a050a891a440a1a08187318031) = box17503_4_gram756_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918484a04031438184a0431051a890844081904184a051a050a891a440a1a08187318031 box17503_4_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x918484a04031438184a0431051a8908440819041 box17503_4_gram756_run8_eq (box17503_4_gram756_run16_eq))

private def box17503_4_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram756_run16 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram756_left : Option (Grid 11) := box17503_4_gram756_leftRows.map Grid.ofRows
private theorem box17503_4_gram756_left_eq : splitChild? row17503Orientation.signs box17503_4_gram756_run16 0 0 1 10 (132287420100097) false = box17503_4_gram756_left := by decide +kernel

private def box17503_4_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram756_run16 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram756_right : Option (Grid 11) := box17503_4_gram756_rightRows.map Grid.ofRows
private theorem box17503_4_gram756_right_eq : splitChild? row17503Orientation.signs box17503_4_gram756_run16 0 0 1 10 (132287420100097) true = box17503_4_gram756_right := by decide +kernel

private def box17503_4_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram756_left.bind (run row17503Orientation.signs 8 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a28587a3905282a1a381a0819081a2519580))).map Grid.toRows)
private def box17503_4_gram757_run0 : Option (Grid 11) := box17503_4_gram757_run0Rows.map Grid.ofRows
private theorem box17503_4_gram757_run0_eq : (box17503_4_gram756_left.bind (run row17503Orientation.signs 8 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a28587a3905282a1a381a0819081a2519580)) = box17503_4_gram757_run0 := by decide +kernel

private def box17503_4_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram757_run0.bind (run row17503Orientation.signs 8 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a285))).map Grid.toRows)
private def box17503_4_gram757_run8 : Option (Grid 11) := box17503_4_gram757_run8Rows.map Grid.ofRows
private theorem box17503_4_gram757_run8_eq : (box17503_4_gram757_run0.bind (run row17503Orientation.signs 8 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a285)) = box17503_4_gram757_run8 := by decide +kernel

private def box17503_4_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram757_run8.bind (run row17503Orientation.signs 8 0x72969285728597a487a175a174a1a98182a0))).map Grid.toRows)
private def box17503_4_gram757_run16 : Option (Grid 11) := box17503_4_gram757_run16Rows.map Grid.ofRows
private theorem box17503_4_gram757_run16_eq : (box17503_4_gram757_run8.bind (run row17503Orientation.signs 8 0x72969285728597a487a175a174a1a98182a0)) = box17503_4_gram757_run16 := by decide +kernel

private def box17503_4_gram757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram757_run16.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_4_gram757_run24 : Option (Grid 11) := box17503_4_gram757_run24Rows.map Grid.ofRows
private theorem box17503_4_gram757_run24_eq : (box17503_4_gram757_run16.bind (run row17503Orientation.signs 1 0x7296)) = box17503_4_gram757_run24 := by decide +kernel

private theorem box17503_4_gram757_run : box17503_4_gram756_left.bind (run row17503Orientation.signs 25 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a28587a3905282a1a381a0819081a2519580) = box17503_4_gram757_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a28587a3905282a1a381a0819081a2519580 box17503_4_gram757_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a285 box17503_4_gram757_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x72969285728597a487a175a174a1a98182a0 box17503_4_gram757_run16_eq (box17503_4_gram757_run24_eq)))

def box17503_4_gram757 : Tree 11 := .close 25 0x72969285728597a487a175a174a1a98182a09580743075a871a851a870a850a8a28587a3905282a1a381a0819081a2519580
private theorem box17503_4_gram757_checked : box17503_4_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram756_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram757_run (by decide +kernel)

private def box17503_4_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram756_right.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a285918484a082a050a893819081a251a341a041))).map Grid.toRows)
private def box17503_4_gram758_run0 : Option (Grid 11) := box17503_4_gram758_run0Rows.map Grid.ofRows
private theorem box17503_4_gram758_run0_eq : (box17503_4_gram756_right.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a285918484a082a050a893819081a251a341a041)) = box17503_4_gram758_run0 := by decide +kernel

private def box17503_4_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram758_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859184))).map Grid.toRows)
private def box17503_4_gram758_run8 : Option (Grid 11) := box17503_4_gram758_run8Rows.map Grid.ofRows
private theorem box17503_4_gram758_run8_eq : (box17503_4_gram758_run0.bind (run row17503Orientation.signs 8 0x90529081923132a021a09580a2859184)) = box17503_4_gram758_run8 := by decide +kernel

private theorem box17503_4_gram758_run : box17503_4_gram756_right.bind (run row17503Orientation.signs 16 0x90529081923132a021a09580a285918484a082a050a893819081a251a341a041) = box17503_4_gram758_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90529081923132a021a09580a285918484a082a050a893819081a251a341a041 box17503_4_gram758_run0_eq (box17503_4_gram758_run8_eq)

def box17503_4_gram758 : Tree 11 := .close 16 0x90529081923132a021a09580a285918484a082a050a893819081a251a341a041
private theorem box17503_4_gram758_checked : box17503_4_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram756_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram758_run (by decide +kernel)

def box17503_4_gram756 : Tree 11 := .split 18 0x918484a04031438184a0431051a890844081904184a051a050a891a440a1a08187318031 1 10 (132287420100097) box17503_4_gram757 box17503_4_gram758
private theorem box17503_4_gram756_checked : box17503_4_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram755_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram756_run box17503_4_gram756_left_eq box17503_4_gram756_right_eq box17503_4_gram757_checked box17503_4_gram758_checked

private def box17503_4_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram755_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_4_gram759_run0 : Option (Grid 11) := box17503_4_gram759_run0Rows.map Grid.ofRows
private theorem box17503_4_gram759_run0_eq : (box17503_4_gram755_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_4_gram759_run0 := by decide +kernel

private theorem box17503_4_gram759_run : box17503_4_gram755_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_4_gram759_run0 :=
  box17503_4_gram759_run0_eq

private def box17503_4_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram759_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram759_left : Option (Grid 11) := box17503_4_gram759_leftRows.map Grid.ofRows
private theorem box17503_4_gram759_left_eq : splitChild? row17503Orientation.signs box17503_4_gram759_run0 0 0 1 10 (132287420100097) false = box17503_4_gram759_left := by decide +kernel

private def box17503_4_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram759_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram759_right : Option (Grid 11) := box17503_4_gram759_rightRows.map Grid.ofRows
private theorem box17503_4_gram759_right_eq : splitChild? row17503Orientation.signs box17503_4_gram759_run0 0 0 1 10 (132287420100097) true = box17503_4_gram759_right := by decide +kernel

private def box17503_4_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram759_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a25151a8918487a384a140a1a381a081a371))).map Grid.toRows)
private def box17503_4_gram760_run0 : Option (Grid 11) := box17503_4_gram760_run0Rows.map Grid.ofRows
private theorem box17503_4_gram760_run0_eq : (box17503_4_gram759_left.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a25151a8918487a384a140a1a381a081a371)) = box17503_4_gram760_run0 := by decide +kernel

private def box17503_4_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram760_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a251))).map Grid.toRows)
private def box17503_4_gram760_run8 : Option (Grid 11) := box17503_4_gram760_run8Rows.map Grid.ofRows
private theorem box17503_4_gram760_run8_eq : (box17503_4_gram760_run0.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a251)) = box17503_4_gram760_run8 := by decide +kernel

private def box17503_4_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram760_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a1))).map Grid.toRows)
private def box17503_4_gram760_run16 : Option (Grid 11) := box17503_4_gram760_run16Rows.map Grid.ofRows
private theorem box17503_4_gram760_run16_eq : (box17503_4_gram760_run8.bind (run row17503Orientation.signs 8 0x312021a99276a28572859184a97475a174a1)) = box17503_4_gram760_run16 := by decide +kernel

private def box17503_4_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram760_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_4_gram760_run24 : Option (Grid 11) := box17503_4_gram760_run24Rows.map Grid.ofRows
private theorem box17503_4_gram760_run24_eq : (box17503_4_gram760_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_4_gram760_run24 := by decide +kernel

private theorem box17503_4_gram760_run : box17503_4_gram759_left.bind (run row17503Orientation.signs 25 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a25151a8918487a384a140a1a381a081a371) = box17503_4_gram760_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a25151a8918487a384a140a1a381a081a371 box17503_4_gram760_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a251 box17503_4_gram760_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a99276a28572859184a97475a174a1 box17503_4_gram760_run16_eq (box17503_4_gram760_run24_eq)))

def box17503_4_gram760 : Tree 11 := .close 25 0x312021a99276a28572859184a97475a174a19781748184a082a075a8a08787a1a25151a8918487a384a140a1a381a081a371
private theorem box17503_4_gram760_checked : box17503_4_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram759_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram760_run (by decide +kernel)

private def box17503_4_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram759_right.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251904184a051a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_4_gram761_run0 : Option (Grid 11) := box17503_4_gram761_run0Rows.map Grid.ofRows
private theorem box17503_4_gram761_run0_eq : (box17503_4_gram759_right.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251904184a051a851a4918484a140a1a041)) = box17503_4_gram761_run0 := by decide +kernel

private def box17503_4_gram761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram761_run0.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251))).map Grid.toRows)
private def box17503_4_gram761_run8 : Option (Grid 11) := box17503_4_gram761_run8Rows.map Grid.ofRows
private theorem box17503_4_gram761_run8_eq : (box17503_4_gram761_run0.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251)) = box17503_4_gram761_run8 := by decide +kernel

private def box17503_4_gram761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram761_run8.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a0))).map Grid.toRows)
private def box17503_4_gram761_run16 : Option (Grid 11) := box17503_4_gram761_run16Rows.map Grid.ofRows
private theorem box17503_4_gram761_run16_eq : (box17503_4_gram761_run8.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a0)) = box17503_4_gram761_run16 := by decide +kernel

private def box17503_4_gram761_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram761_run16.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4))).map Grid.toRows)
private def box17503_4_gram761_run24 : Option (Grid 11) := box17503_4_gram761_run24Rows.map Grid.ofRows
private theorem box17503_4_gram761_run24_eq : (box17503_4_gram761_run16.bind (run row17503Orientation.signs 8 0xa0949062a932603292a140a1a9819381a321a021321091a421a4)) = box17503_4_gram761_run24 := by decide +kernel

private def box17503_4_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram761_run24.bind (run row17503Orientation.signs 5 0xa0949062a932603292a1))).map Grid.toRows)
private def box17503_4_gram761_run32 : Option (Grid 11) := box17503_4_gram761_run32Rows.map Grid.ofRows
private theorem box17503_4_gram761_run32_eq : (box17503_4_gram761_run24.bind (run row17503Orientation.signs 5 0xa0949062a932603292a1)) = box17503_4_gram761_run32 := by decide +kernel

private theorem box17503_4_gram761_run : box17503_4_gram759_right.bind (run row17503Orientation.signs 37 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251904184a051a851a4918484a140a1a041) = box17503_4_gram761_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251904184a051a851a4918484a140a1a041 box17503_4_gram761_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251 box17503_4_gram761_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a0 box17503_4_gram761_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa0949062a932603292a140a1a9819381a321a021321091a421a4 box17503_4_gram761_run24_eq (box17503_4_gram761_run32_eq))))

def box17503_4_gram761 : Tree 11 := .close 37 0xa0949062a932603292a140a1a9819381a321a021321091a421a4a98292a121a04298a28592a182a042a021a0a28582a0a285a98182a09184a251904184a051a851a4918484a140a1a041
private theorem box17503_4_gram761_checked : box17503_4_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram759_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram761_run (by decide +kernel)

def box17503_4_gram759 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (132287420100097) box17503_4_gram760 box17503_4_gram761
private theorem box17503_4_gram759_checked : box17503_4_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram755_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram759_run box17503_4_gram759_left_eq box17503_4_gram759_right_eq box17503_4_gram760_checked box17503_4_gram761_checked

def box17503_4_gram755 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram756 box17503_4_gram759
private theorem box17503_4_gram755_checked : box17503_4_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram737_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram755_run box17503_4_gram755_left_eq box17503_4_gram755_right_eq box17503_4_gram756_checked box17503_4_gram759_checked

def box17503_4_gram737 : Tree 11 := .split 2 0x51a4a041 8 10 (-68207780939867) box17503_4_gram738 box17503_4_gram755
private theorem box17503_4_gram737_checked : box17503_4_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram727_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram737_run box17503_4_gram737_left_eq box17503_4_gram737_right_eq box17503_4_gram738_checked box17503_4_gram755_checked

def box17503_4_gram727 : Tree 11 := .split 0 0x0 1 10 (119471492268051) box17503_4_gram728 box17503_4_gram737
theorem box17503_4_gram727_checked : box17503_4_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram726_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram727_run box17503_4_gram727_left_eq box17503_4_gram727_right_eq box17503_4_gram728_checked box17503_4_gram737_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
