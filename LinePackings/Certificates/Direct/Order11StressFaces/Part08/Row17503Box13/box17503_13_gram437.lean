module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram437_run : box17503_13_gram436_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram436_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram436_left

private def box17503_13_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram436_left 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram437_left : Option (Grid 11) := box17503_13_gram437_leftRows.map Grid.ofRows
private theorem box17503_13_gram437_left_eq : splitChild? row17503Orientation.signs box17503_13_gram436_left 0 0 1 10 (88835589508000) false = box17503_13_gram437_left := by decide +kernel

private def box17503_13_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram436_left 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram437_right : Option (Grid 11) := box17503_13_gram437_rightRows.map Grid.ofRows
private theorem box17503_13_gram437_right_eq : splitChild? row17503Orientation.signs box17503_13_gram436_left 0 0 1 10 (88835589508000) true = box17503_13_gram437_right := by decide +kernel

private def box17503_13_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram437_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_13_gram438_run0 : Option (Grid 11) := box17503_13_gram438_run0Rows.map Grid.ofRows
private theorem box17503_13_gram438_run0_eq : (box17503_13_gram437_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_13_gram438_run0 := by decide +kernel

private theorem box17503_13_gram438_run : box17503_13_gram437_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_13_gram438_run0 :=
  box17503_13_gram438_run0_eq

private def box17503_13_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram438_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram438_left : Option (Grid 11) := box17503_13_gram438_leftRows.map Grid.ofRows
private theorem box17503_13_gram438_left_eq : splitChild? row17503Orientation.signs box17503_13_gram438_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram438_left := by decide +kernel

private def box17503_13_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram438_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram438_right : Option (Grid 11) := box17503_13_gram438_rightRows.map Grid.ofRows
private theorem box17503_13_gram438_right_eq : splitChild? row17503Orientation.signs box17503_13_gram438_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram438_right := by decide +kernel

private def box17503_13_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram438_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_13_gram439_run0 : Option (Grid 11) := box17503_13_gram439_run0Rows.map Grid.ofRows
private theorem box17503_13_gram439_run0_eq : (box17503_13_gram438_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_13_gram439_run0 := by decide +kernel

private theorem box17503_13_gram439_run : box17503_13_gram438_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_13_gram439_run0 :=
  box17503_13_gram439_run0_eq

private def box17503_13_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram439_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram439_left : Option (Grid 11) := box17503_13_gram439_leftRows.map Grid.ofRows
private theorem box17503_13_gram439_left_eq : splitChild? row17503Orientation.signs box17503_13_gram439_run0 0 0 1 8 (164169362333132) false = box17503_13_gram439_left := by decide +kernel

private def box17503_13_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram439_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram439_right : Option (Grid 11) := box17503_13_gram439_rightRows.map Grid.ofRows
private theorem box17503_13_gram439_right_eq : splitChild? row17503Orientation.signs box17503_13_gram439_run0 0 0 1 8 (164169362333132) true = box17503_13_gram439_right := by decide +kernel

private def box17503_13_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram439_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a893849184518384a14381a0818031))).map Grid.toRows)
private def box17503_13_gram440_run0 : Option (Grid 11) := box17503_13_gram440_run0Rows.map Grid.ofRows
private theorem box17503_13_gram440_run0_eq : (box17503_13_gram439_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a893849184518384a14381a0818031)) = box17503_13_gram440_run0 := by decide +kernel

private def box17503_13_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram440_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a8))).map Grid.toRows)
private def box17503_13_gram440_run8 : Option (Grid 11) := box17503_13_gram440_run8Rows.map Grid.ofRows
private theorem box17503_13_gram440_run8_eq : (box17503_13_gram440_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a8)) = box17503_13_gram440_run8 := by decide +kernel

private def box17503_13_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram440_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1))).map Grid.toRows)
private def box17503_13_gram440_run16 : Option (Grid 11) := box17503_13_gram440_run16Rows.map Grid.ofRows
private theorem box17503_13_gram440_run16_eq : (box17503_13_gram440_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1)) = box17503_13_gram440_run16 := by decide +kernel

private theorem box17503_13_gram440_run : box17503_13_gram439_left.bind (run row17503Orientation.signs 21 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a893849184518384a14381a0818031) = box17503_13_gram440_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a893849184518384a14381a0818031 box17503_13_gram440_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a8 box17503_13_gram440_run8_eq (box17503_13_gram440_run16_eq))

def box17503_13_gram440 : Tree 11 := .close 21 0x21a77296a28597a192a1a25182a021a0a980a2519031215051a850a893849184518384a14381a0818031
private theorem box17503_13_gram440_checked : box17503_13_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram439_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram440_run (by decide +kernel)

private def box17503_13_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram439_right.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041512050a8918484a140a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram441_run0 : Option (Grid 11) := box17503_13_gram441_run0Rows.map Grid.ofRows
private theorem box17503_13_gram441_run0_eq : (box17503_13_gram439_right.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041512050a8918484a140a1a981a0818031)) = box17503_13_gram441_run0 := by decide +kernel

private def box17503_13_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram441_run0.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041))).map Grid.toRows)
private def box17503_13_gram441_run8 : Option (Grid 11) := box17503_13_gram441_run8Rows.map Grid.ofRows
private theorem box17503_13_gram441_run8_eq : (box17503_13_gram441_run0.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041)) = box17503_13_gram441_run8 := by decide +kernel

private def box17503_13_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram441_run8.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1))).map Grid.toRows)
private def box17503_13_gram441_run16 : Option (Grid 11) := box17503_13_gram441_run16Rows.map Grid.ofRows
private theorem box17503_13_gram441_run16_eq : (box17503_13_gram441_run8.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1)) = box17503_13_gram441_run16 := by decide +kernel

private def box17503_13_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram441_run16.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276))).map Grid.toRows)
private def box17503_13_gram441_run24 : Option (Grid 11) := box17503_13_gram441_run24Rows.map Grid.ofRows
private theorem box17503_13_gram441_run24_eq : (box17503_13_gram441_run16.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0321021a99276)) = box17503_13_gram441_run24 := by decide +kernel

private def box17503_13_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram441_run24.bind (run row17503Orientation.signs 2 0x50929582))).map Grid.toRows)
private def box17503_13_gram441_run32 : Option (Grid 11) := box17503_13_gram441_run32Rows.map Grid.ofRows
private theorem box17503_13_gram441_run32_eq : (box17503_13_gram441_run24.bind (run row17503Orientation.signs 2 0x50929582)) = box17503_13_gram441_run32 := by decide +kernel

private theorem box17503_13_gram441_run : box17503_13_gram439_right.bind (run row17503Orientation.signs 34 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041512050a8918484a140a1a981a0818031) = box17503_13_gram441_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041512050a8918484a140a1a981a0818031 box17503_13_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041 box17503_13_gram441_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1 box17503_13_gram441_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x50929582905292a18231502121a0321021a99276 box17503_13_gram441_run24_eq (box17503_13_gram441_run32_eq))))

def box17503_13_gram441 : Tree 11 := .close 34 0x50929582905292a18231502121a0321021a99276a285725182a021a0954397a175a154a1a251a98051a89384908490a143819041512050a8918484a140a1a981a0818031
private theorem box17503_13_gram441_checked : box17503_13_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram439_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram441_run (by decide +kernel)

def box17503_13_gram439 : Tree 11 := .split 2 0x53a8a381 1 8 (164169362333132) box17503_13_gram440 box17503_13_gram441
private theorem box17503_13_gram439_checked : box17503_13_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram438_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram439_run box17503_13_gram439_left_eq box17503_13_gram439_right_eq box17503_13_gram440_checked box17503_13_gram441_checked

private def box17503_13_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram438_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_13_gram442_run0 : Option (Grid 11) := box17503_13_gram442_run0Rows.map Grid.ofRows
private theorem box17503_13_gram442_run0_eq : (box17503_13_gram438_right.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25151a8518353a8a381)) = box17503_13_gram442_run0 := by decide +kernel

private def box17503_13_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram442_run0.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_13_gram442_run8 : Option (Grid 11) := box17503_13_gram442_run8Rows.map Grid.ofRows
private theorem box17503_13_gram442_run8_eq : (box17503_13_gram442_run0.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_13_gram442_run8 := by decide +kernel

private theorem box17503_13_gram442_run : box17503_13_gram438_right.bind (run row17503Orientation.signs 9 0x74a1745175a154a1a25151a8518353a8a381) = box17503_13_gram442_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74a1745175a154a1a25151a8518353a8a381 box17503_13_gram442_run0_eq (box17503_13_gram442_run8_eq)

private def box17503_13_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram442_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram442_left : Option (Grid 11) := box17503_13_gram442_leftRows.map Grid.ofRows
private theorem box17503_13_gram442_left_eq : splitChild? row17503Orientation.signs box17503_13_gram442_run8 0 0 1 8 (164169362333132) false = box17503_13_gram442_left := by decide +kernel

private def box17503_13_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram442_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram442_right : Option (Grid 11) := box17503_13_gram442_rightRows.map Grid.ofRows
private theorem box17503_13_gram442_right_eq : splitChild? row17503Orientation.signs box17503_13_gram442_run8 0 0 1 8 (164169362333132) true = box17503_13_gram442_right := by decide +kernel

private def box17503_13_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram442_left.bind (run row17503Orientation.signs 8 0x429842a772969276a28597a192a142a1a981a2517251425182a021a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram443_run0 : Option (Grid 11) := box17503_13_gram443_run0Rows.map Grid.ofRows
private theorem box17503_13_gram443_run0_eq : (box17503_13_gram442_left.bind (run row17503Orientation.signs 8 0x429842a772969276a28597a192a142a1a981a2517251425182a021a051a8918484a1a0818031)) = box17503_13_gram443_run0 := by decide +kernel

private def box17503_13_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram443_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28597a192a142a1a981a2517251))).map Grid.toRows)
private def box17503_13_gram443_run8 : Option (Grid 11) := box17503_13_gram443_run8Rows.map Grid.ofRows
private theorem box17503_13_gram443_run8_eq : (box17503_13_gram443_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28597a192a142a1a981a2517251)) = box17503_13_gram443_run8 := by decide +kernel

private def box17503_13_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram443_run8.bind (run row17503Orientation.signs 3 0x429842a77296))).map Grid.toRows)
private def box17503_13_gram443_run16 : Option (Grid 11) := box17503_13_gram443_run16Rows.map Grid.ofRows
private theorem box17503_13_gram443_run16_eq : (box17503_13_gram443_run8.bind (run row17503Orientation.signs 3 0x429842a77296)) = box17503_13_gram443_run16 := by decide +kernel

private theorem box17503_13_gram443_run : box17503_13_gram442_left.bind (run row17503Orientation.signs 19 0x429842a772969276a28597a192a142a1a981a2517251425182a021a051a8918484a1a0818031) = box17503_13_gram443_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x429842a772969276a28597a192a142a1a981a2517251425182a021a051a8918484a1a0818031 box17503_13_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x429842a772969276a28597a192a142a1a981a2517251 box17503_13_gram443_run8_eq (box17503_13_gram443_run16_eq))

def box17503_13_gram443 : Tree 11 := .close 19 0x429842a772969276a28597a192a142a1a981a2517251425182a021a051a8918484a1a0818031
private theorem box17503_13_gram443_checked : box17503_13_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram442_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram443_run (by decide +kernel)

private def box17503_13_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram442_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram444_run0 : Option (Grid 11) := box17503_13_gram444_run0Rows.map Grid.ofRows
private theorem box17503_13_gram444_run0_eq : (box17503_13_gram442_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031)) = box17503_13_gram444_run0 := by decide +kernel

private def box17503_13_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram444_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a9817251))).map Grid.toRows)
private def box17503_13_gram444_run8 : Option (Grid 11) := box17503_13_gram444_run8Rows.map Grid.ofRows
private theorem box17503_13_gram444_run8_eq : (box17503_13_gram444_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1a9817251)) = box17503_13_gram444_run8 := by decide +kernel

private def box17503_13_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram444_run8.bind (run row17503Orientation.signs 2 0xa52121a0))).map Grid.toRows)
private def box17503_13_gram444_run16 : Option (Grid 11) := box17503_13_gram444_run16Rows.map Grid.ofRows
private theorem box17503_13_gram444_run16_eq : (box17503_13_gram444_run8.bind (run row17503Orientation.signs 2 0xa52121a0)) = box17503_13_gram444_run16 := by decide +kernel

private theorem box17503_13_gram444_run : box17503_13_gram442_right.bind (run row17503Orientation.signs 18 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031) = box17503_13_gram444_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031 box17503_13_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121a05120a21021a99276a28597a1a9817251 box17503_13_gram444_run8_eq (box17503_13_gram444_run16_eq))

def box17503_13_gram444 : Tree 11 := .close 18 0xa52121a05120a21021a99276a28597a1a981725182a021a051a850a8918484a1a0818031
private theorem box17503_13_gram444_checked : box17503_13_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram442_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram444_run (by decide +kernel)

def box17503_13_gram442 : Tree 11 := .split 9 0x74a1745175a154a1a25151a8518353a8a381 1 8 (164169362333132) box17503_13_gram443 box17503_13_gram444
private theorem box17503_13_gram442_checked : box17503_13_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram438_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram442_run box17503_13_gram442_left_eq box17503_13_gram442_right_eq box17503_13_gram443_checked box17503_13_gram444_checked

def box17503_13_gram438 : Tree 11 := .split 2 0xa031a381 8 10 (-113591201807177) box17503_13_gram439 box17503_13_gram442
private theorem box17503_13_gram438_checked : box17503_13_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram437_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram438_run box17503_13_gram438_left_eq box17503_13_gram438_right_eq box17503_13_gram439_checked box17503_13_gram442_checked

private def box17503_13_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram437_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_13_gram445_run0 : Option (Grid 11) := box17503_13_gram445_run0Rows.map Grid.ofRows
private theorem box17503_13_gram445_run0_eq : (box17503_13_gram437_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram445_run0 := by decide +kernel

private theorem box17503_13_gram445_run : box17503_13_gram437_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram445_run0 :=
  box17503_13_gram445_run0_eq

private def box17503_13_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram445_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram445_left : Option (Grid 11) := box17503_13_gram445_leftRows.map Grid.ofRows
private theorem box17503_13_gram445_left_eq : splitChild? row17503Orientation.signs box17503_13_gram445_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram445_left := by decide +kernel

private def box17503_13_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram445_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram445_right : Option (Grid 11) := box17503_13_gram445_rightRows.map Grid.ofRows
private theorem box17503_13_gram445_right_eq : splitChild? row17503Orientation.signs box17503_13_gram445_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram445_right := by decide +kernel

private def box17503_13_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram445_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_13_gram446_run0 : Option (Grid 11) := box17503_13_gram446_run0Rows.map Grid.ofRows
private theorem box17503_13_gram446_run0_eq : (box17503_13_gram445_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_13_gram446_run0 := by decide +kernel

private theorem box17503_13_gram446_run : box17503_13_gram445_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_13_gram446_run0 :=
  box17503_13_gram446_run0_eq

private def box17503_13_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram446_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram446_left : Option (Grid 11) := box17503_13_gram446_leftRows.map Grid.ofRows
private theorem box17503_13_gram446_left_eq : splitChild? row17503Orientation.signs box17503_13_gram446_run0 0 0 1 8 (164169362333132) false = box17503_13_gram446_left := by decide +kernel

private def box17503_13_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram446_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram446_right : Option (Grid 11) := box17503_13_gram446_rightRows.map Grid.ofRows
private theorem box17503_13_gram446_right_eq : splitChild? row17503Orientation.signs box17503_13_gram446_run0 0 0 1 8 (164169362333132) true = box17503_13_gram446_right := by decide +kernel

private def box17503_13_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram446_left.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a850a89384918484a140a14381a0818031))).map Grid.toRows)
private def box17503_13_gram447_run0 : Option (Grid 11) := box17503_13_gram447_run0Rows.map Grid.ofRows
private theorem box17503_13_gram447_run0_eq : (box17503_13_gram446_left.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a850a89384918484a140a14381a0818031)) = box17503_13_gram447_run0 := by decide +kernel

private def box17503_13_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram447_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a8))).map Grid.toRows)
private def box17503_13_gram447_run8 : Option (Grid 11) := box17503_13_gram447_run8Rows.map Grid.ofRows
private theorem box17503_13_gram447_run8_eq : (box17503_13_gram447_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a8)) = box17503_13_gram447_run8 := by decide +kernel

private def box17503_13_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram447_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a28597a1725182a021a0))).map Grid.toRows)
private def box17503_13_gram447_run16 : Option (Grid 11) := box17503_13_gram447_run16Rows.map Grid.ofRows
private theorem box17503_13_gram447_run16_eq : (box17503_13_gram447_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a19276a28597a1725182a021a0)) = box17503_13_gram447_run16 := by decide +kernel

private def box17503_13_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram447_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_13_gram447_run24 : Option (Grid 11) := box17503_13_gram447_run24Rows.map Grid.ofRows
private theorem box17503_13_gram447_run24_eq : (box17503_13_gram447_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_13_gram447_run24 := by decide +kernel

private theorem box17503_13_gram447_run : box17503_13_gram446_left.bind (run row17503Orientation.signs 26 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a850a89384918484a140a14381a0818031) = box17503_13_gram447_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a850a89384918484a140a14381a0818031 box17503_13_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a8 box17503_13_gram447_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a19276a28597a1725182a021a0 box17503_13_gram447_run16_eq (box17503_13_gram447_run24_eq)))

def box17503_13_gram447 : Tree 11 := .close 26 0x809490a2905292a19276a28597a1725182a021a0a980908475a190a1a981a251903151a850a89384918484a140a14381a0818031
private theorem box17503_13_gram447_checked : box17503_13_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram446_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram447_run (by decide +kernel)

private def box17503_13_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram446_right.bind (run row17503Orientation.signs 8 0xa25121a087a575a1a25151a890a1a9419041512091a850a840a1a0818031))).map Grid.toRows)
private def box17503_13_gram448_run0 : Option (Grid 11) := box17503_13_gram448_run0Rows.map Grid.ofRows
private theorem box17503_13_gram448_run0_eq : (box17503_13_gram446_right.bind (run row17503Orientation.signs 8 0xa25121a087a575a1a25151a890a1a9419041512091a850a840a1a0818031)) = box17503_13_gram448_run0 := by decide +kernel

private def box17503_13_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram448_run0.bind (run row17503Orientation.signs 7 0xa25121a087a575a1a25151a890a1))).map Grid.toRows)
private def box17503_13_gram448_run8 : Option (Grid 11) := box17503_13_gram448_run8Rows.map Grid.ofRows
private theorem box17503_13_gram448_run8_eq : (box17503_13_gram448_run0.bind (run row17503Orientation.signs 7 0xa25121a087a575a1a25151a890a1)) = box17503_13_gram448_run8 := by decide +kernel

private theorem box17503_13_gram448_run : box17503_13_gram446_right.bind (run row17503Orientation.signs 15 0xa25121a087a575a1a25151a890a1a9419041512091a850a840a1a0818031) = box17503_13_gram448_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa25121a087a575a1a25151a890a1a9419041512091a850a840a1a0818031 box17503_13_gram448_run0_eq (box17503_13_gram448_run8_eq)

private def box17503_13_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram448_run8 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram448_left : Option (Grid 11) := box17503_13_gram448_leftRows.map Grid.ofRows
private theorem box17503_13_gram448_left_eq : splitChild? row17503Orientation.signs box17503_13_gram448_run8 0 0 1 10 (95024492582794) false = box17503_13_gram448_left := by decide +kernel

private def box17503_13_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram448_run8 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram448_right : Option (Grid 11) := box17503_13_gram448_rightRows.map Grid.ofRows
private theorem box17503_13_gram448_right_eq : splitChild? row17503Orientation.signs box17503_13_gram448_run8 0 0 1 10 (95024492582794) true = box17503_13_gram448_right := by decide +kernel

private def box17503_13_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram448_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram449_run0 : Option (Grid 11) := box17503_13_gram449_run0Rows.map Grid.ofRows
private theorem box17503_13_gram449_run0_eq : (box17503_13_gram448_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a94121a0)) = box17503_13_gram449_run0 := by decide +kernel

private def box17503_13_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram449_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a1))).map Grid.toRows)
private def box17503_13_gram449_run8 : Option (Grid 11) := box17503_13_gram449_run8Rows.map Grid.ofRows
private theorem box17503_13_gram449_run8_eq : (box17503_13_gram449_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a1)) = box17503_13_gram449_run8 := by decide +kernel

private def box17503_13_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram449_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251))).map Grid.toRows)
private def box17503_13_gram449_run16 : Option (Grid 11) := box17503_13_gram449_run16Rows.map Grid.ofRows
private theorem box17503_13_gram449_run16_eq : (box17503_13_gram449_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a251)) = box17503_13_gram449_run16 := by decide +kernel

private theorem box17503_13_gram449_run : box17503_13_gram448_left.bind (run row17503Orientation.signs 24 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a94121a0) = box17503_13_gram449_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a94121a0 box17503_13_gram449_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a1 box17503_13_gram449_run8_eq (box17503_13_gram449_run16_eq))

def box17503_13_gram449 : Tree 11 := .close 24 0x21a7219772969276976297a192a1a2517251a94121a051a872969276918497a175a184a192a1a081a2517251a94121a0
private theorem box17503_13_gram449_checked : box17503_13_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram448_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram449_run (by decide +kernel)

private def box17503_13_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram448_right.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a891a4718387a184a140a1a081a25121a0))).map Grid.toRows)
private def box17503_13_gram450_run0 : Option (Grid 11) := box17503_13_gram450_run0Rows.map Grid.ofRows
private theorem box17503_13_gram450_run0_eq : (box17503_13_gram448_right.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a891a4718387a184a140a1a081a25121a0)) = box17503_13_gram450_run0 := by decide +kernel

private def box17503_13_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram450_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a8))).map Grid.toRows)
private def box17503_13_gram450_run8 : Option (Grid 11) := box17503_13_gram450_run8Rows.map Grid.ofRows
private theorem box17503_13_gram450_run8_eq : (box17503_13_gram450_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a8)) = box17503_13_gram450_run8 := by decide +kernel

private def box17503_13_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram450_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a032109276))).map Grid.toRows)
private def box17503_13_gram450_run16 : Option (Grid 11) := box17503_13_gram450_run16Rows.map Grid.ofRows
private theorem box17503_13_gram450_run16_eq : (box17503_13_gram450_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a032109276)) = box17503_13_gram450_run16 := by decide +kernel

private def box17503_13_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram450_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2))).map Grid.toRows)
private def box17503_13_gram450_run24 : Option (Grid 11) := box17503_13_gram450_run24Rows.map Grid.ofRows
private theorem box17503_13_gram450_run24_eq : (box17503_13_gram450_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276a28591a290a2)) = box17503_13_gram450_run24 := by decide +kernel

private def box17503_13_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram450_run24.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_13_gram450_run32 : Option (Grid 11) := box17503_13_gram450_run32Rows.map Grid.ofRows
private theorem box17503_13_gram450_run32_eq : (box17503_13_gram450_run24.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_13_gram450_run32 := by decide +kernel

private theorem box17503_13_gram450_run : box17503_13_gram448_right.bind (run row17503Orientation.signs 34 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a891a4718387a184a140a1a081a25121a0) = box17503_13_gram450_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a891a4718387a184a140a1a081a25121a0 box17503_13_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a8 box17503_13_gram450_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a032109276 box17503_13_gram450_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2a941a041918040989276a28591a290a2 box17503_13_gram450_run24_eq (box17503_13_gram450_run32_eq))))

def box17503_13_gram450 : Tree 11 := .close 34 0x809490a2a941a041918040989276a28591a290a2905292a1a2517251823121a03210927697a175a1a2517251a94121a091a851a891a4718387a184a140a1a081a25121a0
private theorem box17503_13_gram450_checked : box17503_13_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram448_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram450_run (by decide +kernel)

def box17503_13_gram448 : Tree 11 := .split 15 0xa25121a087a575a1a25151a890a1a9419041512091a850a840a1a0818031 1 10 (95024492582794) box17503_13_gram449 box17503_13_gram450
private theorem box17503_13_gram448_checked : box17503_13_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram446_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram448_run box17503_13_gram448_left_eq box17503_13_gram448_right_eq box17503_13_gram449_checked box17503_13_gram450_checked

def box17503_13_gram446 : Tree 11 := .split 2 0xa031a381 1 8 (164169362333132) box17503_13_gram447 box17503_13_gram448
private theorem box17503_13_gram446_checked : box17503_13_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram445_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram446_run box17503_13_gram446_left_eq box17503_13_gram446_right_eq box17503_13_gram447_checked box17503_13_gram448_checked

private def box17503_13_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram445_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_13_gram451_run0 : Option (Grid 11) := box17503_13_gram451_run0Rows.map Grid.ofRows
private theorem box17503_13_gram451_run0_eq : (box17503_13_gram445_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_13_gram451_run0 := by decide +kernel

private theorem box17503_13_gram451_run : box17503_13_gram445_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_13_gram451_run0 :=
  box17503_13_gram451_run0_eq

private def box17503_13_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram451_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram451_left : Option (Grid 11) := box17503_13_gram451_leftRows.map Grid.ofRows
private theorem box17503_13_gram451_left_eq : splitChild? row17503Orientation.signs box17503_13_gram451_run0 0 0 1 8 (164169362333132) false = box17503_13_gram451_left := by decide +kernel

private def box17503_13_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram451_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram451_right : Option (Grid 11) := box17503_13_gram451_rightRows.map Grid.ofRows
private theorem box17503_13_gram451_right_eq : splitChild? row17503Orientation.signs box17503_13_gram451_run0 0 0 1 8 (164169362333132) true = box17503_13_gram451_right := by decide +kernel

private def box17503_13_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram451_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram452_run0 : Option (Grid 11) := box17503_13_gram452_run0Rows.map Grid.ofRows
private theorem box17503_13_gram452_run0_eq : (box17503_13_gram451_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a851a850a8918487a384a1a381a0818031)) = box17503_13_gram452_run0 := by decide +kernel

private def box17503_13_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram452_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a8))).map Grid.toRows)
private def box17503_13_gram452_run8 : Option (Grid 11) := box17503_13_gram452_run8Rows.map Grid.ofRows
private theorem box17503_13_gram452_run8_eq : (box17503_13_gram452_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a8)) = box17503_13_gram452_run8 := by decide +kernel

private def box17503_13_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram452_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a1))).map Grid.toRows)
private def box17503_13_gram452_run16 : Option (Grid 11) := box17503_13_gram452_run16Rows.map Grid.ofRows
private theorem box17503_13_gram452_run16_eq : (box17503_13_gram452_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a1)) = box17503_13_gram452_run16 := by decide +kernel

private def box17503_13_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram452_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251))).map Grid.toRows)
private def box17503_13_gram452_run24 : Option (Grid 11) := box17503_13_gram452_run24Rows.map Grid.ofRows
private theorem box17503_13_gram452_run24_eq : (box17503_13_gram452_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857251)) = box17503_13_gram452_run24 := by decide +kernel

private theorem box17503_13_gram452_run : box17503_13_gram451_left.bind (run row17503Orientation.signs 32 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a851a850a8918487a384a1a381a0818031) = box17503_13_gram452_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a851a850a8918487a384a1a381a0818031 box17503_13_gram452_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a8 box17503_13_gram452_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a1 box17503_13_gram452_run16_eq (box17503_13_gram452_run24_eq)))

def box17503_13_gram452 : Tree 11 := .close 32 0x429882a742a772969276a28592857251425182a021a0954397a187a175a174a154a1a981748193814381a251215053a851a850a8918487a384a1a381a0818031
private theorem box17503_13_gram452_checked : box17503_13_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram451_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram452_run (by decide +kernel)

private def box17503_13_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram451_right.bind (run row17503Orientation.signs 8 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a851a850a8918484a140a19381a0818031))).map Grid.toRows)
private def box17503_13_gram453_run0 : Option (Grid 11) := box17503_13_gram453_run0Rows.map Grid.ofRows
private theorem box17503_13_gram453_run0_eq : (box17503_13_gram451_right.bind (run row17503Orientation.signs 8 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a851a850a8918484a140a19381a0818031)) = box17503_13_gram453_run0 := by decide +kernel

private def box17503_13_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram453_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a8))).map Grid.toRows)
private def box17503_13_gram453_run8 : Option (Grid 11) := box17503_13_gram453_run8Rows.map Grid.ofRows
private theorem box17503_13_gram453_run8_eq : (box17503_13_gram453_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a8)) = box17503_13_gram453_run8 := by decide +kernel

private def box17503_13_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram453_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a19276a285725182a021a0a28597a182a0))).map Grid.toRows)
private def box17503_13_gram453_run16 : Option (Grid 11) := box17503_13_gram453_run16Rows.map Grid.ofRows
private theorem box17503_13_gram453_run16_eq : (box17503_13_gram453_run8.bind (run row17503Orientation.signs 8 0x409890a2905292a19276a285725182a021a0a28597a182a0)) = box17503_13_gram453_run16 := by decide +kernel

private def box17503_13_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram453_run16.bind (run row17503Orientation.signs 4 0x409890a2905292a1))).map Grid.toRows)
private def box17503_13_gram453_run24 : Option (Grid 11) := box17503_13_gram453_run24Rows.map Grid.ofRows
private theorem box17503_13_gram453_run24_eq : (box17503_13_gram453_run16.bind (run row17503Orientation.signs 4 0x409890a2905292a1)) = box17503_13_gram453_run24 := by decide +kernel

private theorem box17503_13_gram453_run : box17503_13_gram451_right.bind (run row17503Orientation.signs 28 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a851a850a8918484a140a19381a0818031) = box17503_13_gram453_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a851a850a8918484a140a19381a0818031 box17503_13_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a8 box17503_13_gram453_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x409890a2905292a19276a285725182a021a0a28597a182a0 box17503_13_gram453_run16_eq (box17503_13_gram453_run24_eq)))

def box17503_13_gram453 : Tree 11 := .close 28 0x409890a2905292a19276a285725182a021a0a28597a182a0a980908475a190a1a251a941903191a851a850a8918484a140a19381a0818031
private theorem box17503_13_gram453_checked : box17503_13_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram451_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram453_run (by decide +kernel)

def box17503_13_gram451 : Tree 11 := .split 2 0xa031a381 1 8 (164169362333132) box17503_13_gram452 box17503_13_gram453
private theorem box17503_13_gram451_checked : box17503_13_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram445_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram451_run box17503_13_gram451_left_eq box17503_13_gram451_right_eq box17503_13_gram452_checked box17503_13_gram453_checked

def box17503_13_gram445 : Tree 11 := .split 2 0x91a451a4 8 10 (-113591201807177) box17503_13_gram446 box17503_13_gram451
private theorem box17503_13_gram445_checked : box17503_13_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram437_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram445_run box17503_13_gram445_left_eq box17503_13_gram445_right_eq box17503_13_gram446_checked box17503_13_gram451_checked

def box17503_13_gram437 : Tree 11 := .split 0 0x0 1 10 (88835589508000) box17503_13_gram438 box17503_13_gram445
theorem box17503_13_gram437_checked : box17503_13_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram436_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram437_run box17503_13_gram437_left_eq box17503_13_gram437_right_eq box17503_13_gram438_checked box17503_13_gram445_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
