module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_12_gram460_run : box36647_12_gram432_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram432_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram432_right

private def box36647_12_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram432_right 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram460_left : Option (Grid 11) := box36647_12_gram460_leftRows.map Grid.ofRows
private theorem box36647_12_gram460_left_eq : splitChild? row36647Orientation.signs box36647_12_gram432_right 0 0 5 6 (125243122861795) false = box36647_12_gram460_left := by decide +kernel

private def box36647_12_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram432_right 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram460_right : Option (Grid 11) := box36647_12_gram460_rightRows.map Grid.ofRows
private theorem box36647_12_gram460_right_eq : splitChild? row36647Orientation.signs box36647_12_gram432_right 0 0 5 6 (125243122861795) true = box36647_12_gram460_right := by decide +kernel

private def box36647_12_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram460_left.bind (run row36647Orientation.signs 5 0x615242a69276a2659564))).map Grid.toRows)
private def box36647_12_gram461_run0 : Option (Grid 11) := box36647_12_gram461_run0Rows.map Grid.ofRows
private theorem box36647_12_gram461_run0_eq : (box36647_12_gram460_left.bind (run row36647Orientation.signs 5 0x615242a69276a2659564)) = box36647_12_gram461_run0 := by decide +kernel

private theorem box36647_12_gram461_run : box36647_12_gram460_left.bind (run row36647Orientation.signs 5 0x615242a69276a2659564) = box36647_12_gram461_run0 :=
  box36647_12_gram461_run0_eq

private def box36647_12_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram461_run0 0 0 4 5 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram461_left : Option (Grid 11) := box36647_12_gram461_leftRows.map Grid.ofRows
private theorem box36647_12_gram461_left_eq : splitChild? row36647Orientation.signs box36647_12_gram461_run0 0 0 4 5 (87961694398547) false = box36647_12_gram461_left := by decide +kernel

private def box36647_12_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram461_run0 0 0 4 5 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram461_right : Option (Grid 11) := box36647_12_gram461_rightRows.map Grid.ofRows
private theorem box36647_12_gram461_right_eq : splitChild? row36647Orientation.signs box36647_12_gram461_run0 0 0 4 5 (87961694398547) true = box36647_12_gram461_right := by decide +kernel

private def box36647_12_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram461_left.bind (run row36647Orientation.signs 8 0x526464526542425121a6426561949154))).map Grid.toRows)
private def box36647_12_gram462_run0 : Option (Grid 11) := box36647_12_gram462_run0Rows.map Grid.ofRows
private theorem box36647_12_gram462_run0_eq : (box36647_12_gram461_left.bind (run row36647Orientation.signs 8 0x526464526542425121a6426561949154)) = box36647_12_gram462_run0 := by decide +kernel

private theorem box36647_12_gram462_run : box36647_12_gram461_left.bind (run row36647Orientation.signs 8 0x526464526542425121a6426561949154) = box36647_12_gram462_run0 :=
  box36647_12_gram462_run0_eq

def box36647_12_gram462 : Tree 11 := .close 8 0x526464526542425121a6426561949154
private theorem box36647_12_gram462_checked : box36647_12_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram461_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram462_run (by decide +kernel)

private def box36647_12_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram461_right.bind (run row36647Orientation.signs 8 0x6542429692a4a264a462a452425121a942a6a465a49292a1a9616152425121a66194a96491549564))).map Grid.toRows)
private def box36647_12_gram463_run0 : Option (Grid 11) := box36647_12_gram463_run0Rows.map Grid.ofRows
private theorem box36647_12_gram463_run0_eq : (box36647_12_gram461_right.bind (run row36647Orientation.signs 8 0x6542429692a4a264a462a452425121a942a6a465a49292a1a9616152425121a66194a96491549564)) = box36647_12_gram463_run0 := by decide +kernel

private def box36647_12_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram463_run0.bind (run row36647Orientation.signs 8 0x6542429692a4a264a462a452425121a942a6a465a49292a1))).map Grid.toRows)
private def box36647_12_gram463_run8 : Option (Grid 11) := box36647_12_gram463_run8Rows.map Grid.ofRows
private theorem box36647_12_gram463_run8_eq : (box36647_12_gram463_run0.bind (run row36647Orientation.signs 8 0x6542429692a4a264a462a452425121a942a6a465a49292a1)) = box36647_12_gram463_run8 := by decide +kernel

private def box36647_12_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram463_run8.bind (run row36647Orientation.signs 4 0x6542429692a4a264))).map Grid.toRows)
private def box36647_12_gram463_run16 : Option (Grid 11) := box36647_12_gram463_run16Rows.map Grid.ofRows
private theorem box36647_12_gram463_run16_eq : (box36647_12_gram463_run8.bind (run row36647Orientation.signs 4 0x6542429692a4a264)) = box36647_12_gram463_run16 := by decide +kernel

private theorem box36647_12_gram463_run : box36647_12_gram461_right.bind (run row36647Orientation.signs 20 0x6542429692a4a264a462a452425121a942a6a465a49292a1a9616152425121a66194a96491549564) = box36647_12_gram463_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6542429692a4a264a462a452425121a942a6a465a49292a1a9616152425121a66194a96491549564 box36647_12_gram463_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x6542429692a4a264a462a452425121a942a6a465a49292a1 box36647_12_gram463_run8_eq (box36647_12_gram463_run16_eq))

def box36647_12_gram463 : Tree 11 := .close 20 0x6542429692a4a264a462a452425121a942a6a465a49292a1a9616152425121a66194a96491549564
private theorem box36647_12_gram463_checked : box36647_12_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram461_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram463_run (by decide +kernel)

def box36647_12_gram461 : Tree 11 := .split 5 0x615242a69276a2659564 4 5 (87961694398547) box36647_12_gram462 box36647_12_gram463
private theorem box36647_12_gram461_checked : box36647_12_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram460_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram461_run box36647_12_gram461_left_eq box36647_12_gram461_right_eq box36647_12_gram462_checked box36647_12_gram463_checked

private def box36647_12_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram460_right.bind (run row36647Orientation.signs 8 0x429692a1a96491546152927621a5a465a2659564))).map Grid.toRows)
private def box36647_12_gram464_run0 : Option (Grid 11) := box36647_12_gram464_run0Rows.map Grid.ofRows
private theorem box36647_12_gram464_run0_eq : (box36647_12_gram460_right.bind (run row36647Orientation.signs 8 0x429692a1a96491546152927621a5a465a2659564)) = box36647_12_gram464_run0 := by decide +kernel

private def box36647_12_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram464_run0.bind (run row36647Orientation.signs 2 0x429692a1))).map Grid.toRows)
private def box36647_12_gram464_run8 : Option (Grid 11) := box36647_12_gram464_run8Rows.map Grid.ofRows
private theorem box36647_12_gram464_run8_eq : (box36647_12_gram464_run0.bind (run row36647Orientation.signs 2 0x429692a1)) = box36647_12_gram464_run8 := by decide +kernel

private theorem box36647_12_gram464_run : box36647_12_gram460_right.bind (run row36647Orientation.signs 10 0x429692a1a96491546152927621a5a465a2659564) = box36647_12_gram464_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692a1a96491546152927621a5a465a2659564 box36647_12_gram464_run0_eq (box36647_12_gram464_run8_eq)

private def box36647_12_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram464_run8 0 0 4 5 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram464_left : Option (Grid 11) := box36647_12_gram464_leftRows.map Grid.ofRows
private theorem box36647_12_gram464_left_eq : splitChild? row36647Orientation.signs box36647_12_gram464_run8 0 0 4 5 (87961694398547) false = box36647_12_gram464_left := by decide +kernel

private def box36647_12_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram464_run8 0 0 4 5 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram464_right : Option (Grid 11) := box36647_12_gram464_rightRows.map Grid.ofRows
private theorem box36647_12_gram464_right_eq : splitChild? row36647Orientation.signs box36647_12_gram464_run8 0 0 4 5 (87961694398547) true = box36647_12_gram464_right := by decide +kernel

private def box36647_12_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram464_left.bind (run row36647Orientation.signs 8 0x42969276926476926452429692a4a462429692a4a492a462a452425121a9429692a1a961619491549564))).map Grid.toRows)
private def box36647_12_gram465_run0 : Option (Grid 11) := box36647_12_gram465_run0Rows.map Grid.ofRows
private theorem box36647_12_gram465_run0_eq : (box36647_12_gram464_left.bind (run row36647Orientation.signs 8 0x42969276926476926452429692a4a462429692a4a492a462a452425121a9429692a1a961619491549564)) = box36647_12_gram465_run0 := by decide +kernel

private def box36647_12_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram465_run0.bind (run row36647Orientation.signs 8 0x42969276926476926452429692a4a462429692a4a492a462a452))).map Grid.toRows)
private def box36647_12_gram465_run8 : Option (Grid 11) := box36647_12_gram465_run8Rows.map Grid.ofRows
private theorem box36647_12_gram465_run8_eq : (box36647_12_gram465_run0.bind (run row36647Orientation.signs 8 0x42969276926476926452429692a4a462429692a4a492a462a452)) = box36647_12_gram465_run8 := by decide +kernel

private def box36647_12_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram465_run8.bind (run row36647Orientation.signs 5 0x42969276926476926452))).map Grid.toRows)
private def box36647_12_gram465_run16 : Option (Grid 11) := box36647_12_gram465_run16Rows.map Grid.ofRows
private theorem box36647_12_gram465_run16_eq : (box36647_12_gram465_run8.bind (run row36647Orientation.signs 5 0x42969276926476926452)) = box36647_12_gram465_run16 := by decide +kernel

private theorem box36647_12_gram465_run : box36647_12_gram464_left.bind (run row36647Orientation.signs 21 0x42969276926476926452429692a4a462429692a4a492a462a452425121a9429692a1a961619491549564) = box36647_12_gram465_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x42969276926476926452429692a4a462429692a4a492a462a452425121a9429692a1a961619491549564 box36647_12_gram465_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x42969276926476926452429692a4a462429692a4a492a462a452 box36647_12_gram465_run8_eq (box36647_12_gram465_run16_eq))

def box36647_12_gram465 : Tree 11 := .close 21 0x42969276926476926452429692a4a462429692a4a492a462a452425121a9429692a1a961619491549564
private theorem box36647_12_gram465_checked : box36647_12_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram464_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram465_run (by decide +kernel)

private def box36647_12_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram464_right.bind (run row36647Orientation.signs 8 0x5421429692642154429692a4a964a492a452425121a9429692a1a9616194a9649154a4524251))).map Grid.toRows)
private def box36647_12_gram466_run0 : Option (Grid 11) := box36647_12_gram466_run0Rows.map Grid.ofRows
private theorem box36647_12_gram466_run0_eq : (box36647_12_gram464_right.bind (run row36647Orientation.signs 8 0x5421429692642154429692a4a964a492a452425121a9429692a1a9616194a9649154a4524251)) = box36647_12_gram466_run0 := by decide +kernel

private def box36647_12_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram466_run0.bind (run row36647Orientation.signs 8 0x5421429692642154429692a4a964a492a452425121a9))).map Grid.toRows)
private def box36647_12_gram466_run8 : Option (Grid 11) := box36647_12_gram466_run8Rows.map Grid.ofRows
private theorem box36647_12_gram466_run8_eq : (box36647_12_gram466_run0.bind (run row36647Orientation.signs 8 0x5421429692642154429692a4a964a492a452425121a9)) = box36647_12_gram466_run8 := by decide +kernel

private def box36647_12_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram466_run8.bind (run row36647Orientation.signs 3 0x542142969264))).map Grid.toRows)
private def box36647_12_gram466_run16 : Option (Grid 11) := box36647_12_gram466_run16Rows.map Grid.ofRows
private theorem box36647_12_gram466_run16_eq : (box36647_12_gram466_run8.bind (run row36647Orientation.signs 3 0x542142969264)) = box36647_12_gram466_run16 := by decide +kernel

private theorem box36647_12_gram466_run : box36647_12_gram464_right.bind (run row36647Orientation.signs 19 0x5421429692642154429692a4a964a492a452425121a9429692a1a9616194a9649154a4524251) = box36647_12_gram466_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5421429692642154429692a4a964a492a452425121a9429692a1a9616194a9649154a4524251 box36647_12_gram466_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x5421429692642154429692a4a964a492a452425121a9 box36647_12_gram466_run8_eq (box36647_12_gram466_run16_eq))

def box36647_12_gram466 : Tree 11 := .close 19 0x5421429692642154429692a4a964a492a452425121a9429692a1a9616194a9649154a4524251
private theorem box36647_12_gram466_checked : box36647_12_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram464_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram466_run (by decide +kernel)

def box36647_12_gram464 : Tree 11 := .split 10 0x429692a1a96491546152927621a5a465a2659564 4 5 (87961694398547) box36647_12_gram465 box36647_12_gram466
private theorem box36647_12_gram464_checked : box36647_12_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram460_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram464_run box36647_12_gram464_left_eq box36647_12_gram464_right_eq box36647_12_gram465_checked box36647_12_gram466_checked

def box36647_12_gram460 : Tree 11 := .split 0 0x0 5 6 (125243122861795) box36647_12_gram461 box36647_12_gram464
theorem box36647_12_gram460_checked : box36647_12_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram432_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram460_run box36647_12_gram460_left_eq box36647_12_gram460_right_eq box36647_12_gram461_checked box36647_12_gram464_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
