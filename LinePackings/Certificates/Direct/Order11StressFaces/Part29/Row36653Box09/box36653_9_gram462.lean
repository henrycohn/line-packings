module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram462_run : box36653_9_gram461_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram461_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram461_left

private def box36653_9_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram461_left 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram462_left : Option (Grid 11) := box36653_9_gram462_leftRows.map Grid.ofRows
private theorem box36653_9_gram462_left_eq : splitChild? row36653Orientation.signs box36653_9_gram461_left 0 0 0 5 (173368048372834) false = box36653_9_gram462_left := by decide +kernel

private def box36653_9_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram461_left 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram462_right : Option (Grid 11) := box36653_9_gram462_rightRows.map Grid.ofRows
private theorem box36653_9_gram462_right_eq : splitChild? row36653Orientation.signs box36653_9_gram461_left 0 0 0 5 (173368048372834) true = box36653_9_gram462_right := by decide +kernel

private def box36653_9_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram462_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_9_gram463_run0 : Option (Grid 11) := box36653_9_gram463_run0Rows.map Grid.ofRows
private theorem box36653_9_gram463_run0_eq : (box36653_9_gram462_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_9_gram463_run0 := by decide +kernel

private theorem box36653_9_gram463_run : box36653_9_gram462_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_9_gram463_run0 :=
  box36653_9_gram463_run0_eq

private def box36653_9_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram463_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram463_left : Option (Grid 11) := box36653_9_gram463_leftRows.map Grid.ofRows
private theorem box36653_9_gram463_left_eq : splitChild? row36653Orientation.signs box36653_9_gram463_run0 0 0 0 8 (123071375937892) false = box36653_9_gram463_left := by decide +kernel

private def box36653_9_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram463_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram463_right : Option (Grid 11) := box36653_9_gram463_rightRows.map Grid.ofRows
private theorem box36653_9_gram463_right_eq : splitChild? row36653Orientation.signs box36653_9_gram463_run0 0 0 0 8 (123071375937892) true = box36653_9_gram463_right := by decide +kernel

private theorem box36653_9_gram464_run : box36653_9_gram463_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram463_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram463_left

private def box36653_9_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram463_left 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram464_left : Option (Grid 11) := box36653_9_gram464_leftRows.map Grid.ofRows
private theorem box36653_9_gram464_left_eq : splitChild? row36653Orientation.signs box36653_9_gram463_left 0 0 5 8 (-72774703502951) false = box36653_9_gram464_left := by decide +kernel

private def box36653_9_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram463_left 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram464_right : Option (Grid 11) := box36653_9_gram464_rightRows.map Grid.ofRows
private theorem box36653_9_gram464_right_eq : splitChild? row36653Orientation.signs box36653_9_gram463_left 0 0 5 8 (-72774703502951) true = box36653_9_gram464_right := by decide +kernel

private def box36653_9_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram464_left.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_9_gram465_run0 : Option (Grid 11) := box36653_9_gram465_run0Rows.map Grid.ofRows
private theorem box36653_9_gram465_run0_eq : (box36653_9_gram464_left.bind (run row36653Orientation.signs 1 0x4210)) = box36653_9_gram465_run0 := by decide +kernel

private theorem box36653_9_gram465_run : box36653_9_gram464_left.bind (run row36653Orientation.signs 1 0x4210) = box36653_9_gram465_run0 :=
  box36653_9_gram465_run0_eq

private def box36653_9_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram465_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram465_left : Option (Grid 11) := box36653_9_gram465_leftRows.map Grid.ofRows
private theorem box36653_9_gram465_left_eq : splitChild? row36653Orientation.signs box36653_9_gram465_run0 0 0 0 5 (160793880264098) false = box36653_9_gram465_left := by decide +kernel

private def box36653_9_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram465_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram465_right : Option (Grid 11) := box36653_9_gram465_rightRows.map Grid.ofRows
private theorem box36653_9_gram465_right_eq : splitChild? row36653Orientation.signs box36653_9_gram465_run0 0 0 0 5 (160793880264098) true = box36653_9_gram465_right := by decide +kernel

private def box36653_9_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram465_left.bind (run row36653Orientation.signs 8 0x53a8a340a083a384a05243805310a285318082508150))).map Grid.toRows)
private def box36653_9_gram466_run0 : Option (Grid 11) := box36653_9_gram466_run0Rows.map Grid.ofRows
private theorem box36653_9_gram466_run0_eq : (box36653_9_gram465_left.bind (run row36653Orientation.signs 8 0x53a8a340a083a384a05243805310a285318082508150)) = box36653_9_gram466_run0 := by decide +kernel

private def box36653_9_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram466_run0.bind (run row36653Orientation.signs 3 0x53a8a340a083))).map Grid.toRows)
private def box36653_9_gram466_run8 : Option (Grid 11) := box36653_9_gram466_run8Rows.map Grid.ofRows
private theorem box36653_9_gram466_run8_eq : (box36653_9_gram466_run0.bind (run row36653Orientation.signs 3 0x53a8a340a083)) = box36653_9_gram466_run8 := by decide +kernel

private theorem box36653_9_gram466_run : box36653_9_gram465_left.bind (run row36653Orientation.signs 11 0x53a8a340a083a384a05243805310a285318082508150) = box36653_9_gram466_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a340a083a384a05243805310a285318082508150 box36653_9_gram466_run0_eq (box36653_9_gram466_run8_eq)

private def box36653_9_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram466_run8 0 0 0 8 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram466_left : Option (Grid 11) := box36653_9_gram466_leftRows.map Grid.ofRows
private theorem box36653_9_gram466_left_eq : splitChild? row36653Orientation.signs box36653_9_gram466_run8 0 0 0 8 (110497207829156) false = box36653_9_gram466_left := by decide +kernel

private def box36653_9_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram466_run8 0 0 0 8 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram466_right : Option (Grid 11) := box36653_9_gram466_rightRows.map Grid.ofRows
private theorem box36653_9_gram466_right_eq : splitChild? row36653Orientation.signs box36653_9_gram466_run8 0 0 0 8 (110497207829156) true = box36653_9_gram466_right := by decide +kernel

private def box36653_9_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram466_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380438031808150))).map Grid.toRows)
private def box36653_9_gram467_run0 : Option (Grid 11) := box36653_9_gram467_run0Rows.map Grid.ofRows
private theorem box36653_9_gram467_run0_eq : (box36653_9_gram466_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380438031808150)) = box36653_9_gram467_run0 := by decide +kernel

private theorem box36653_9_gram467_run : box36653_9_gram466_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380438031808150) = box36653_9_gram467_run0 :=
  box36653_9_gram467_run0_eq

def box36653_9_gram467 : Tree 11 := .close 7 0x53a8a35454315380438031808150
private theorem box36653_9_gram467_checked : box36653_9_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram466_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram467_run (by decide +kernel)

private def box36653_9_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram466_right.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180))).map Grid.toRows)
private def box36653_9_gram468_run0 : Option (Grid 11) := box36653_9_gram468_run0Rows.map Grid.ofRows
private theorem box36653_9_gram468_run0_eq : (box36653_9_gram466_right.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180)) = box36653_9_gram468_run0 := by decide +kernel

private theorem box36653_9_gram468_run : box36653_9_gram466_right.bind (run row36653Orientation.signs 7 0x853053a8a3545431538043803180) = box36653_9_gram468_run0 :=
  box36653_9_gram468_run0_eq

def box36653_9_gram468 : Tree 11 := .close 7 0x853053a8a3545431538043803180
private theorem box36653_9_gram468_checked : box36653_9_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram466_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram468_run (by decide +kernel)

def box36653_9_gram466 : Tree 11 := .split 11 0x53a8a340a083a384a05243805310a285318082508150 0 8 (110497207829156) box36653_9_gram467 box36653_9_gram468
private theorem box36653_9_gram466_checked : box36653_9_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram465_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram466_run box36653_9_gram466_left_eq box36653_9_gram466_right_eq box36653_9_gram467_checked box36653_9_gram468_checked

private def box36653_9_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram465_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343804051612054a153203210a185318081502150))).map Grid.toRows)
private def box36653_9_gram469_run0 : Option (Grid 11) := box36653_9_gram469_run0Rows.map Grid.ofRows
private theorem box36653_9_gram469_run0_eq : (box36653_9_gram465_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343804051612054a153203210a185318081502150)) = box36653_9_gram469_run0 := by decide +kernel

private def box36653_9_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram469_run0.bind (run row36653Orientation.signs 6 0x53a8a3846184648343804051))).map Grid.toRows)
private def box36653_9_gram469_run8 : Option (Grid 11) := box36653_9_gram469_run8Rows.map Grid.ofRows
private theorem box36653_9_gram469_run8_eq : (box36653_9_gram469_run0.bind (run row36653Orientation.signs 6 0x53a8a3846184648343804051)) = box36653_9_gram469_run8 := by decide +kernel

private theorem box36653_9_gram469_run : box36653_9_gram465_right.bind (run row36653Orientation.signs 14 0x53a8a3846184648343804051612054a153203210a185318081502150) = box36653_9_gram469_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a3846184648343804051612054a153203210a185318081502150 box36653_9_gram469_run0_eq (box36653_9_gram469_run8_eq)

private def box36653_9_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram469_run8 0 0 0 8 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram469_left : Option (Grid 11) := box36653_9_gram469_leftRows.map Grid.ofRows
private theorem box36653_9_gram469_left_eq : splitChild? row36653Orientation.signs box36653_9_gram469_run8 0 0 0 8 (110497207829156) false = box36653_9_gram469_left := by decide +kernel

private def box36653_9_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram469_run8 0 0 0 8 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram469_right : Option (Grid 11) := box36653_9_gram469_rightRows.map Grid.ofRows
private theorem box36653_9_gram469_right_eq : splitChild? row36653Orientation.signs box36653_9_gram469_run8 0 0 0 8 (110497207829156) true = box36653_9_gram469_right := by decide +kernel

private def box36653_9_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram469_left.bind (run row36653Orientation.signs 8 0x8532824132414231432143804286645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_9_gram470_run0 : Option (Grid 11) := box36653_9_gram470_run0Rows.map Grid.ofRows
private theorem box36653_9_gram470_run0_eq : (box36653_9_gram469_left.bind (run row36653Orientation.signs 8 0x8532824132414231432143804286645365824081543153804380318082508150)) = box36653_9_gram470_run0 := by decide +kernel

private def box36653_9_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram470_run0.bind (run row36653Orientation.signs 8 0x85328241324142314321438042866453))).map Grid.toRows)
private def box36653_9_gram470_run8 : Option (Grid 11) := box36653_9_gram470_run8Rows.map Grid.ofRows
private theorem box36653_9_gram470_run8_eq : (box36653_9_gram470_run0.bind (run row36653Orientation.signs 8 0x85328241324142314321438042866453)) = box36653_9_gram470_run8 := by decide +kernel

private theorem box36653_9_gram470_run : box36653_9_gram469_left.bind (run row36653Orientation.signs 16 0x8532824132414231432143804286645365824081543153804380318082508150) = box36653_9_gram470_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8532824132414231432143804286645365824081543153804380318082508150 box36653_9_gram470_run0_eq (box36653_9_gram470_run8_eq)

def box36653_9_gram470 : Tree 11 := .close 16 0x8532824132414231432143804286645365824081543153804380318082508150
private theorem box36653_9_gram470_checked : box36653_9_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram469_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram470_run (by decide +kernel)

private def box36653_9_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram469_right.bind (run row36653Orientation.signs 8 0x5042425140515431432153a84286a3546431543153804380318082508150))).map Grid.toRows)
private def box36653_9_gram471_run0 : Option (Grid 11) := box36653_9_gram471_run0Rows.map Grid.ofRows
private theorem box36653_9_gram471_run0_eq : (box36653_9_gram469_right.bind (run row36653Orientation.signs 8 0x5042425140515431432153a84286a3546431543153804380318082508150)) = box36653_9_gram471_run0 := by decide +kernel

private def box36653_9_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram471_run0.bind (run row36653Orientation.signs 7 0x5042425140515431432153a84286))).map Grid.toRows)
private def box36653_9_gram471_run8 : Option (Grid 11) := box36653_9_gram471_run8Rows.map Grid.ofRows
private theorem box36653_9_gram471_run8_eq : (box36653_9_gram471_run0.bind (run row36653Orientation.signs 7 0x5042425140515431432153a84286)) = box36653_9_gram471_run8 := by decide +kernel

private theorem box36653_9_gram471_run : box36653_9_gram469_right.bind (run row36653Orientation.signs 15 0x5042425140515431432153a84286a3546431543153804380318082508150) = box36653_9_gram471_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5042425140515431432153a84286a3546431543153804380318082508150 box36653_9_gram471_run0_eq (box36653_9_gram471_run8_eq)

def box36653_9_gram471 : Tree 11 := .close 15 0x5042425140515431432153a84286a3546431543153804380318082508150
private theorem box36653_9_gram471_checked : box36653_9_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram469_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram471_run (by decide +kernel)

def box36653_9_gram469 : Tree 11 := .split 14 0x53a8a3846184648343804051612054a153203210a185318081502150 0 8 (110497207829156) box36653_9_gram470 box36653_9_gram471
private theorem box36653_9_gram469_checked : box36653_9_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram465_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram469_run box36653_9_gram469_left_eq box36653_9_gram469_right_eq box36653_9_gram470_checked box36653_9_gram471_checked

def box36653_9_gram465 : Tree 11 := .split 1 0x4210 0 5 (160793880264098) box36653_9_gram466 box36653_9_gram469
private theorem box36653_9_gram465_checked : box36653_9_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram464_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram465_run box36653_9_gram465_left_eq box36653_9_gram465_right_eq box36653_9_gram466_checked box36653_9_gram469_checked

private def box36653_9_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram464_right.bind (run row36653Orientation.signs 5 0xa3844380531031808150))).map Grid.toRows)
private def box36653_9_gram472_run0 : Option (Grid 11) := box36653_9_gram472_run0Rows.map Grid.ofRows
private theorem box36653_9_gram472_run0_eq : (box36653_9_gram464_right.bind (run row36653Orientation.signs 5 0xa3844380531031808150)) = box36653_9_gram472_run0 := by decide +kernel

private theorem box36653_9_gram472_run : box36653_9_gram464_right.bind (run row36653Orientation.signs 5 0xa3844380531031808150) = box36653_9_gram472_run0 :=
  box36653_9_gram472_run0_eq

private def box36653_9_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram472_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram472_left : Option (Grid 11) := box36653_9_gram472_leftRows.map Grid.ofRows
private theorem box36653_9_gram472_left_eq : splitChild? row36653Orientation.signs box36653_9_gram472_run0 0 0 0 5 (160793880264098) false = box36653_9_gram472_left := by decide +kernel

private def box36653_9_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram472_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram472_right : Option (Grid 11) := box36653_9_gram472_rightRows.map Grid.ofRows
private theorem box36653_9_gram472_right_eq : splitChild? row36653Orientation.signs box36653_9_gram472_run0 0 0 0 5 (160793880264098) true = box36653_9_gram472_right := by decide +kernel

private def box36653_9_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram472_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_9_gram473_run0 : Option (Grid 11) := box36653_9_gram473_run0Rows.map Grid.ofRows
private theorem box36653_9_gram473_run0_eq : (box36653_9_gram472_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_9_gram473_run0 := by decide +kernel

private theorem box36653_9_gram473_run : box36653_9_gram472_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_9_gram473_run0 :=
  box36653_9_gram473_run0_eq

def box36653_9_gram473 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_9_gram473_checked : box36653_9_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram472_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram473_run (by decide +kernel)

private def box36653_9_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram472_right.bind (run row36653Orientation.signs 8 0x53a8a340a0834051a05254a14210a285a18582502150))).map Grid.toRows)
private def box36653_9_gram474_run0 : Option (Grid 11) := box36653_9_gram474_run0Rows.map Grid.ofRows
private theorem box36653_9_gram474_run0_eq : (box36653_9_gram472_right.bind (run row36653Orientation.signs 8 0x53a8a340a0834051a05254a14210a285a18582502150)) = box36653_9_gram474_run0 := by decide +kernel

private def box36653_9_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram474_run0.bind (run row36653Orientation.signs 3 0x53a8a340a083))).map Grid.toRows)
private def box36653_9_gram474_run8 : Option (Grid 11) := box36653_9_gram474_run8Rows.map Grid.ofRows
private theorem box36653_9_gram474_run8_eq : (box36653_9_gram474_run0.bind (run row36653Orientation.signs 3 0x53a8a340a083)) = box36653_9_gram474_run8 := by decide +kernel

private theorem box36653_9_gram474_run : box36653_9_gram472_right.bind (run row36653Orientation.signs 11 0x53a8a340a0834051a05254a14210a285a18582502150) = box36653_9_gram474_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a340a0834051a05254a14210a285a18582502150 box36653_9_gram474_run0_eq (box36653_9_gram474_run8_eq)

private def box36653_9_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram474_run8 0 0 0 8 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram474_left : Option (Grid 11) := box36653_9_gram474_leftRows.map Grid.ofRows
private theorem box36653_9_gram474_left_eq : splitChild? row36653Orientation.signs box36653_9_gram474_run8 0 0 0 8 (110497207829156) false = box36653_9_gram474_left := by decide +kernel

private def box36653_9_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram474_run8 0 0 0 8 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram474_right : Option (Grid 11) := box36653_9_gram474_rightRows.map Grid.ofRows
private theorem box36653_9_gram474_right_eq : splitChild? row36653Orientation.signs box36653_9_gram474_run8 0 0 0 8 (110497207829156) true = box36653_9_gram474_right := by decide +kernel

private def box36653_9_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram474_left.bind (run row36653Orientation.signs 8 0x432143803240321042866453658240815380318082508150))).map Grid.toRows)
private def box36653_9_gram475_run0 : Option (Grid 11) := box36653_9_gram475_run0Rows.map Grid.ofRows
private theorem box36653_9_gram475_run0_eq : (box36653_9_gram474_left.bind (run row36653Orientation.signs 8 0x432143803240321042866453658240815380318082508150)) = box36653_9_gram475_run0 := by decide +kernel

private def box36653_9_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram475_run0.bind (run row36653Orientation.signs 4 0x4321438032403210))).map Grid.toRows)
private def box36653_9_gram475_run8 : Option (Grid 11) := box36653_9_gram475_run8Rows.map Grid.ofRows
private theorem box36653_9_gram475_run8_eq : (box36653_9_gram475_run0.bind (run row36653Orientation.signs 4 0x4321438032403210)) = box36653_9_gram475_run8 := by decide +kernel

private theorem box36653_9_gram475_run : box36653_9_gram474_left.bind (run row36653Orientation.signs 12 0x432143803240321042866453658240815380318082508150) = box36653_9_gram475_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x432143803240321042866453658240815380318082508150 box36653_9_gram475_run0_eq (box36653_9_gram475_run8_eq)

def box36653_9_gram475 : Tree 11 := .close 12 0x432143803240321042866453658240815380318082508150
private theorem box36653_9_gram475_checked : box36653_9_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram474_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram475_run (by decide +kernel)

private def box36653_9_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram474_right.bind (run row36653Orientation.signs 8 0x3241432132403210428664536582408154314380318082508150))).map Grid.toRows)
private def box36653_9_gram476_run0 : Option (Grid 11) := box36653_9_gram476_run0Rows.map Grid.ofRows
private theorem box36653_9_gram476_run0_eq : (box36653_9_gram474_right.bind (run row36653Orientation.signs 8 0x3241432132403210428664536582408154314380318082508150)) = box36653_9_gram476_run0 := by decide +kernel

private def box36653_9_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram476_run0.bind (run row36653Orientation.signs 5 0x32414321324032104286))).map Grid.toRows)
private def box36653_9_gram476_run8 : Option (Grid 11) := box36653_9_gram476_run8Rows.map Grid.ofRows
private theorem box36653_9_gram476_run8_eq : (box36653_9_gram476_run0.bind (run row36653Orientation.signs 5 0x32414321324032104286)) = box36653_9_gram476_run8 := by decide +kernel

private theorem box36653_9_gram476_run : box36653_9_gram474_right.bind (run row36653Orientation.signs 13 0x3241432132403210428664536582408154314380318082508150) = box36653_9_gram476_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3241432132403210428664536582408154314380318082508150 box36653_9_gram476_run0_eq (box36653_9_gram476_run8_eq)

def box36653_9_gram476 : Tree 11 := .close 13 0x3241432132403210428664536582408154314380318082508150
private theorem box36653_9_gram476_checked : box36653_9_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram474_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram476_run (by decide +kernel)

def box36653_9_gram474 : Tree 11 := .split 11 0x53a8a340a0834051a05254a14210a285a18582502150 0 8 (110497207829156) box36653_9_gram475 box36653_9_gram476
private theorem box36653_9_gram474_checked : box36653_9_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram472_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram474_run box36653_9_gram474_left_eq box36653_9_gram474_right_eq box36653_9_gram475_checked box36653_9_gram476_checked

def box36653_9_gram472 : Tree 11 := .split 5 0xa3844380531031808150 0 5 (160793880264098) box36653_9_gram473 box36653_9_gram474
private theorem box36653_9_gram472_checked : box36653_9_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram464_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram472_run box36653_9_gram472_left_eq box36653_9_gram472_right_eq box36653_9_gram473_checked box36653_9_gram474_checked

def box36653_9_gram464 : Tree 11 := .split 0 0x0 5 8 (-72774703502951) box36653_9_gram465 box36653_9_gram472
private theorem box36653_9_gram464_checked : box36653_9_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram463_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram464_run box36653_9_gram464_left_eq box36653_9_gram464_right_eq box36653_9_gram465_checked box36653_9_gram472_checked

private def box36653_9_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram463_right.bind (run row36653Orientation.signs 6 0xa384a6434380321040833180))).map Grid.toRows)
private def box36653_9_gram477_run0 : Option (Grid 11) := box36653_9_gram477_run0Rows.map Grid.ofRows
private theorem box36653_9_gram477_run0_eq : (box36653_9_gram463_right.bind (run row36653Orientation.signs 6 0xa384a6434380321040833180)) = box36653_9_gram477_run0 := by decide +kernel

private theorem box36653_9_gram477_run : box36653_9_gram463_right.bind (run row36653Orientation.signs 6 0xa384a6434380321040833180) = box36653_9_gram477_run0 :=
  box36653_9_gram477_run0_eq

private def box36653_9_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram477_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram477_left : Option (Grid 11) := box36653_9_gram477_leftRows.map Grid.ofRows
private theorem box36653_9_gram477_left_eq : splitChild? row36653Orientation.signs box36653_9_gram477_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram477_left := by decide +kernel

private def box36653_9_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram477_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram477_right : Option (Grid 11) := box36653_9_gram477_rightRows.map Grid.ofRows
private theorem box36653_9_gram477_right_eq : splitChild? row36653Orientation.signs box36653_9_gram477_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram477_right := by decide +kernel

private def box36653_9_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram477_left.bind (run row36653Orientation.signs 3 0x605265a853a8))).map Grid.toRows)
private def box36653_9_gram478_run0 : Option (Grid 11) := box36653_9_gram478_run0Rows.map Grid.ofRows
private theorem box36653_9_gram478_run0_eq : (box36653_9_gram477_left.bind (run row36653Orientation.signs 3 0x605265a853a8)) = box36653_9_gram478_run0 := by decide +kernel

private theorem box36653_9_gram478_run : box36653_9_gram477_left.bind (run row36653Orientation.signs 3 0x605265a853a8) = box36653_9_gram478_run0 :=
  box36653_9_gram478_run0_eq

private def box36653_9_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram478_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram478_left : Option (Grid 11) := box36653_9_gram478_leftRows.map Grid.ofRows
private theorem box36653_9_gram478_left_eq : splitChild? row36653Orientation.signs box36653_9_gram478_run0 0 0 0 5 (160793880264098) false = box36653_9_gram478_left := by decide +kernel

private def box36653_9_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram478_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram478_right : Option (Grid 11) := box36653_9_gram478_rightRows.map Grid.ofRows
private theorem box36653_9_gram478_right_eq : splitChild? row36653Orientation.signs box36653_9_gram478_run0 0 0 0 5 (160793880264098) true = box36653_9_gram478_right := by decide +kernel

private def box36653_9_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram478_left.bind (run row36653Orientation.signs 8 0x83508530532053a8a35432515431315053a8a3545431318053608150215065205320))).map Grid.toRows)
private def box36653_9_gram479_run0 : Option (Grid 11) := box36653_9_gram479_run0Rows.map Grid.ofRows
private theorem box36653_9_gram479_run0_eq : (box36653_9_gram478_left.bind (run row36653Orientation.signs 8 0x83508530532053a8a35432515431315053a8a3545431318053608150215065205320)) = box36653_9_gram479_run0 := by decide +kernel

private def box36653_9_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram479_run0.bind (run row36653Orientation.signs 8 0x83508530532053a8a35432515431315053a8))).map Grid.toRows)
private def box36653_9_gram479_run8 : Option (Grid 11) := box36653_9_gram479_run8Rows.map Grid.ofRows
private theorem box36653_9_gram479_run8_eq : (box36653_9_gram479_run0.bind (run row36653Orientation.signs 8 0x83508530532053a8a35432515431315053a8)) = box36653_9_gram479_run8 := by decide +kernel

private def box36653_9_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram479_run8.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_9_gram479_run16 : Option (Grid 11) := box36653_9_gram479_run16Rows.map Grid.ofRows
private theorem box36653_9_gram479_run16_eq : (box36653_9_gram479_run8.bind (run row36653Orientation.signs 1 0x8350)) = box36653_9_gram479_run16 := by decide +kernel

private theorem box36653_9_gram479_run : box36653_9_gram478_left.bind (run row36653Orientation.signs 17 0x83508530532053a8a35432515431315053a8a3545431318053608150215065205320) = box36653_9_gram479_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x83508530532053a8a35432515431315053a8a3545431318053608150215065205320 box36653_9_gram479_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x83508530532053a8a35432515431315053a8 box36653_9_gram479_run8_eq (box36653_9_gram479_run16_eq))

def box36653_9_gram479 : Tree 11 := .close 17 0x83508530532053a8a35432515431315053a8a3545431318053608150215065205320
private theorem box36653_9_gram479_checked : box36653_9_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram478_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram479_run (by decide +kernel)

private def box36653_9_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram478_right.bind (run row36653Orientation.signs 8 0x40866453605240516531543143803150652053206120321053a86184a3546453605240515431318032608130652053203120321081502150))).map Grid.toRows)
private def box36653_9_gram480_run0 : Option (Grid 11) := box36653_9_gram480_run0Rows.map Grid.ofRows
private theorem box36653_9_gram480_run0_eq : (box36653_9_gram478_right.bind (run row36653Orientation.signs 8 0x40866453605240516531543143803150652053206120321053a86184a3546453605240515431318032608130652053203120321081502150)) = box36653_9_gram480_run0 := by decide +kernel

private def box36653_9_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram480_run0.bind (run row36653Orientation.signs 8 0x40866453605240516531543143803150652053206120321053a86184a35464536052405154313180))).map Grid.toRows)
private def box36653_9_gram480_run8 : Option (Grid 11) := box36653_9_gram480_run8Rows.map Grid.ofRows
private theorem box36653_9_gram480_run8_eq : (box36653_9_gram480_run0.bind (run row36653Orientation.signs 8 0x40866453605240516531543143803150652053206120321053a86184a35464536052405154313180)) = box36653_9_gram480_run8 := by decide +kernel

private def box36653_9_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram480_run8.bind (run row36653Orientation.signs 8 0x408664536052405165315431438031506520532061203210))).map Grid.toRows)
private def box36653_9_gram480_run16 : Option (Grid 11) := box36653_9_gram480_run16Rows.map Grid.ofRows
private theorem box36653_9_gram480_run16_eq : (box36653_9_gram480_run8.bind (run row36653Orientation.signs 8 0x408664536052405165315431438031506520532061203210)) = box36653_9_gram480_run16 := by decide +kernel

private def box36653_9_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram480_run16.bind (run row36653Orientation.signs 4 0x4086645360524051))).map Grid.toRows)
private def box36653_9_gram480_run24 : Option (Grid 11) := box36653_9_gram480_run24Rows.map Grid.ofRows
private theorem box36653_9_gram480_run24_eq : (box36653_9_gram480_run16.bind (run row36653Orientation.signs 4 0x4086645360524051)) = box36653_9_gram480_run24 := by decide +kernel

private theorem box36653_9_gram480_run : box36653_9_gram478_right.bind (run row36653Orientation.signs 28 0x40866453605240516531543143803150652053206120321053a86184a3546453605240515431318032608130652053203120321081502150) = box36653_9_gram480_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x40866453605240516531543143803150652053206120321053a86184a3546453605240515431318032608130652053203120321081502150 box36653_9_gram480_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40866453605240516531543143803150652053206120321053a86184a35464536052405154313180 box36653_9_gram480_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408664536052405165315431438031506520532061203210 box36653_9_gram480_run16_eq (box36653_9_gram480_run24_eq)))

def box36653_9_gram480 : Tree 11 := .close 28 0x40866453605240516531543143803150652053206120321053a86184a3546453605240515431318032608130652053203120321081502150
private theorem box36653_9_gram480_checked : box36653_9_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram478_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram480_run (by decide +kernel)

def box36653_9_gram478 : Tree 11 := .split 3 0x605265a853a8 0 5 (160793880264098) box36653_9_gram479 box36653_9_gram480
private theorem box36653_9_gram478_checked : box36653_9_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram477_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram478_run box36653_9_gram478_left_eq box36653_9_gram478_right_eq box36653_9_gram479_checked box36653_9_gram480_checked

private def box36653_9_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram477_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram481_run0 : Option (Grid 11) := box36653_9_gram481_run0Rows.map Grid.ofRows
private theorem box36653_9_gram481_run0_eq : (box36653_9_gram477_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram481_run0 := by decide +kernel

private theorem box36653_9_gram481_run : box36653_9_gram477_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram481_run0 :=
  box36653_9_gram481_run0_eq

private def box36653_9_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram481_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram481_left : Option (Grid 11) := box36653_9_gram481_leftRows.map Grid.ofRows
private theorem box36653_9_gram481_left_eq : splitChild? row36653Orientation.signs box36653_9_gram481_run0 0 0 0 5 (160793880264098) false = box36653_9_gram481_left := by decide +kernel

private def box36653_9_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram481_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram481_right : Option (Grid 11) := box36653_9_gram481_rightRows.map Grid.ofRows
private theorem box36653_9_gram481_right_eq : splitChild? row36653Orientation.signs box36653_9_gram481_run0 0 0 0 5 (160793880264098) true = box36653_9_gram481_right := by decide +kernel

private def box36653_9_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram481_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3545431541053a8a384438031204051538031808150215053205410))).map Grid.toRows)
private def box36653_9_gram482_run0 : Option (Grid 11) := box36653_9_gram482_run0Rows.map Grid.ofRows
private theorem box36653_9_gram482_run0_eq : (box36653_9_gram481_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3545431541053a8a384438031204051538031808150215053205410)) = box36653_9_gram482_run0 := by decide +kernel

private def box36653_9_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram482_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a3545431541053a8a3844380))).map Grid.toRows)
private def box36653_9_gram482_run8 : Option (Grid 11) := box36653_9_gram482_run8Rows.map Grid.ofRows
private theorem box36653_9_gram482_run8_eq : (box36653_9_gram482_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a3545431541053a8a3844380)) = box36653_9_gram482_run8 := by decide +kernel

private def box36653_9_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram482_run8.bind (run row36653Orientation.signs 1 0x8350))).map Grid.toRows)
private def box36653_9_gram482_run16 : Option (Grid 11) := box36653_9_gram482_run16Rows.map Grid.ofRows
private theorem box36653_9_gram482_run16_eq : (box36653_9_gram482_run8.bind (run row36653Orientation.signs 1 0x8350)) = box36653_9_gram482_run16 := by decide +kernel

private theorem box36653_9_gram482_run : box36653_9_gram481_left.bind (run row36653Orientation.signs 17 0x8350853053a8a3545431541053a8a384438031204051538031808150215053205410) = box36653_9_gram482_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x8350853053a8a3545431541053a8a384438031204051538031808150215053205410 box36653_9_gram482_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x8350853053a8a3545431541053a8a3844380 box36653_9_gram482_run8_eq (box36653_9_gram482_run16_eq))

def box36653_9_gram482 : Tree 11 := .close 17 0x8350853053a8a3545431541053a8a384438031204051538031808150215053205410
private theorem box36653_9_gram482_checked : box36653_9_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram481_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram482_run (by decide +kernel)

private def box36653_9_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram481_right.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a354654354315380438053203120321040515431318082508150215053205410))).map Grid.toRows)
private def box36653_9_gram483_run0 : Option (Grid 11) := box36653_9_gram483_run0Rows.map Grid.ofRows
private theorem box36653_9_gram483_run0_eq : (box36653_9_gram481_right.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a354654354315380438053203120321040515431318082508150215053205410)) = box36653_9_gram483_run0 := by decide +kernel

private def box36653_9_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram483_run0.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a3546543543153804380532031203210))).map Grid.toRows)
private def box36653_9_gram483_run8 : Option (Grid 11) := box36653_9_gram483_run8Rows.map Grid.ofRows
private theorem box36653_9_gram483_run8_eq : (box36653_9_gram483_run0.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a3546543543153804380532031203210)) = box36653_9_gram483_run8 := by decide +kernel

private def box36653_9_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram483_run8.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8))).map Grid.toRows)
private def box36653_9_gram483_run16 : Option (Grid 11) := box36653_9_gram483_run16Rows.map Grid.ofRows
private theorem box36653_9_gram483_run16_eq : (box36653_9_gram483_run8.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8)) = box36653_9_gram483_run16 := by decide +kernel

private def box36653_9_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram483_run16.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a84286))).map Grid.toRows)
private def box36653_9_gram483_run24 : Option (Grid 11) := box36653_9_gram483_run24Rows.map Grid.ofRows
private theorem box36653_9_gram483_run24_eq : (box36653_9_gram483_run16.bind (run row36653Orientation.signs 8 0x63414321436031505320612031204210618440636453605232614051543132606520612053a84286)) = box36653_9_gram483_run24 := by decide +kernel

private def box36653_9_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram483_run24.bind (run row36653Orientation.signs 8 0x634143214360315053206120312042106184406364536052))).map Grid.toRows)
private def box36653_9_gram483_run32 : Option (Grid 11) := box36653_9_gram483_run32Rows.map Grid.ofRows
private theorem box36653_9_gram483_run32_eq : (box36653_9_gram483_run24.bind (run row36653Orientation.signs 8 0x634143214360315053206120312042106184406364536052)) = box36653_9_gram483_run32 := by decide +kernel

private def box36653_9_gram483_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram483_run32.bind (run row36653Orientation.signs 4 0x6341432143603150))).map Grid.toRows)
private def box36653_9_gram483_run40 : Option (Grid 11) := box36653_9_gram483_run40Rows.map Grid.ofRows
private theorem box36653_9_gram483_run40_eq : (box36653_9_gram483_run32.bind (run row36653Orientation.signs 4 0x6341432143603150)) = box36653_9_gram483_run40 := by decide +kernel

private theorem box36653_9_gram483_run : box36653_9_gram481_right.bind (run row36653Orientation.signs 44 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a354654354315380438053203120321040515431318082508150215053205410) = box36653_9_gram483_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a354654354315380438053203120321040515431318082508150215053205410 box36653_9_gram483_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a3546543543153804380532031203210 box36653_9_gram483_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8 box36653_9_gram483_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x63414321436031505320612031204210618440636453605232614051543132606520612053a84286 box36653_9_gram483_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x634143214360315053206120312042106184406364536052 box36653_9_gram483_run32_eq (box36653_9_gram483_run40_eq)))))

def box36653_9_gram483 : Tree 11 := .close 44 0x63414321436031505320612031204210618440636453605232614051543132606520612053a8428643856184a354645365436052543153a8a354654354315380438053203120321040515431318082508150215053205410
private theorem box36653_9_gram483_checked : box36653_9_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram481_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram483_run (by decide +kernel)

def box36653_9_gram481 : Tree 11 := .split 1 0x53a8 0 5 (160793880264098) box36653_9_gram482 box36653_9_gram483
private theorem box36653_9_gram481_checked : box36653_9_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram477_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram481_run box36653_9_gram481_left_eq box36653_9_gram481_right_eq box36653_9_gram482_checked box36653_9_gram483_checked

def box36653_9_gram477 : Tree 11 := .split 6 0xa384a6434380321040833180 5 8 (-72774703502951) box36653_9_gram478 box36653_9_gram481
private theorem box36653_9_gram477_checked : box36653_9_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram463_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram477_run box36653_9_gram477_left_eq box36653_9_gram477_right_eq box36653_9_gram478_checked box36653_9_gram481_checked

def box36653_9_gram463 : Tree 11 := .split 2 0x40512150 0 8 (123071375937892) box36653_9_gram464 box36653_9_gram477
private theorem box36653_9_gram463_checked : box36653_9_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram462_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram463_run box36653_9_gram463_left_eq box36653_9_gram463_right_eq box36653_9_gram464_checked box36653_9_gram477_checked

private def box36653_9_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram462_right.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_9_gram484_run0 : Option (Grid 11) := box36653_9_gram484_run0Rows.map Grid.ofRows
private theorem box36653_9_gram484_run0_eq : (box36653_9_gram462_right.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_9_gram484_run0 := by decide +kernel

private theorem box36653_9_gram484_run : box36653_9_gram462_right.bind (run row36653Orientation.signs 2 0x42512150) = box36653_9_gram484_run0 :=
  box36653_9_gram484_run0_eq

private def box36653_9_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram484_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram484_left : Option (Grid 11) := box36653_9_gram484_leftRows.map Grid.ofRows
private theorem box36653_9_gram484_left_eq : splitChild? row36653Orientation.signs box36653_9_gram484_run0 0 0 0 8 (123071375937892) false = box36653_9_gram484_left := by decide +kernel

private def box36653_9_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram484_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram484_right : Option (Grid 11) := box36653_9_gram484_rightRows.map Grid.ofRows
private theorem box36653_9_gram484_right_eq : splitChild? row36653Orientation.signs box36653_9_gram484_run0 0 0 0 8 (123071375937892) true = box36653_9_gram484_right := by decide +kernel

private theorem box36653_9_gram485_run : box36653_9_gram484_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram484_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram484_left

private def box36653_9_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram484_left 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram485_left : Option (Grid 11) := box36653_9_gram485_leftRows.map Grid.ofRows
private theorem box36653_9_gram485_left_eq : splitChild? row36653Orientation.signs box36653_9_gram484_left 0 0 5 8 (-72774703502951) false = box36653_9_gram485_left := by decide +kernel

private def box36653_9_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram484_left 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram485_right : Option (Grid 11) := box36653_9_gram485_rightRows.map Grid.ofRows
private theorem box36653_9_gram485_right_eq : splitChild? row36653Orientation.signs box36653_9_gram484_left 0 0 5 8 (-72774703502951) true = box36653_9_gram485_right := by decide +kernel

private theorem box36653_9_gram486_run : box36653_9_gram485_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram485_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram485_left

private def box36653_9_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram485_left 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram486_left : Option (Grid 11) := box36653_9_gram486_leftRows.map Grid.ofRows
private theorem box36653_9_gram486_left_eq : splitChild? row36653Orientation.signs box36653_9_gram485_left 0 0 0 5 (185942216481569) false = box36653_9_gram486_left := by decide +kernel

private def box36653_9_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram485_left 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram486_right : Option (Grid 11) := box36653_9_gram486_rightRows.map Grid.ofRows
private theorem box36653_9_gram486_right_eq : splitChild? row36653Orientation.signs box36653_9_gram485_left 0 0 0 5 (185942216481569) true = box36653_9_gram486_right := by decide +kernel

private def box36653_9_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram486_left.bind (run row36653Orientation.signs 8 0x6120618464836032438053203210318081502150))).map Grid.toRows)
private def box36653_9_gram487_run0 : Option (Grid 11) := box36653_9_gram487_run0Rows.map Grid.ofRows
private theorem box36653_9_gram487_run0_eq : (box36653_9_gram486_left.bind (run row36653Orientation.signs 8 0x6120618464836032438053203210318081502150)) = box36653_9_gram487_run0 := by decide +kernel

private def box36653_9_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram487_run0.bind (run row36653Orientation.signs 2 0x61206184))).map Grid.toRows)
private def box36653_9_gram487_run8 : Option (Grid 11) := box36653_9_gram487_run8Rows.map Grid.ofRows
private theorem box36653_9_gram487_run8_eq : (box36653_9_gram487_run0.bind (run row36653Orientation.signs 2 0x61206184)) = box36653_9_gram487_run8 := by decide +kernel

private theorem box36653_9_gram487_run : box36653_9_gram486_left.bind (run row36653Orientation.signs 10 0x6120618464836032438053203210318081502150) = box36653_9_gram487_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6120618464836032438053203210318081502150 box36653_9_gram487_run0_eq (box36653_9_gram487_run8_eq)

private def box36653_9_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram487_run8 0 0 0 8 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram487_left : Option (Grid 11) := box36653_9_gram487_leftRows.map Grid.ofRows
private theorem box36653_9_gram487_left_eq : splitChild? row36653Orientation.signs box36653_9_gram487_run8 0 0 0 8 (110497207829156) false = box36653_9_gram487_left := by decide +kernel

private def box36653_9_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram487_run8 0 0 0 8 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram487_right : Option (Grid 11) := box36653_9_gram487_rightRows.map Grid.ofRows
private theorem box36653_9_gram487_right_eq : splitChild? row36653Orientation.signs box36653_9_gram487_run8 0 0 0 8 (110497207829156) true = box36653_9_gram487_right := by decide +kernel

private def box36653_9_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram487_left.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a384405164315431548053804380318082508150))).map Grid.toRows)
private def box36653_9_gram488_run0 : Option (Grid 11) := box36653_9_gram488_run0Rows.map Grid.ofRows
private theorem box36653_9_gram488_run0_eq : (box36653_9_gram487_left.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a384405164315431548053804380318082508150)) = box36653_9_gram488_run0 := by decide +kernel

private def box36653_9_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram488_run0.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a3844051))).map Grid.toRows)
private def box36653_9_gram488_run8 : Option (Grid 11) := box36653_9_gram488_run8Rows.map Grid.ofRows
private theorem box36653_9_gram488_run8_eq : (box36653_9_gram488_run0.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a3844051)) = box36653_9_gram488_run8 := by decide +kernel

private def box36653_9_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram488_run8.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241))).map Grid.toRows)
private def box36653_9_gram488_run16 : Option (Grid 11) := box36653_9_gram488_run16Rows.map Grid.ofRows
private theorem box36653_9_gram488_run16_eq : (box36653_9_gram488_run8.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241)) = box36653_9_gram488_run16 := by decide +kernel

private theorem box36653_9_gram488_run : box36653_9_gram487_left.bind (run row36653Orientation.signs 24 0x31643154546364536153658231428241543142314321438053a84286a384405164315431548053804380318082508150) = box36653_9_gram488_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x31643154546364536153658231428241543142314321438053a84286a384405164315431548053804380318082508150 box36653_9_gram488_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x31643154546364536153658231428241543142314321438053a84286a3844051 box36653_9_gram488_run8_eq (box36653_9_gram488_run16_eq))

def box36653_9_gram488 : Tree 11 := .close 24 0x31643154546364536153658231428241543142314321438053a84286a384405164315431548053804380318082508150
private theorem box36653_9_gram488_checked : box36653_9_gram488.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram487_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram488_run (by decide +kernel)

private def box36653_9_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram487_right.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431432153a842866184a3546431543153804380318082508150))).map Grid.toRows)
private def box36653_9_gram489_run0 : Option (Grid 11) := box36653_9_gram489_run0Rows.map Grid.ofRows
private theorem box36653_9_gram489_run0_eq : (box36653_9_gram487_right.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431432153a842866184a3546431543153804380318082508150)) = box36653_9_gram489_run0 := by decide +kernel

private def box36653_9_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram489_run0.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431432153a842866184))).map Grid.toRows)
private def box36653_9_gram489_run8 : Option (Grid 11) := box36653_9_gram489_run8Rows.map Grid.ofRows
private theorem box36653_9_gram489_run8_eq : (box36653_9_gram489_run0.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431432153a842866184)) = box36653_9_gram489_run8 := by decide +kernel

private def box36653_9_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram489_run8.bind (run row36653Orientation.signs 3 0x408640636052))).map Grid.toRows)
private def box36653_9_gram489_run16 : Option (Grid 11) := box36653_9_gram489_run16Rows.map Grid.ofRows
private theorem box36653_9_gram489_run16_eq : (box36653_9_gram489_run8.bind (run row36653Orientation.signs 3 0x408640636052)) = box36653_9_gram489_run16 := by decide +kernel

private theorem box36653_9_gram489_run : box36653_9_gram487_right.bind (run row36653Orientation.signs 19 0x4086406360524051653164315431432153a842866184a3546431543153804380318082508150) = box36653_9_gram489_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086406360524051653164315431432153a842866184a3546431543153804380318082508150 box36653_9_gram489_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4086406360524051653164315431432153a842866184 box36653_9_gram489_run8_eq (box36653_9_gram489_run16_eq))

def box36653_9_gram489 : Tree 11 := .close 19 0x4086406360524051653164315431432153a842866184a3546431543153804380318082508150
private theorem box36653_9_gram489_checked : box36653_9_gram489.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram487_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram489_run (by decide +kernel)

def box36653_9_gram487 : Tree 11 := .split 10 0x6120618464836032438053203210318081502150 0 8 (110497207829156) box36653_9_gram488 box36653_9_gram489
private theorem box36653_9_gram487_checked : box36653_9_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram486_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram487_run box36653_9_gram487_left_eq box36653_9_gram487_right_eq box36653_9_gram488_checked box36653_9_gram489_checked

private def box36653_9_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram486_right.bind (run row36653Orientation.signs 8 0x61846431438081306120312061846453405154314380326081306520605240515480652053203120321040856052405165805480318081502150))).map Grid.toRows)
private def box36653_9_gram490_run0 : Option (Grid 11) := box36653_9_gram490_run0Rows.map Grid.ofRows
private theorem box36653_9_gram490_run0_eq : (box36653_9_gram486_right.bind (run row36653Orientation.signs 8 0x61846431438081306120312061846453405154314380326081306520605240515480652053203120321040856052405165805480318081502150)) = box36653_9_gram490_run0 := by decide +kernel

private def box36653_9_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram490_run0.bind (run row36653Orientation.signs 8 0x618464314380813061203120618464534051543143803260813065206052405154806520532031203210))).map Grid.toRows)
private def box36653_9_gram490_run8 : Option (Grid 11) := box36653_9_gram490_run8Rows.map Grid.ofRows
private theorem box36653_9_gram490_run8_eq : (box36653_9_gram490_run0.bind (run row36653Orientation.signs 8 0x618464314380813061203120618464534051543143803260813065206052405154806520532031203210)) = box36653_9_gram490_run8 := by decide +kernel

private def box36653_9_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram490_run8.bind (run row36653Orientation.signs 8 0x6184643143808130612031206184645340515431438032608130))).map Grid.toRows)
private def box36653_9_gram490_run16 : Option (Grid 11) := box36653_9_gram490_run16Rows.map Grid.ofRows
private theorem box36653_9_gram490_run16_eq : (box36653_9_gram490_run8.bind (run row36653Orientation.signs 8 0x6184643143808130612031206184645340515431438032608130)) = box36653_9_gram490_run16 := by decide +kernel

private def box36653_9_gram490_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram490_run16.bind (run row36653Orientation.signs 5 0x61846431438081306120))).map Grid.toRows)
private def box36653_9_gram490_run24 : Option (Grid 11) := box36653_9_gram490_run24Rows.map Grid.ofRows
private theorem box36653_9_gram490_run24_eq : (box36653_9_gram490_run16.bind (run row36653Orientation.signs 5 0x61846431438081306120)) = box36653_9_gram490_run24 := by decide +kernel

private theorem box36653_9_gram490_run : box36653_9_gram486_right.bind (run row36653Orientation.signs 29 0x61846431438081306120312061846453405154314380326081306520605240515480652053203120321040856052405165805480318081502150) = box36653_9_gram490_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x61846431438081306120312061846453405154314380326081306520605240515480652053203120321040856052405165805480318081502150 box36653_9_gram490_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x618464314380813061203120618464534051543143803260813065206052405154806520532031203210 box36653_9_gram490_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x6184643143808130612031206184645340515431438032608130 box36653_9_gram490_run16_eq (box36653_9_gram490_run24_eq)))

private def box36653_9_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram490_run24 0 0 0 8 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram490_left : Option (Grid 11) := box36653_9_gram490_leftRows.map Grid.ofRows
private theorem box36653_9_gram490_left_eq : splitChild? row36653Orientation.signs box36653_9_gram490_run24 0 0 0 8 (110497207829156) false = box36653_9_gram490_left := by decide +kernel

private def box36653_9_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram490_run24 0 0 0 8 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram490_right : Option (Grid 11) := box36653_9_gram490_rightRows.map Grid.ofRows
private theorem box36653_9_gram490_right_eq : splitChild? row36653Orientation.signs box36653_9_gram490_run24 0 0 0 8 (110497207829156) true = box36653_9_gram490_right := by decide +kernel

private def box36653_9_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram490_left.bind (run row36653Orientation.signs 8 0x4086406360524051653153a86184a354643154315380438031808150))).map Grid.toRows)
private def box36653_9_gram491_run0 : Option (Grid 11) := box36653_9_gram491_run0Rows.map Grid.ofRows
private theorem box36653_9_gram491_run0_eq : (box36653_9_gram490_left.bind (run row36653Orientation.signs 8 0x4086406360524051653153a86184a354643154315380438031808150)) = box36653_9_gram491_run0 := by decide +kernel

private def box36653_9_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram491_run0.bind (run row36653Orientation.signs 6 0x4086406360524051653153a8))).map Grid.toRows)
private def box36653_9_gram491_run8 : Option (Grid 11) := box36653_9_gram491_run8Rows.map Grid.ofRows
private theorem box36653_9_gram491_run8_eq : (box36653_9_gram491_run0.bind (run row36653Orientation.signs 6 0x4086406360524051653153a8)) = box36653_9_gram491_run8 := by decide +kernel

private theorem box36653_9_gram491_run : box36653_9_gram490_left.bind (run row36653Orientation.signs 14 0x4086406360524051653153a86184a354643154315380438031808150) = box36653_9_gram491_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x4086406360524051653153a86184a354643154315380438031808150 box36653_9_gram491_run0_eq (box36653_9_gram491_run8_eq)

def box36653_9_gram491 : Tree 11 := .close 14 0x4086406360524051653153a86184a354643154315380438031808150
private theorem box36653_9_gram491_checked : box36653_9_gram491.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram490_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram491_run (by decide +kernel)

private def box36653_9_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram490_right.bind (run row36653Orientation.signs 8 0x5062653153a8a3546143643154314380318081508130))).map Grid.toRows)
private def box36653_9_gram492_run0 : Option (Grid 11) := box36653_9_gram492_run0Rows.map Grid.ofRows
private theorem box36653_9_gram492_run0_eq : (box36653_9_gram490_right.bind (run row36653Orientation.signs 8 0x5062653153a8a3546143643154314380318081508130)) = box36653_9_gram492_run0 := by decide +kernel

private def box36653_9_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram492_run0.bind (run row36653Orientation.signs 3 0x5062653153a8))).map Grid.toRows)
private def box36653_9_gram492_run8 : Option (Grid 11) := box36653_9_gram492_run8Rows.map Grid.ofRows
private theorem box36653_9_gram492_run8_eq : (box36653_9_gram492_run0.bind (run row36653Orientation.signs 3 0x5062653153a8)) = box36653_9_gram492_run8 := by decide +kernel

private theorem box36653_9_gram492_run : box36653_9_gram490_right.bind (run row36653Orientation.signs 11 0x5062653153a8a3546143643154314380318081508130) = box36653_9_gram492_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x5062653153a8a3546143643154314380318081508130 box36653_9_gram492_run0_eq (box36653_9_gram492_run8_eq)

def box36653_9_gram492 : Tree 11 := .close 11 0x5062653153a8a3546143643154314380318081508130
private theorem box36653_9_gram492_checked : box36653_9_gram492.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram490_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram492_run (by decide +kernel)

def box36653_9_gram490 : Tree 11 := .split 29 0x61846431438081306120312061846453405154314380326081306520605240515480652053203120321040856052405165805480318081502150 0 8 (110497207829156) box36653_9_gram491 box36653_9_gram492
private theorem box36653_9_gram490_checked : box36653_9_gram490.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram486_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram490_run box36653_9_gram490_left_eq box36653_9_gram490_right_eq box36653_9_gram491_checked box36653_9_gram492_checked

def box36653_9_gram486 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram487 box36653_9_gram490
private theorem box36653_9_gram486_checked : box36653_9_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram485_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram486_run box36653_9_gram486_left_eq box36653_9_gram486_right_eq box36653_9_gram487_checked box36653_9_gram490_checked

private theorem box36653_9_gram493_run : box36653_9_gram485_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram485_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram485_right

private def box36653_9_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram485_right 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram493_left : Option (Grid 11) := box36653_9_gram493_leftRows.map Grid.ofRows
private theorem box36653_9_gram493_left_eq : splitChild? row36653Orientation.signs box36653_9_gram485_right 0 0 0 5 (185942216481569) false = box36653_9_gram493_left := by decide +kernel

private def box36653_9_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram485_right 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram493_right : Option (Grid 11) := box36653_9_gram493_rightRows.map Grid.ofRows
private theorem box36653_9_gram493_right_eq : splitChild? row36653Orientation.signs box36653_9_gram485_right 0 0 0 5 (185942216481569) true = box36653_9_gram493_right := by decide +kernel

private def box36653_9_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram493_left.bind (run row36653Orientation.signs 8 0x54a161205310a1854051318081502150))).map Grid.toRows)
private def box36653_9_gram494_run0 : Option (Grid 11) := box36653_9_gram494_run0Rows.map Grid.ofRows
private theorem box36653_9_gram494_run0_eq : (box36653_9_gram493_left.bind (run row36653Orientation.signs 8 0x54a161205310a1854051318081502150)) = box36653_9_gram494_run0 := by decide +kernel

private theorem box36653_9_gram494_run : box36653_9_gram493_left.bind (run row36653Orientation.signs 8 0x54a161205310a1854051318081502150) = box36653_9_gram494_run0 :=
  box36653_9_gram494_run0_eq

private def box36653_9_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram494_run0 0 0 0 8 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram494_left : Option (Grid 11) := box36653_9_gram494_leftRows.map Grid.ofRows
private theorem box36653_9_gram494_left_eq : splitChild? row36653Orientation.signs box36653_9_gram494_run0 0 0 0 8 (110497207829156) false = box36653_9_gram494_left := by decide +kernel

private def box36653_9_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram494_run0 0 0 0 8 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram494_right : Option (Grid 11) := box36653_9_gram494_rightRows.map Grid.ofRows
private theorem box36653_9_gram494_right_eq : splitChild? row36653Orientation.signs box36653_9_gram494_run0 0 0 0 8 (110497207829156) true = box36653_9_gram494_right := by decide +kernel

private def box36653_9_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram494_left.bind (run row36653Orientation.signs 8 0x40324051324154314231432143805420321053a84286a384645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_9_gram495_run0 : Option (Grid 11) := box36653_9_gram495_run0Rows.map Grid.ofRows
private theorem box36653_9_gram495_run0_eq : (box36653_9_gram494_left.bind (run row36653Orientation.signs 8 0x40324051324154314231432143805420321053a84286a384645365824081423153804380318082508150)) = box36653_9_gram495_run0 := by decide +kernel

private def box36653_9_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram495_run0.bind (run row36653Orientation.signs 8 0x40324051324154314231432143805420321053a84286a3846453))).map Grid.toRows)
private def box36653_9_gram495_run8 : Option (Grid 11) := box36653_9_gram495_run8Rows.map Grid.ofRows
private theorem box36653_9_gram495_run8_eq : (box36653_9_gram495_run0.bind (run row36653Orientation.signs 8 0x40324051324154314231432143805420321053a84286a3846453)) = box36653_9_gram495_run8 := by decide +kernel

private def box36653_9_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram495_run8.bind (run row36653Orientation.signs 5 0x40324051324154314231))).map Grid.toRows)
private def box36653_9_gram495_run16 : Option (Grid 11) := box36653_9_gram495_run16Rows.map Grid.ofRows
private theorem box36653_9_gram495_run16_eq : (box36653_9_gram495_run8.bind (run row36653Orientation.signs 5 0x40324051324154314231)) = box36653_9_gram495_run16 := by decide +kernel

private theorem box36653_9_gram495_run : box36653_9_gram494_left.bind (run row36653Orientation.signs 21 0x40324051324154314231432143805420321053a84286a384645365824081423153804380318082508150) = box36653_9_gram495_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x40324051324154314231432143805420321053a84286a384645365824081423153804380318082508150 box36653_9_gram495_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x40324051324154314231432143805420321053a84286a3846453 box36653_9_gram495_run8_eq (box36653_9_gram495_run16_eq))

def box36653_9_gram495 : Tree 11 := .close 21 0x40324051324154314231432143805420321053a84286a384645365824081423153804380318082508150
private theorem box36653_9_gram495_checked : box36653_9_gram495.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram494_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram495_run (by decide +kernel)

private def box36653_9_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram494_right.bind (run row36653Orientation.signs 8 0x1084816440836453615365828241543143214380321053a84286a384618464834081423153804380318082508150))).map Grid.toRows)
private def box36653_9_gram496_run0 : Option (Grid 11) := box36653_9_gram496_run0Rows.map Grid.ofRows
private theorem box36653_9_gram496_run0_eq : (box36653_9_gram494_right.bind (run row36653Orientation.signs 8 0x1084816440836453615365828241543143214380321053a84286a384618464834081423153804380318082508150)) = box36653_9_gram496_run0 := by decide +kernel

private def box36653_9_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram496_run0.bind (run row36653Orientation.signs 8 0x1084816440836453615365828241543143214380321053a84286a3846184))).map Grid.toRows)
private def box36653_9_gram496_run8 : Option (Grid 11) := box36653_9_gram496_run8Rows.map Grid.ofRows
private theorem box36653_9_gram496_run8_eq : (box36653_9_gram496_run0.bind (run row36653Orientation.signs 8 0x1084816440836453615365828241543143214380321053a84286a3846184)) = box36653_9_gram496_run8 := by decide +kernel

private def box36653_9_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram496_run8.bind (run row36653Orientation.signs 7 0x1084816440836453615365828241))).map Grid.toRows)
private def box36653_9_gram496_run16 : Option (Grid 11) := box36653_9_gram496_run16Rows.map Grid.ofRows
private theorem box36653_9_gram496_run16_eq : (box36653_9_gram496_run8.bind (run row36653Orientation.signs 7 0x1084816440836453615365828241)) = box36653_9_gram496_run16 := by decide +kernel

private theorem box36653_9_gram496_run : box36653_9_gram494_right.bind (run row36653Orientation.signs 23 0x1084816440836453615365828241543143214380321053a84286a384618464834081423153804380318082508150) = box36653_9_gram496_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x1084816440836453615365828241543143214380321053a84286a384618464834081423153804380318082508150 box36653_9_gram496_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x1084816440836453615365828241543143214380321053a84286a3846184 box36653_9_gram496_run8_eq (box36653_9_gram496_run16_eq))

def box36653_9_gram496 : Tree 11 := .close 23 0x1084816440836453615365828241543143214380321053a84286a384618464834081423153804380318082508150
private theorem box36653_9_gram496_checked : box36653_9_gram496.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram494_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram496_run (by decide +kernel)

def box36653_9_gram494 : Tree 11 := .split 8 0x54a161205310a1854051318081502150 0 8 (110497207829156) box36653_9_gram495 box36653_9_gram496
private theorem box36653_9_gram494_checked : box36653_9_gram494.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram493_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram494_run box36653_9_gram494_left_eq box36653_9_gram494_right_eq box36653_9_gram495_checked box36653_9_gram496_checked

private def box36653_9_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram493_right.bind (run row36653Orientation.signs 7 0x5310312054a1a185318081502150))).map Grid.toRows)
private def box36653_9_gram497_run0 : Option (Grid 11) := box36653_9_gram497_run0Rows.map Grid.ofRows
private theorem box36653_9_gram497_run0_eq : (box36653_9_gram493_right.bind (run row36653Orientation.signs 7 0x5310312054a1a185318081502150)) = box36653_9_gram497_run0 := by decide +kernel

private theorem box36653_9_gram497_run : box36653_9_gram493_right.bind (run row36653Orientation.signs 7 0x5310312054a1a185318081502150) = box36653_9_gram497_run0 :=
  box36653_9_gram497_run0_eq

private def box36653_9_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram497_run0 0 0 0 8 (110497207829156) false).map Grid.toRows)
private def box36653_9_gram497_left : Option (Grid 11) := box36653_9_gram497_leftRows.map Grid.ofRows
private theorem box36653_9_gram497_left_eq : splitChild? row36653Orientation.signs box36653_9_gram497_run0 0 0 0 8 (110497207829156) false = box36653_9_gram497_left := by decide +kernel

private def box36653_9_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram497_run0 0 0 0 8 (110497207829156) true).map Grid.toRows)
private def box36653_9_gram497_right : Option (Grid 11) := box36653_9_gram497_rightRows.map Grid.ofRows
private theorem box36653_9_gram497_right_eq : splitChild? row36653Orientation.signs box36653_9_gram497_run0 0 0 0 8 (110497207829156) true = box36653_9_gram497_right := by decide +kernel

private def box36653_9_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram497_left.bind (run row36653Orientation.signs 8 0x425154314321438042864085546364536582824142314380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_9_gram498_run0 : Option (Grid 11) := box36653_9_gram498_run0Rows.map Grid.ofRows
private theorem box36653_9_gram498_run0_eq : (box36653_9_gram497_left.bind (run row36653Orientation.signs 8 0x425154314321438042864085546364536582824142314380428664536582408153804380318082508150)) = box36653_9_gram498_run0 := by decide +kernel

private def box36653_9_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram498_run0.bind (run row36653Orientation.signs 8 0x4251543143214380428640855463645365828241423143804286))).map Grid.toRows)
private def box36653_9_gram498_run8 : Option (Grid 11) := box36653_9_gram498_run8Rows.map Grid.ofRows
private theorem box36653_9_gram498_run8_eq : (box36653_9_gram498_run0.bind (run row36653Orientation.signs 8 0x4251543143214380428640855463645365828241423143804286)) = box36653_9_gram498_run8 := by decide +kernel

private def box36653_9_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram498_run8.bind (run row36653Orientation.signs 5 0x42515431432143804286))).map Grid.toRows)
private def box36653_9_gram498_run16 : Option (Grid 11) := box36653_9_gram498_run16Rows.map Grid.ofRows
private theorem box36653_9_gram498_run16_eq : (box36653_9_gram498_run8.bind (run row36653Orientation.signs 5 0x42515431432143804286)) = box36653_9_gram498_run16 := by decide +kernel

private theorem box36653_9_gram498_run : box36653_9_gram497_left.bind (run row36653Orientation.signs 21 0x425154314321438042864085546364536582824142314380428664536582408153804380318082508150) = box36653_9_gram498_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x425154314321438042864085546364536582824142314380428664536582408153804380318082508150 box36653_9_gram498_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4251543143214380428640855463645365828241423143804286 box36653_9_gram498_run8_eq (box36653_9_gram498_run16_eq))

def box36653_9_gram498 : Tree 11 := .close 21 0x425154314321438042864085546364536582824142314380428664536582408153804380318082508150
private theorem box36653_9_gram498_checked : box36653_9_gram498.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram497_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram498_run (by decide +kernel)

private def box36653_9_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram497_right.bind (run row36653Orientation.signs 8 0x5420541042864083645340515431432153a84286a354645365825431423153804380318082508150))).map Grid.toRows)
private def box36653_9_gram499_run0 : Option (Grid 11) := box36653_9_gram499_run0Rows.map Grid.ofRows
private theorem box36653_9_gram499_run0_eq : (box36653_9_gram497_right.bind (run row36653Orientation.signs 8 0x5420541042864083645340515431432153a84286a354645365825431423153804380318082508150)) = box36653_9_gram499_run0 := by decide +kernel

private def box36653_9_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram499_run0.bind (run row36653Orientation.signs 8 0x5420541042864083645340515431432153a84286a3546453))).map Grid.toRows)
private def box36653_9_gram499_run8 : Option (Grid 11) := box36653_9_gram499_run8Rows.map Grid.ofRows
private theorem box36653_9_gram499_run8_eq : (box36653_9_gram499_run0.bind (run row36653Orientation.signs 8 0x5420541042864083645340515431432153a84286a3546453)) = box36653_9_gram499_run8 := by decide +kernel

private def box36653_9_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram499_run8.bind (run row36653Orientation.signs 4 0x5420541042864083))).map Grid.toRows)
private def box36653_9_gram499_run16 : Option (Grid 11) := box36653_9_gram499_run16Rows.map Grid.ofRows
private theorem box36653_9_gram499_run16_eq : (box36653_9_gram499_run8.bind (run row36653Orientation.signs 4 0x5420541042864083)) = box36653_9_gram499_run16 := by decide +kernel

private theorem box36653_9_gram499_run : box36653_9_gram497_right.bind (run row36653Orientation.signs 20 0x5420541042864083645340515431432153a84286a354645365825431423153804380318082508150) = box36653_9_gram499_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x5420541042864083645340515431432153a84286a354645365825431423153804380318082508150 box36653_9_gram499_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x5420541042864083645340515431432153a84286a3546453 box36653_9_gram499_run8_eq (box36653_9_gram499_run16_eq))

def box36653_9_gram499 : Tree 11 := .close 20 0x5420541042864083645340515431432153a84286a354645365825431423153804380318082508150
private theorem box36653_9_gram499_checked : box36653_9_gram499.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram497_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram499_run (by decide +kernel)

def box36653_9_gram497 : Tree 11 := .split 7 0x5310312054a1a185318081502150 0 8 (110497207829156) box36653_9_gram498 box36653_9_gram499
private theorem box36653_9_gram497_checked : box36653_9_gram497.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram493_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram497_run box36653_9_gram497_left_eq box36653_9_gram497_right_eq box36653_9_gram498_checked box36653_9_gram499_checked

def box36653_9_gram493 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram494 box36653_9_gram497
private theorem box36653_9_gram493_checked : box36653_9_gram493.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram485_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram493_run box36653_9_gram493_left_eq box36653_9_gram493_right_eq box36653_9_gram494_checked box36653_9_gram497_checked

def box36653_9_gram485 : Tree 11 := .split 0 0x0 5 8 (-72774703502951) box36653_9_gram486 box36653_9_gram493
private theorem box36653_9_gram485_checked : box36653_9_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram484_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram485_run box36653_9_gram485_left_eq box36653_9_gram485_right_eq box36653_9_gram486_checked box36653_9_gram493_checked

private def box36653_9_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram484_right.bind (run row36653Orientation.signs 8 0x4051541040518130312054104051326054103210608340833180))).map Grid.toRows)
private def box36653_9_gram500_run0 : Option (Grid 11) := box36653_9_gram500_run0Rows.map Grid.ofRows
private theorem box36653_9_gram500_run0_eq : (box36653_9_gram484_right.bind (run row36653Orientation.signs 8 0x4051541040518130312054104051326054103210608340833180)) = box36653_9_gram500_run0 := by decide +kernel

private def box36653_9_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram500_run0.bind (run row36653Orientation.signs 5 0x40515410405181303120))).map Grid.toRows)
private def box36653_9_gram500_run8 : Option (Grid 11) := box36653_9_gram500_run8Rows.map Grid.ofRows
private theorem box36653_9_gram500_run8_eq : (box36653_9_gram500_run0.bind (run row36653Orientation.signs 5 0x40515410405181303120)) = box36653_9_gram500_run8 := by decide +kernel

private theorem box36653_9_gram500_run : box36653_9_gram484_right.bind (run row36653Orientation.signs 13 0x4051541040518130312054104051326054103210608340833180) = box36653_9_gram500_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4051541040518130312054104051326054103210608340833180 box36653_9_gram500_run0_eq (box36653_9_gram500_run8_eq)

private def box36653_9_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram500_run8 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram500_left : Option (Grid 11) := box36653_9_gram500_leftRows.map Grid.ofRows
private theorem box36653_9_gram500_left_eq : splitChild? row36653Orientation.signs box36653_9_gram500_run8 0 0 5 8 (-72774703502951) false = box36653_9_gram500_left := by decide +kernel

private def box36653_9_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram500_run8 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram500_right : Option (Grid 11) := box36653_9_gram500_rightRows.map Grid.ofRows
private theorem box36653_9_gram500_right_eq : splitChild? row36653Orientation.signs box36653_9_gram500_run8 0 0 5 8 (-72774703502951) true = box36653_9_gram500_right := by decide +kernel

private def box36653_9_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram500_left.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085a3846052405165805480438031808150))).map Grid.toRows)
private def box36653_9_gram501_run0 : Option (Grid 11) := box36653_9_gram501_run0Rows.map Grid.ofRows
private theorem box36653_9_gram501_run0_eq : (box36653_9_gram500_left.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085a3846052405165805480438031808150)) = box36653_9_gram501_run0 := by decide +kernel

private def box36653_9_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram501_run0.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085))).map Grid.toRows)
private def box36653_9_gram501_run8 : Option (Grid 11) := box36653_9_gram501_run8Rows.map Grid.ofRows
private theorem box36653_9_gram501_run8_eq : (box36653_9_gram501_run0.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085)) = box36653_9_gram501_run8 := by decide +kernel

private def box36653_9_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram501_run8.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a64360524051))).map Grid.toRows)
private def box36653_9_gram501_run16 : Option (Grid 11) := box36653_9_gram501_run16Rows.map Grid.ofRows
private theorem box36653_9_gram501_run16_eq : (box36653_9_gram501_run8.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a64360524051)) = box36653_9_gram501_run16 := by decide +kernel

private def box36653_9_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram501_run16.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520))).map Grid.toRows)
private def box36653_9_gram501_run24 : Option (Grid 11) := box36653_9_gram501_run24Rows.map Grid.ofRows
private theorem box36653_9_gram501_run24_eq : (box36653_9_gram501_run16.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520)) = box36653_9_gram501_run24 := by decide +kernel

private def box36653_9_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram501_run24.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a35440636543))).map Grid.toRows)
private def box36653_9_gram501_run32 : Option (Grid 11) := box36653_9_gram501_run32Rows.map Grid.ofRows
private theorem box36653_9_gram501_run32_eq : (box36653_9_gram501_run24.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a35440636543)) = box36653_9_gram501_run32 := by decide +kernel

private def box36653_9_gram501_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram501_run32.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a08354636453654360524051543131805360))).map Grid.toRows)
private def box36653_9_gram501_run40 : Option (Grid 11) := box36653_9_gram501_run40Rows.map Grid.ofRows
private theorem box36653_9_gram501_run40_eq : (box36653_9_gram501_run32.bind (run row36653Orientation.signs 8 0x54105486408660a4a064a054a08354636453654360524051543131805360)) = box36653_9_gram501_run40 := by decide +kernel

private def box36653_9_gram501_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram501_run40.bind (run row36653Orientation.signs 7 0x54105486408660a4a064a054a083))).map Grid.toRows)
private def box36653_9_gram501_run48 : Option (Grid 11) := box36653_9_gram501_run48Rows.map Grid.ofRows
private theorem box36653_9_gram501_run48_eq : (box36653_9_gram501_run40.bind (run row36653Orientation.signs 7 0x54105486408660a4a064a054a083)) = box36653_9_gram501_run48 := by decide +kernel

private theorem box36653_9_gram501_run : box36653_9_gram500_left.bind (run row36653Orientation.signs 55 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085a3846052405165805480438031808150) = box36653_9_gram501_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085a3846052405165805480438031808150 box36653_9_gram501_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085 box36653_9_gram501_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a64360524051 box36653_9_gram501_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520 box36653_9_gram501_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a35440636543 box36653_9_gram501_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x54105486408660a4a064a054a08354636453654360524051543131805360 box36653_9_gram501_run40_eq (box36653_9_gram501_run48_eq))))))

def box36653_9_gram501 : Tree 11 := .close 55 0x54105486408660a4a064a054a0835463645365436052405154313180536043608140652053a8a685a3544063654360524051543143803180536081306520312065a853a8a3544063a6436052405154314380326065205320321053a84085a3846052405165805480438031808150
private theorem box36653_9_gram501_checked : box36653_9_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram500_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram501_run (by decide +kernel)

private def box36653_9_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram500_right.bind (run row36653Orientation.signs 3 0x53a8a3844380))).map Grid.toRows)
private def box36653_9_gram502_run0 : Option (Grid 11) := box36653_9_gram502_run0Rows.map Grid.ofRows
private theorem box36653_9_gram502_run0_eq : (box36653_9_gram500_right.bind (run row36653Orientation.signs 3 0x53a8a3844380)) = box36653_9_gram502_run0 := by decide +kernel

private theorem box36653_9_gram502_run : box36653_9_gram500_right.bind (run row36653Orientation.signs 3 0x53a8a3844380) = box36653_9_gram502_run0 :=
  box36653_9_gram502_run0_eq

private def box36653_9_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram502_run0 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram502_left : Option (Grid 11) := box36653_9_gram502_leftRows.map Grid.ofRows
private theorem box36653_9_gram502_left_eq : splitChild? row36653Orientation.signs box36653_9_gram502_run0 0 0 0 5 (185942216481569) false = box36653_9_gram502_left := by decide +kernel

private def box36653_9_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram502_run0 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram502_right : Option (Grid 11) := box36653_9_gram502_rightRows.map Grid.ofRows
private theorem box36653_9_gram502_right_eq : splitChild? row36653Orientation.signs box36653_9_gram502_run0 0 0 0 5 (185942216481569) true = box36653_9_gram502_right := by decide +kernel

private def box36653_9_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram502_left.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a354654360524051543153804380815081305320312032106543405154313180815021505320))).map Grid.toRows)
private def box36653_9_gram503_run0 : Option (Grid 11) := box36653_9_gram503_run0Rows.map Grid.ofRows
private theorem box36653_9_gram503_run0_eq : (box36653_9_gram502_left.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a354654360524051543153804380815081305320312032106543405154313180815021505320)) = box36653_9_gram503_run0 := by decide +kernel

private def box36653_9_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram503_run0.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a3546543605240515431538043808150813053203120))).map Grid.toRows)
private def box36653_9_gram503_run8 : Option (Grid 11) := box36653_9_gram503_run8Rows.map Grid.ofRows
private theorem box36653_9_gram503_run8_eq : (box36653_9_gram503_run0.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a3546543605240515431538043808150813053203120)) = box36653_9_gram503_run8 := by decide +kernel

private def box36653_9_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram503_run8.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a35465436052))).map Grid.toRows)
private def box36653_9_gram503_run16 : Option (Grid 11) := box36653_9_gram503_run16Rows.map Grid.ofRows
private theorem box36653_9_gram503_run16_eq : (box36653_9_gram503_run8.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a35465436052)) = box36653_9_gram503_run16 := by decide +kernel

private def box36653_9_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram503_run16.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052))).map Grid.toRows)
private def box36653_9_gram503_run24 : Option (Grid 11) := box36653_9_gram503_run24Rows.map Grid.ofRows
private theorem box36653_9_gram503_run24_eq : (box36653_9_gram503_run16.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380652053a865846184a354645365436052)) = box36653_9_gram503_run24 := by decide +kernel

private def box36653_9_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram503_run24.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380))).map Grid.toRows)
private def box36653_9_gram503_run32 : Option (Grid 11) := box36653_9_gram503_run32Rows.map Grid.ofRows
private theorem box36653_9_gram503_run32_eq : (box36653_9_gram503_run24.bind (run row36653Orientation.signs 8 0x634143603160612040636052405154314380)) = box36653_9_gram503_run32 := by decide +kernel

private def box36653_9_gram503_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram503_run32.bind (run row36653Orientation.signs 1 0x6341))).map Grid.toRows)
private def box36653_9_gram503_run40 : Option (Grid 11) := box36653_9_gram503_run40Rows.map Grid.ofRows
private theorem box36653_9_gram503_run40_eq : (box36653_9_gram503_run32.bind (run row36653Orientation.signs 1 0x6341)) = box36653_9_gram503_run40 := by decide +kernel

private theorem box36653_9_gram503_run : box36653_9_gram502_left.bind (run row36653Orientation.signs 41 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a354654360524051543153804380815081305320312032106543405154313180815021505320) = box36653_9_gram503_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a354654360524051543153804380815081305320312032106543405154313180815021505320 box36653_9_gram503_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a3546543605240515431538043808150813053203120 box36653_9_gram503_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a35465436052 box36653_9_gram503_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x634143603160612040636052405154314380652053a865846184a354645365436052 box36653_9_gram503_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x634143603160612040636052405154314380 box36653_9_gram503_run32_eq (box36653_9_gram503_run40_eq)))))

def box36653_9_gram503 : Tree 11 := .close 41 0x634143603160612040636052405154314380652053a865846184a354645365436052405154314380652053a8a354654360524051543153804380815081305320312032106543405154313180815021505320
private theorem box36653_9_gram503_checked : box36653_9_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram502_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram503_run (by decide +kernel)

private def box36653_9_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram502_right.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a86143605265206184a354645365436052613254314380318081306520532061203120321060524051543165803180815021505320))).map Grid.toRows)
private def box36653_9_gram504_run0 : Option (Grid 11) := box36653_9_gram504_run0Rows.map Grid.ofRows
private theorem box36653_9_gram504_run0_eq : (box36653_9_gram502_right.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a86143605265206184a354645365436052613254314380318081306520532061203120321060524051543165803180815021505320)) = box36653_9_gram504_run0 := by decide +kernel

private def box36653_9_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram504_run0.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a86143605265206184a3546453654360526132543143803180813065205320612031203210))).map Grid.toRows)
private def box36653_9_gram504_run8 : Option (Grid 11) := box36653_9_gram504_run8Rows.map Grid.ofRows
private theorem box36653_9_gram504_run8_eq : (box36653_9_gram504_run0.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a86143605265206184a3546453654360526132543143803180813065205320612031203210)) = box36653_9_gram504_run8 := by decide +kernel

private def box36653_9_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram504_run8.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a86143605265206184a35464536543605261325431))).map Grid.toRows)
private def box36653_9_gram504_run16 : Option (Grid 11) := box36653_9_gram504_run16Rows.map Grid.ofRows
private theorem box36653_9_gram504_run16_eq : (box36653_9_gram504_run8.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a86143605265206184a35464536543605261325431)) = box36653_9_gram504_run16 := by decide +kernel

private def box36653_9_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram504_run16.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a861436052))).map Grid.toRows)
private def box36653_9_gram504_run24 : Option (Grid 11) := box36653_9_gram504_run24Rows.map Grid.ofRows
private theorem box36653_9_gram504_run24_eq : (box36653_9_gram504_run16.bind (run row36653Orientation.signs 8 0x541054864086648565844063645360524051653154313160652053a861436052)) = box36653_9_gram504_run24 := by decide +kernel

private def box36653_9_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram504_run24.bind (run row36653Orientation.signs 8 0x54105486408664856584406364536052))).map Grid.toRows)
private def box36653_9_gram504_run32 : Option (Grid 11) := box36653_9_gram504_run32Rows.map Grid.ofRows
private theorem box36653_9_gram504_run32_eq : (box36653_9_gram504_run24.bind (run row36653Orientation.signs 8 0x54105486408664856584406364536052)) = box36653_9_gram504_run32 := by decide +kernel

private theorem box36653_9_gram504_run : box36653_9_gram502_right.bind (run row36653Orientation.signs 40 0x541054864086648565844063645360524051653154313160652053a86143605265206184a354645365436052613254314380318081306520532061203120321060524051543165803180815021505320) = box36653_9_gram504_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x541054864086648565844063645360524051653154313160652053a86143605265206184a354645365436052613254314380318081306520532061203120321060524051543165803180815021505320 box36653_9_gram504_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x541054864086648565844063645360524051653154313160652053a86143605265206184a3546453654360526132543143803180813065205320612031203210 box36653_9_gram504_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x541054864086648565844063645360524051653154313160652053a86143605265206184a35464536543605261325431 box36653_9_gram504_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x541054864086648565844063645360524051653154313160652053a861436052 box36653_9_gram504_run24_eq (box36653_9_gram504_run32_eq))))

def box36653_9_gram504 : Tree 11 := .close 40 0x541054864086648565844063645360524051653154313160652053a86143605265206184a354645365436052613254314380318081306520532061203120321060524051543165803180815021505320
private theorem box36653_9_gram504_checked : box36653_9_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram502_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram504_run (by decide +kernel)

def box36653_9_gram502 : Tree 11 := .split 3 0x53a8a3844380 0 5 (185942216481569) box36653_9_gram503 box36653_9_gram504
private theorem box36653_9_gram502_checked : box36653_9_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram500_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram502_run box36653_9_gram502_left_eq box36653_9_gram502_right_eq box36653_9_gram503_checked box36653_9_gram504_checked

def box36653_9_gram500 : Tree 11 := .split 13 0x4051541040518130312054104051326054103210608340833180 5 8 (-72774703502951) box36653_9_gram501 box36653_9_gram502
private theorem box36653_9_gram500_checked : box36653_9_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram484_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram500_run box36653_9_gram500_left_eq box36653_9_gram500_right_eq box36653_9_gram501_checked box36653_9_gram502_checked

def box36653_9_gram484 : Tree 11 := .split 2 0x42512150 0 8 (123071375937892) box36653_9_gram485 box36653_9_gram500
private theorem box36653_9_gram484_checked : box36653_9_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram462_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram484_run box36653_9_gram484_left_eq box36653_9_gram484_right_eq box36653_9_gram485_checked box36653_9_gram500_checked

def box36653_9_gram462 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram463 box36653_9_gram484
theorem box36653_9_gram462_checked : box36653_9_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram461_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram462_run box36653_9_gram462_left_eq box36653_9_gram462_right_eq box36653_9_gram463_checked box36653_9_gram484_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
