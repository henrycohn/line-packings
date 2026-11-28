module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram459_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_23_gram460_run0 : Option (Grid 12) := box30328_23_gram460_run0Rows.map Grid.ofRows
private theorem box30328_23_gram460_run0_eq : (box30328_23_gram459_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_23_gram460_run0 := by decide +kernel

private theorem box30328_23_gram460_run : box30328_23_gram459_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_23_gram460_run0 :=
  box30328_23_gram460_run0_eq

private def box30328_23_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram460_run0 0 0 0 7 (71586646132273) false).map Grid.toRows)
private def box30328_23_gram460_left : Option (Grid 12) := box30328_23_gram460_leftRows.map Grid.ofRows
private theorem box30328_23_gram460_left_eq : splitChild? row30328Orientation.signs box30328_23_gram460_run0 0 0 0 7 (71586646132273) false = box30328_23_gram460_left := by decide +kernel

private def box30328_23_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram460_run0 0 0 0 7 (71586646132273) true).map Grid.toRows)
private def box30328_23_gram460_right : Option (Grid 12) := box30328_23_gram460_rightRows.map Grid.ofRows
private theorem box30328_23_gram460_right_eq : splitChild? row30328Orientation.signs box30328_23_gram460_run0 0 0 0 7 (71586646132273) true = box30328_23_gram460_right := by decide +kernel

private def box30328_23_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram460_left.bind (run row30328Orientation.signs 5 0x70656052657075607650))).map Grid.toRows)
private def box30328_23_gram461_run0 : Option (Grid 12) := box30328_23_gram461_run0Rows.map Grid.ofRows
private theorem box30328_23_gram461_run0_eq : (box30328_23_gram460_left.bind (run row30328Orientation.signs 5 0x70656052657075607650)) = box30328_23_gram461_run0 := by decide +kernel

private theorem box30328_23_gram461_run : box30328_23_gram460_left.bind (run row30328Orientation.signs 5 0x70656052657075607650) = box30328_23_gram461_run0 :=
  box30328_23_gram461_run0_eq

def box30328_23_gram461 : Tree 12 := .close 5 0x70656052657075607650
private theorem box30328_23_gram461_checked : box30328_23_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram460_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram461_run (by decide +kernel)

private theorem box30328_23_gram462_run : box30328_23_gram460_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram460_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram460_right

private def box30328_23_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram460_right 0 0 5 7 (-86948049968411) false).map Grid.toRows)
private def box30328_23_gram462_left : Option (Grid 12) := box30328_23_gram462_leftRows.map Grid.ofRows
private theorem box30328_23_gram462_left_eq : splitChild? row30328Orientation.signs box30328_23_gram460_right 0 0 5 7 (-86948049968411) false = box30328_23_gram462_left := by decide +kernel

private def box30328_23_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram460_right 0 0 5 7 (-86948049968411) true).map Grid.toRows)
private def box30328_23_gram462_right : Option (Grid 12) := box30328_23_gram462_rightRows.map Grid.ofRows
private theorem box30328_23_gram462_right_eq : splitChild? row30328Orientation.signs box30328_23_gram460_right 0 0 5 7 (-86948049968411) true = box30328_23_gram462_right := by decide +kernel

private def box30328_23_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram462_left.bind (run row30328Orientation.signs 14 0xa072b2a672a672b586756052a6b765b7b3a7b2a6a8b587b5a6b5ba75))).map Grid.toRows)
private def box30328_23_gram463_run0 : Option (Grid 12) := box30328_23_gram463_run0Rows.map Grid.ofRows
private theorem box30328_23_gram463_run0_eq : (box30328_23_gram462_left.bind (run row30328Orientation.signs 14 0xa072b2a672a672b586756052a6b765b7b3a7b2a6a8b587b5a6b5ba75)) = box30328_23_gram463_run0 := by decide +kernel

private theorem box30328_23_gram463_run : box30328_23_gram462_left.bind (run row30328Orientation.signs 14 0xa072b2a672a672b586756052a6b765b7b3a7b2a6a8b587b5a6b5ba75) = box30328_23_gram463_run0 :=
  box30328_23_gram463_run0_eq

private def box30328_23_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram463_run0 0 0 0 5 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram463_left : Option (Grid 12) := box30328_23_gram463_leftRows.map Grid.ofRows
private theorem box30328_23_gram463_left_eq : splitChild? row30328Orientation.signs box30328_23_gram463_run0 0 0 0 5 (139903880076989) false = box30328_23_gram463_left := by decide +kernel

private def box30328_23_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram463_run0 0 0 0 5 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram463_right : Option (Grid 12) := box30328_23_gram463_rightRows.map Grid.ofRows
private theorem box30328_23_gram463_right_eq : splitChild? row30328Orientation.signs box30328_23_gram463_run0 0 0 0 5 (139903880076989) true = box30328_23_gram463_right := by decide +kernel

private def box30328_23_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram463_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_23_gram464_run0 : Option (Grid 12) := box30328_23_gram464_run0Rows.map Grid.ofRows
private theorem box30328_23_gram464_run0_eq : (box30328_23_gram463_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_23_gram464_run0 := by decide +kernel

private theorem box30328_23_gram464_run : box30328_23_gram463_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_23_gram464_run0 :=
  box30328_23_gram464_run0_eq

def box30328_23_gram464 : Tree 12 := .close 2 0x60756570
private theorem box30328_23_gram464_checked : box30328_23_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram463_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram464_run (by decide +kernel)

private def box30328_23_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram463_right.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_23_gram465_run0 : Option (Grid 12) := box30328_23_gram465_run0Rows.map Grid.ofRows
private theorem box30328_23_gram465_run0_eq : (box30328_23_gram463_right.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_23_gram465_run0 := by decide +kernel

private theorem box30328_23_gram465_run : box30328_23_gram463_right.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_23_gram465_run0 :=
  box30328_23_gram465_run0_eq

private def box30328_23_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram465_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram465_left : Option (Grid 12) := box30328_23_gram465_leftRows.map Grid.ofRows
private theorem box30328_23_gram465_left_eq : splitChild? row30328Orientation.signs box30328_23_gram465_run0 0 0 0 7 (94359057447178) false = box30328_23_gram465_left := by decide +kernel

private def box30328_23_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram465_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram465_right : Option (Grid 12) := box30328_23_gram465_rightRows.map Grid.ofRows
private theorem box30328_23_gram465_right_eq : splitChild? row30328Orientation.signs box30328_23_gram465_run0 0 0 0 7 (94359057447178) true = box30328_23_gram465_right := by decide +kernel

private def box30328_23_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram465_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5b265a16561526570))).map Grid.toRows)
private def box30328_23_gram466_run0 : Option (Grid 12) := box30328_23_gram466_run0Rows.map Grid.ofRows
private theorem box30328_23_gram466_run0_eq : (box30328_23_gram465_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5b265a16561526570)) = box30328_23_gram466_run0 := by decide +kernel

private theorem box30328_23_gram466_run : box30328_23_gram465_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5b265a16561526570) = box30328_23_gram466_run0 :=
  box30328_23_gram466_run0_eq

def box30328_23_gram466 : Tree 12 := .close 8 0x7520721072b571a5b265a16561526570
private theorem box30328_23_gram466_checked : box30328_23_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram465_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram466_run (by decide +kernel)

private def box30328_23_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram465_right.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5805272a063703270ba6082306372b052a051a6b072a03270a120a0b782b6b2a672b5b052a6b072a0b2a6a051a6b0a120a0b7b0a7a0738073))).map Grid.toRows)
private def box30328_23_gram467_run0 : Option (Grid 12) := box30328_23_gram467_run0Rows.map Grid.ofRows
private theorem box30328_23_gram467_run0_eq : (box30328_23_gram465_right.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5805272a063703270ba6082306372b052a051a6b072a03270a120a0b782b6b2a672b5b052a6b072a0b2a6a051a6b0a120a0b7b0a7a0738073)) = box30328_23_gram467_run0 := by decide +kernel

private def box30328_23_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram467_run0.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b7))).map Grid.toRows)
private def box30328_23_gram467_run32 : Option (Grid 12) := box30328_23_gram467_run32Rows.map Grid.ofRows
private theorem box30328_23_gram467_run32_eq : (box30328_23_gram467_run0.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b7)) = box30328_23_gram467_run32 := by decide +kernel

private def box30328_23_gram467_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram467_run32.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8))).map Grid.toRows)
private def box30328_23_gram467_run64 : Option (Grid 12) := box30328_23_gram467_run64Rows.map Grid.ofRows
private theorem box30328_23_gram467_run64_eq : (box30328_23_gram467_run32.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8)) = box30328_23_gram467_run64 := by decide +kernel

private theorem box30328_23_gram467_run : box30328_23_gram465_right.bind (run row30328Orientation.signs 96 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5805272a063703270ba6082306372b052a051a6b072a03270a120a0b782b6b2a672b5b052a6b072a0b2a6a051a6b0a120a0b7b0a7a0738073) = box30328_23_gram467_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5805272a063703270ba6082306372b052a051a6b072a03270a120a0b782b6b2a672b5b052a6b072a0b2a6a051a6b0a120a0b7b0a7a0738073 box30328_23_gram467_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b7 box30328_23_gram467_run32_eq (box30328_23_gram467_run64_eq))

def box30328_23_gram467 : Tree 12 := .close 96 0x76507630652063b86587b387876560738730652063b8b37686756073805282a06370873063b8a0b782b6b3768675a8736073b0528052a05182a08730a12063b8a8b7a3b7a0b782b6b2a6b3768675b0528052a051a6b0ba6087308230a12063b8a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5805272a063703270ba6082306372b052a051a6b072a03270a120a0b782b6b2a672b5b052a6b072a0b2a6a051a6b0a120a0b7b0a7a0738073
private theorem box30328_23_gram467_checked : box30328_23_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram465_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram467_run (by decide +kernel)

def box30328_23_gram465 : Tree 12 := .split 3 0xb05260522150 0 7 (94359057447178) box30328_23_gram466 box30328_23_gram467
private theorem box30328_23_gram465_checked : box30328_23_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram463_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram465_run box30328_23_gram465_left_eq box30328_23_gram465_right_eq box30328_23_gram466_checked box30328_23_gram467_checked

def box30328_23_gram463 : Tree 12 := .split 14 0xa072b2a672a672b586756052a6b765b7b3a7b2a6a8b587b5a6b5ba75 0 5 (139903880076989) box30328_23_gram464 box30328_23_gram465
private theorem box30328_23_gram463_checked : box30328_23_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram462_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram463_run box30328_23_gram463_left_eq box30328_23_gram463_right_eq box30328_23_gram464_checked box30328_23_gram465_checked

private def box30328_23_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram462_right.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_23_gram468_run0 : Option (Grid 12) := box30328_23_gram468_run0Rows.map Grid.ofRows
private theorem box30328_23_gram468_run0_eq : (box30328_23_gram462_right.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_23_gram468_run0 := by decide +kernel

private theorem box30328_23_gram468_run : box30328_23_gram462_right.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_23_gram468_run0 :=
  box30328_23_gram468_run0_eq

def box30328_23_gram468 : Tree 12 := .close 3 0x607560526570
private theorem box30328_23_gram468_checked : box30328_23_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram462_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram468_run (by decide +kernel)

def box30328_23_gram462 : Tree 12 := .split 0 0x0 5 7 (-86948049968411) box30328_23_gram463 box30328_23_gram468
private theorem box30328_23_gram462_checked : box30328_23_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram460_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram462_run box30328_23_gram462_left_eq box30328_23_gram462_right_eq box30328_23_gram463_checked box30328_23_gram468_checked

def box30328_23_gram460 : Tree 12 := .split 1 0x6052 0 7 (71586646132273) box30328_23_gram461 box30328_23_gram462
theorem box30328_23_gram460_checked : box30328_23_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram459_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram460_run box30328_23_gram460_left_eq box30328_23_gram460_right_eq box30328_23_gram461_checked box30328_23_gram462_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
