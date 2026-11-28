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
private def box17503_13_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram489_left.bind (run row17503Orientation.signs 2 0x70818731))).map Grid.toRows)
private def box17503_13_gram490_run0 : Option (Grid 11) := box17503_13_gram490_run0Rows.map Grid.ofRows
private theorem box17503_13_gram490_run0_eq : (box17503_13_gram489_left.bind (run row17503Orientation.signs 2 0x70818731)) = box17503_13_gram490_run0 := by decide +kernel

private theorem box17503_13_gram490_run : box17503_13_gram489_left.bind (run row17503Orientation.signs 2 0x70818731) = box17503_13_gram490_run0 :=
  box17503_13_gram490_run0_eq

private def box17503_13_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram490_run0 0 0 8 10 (-51702171059240) false).map Grid.toRows)
private def box17503_13_gram490_left : Option (Grid 11) := box17503_13_gram490_leftRows.map Grid.ofRows
private theorem box17503_13_gram490_left_eq : splitChild? row17503Orientation.signs box17503_13_gram490_run0 0 0 8 10 (-51702171059240) false = box17503_13_gram490_left := by decide +kernel

private def box17503_13_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram490_run0 0 0 8 10 (-51702171059240) true).map Grid.toRows)
private def box17503_13_gram490_right : Option (Grid 11) := box17503_13_gram490_rightRows.map Grid.ofRows
private theorem box17503_13_gram490_right_eq : splitChild? row17503Orientation.signs box17503_13_gram490_run0 0 0 8 10 (-51702171059240) true = box17503_13_gram490_right := by decide +kernel

private def box17503_13_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram490_left.bind (run row17503Orientation.signs 8 0x20a1a281a081a07170312130321071a821a881a7a28582a1a871a18787a1))).map Grid.toRows)
private def box17503_13_gram491_run0 : Option (Grid 11) := box17503_13_gram491_run0Rows.map Grid.ofRows
private theorem box17503_13_gram491_run0_eq : (box17503_13_gram490_left.bind (run row17503Orientation.signs 8 0x20a1a281a081a07170312130321071a821a881a7a28582a1a871a18787a1)) = box17503_13_gram491_run0 := by decide +kernel

private def box17503_13_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram491_run0.bind (run row17503Orientation.signs 7 0x20a1a281a081a071703121303210))).map Grid.toRows)
private def box17503_13_gram491_run8 : Option (Grid 11) := box17503_13_gram491_run8Rows.map Grid.ofRows
private theorem box17503_13_gram491_run8_eq : (box17503_13_gram491_run0.bind (run row17503Orientation.signs 7 0x20a1a281a081a071703121303210)) = box17503_13_gram491_run8 := by decide +kernel

private theorem box17503_13_gram491_run : box17503_13_gram490_left.bind (run row17503Orientation.signs 15 0x20a1a281a081a07170312130321071a821a881a7a28582a1a871a18787a1) = box17503_13_gram491_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x20a1a281a081a07170312130321071a821a881a7a28582a1a871a18787a1 box17503_13_gram491_run0_eq (box17503_13_gram491_run8_eq)

def box17503_13_gram491 : Tree 11 := .close 15 0x20a1a281a081a07170312130321071a821a881a7a28582a1a871a18787a1
private theorem box17503_13_gram491_checked : box17503_13_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram490_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram491_run (by decide +kernel)

private def box17503_13_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram490_right.bind (run row17503Orientation.signs 8 0xa38787a3a38787a3a38787a387a1a387))).map Grid.toRows)
private def box17503_13_gram492_run0 : Option (Grid 11) := box17503_13_gram492_run0Rows.map Grid.ofRows
private theorem box17503_13_gram492_run0_eq : (box17503_13_gram490_right.bind (run row17503Orientation.signs 8 0xa38787a3a38787a3a38787a387a1a387)) = box17503_13_gram492_run0 := by decide +kernel

private theorem box17503_13_gram492_run : box17503_13_gram490_right.bind (run row17503Orientation.signs 8 0xa38787a3a38787a3a38787a387a1a387) = box17503_13_gram492_run0 :=
  box17503_13_gram492_run0_eq

private def box17503_13_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram492_run0 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram492_left : Option (Grid 11) := box17503_13_gram492_leftRows.map Grid.ofRows
private theorem box17503_13_gram492_left_eq : splitChild? row17503Orientation.signs box17503_13_gram492_run0 0 0 1 8 (55969914769670) false = box17503_13_gram492_left := by decide +kernel

private def box17503_13_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram492_run0 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram492_right : Option (Grid 11) := box17503_13_gram492_rightRows.map Grid.ofRows
private theorem box17503_13_gram492_right_eq : splitChild? row17503Orientation.signs box17503_13_gram492_run0 0 0 1 8 (55969914769670) true = box17503_13_gram492_right := by decide +kernel

private def box17503_13_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram492_left.bind (run row17503Orientation.signs 8 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a853a8a387a18787a3807387a17081a871))).map Grid.toRows)
private def box17503_13_gram493_run0 : Option (Grid 11) := box17503_13_gram493_run0Rows.map Grid.ofRows
private theorem box17503_13_gram493_run0_eq : (box17503_13_gram492_left.bind (run row17503Orientation.signs 8 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a853a8a387a18787a3807387a17081a871)) = box17503_13_gram493_run0 := by decide +kernel

private def box17503_13_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram493_run0.bind (run row17503Orientation.signs 8 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a8))).map Grid.toRows)
private def box17503_13_gram493_run8 : Option (Grid 11) := box17503_13_gram493_run8Rows.map Grid.ofRows
private theorem box17503_13_gram493_run8_eq : (box17503_13_gram493_run0.bind (run row17503Orientation.signs 8 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a8)) = box17503_13_gram493_run8 := by decide +kernel

private def box17503_13_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram493_run8.bind (run row17503Orientation.signs 8 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a085))).map Grid.toRows)
private def box17503_13_gram493_run16 : Option (Grid 11) := box17503_13_gram493_run16Rows.map Grid.ofRows
private theorem box17503_13_gram493_run16_eq : (box17503_13_gram493_run8.bind (run row17503Orientation.signs 8 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a085)) = box17503_13_gram493_run16 := by decide +kernel

private def box17503_13_gram493_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram493_run16.bind (run row17503Orientation.signs 6 0xa271a2517251a18021505120))).map Grid.toRows)
private def box17503_13_gram493_run24 : Option (Grid 11) := box17503_13_gram493_run24Rows.map Grid.ofRows
private theorem box17503_13_gram493_run24_eq : (box17503_13_gram493_run16.bind (run row17503Orientation.signs 6 0xa271a2517251a18021505120)) = box17503_13_gram493_run24 := by decide +kernel

private theorem box17503_13_gram493_run : box17503_13_gram492_left.bind (run row17503Orientation.signs 30 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a853a8a387a18787a3807387a17081a871) = box17503_13_gram493_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a853a8a387a18787a3807387a17081a871 box17503_13_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a8 box17503_13_gram493_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a085 box17503_13_gram493_run16_eq (box17503_13_gram493_run24_eq)))

def box17503_13_gram493 : Tree 11 := .close 30 0xa271a2517251a1802150512075a871a850a881a751a7a1875187a08587a35183807387a1a081a871a07175a853a8a387a18787a3807387a17081a871
private theorem box17503_13_gram493_checked : box17503_13_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram492_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram493_run (by decide +kernel)

private def box17503_13_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram492_right.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a381a871a18787a3a381))).map Grid.toRows)
private def box17503_13_gram494_run0 : Option (Grid 11) := box17503_13_gram494_run0Rows.map Grid.ofRows
private theorem box17503_13_gram494_run0_eq : (box17503_13_gram492_right.bind (run row17503Orientation.signs 8 0x81a787a3a87387a1a381a871a18787a3a381)) = box17503_13_gram494_run0 := by decide +kernel

private def box17503_13_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram494_run0.bind (run row17503Orientation.signs 1 0x81a7))).map Grid.toRows)
private def box17503_13_gram494_run8 : Option (Grid 11) := box17503_13_gram494_run8Rows.map Grid.ofRows
private theorem box17503_13_gram494_run8_eq : (box17503_13_gram494_run0.bind (run row17503Orientation.signs 1 0x81a7)) = box17503_13_gram494_run8 := by decide +kernel

private theorem box17503_13_gram494_run : box17503_13_gram492_right.bind (run row17503Orientation.signs 9 0x81a787a3a87387a1a381a871a18787a3a381) = box17503_13_gram494_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x81a787a3a87387a1a381a871a18787a3a381 box17503_13_gram494_run0_eq (box17503_13_gram494_run8_eq)

def box17503_13_gram494 : Tree 11 := .close 9 0x81a787a3a87387a1a381a871a18787a3a381
private theorem box17503_13_gram494_checked : box17503_13_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram492_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram494_run (by decide +kernel)

def box17503_13_gram492 : Tree 11 := .split 8 0xa38787a3a38787a3a38787a387a1a387 1 8 (55969914769670) box17503_13_gram493 box17503_13_gram494
private theorem box17503_13_gram492_checked : box17503_13_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram490_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram492_run box17503_13_gram492_left_eq box17503_13_gram492_right_eq box17503_13_gram493_checked box17503_13_gram494_checked

def box17503_13_gram490 : Tree 11 := .split 2 0x70818731 8 10 (-51702171059240) box17503_13_gram491 box17503_13_gram492
theorem box17503_13_gram490_checked : box17503_13_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram489_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram490_run box17503_13_gram490_left_eq box17503_13_gram490_right_eq box17503_13_gram491_checked box17503_13_gram492_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
