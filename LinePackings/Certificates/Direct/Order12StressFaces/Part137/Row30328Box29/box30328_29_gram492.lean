module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram480_right.bind (run row30328Orientation.signs 2 0x72507150))).map Grid.toRows)
private def box30328_29_gram492_run0 : Option (Grid 12) := box30328_29_gram492_run0Rows.map Grid.ofRows
private theorem box30328_29_gram492_run0_eq : (box30328_29_gram480_right.bind (run row30328Orientation.signs 2 0x72507150)) = box30328_29_gram492_run0 := by decide +kernel

private theorem box30328_29_gram492_run : box30328_29_gram480_right.bind (run row30328Orientation.signs 2 0x72507150) = box30328_29_gram492_run0 :=
  box30328_29_gram492_run0_eq

private def box30328_29_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram492_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram492_left : Option (Grid 12) := box30328_29_gram492_leftRows.map Grid.ofRows
private theorem box30328_29_gram492_left_eq : splitChild? row30328Orientation.signs box30328_29_gram492_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram492_left := by decide +kernel

private def box30328_29_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram492_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram492_right : Option (Grid 12) := box30328_29_gram492_rightRows.map Grid.ofRows
private theorem box30328_29_gram492_right_eq : splitChild? row30328Orientation.signs box30328_29_gram492_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram492_right := by decide +kernel

private def box30328_29_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram492_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram493_run0 : Option (Grid 12) := box30328_29_gram493_run0Rows.map Grid.ofRows
private theorem box30328_29_gram493_run0_eq : (box30328_29_gram492_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram493_run0 := by decide +kernel

private theorem box30328_29_gram493_run : box30328_29_gram492_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram493_run0 :=
  box30328_29_gram493_run0_eq

def box30328_29_gram493 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram493_checked : box30328_29_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram492_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram493_run (by decide +kernel)

private def box30328_29_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram492_right.bind (run row30328Orientation.signs 8 0x72b5b27171a5a17272b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram494_run0 : Option (Grid 12) := box30328_29_gram494_run0Rows.map Grid.ofRows
private theorem box30328_29_gram494_run0_eq : (box30328_29_gram492_right.bind (run row30328Orientation.signs 8 0x72b5b27171a5a17272b5b2a571a5ba75)) = box30328_29_gram494_run0 := by decide +kernel

private theorem box30328_29_gram494_run : box30328_29_gram492_right.bind (run row30328Orientation.signs 8 0x72b5b27171a5a17272b5b2a571a5ba75) = box30328_29_gram494_run0 :=
  box30328_29_gram494_run0_eq

private def box30328_29_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram494_run0 0 0 0 5 (198079278175089) false).map Grid.toRows)
private def box30328_29_gram494_left : Option (Grid 12) := box30328_29_gram494_leftRows.map Grid.ofRows
private theorem box30328_29_gram494_left_eq : splitChild? row30328Orientation.signs box30328_29_gram494_run0 0 0 0 5 (198079278175089) false = box30328_29_gram494_left := by decide +kernel

private def box30328_29_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram494_run0 0 0 0 5 (198079278175089) true).map Grid.toRows)
private def box30328_29_gram494_right : Option (Grid 12) := box30328_29_gram494_rightRows.map Grid.ofRows
private theorem box30328_29_gram494_right_eq : splitChild? row30328Orientation.signs box30328_29_gram494_run0 0 0 0 5 (198079278175089) true = box30328_29_gram494_right := by decide +kernel

private def box30328_29_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram494_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram495_run0 : Option (Grid 12) := box30328_29_gram495_run0Rows.map Grid.ofRows
private theorem box30328_29_gram495_run0_eq : (box30328_29_gram494_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram495_run0 := by decide +kernel

private theorem box30328_29_gram495_run : box30328_29_gram494_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram495_run0 :=
  box30328_29_gram495_run0_eq

private def box30328_29_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram495_run0 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram495_left : Option (Grid 12) := box30328_29_gram495_leftRows.map Grid.ofRows
private theorem box30328_29_gram495_left_eq : splitChild? row30328Orientation.signs box30328_29_gram495_run0 0 0 0 7 (63077555366089) false = box30328_29_gram495_left := by decide +kernel

private def box30328_29_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram495_run0 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram495_right : Option (Grid 12) := box30328_29_gram495_rightRows.map Grid.ofRows
private theorem box30328_29_gram495_right_eq : splitChild? row30328Orientation.signs box30328_29_gram495_run0 0 0 0 7 (63077555366089) true = box30328_29_gram495_right := by decide +kernel

private def box30328_29_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram495_left.bind (run row30328Orientation.signs 23 0x6072b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a56372b052a05132707250))).map Grid.toRows)
private def box30328_29_gram496_run0 : Option (Grid 12) := box30328_29_gram496_run0Rows.map Grid.ofRows
private theorem box30328_29_gram496_run0_eq : (box30328_29_gram495_left.bind (run row30328Orientation.signs 23 0x6072b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a56372b052a05132707250)) = box30328_29_gram496_run0 := by decide +kernel

private theorem box30328_29_gram496_run : box30328_29_gram495_left.bind (run row30328Orientation.signs 23 0x6072b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a56372b052a05132707250) = box30328_29_gram496_run0 :=
  box30328_29_gram496_run0_eq

private def box30328_29_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram496_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram496_left : Option (Grid 12) := box30328_29_gram496_leftRows.map Grid.ofRows
private theorem box30328_29_gram496_left_eq : splitChild? row30328Orientation.signs box30328_29_gram496_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram496_left := by decide +kernel

private def box30328_29_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram496_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram496_right : Option (Grid 12) := box30328_29_gram496_rightRows.map Grid.ofRows
private theorem box30328_29_gram496_right_eq : splitChild? row30328Orientation.signs box30328_29_gram496_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram496_right := by decide +kernel

private def box30328_29_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram496_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram497_run0 : Option (Grid 12) := box30328_29_gram497_run0Rows.map Grid.ofRows
private theorem box30328_29_gram497_run0_eq : (box30328_29_gram496_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram497_run0 := by decide +kernel

private theorem box30328_29_gram497_run : box30328_29_gram496_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram497_run0 :=
  box30328_29_gram497_run0_eq

def box30328_29_gram497 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram497_checked : box30328_29_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram496_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram497_run (by decide +kernel)

private def box30328_29_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram496_right.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5b1a58673a0726072b052a2b1b0717251a051a6b0a1b071b0b2a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7586738753b052a051a1b0b2a0b370a37063705370))).map Grid.toRows)
private def box30328_29_gram498_run0 : Option (Grid 12) := box30328_29_gram498_run0Rows.map Grid.ofRows
private theorem box30328_29_gram498_run0_eq : (box30328_29_gram496_right.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5b1a58673a0726072b052a2b1b0717251a051a6b0a1b071b0b2a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7586738753b052a051a1b0b2a0b370a37063705370)) = box30328_29_gram498_run0 := by decide +kernel

private def box30328_29_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram498_run0.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5))).map Grid.toRows)
private def box30328_29_gram498_run32 : Option (Grid 12) := box30328_29_gram498_run32Rows.map Grid.ofRows
private theorem box30328_29_gram498_run32_eq : (box30328_29_gram498_run0.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5)) = box30328_29_gram498_run32 := by decide +kernel

private def box30328_29_gram498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram498_run32.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a06370))).map Grid.toRows)
private def box30328_29_gram498_run64 : Option (Grid 12) := box30328_29_gram498_run64Rows.map Grid.ofRows
private theorem box30328_29_gram498_run64_eq : (box30328_29_gram498_run32.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a06370)) = box30328_29_gram498_run64 := by decide +kernel

private def box30328_29_gram498_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram498_run64.bind (run row30328Orientation.signs 2 0x61949184))).map Grid.toRows)
private def box30328_29_gram498_run96 : Option (Grid 12) := box30328_29_gram498_run96Rows.map Grid.ofRows
private theorem box30328_29_gram498_run96_eq : (box30328_29_gram498_run64.bind (run row30328Orientation.signs 2 0x61949184)) = box30328_29_gram498_run96 := by decide +kernel

private theorem box30328_29_gram498_run : box30328_29_gram496_right.bind (run row30328Orientation.signs 98 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5b1a58673a0726072b052a2b1b0717251a051a6b0a1b071b0b2a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7586738753b052a051a1b0b2a0b370a37063705370) = box30328_29_gram498_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5b1a58673a0726072b052a2b1b0717251a051a6b0a1b071b0b2a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7586738753b052a051a1b0b2a0b370a37063705370 box30328_29_gram498_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5 box30328_29_gram498_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a06370 box30328_29_gram498_run64_eq (box30328_29_gram498_run96_eq)))

def box30328_29_gram498 : Tree 12 := .close 98 0x6194918498729172817261728732643171b072a031608730321021ba61a963b881b782b692a68673825397a291726172a0726072b0528052a051a6b0a1b0b2a072a0637032703170b31021ba63b831b7b3a782b692a6a2b5b1a58673825397a2b0a2a672a0726072b071a051a6b0a1b071b0b2a072a0b370a3706370327082b692a6a2b5b1a58673a0726072b052a2b1b0717251a051a6b0a1b071b0b2a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba7586738753b052a051a1b0b2a0b370a37063705370
private theorem box30328_29_gram498_checked : box30328_29_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram496_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram498_run (by decide +kernel)

def box30328_29_gram496 : Tree 12 := .split 23 0x6072b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a56372b052a05132707250 5 7 (-179373169228637) box30328_29_gram497 box30328_29_gram498
private theorem box30328_29_gram496_checked : box30328_29_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram495_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram496_run box30328_29_gram496_left_eq box30328_29_gram496_right_eq box30328_29_gram497_checked box30328_29_gram498_checked

private def box30328_29_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram495_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram499_run0 : Option (Grid 12) := box30328_29_gram499_run0Rows.map Grid.ofRows
private theorem box30328_29_gram499_run0_eq : (box30328_29_gram495_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram499_run0 := by decide +kernel

private theorem box30328_29_gram499_run : box30328_29_gram495_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram499_run0 :=
  box30328_29_gram499_run0_eq

def box30328_29_gram499 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram499_checked : box30328_29_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram495_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram499_run (by decide +kernel)

def box30328_29_gram495 : Tree 12 := .split 1 0x2150 0 7 (63077555366089) box30328_29_gram496 box30328_29_gram499
private theorem box30328_29_gram495_checked : box30328_29_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram494_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram495_run box30328_29_gram495_left_eq box30328_29_gram495_right_eq box30328_29_gram496_checked box30328_29_gram499_checked

private def box30328_29_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram494_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram500_run0 : Option (Grid 12) := box30328_29_gram500_run0Rows.map Grid.ofRows
private theorem box30328_29_gram500_run0_eq : (box30328_29_gram494_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram500_run0 := by decide +kernel

private theorem box30328_29_gram500_run : box30328_29_gram494_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram500_run0 :=
  box30328_29_gram500_run0_eq

def box30328_29_gram500 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram500_checked : box30328_29_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram494_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram500_run (by decide +kernel)

def box30328_29_gram494 : Tree 12 := .split 8 0x72b5b27171a5a17272b5b2a571a5ba75 0 5 (198079278175089) box30328_29_gram495 box30328_29_gram500
private theorem box30328_29_gram494_checked : box30328_29_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram492_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram494_run box30328_29_gram494_left_eq box30328_29_gram494_right_eq box30328_29_gram495_checked box30328_29_gram500_checked

def box30328_29_gram492 : Tree 12 := .split 2 0x72507150 5 7 (-189358586733260) box30328_29_gram493 box30328_29_gram494
theorem box30328_29_gram492_checked : box30328_29_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram480_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram492_run box30328_29_gram492_left_eq box30328_29_gram492_right_eq box30328_29_gram493_checked box30328_29_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
