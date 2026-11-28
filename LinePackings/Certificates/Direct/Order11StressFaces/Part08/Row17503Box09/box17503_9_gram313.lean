module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram312_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram313_run0 : Option (Grid 11) := box17503_9_gram313_run0Rows.map Grid.ofRows
private theorem box17503_9_gram313_run0_eq : (box17503_9_gram312_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram313_run0 := by decide +kernel

private theorem box17503_9_gram313_run : box17503_9_gram312_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram313_run0 :=
  box17503_9_gram313_run0_eq

private def box17503_9_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram313_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram313_left : Option (Grid 11) := box17503_9_gram313_leftRows.map Grid.ofRows
private theorem box17503_9_gram313_left_eq : splitChild? row17503Orientation.signs box17503_9_gram313_run0 0 0 1 8 (174126806918569) false = box17503_9_gram313_left := by decide +kernel

private def box17503_9_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram313_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram313_right : Option (Grid 11) := box17503_9_gram313_rightRows.map Grid.ofRows
private theorem box17503_9_gram313_right_eq : splitChild? row17503Orientation.signs box17503_9_gram313_run0 0 0 1 8 (174126806918569) true = box17503_9_gram313_right := by decide +kernel

private theorem box17503_9_gram314_run : box17503_9_gram313_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram313_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram313_left

private def box17503_9_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram313_left 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram314_left : Option (Grid 11) := box17503_9_gram314_leftRows.map Grid.ofRows
private theorem box17503_9_gram314_left_eq : splitChild? row17503Orientation.signs box17503_9_gram313_left 0 0 1 10 (85348871611685) false = box17503_9_gram314_left := by decide +kernel

private def box17503_9_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram313_left 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram314_right : Option (Grid 11) := box17503_9_gram314_rightRows.map Grid.ofRows
private theorem box17503_9_gram314_right_eq : splitChild? row17503Orientation.signs box17503_9_gram313_left 0 0 1 10 (85348871611685) true = box17503_9_gram314_right := by decide +kernel

private def box17503_9_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram314_left.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_9_gram315_run0 : Option (Grid 11) := box17503_9_gram315_run0Rows.map Grid.ofRows
private theorem box17503_9_gram315_run0_eq : (box17503_9_gram314_left.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_9_gram315_run0 := by decide +kernel

private theorem box17503_9_gram315_run : box17503_9_gram314_left.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_9_gram315_run0 :=
  box17503_9_gram315_run0_eq

private def box17503_9_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram315_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram315_left : Option (Grid 11) := box17503_9_gram315_leftRows.map Grid.ofRows
private theorem box17503_9_gram315_left_eq : splitChild? row17503Orientation.signs box17503_9_gram315_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram315_left := by decide +kernel

private def box17503_9_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram315_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram315_right : Option (Grid 11) := box17503_9_gram315_rightRows.map Grid.ofRows
private theorem box17503_9_gram315_right_eq : splitChild? row17503Orientation.signs box17503_9_gram315_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram315_right := by decide +kernel

private def box17503_9_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram315_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1))).map Grid.toRows)
private def box17503_9_gram316_run0 : Option (Grid 11) := box17503_9_gram316_run0Rows.map Grid.ofRows
private theorem box17503_9_gram316_run0_eq : (box17503_9_gram315_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1)) = box17503_9_gram316_run0 := by decide +kernel

private theorem box17503_9_gram316_run : box17503_9_gram315_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1) = box17503_9_gram316_run0 :=
  box17503_9_gram316_run0_eq

private def box17503_9_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram316_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram316_left : Option (Grid 11) := box17503_9_gram316_leftRows.map Grid.ofRows
private theorem box17503_9_gram316_left_eq : splitChild? row17503Orientation.signs box17503_9_gram316_run0 0 0 1 8 (161932018082701) false = box17503_9_gram316_left := by decide +kernel

private def box17503_9_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram316_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram316_right : Option (Grid 11) := box17503_9_gram316_rightRows.map Grid.ofRows
private theorem box17503_9_gram316_right_eq : splitChild? row17503Orientation.signs box17503_9_gram316_run0 0 0 1 8 (161932018082701) true = box17503_9_gram316_right := by decide +kernel

private def box17503_9_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram316_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a182a0918484a140a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram317_run0 : Option (Grid 11) := box17503_9_gram317_run0Rows.map Grid.ofRows
private theorem box17503_9_gram317_run0_eq : (box17503_9_gram316_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a285908490a182a0918484a140a1a981a0818031)) = box17503_9_gram317_run0 := by decide +kernel

private def box17503_9_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram317_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a2859084))).map Grid.toRows)
private def box17503_9_gram317_run8 : Option (Grid 11) := box17503_9_gram317_run8Rows.map Grid.ofRows
private theorem box17503_9_gram317_run8_eq : (box17503_9_gram317_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a2859084)) = box17503_9_gram317_run8 := by decide +kernel

private theorem box17503_9_gram317_run : box17503_9_gram316_left.bind (run row17503Orientation.signs 16 0x927697a192a172a121a0a980a285908490a182a0918484a140a1a981a0818031) = box17503_9_gram317_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a121a0a980a285908490a182a0918484a140a1a981a0818031 box17503_9_gram317_run0_eq (box17503_9_gram317_run8_eq)

def box17503_9_gram317 : Tree 11 := .close 16 0x927697a192a172a121a0a980a285908490a182a0918484a140a1a981a0818031
private theorem box17503_9_gram317_checked : box17503_9_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram316_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram317_run (by decide +kernel)

private def box17503_9_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram316_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a897a1a94121a0512091a850a8a0818031))).map Grid.toRows)
private def box17503_9_gram318_run0 : Option (Grid 11) := box17503_9_gram318_run0Rows.map Grid.ofRows
private theorem box17503_9_gram318_run0_eq : (box17503_9_gram316_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a897a1a94121a0512091a850a8a0818031)) = box17503_9_gram318_run0 := by decide +kernel

private def box17503_9_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram318_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a8))).map Grid.toRows)
private def box17503_9_gram318_run8 : Option (Grid 11) := box17503_9_gram318_run8Rows.map Grid.ofRows
private theorem box17503_9_gram318_run8_eq : (box17503_9_gram318_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a8)) = box17503_9_gram318_run8 := by decide +kernel

private def box17503_9_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram318_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251))).map Grid.toRows)
private def box17503_9_gram318_run16 : Option (Grid 11) := box17503_9_gram318_run16Rows.map Grid.ofRows
private theorem box17503_9_gram318_run16_eq : (box17503_9_gram318_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a2517251)) = box17503_9_gram318_run16 := by decide +kernel

private def box17503_9_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram318_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_9_gram318_run24 : Option (Grid 11) := box17503_9_gram318_run24Rows.map Grid.ofRows
private theorem box17503_9_gram318_run24_eq : (box17503_9_gram318_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_9_gram318_run24 := by decide +kernel

private theorem box17503_9_gram318_run : box17503_9_gram316_right.bind (run row17503Orientation.signs 25 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a897a1a94121a0512091a850a8a0818031) = box17503_9_gram318_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a897a1a94121a0512091a850a8a0818031 box17503_9_gram318_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a8 box17503_9_gram318_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a285976292a1a2517251 box17503_9_gram318_run16_eq (box17503_9_gram318_run24_eq)))

def box17503_9_gram318 : Tree 11 := .close 25 0x21a7219772969276a285976292a1a2517251823121a0729675a192a1a251321051a897a1a94121a0512091a850a8a0818031
private theorem box17503_9_gram318_checked : box17503_9_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram316_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram318_run (by decide +kernel)

def box17503_9_gram316 : Tree 11 := .split 5 0xa04140314381a28584a1 1 8 (161932018082701) box17503_9_gram317 box17503_9_gram318
private theorem box17503_9_gram316_checked : box17503_9_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram315_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram316_run box17503_9_gram316_left_eq box17503_9_gram316_right_eq box17503_9_gram317_checked box17503_9_gram318_checked

private def box17503_9_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram315_right.bind (run row17503Orientation.signs 5 0x75a1a03175a851a8a381))).map Grid.toRows)
private def box17503_9_gram319_run0 : Option (Grid 11) := box17503_9_gram319_run0Rows.map Grid.ofRows
private theorem box17503_9_gram319_run0_eq : (box17503_9_gram315_right.bind (run row17503Orientation.signs 5 0x75a1a03175a851a8a381)) = box17503_9_gram319_run0 := by decide +kernel

private theorem box17503_9_gram319_run : box17503_9_gram315_right.bind (run row17503Orientation.signs 5 0x75a1a03175a851a8a381) = box17503_9_gram319_run0 :=
  box17503_9_gram319_run0_eq

private def box17503_9_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram319_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram319_left : Option (Grid 11) := box17503_9_gram319_leftRows.map Grid.ofRows
private theorem box17503_9_gram319_left_eq : splitChild? row17503Orientation.signs box17503_9_gram319_run0 0 0 1 8 (161932018082701) false = box17503_9_gram319_left := by decide +kernel

private def box17503_9_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram319_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram319_right : Option (Grid 11) := box17503_9_gram319_rightRows.map Grid.ofRows
private theorem box17503_9_gram319_right_eq : splitChild? row17503Orientation.signs box17503_9_gram319_run0 0 0 1 8 (161932018082701) true = box17503_9_gram319_right := by decide +kernel

private def box17503_9_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram319_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a251215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram320_run0 : Option (Grid 11) := box17503_9_gram320_run0Rows.map Grid.ofRows
private theorem box17503_9_gram320_run0_eq : (box17503_9_gram319_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a251215051a850a85187918487a384a1a381a0818031)) = box17503_9_gram320_run0 := by decide +kernel

private def box17503_9_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram320_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a251215051a8))).map Grid.toRows)
private def box17503_9_gram320_run8 : Option (Grid 11) := box17503_9_gram320_run8Rows.map Grid.ofRows
private theorem box17503_9_gram320_run8_eq : (box17503_9_gram320_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a251215051a8)) = box17503_9_gram320_run8 := by decide +kernel

private def box17503_9_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram320_run8.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_9_gram320_run16 : Option (Grid 11) := box17503_9_gram320_run16Rows.map Grid.ofRows
private theorem box17503_9_gram320_run16_eq : (box17503_9_gram320_run8.bind (run row17503Orientation.signs 1 0x5120)) = box17503_9_gram320_run16 := by decide +kernel

private theorem box17503_9_gram320_run : box17503_9_gram319_left.bind (run row17503Orientation.signs 17 0x512021a9927697a172a1a981a251215051a850a85187918487a384a1a381a0818031) = box17503_9_gram320_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x512021a9927697a172a1a981a251215051a850a85187918487a384a1a381a0818031 box17503_9_gram320_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a9927697a172a1a981a251215051a8 box17503_9_gram320_run8_eq (box17503_9_gram320_run16_eq))

def box17503_9_gram320 : Tree 11 := .close 17 0x512021a9927697a172a1a981a251215051a850a85187918487a384a1a381a0818031
private theorem box17503_9_gram320_checked : box17503_9_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram319_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram320_run (by decide +kernel)

private def box17503_9_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram319_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_9_gram321_run0 : Option (Grid 11) := box17503_9_gram321_run0Rows.map Grid.ofRows
private theorem box17503_9_gram321_run0_eq : (box17503_9_gram319_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031)) = box17503_9_gram321_run0 := by decide +kernel

private def box17503_9_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram321_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a9419041))).map Grid.toRows)
private def box17503_9_gram321_run8 : Option (Grid 11) := box17503_9_gram321_run8Rows.map Grid.ofRows
private theorem box17503_9_gram321_run8_eq : (box17503_9_gram321_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a9419041)) = box17503_9_gram321_run8 := by decide +kernel

private def box17503_9_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram321_run8.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a1))).map Grid.toRows)
private def box17503_9_gram321_run16 : Option (Grid 11) := box17503_9_gram321_run16Rows.map Grid.ofRows
private theorem box17503_9_gram321_run16_eq : (box17503_9_gram321_run8.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a1)) = box17503_9_gram321_run16 := by decide +kernel

private theorem box17503_9_gram321_run : box17503_9_gram319_right.bind (run row17503Orientation.signs 24 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031) = box17503_9_gram321_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031 box17503_9_gram321_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a9419041 box17503_9_gram321_run8_eq (box17503_9_gram321_run16_eq))

def box17503_9_gram321 : Tree 11 := .close 24 0x927692a1a251725121a0729697a175a192a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031
private theorem box17503_9_gram321_checked : box17503_9_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram319_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram321_run (by decide +kernel)

def box17503_9_gram319 : Tree 11 := .split 5 0x75a1a03175a851a8a381 1 8 (161932018082701) box17503_9_gram320 box17503_9_gram321
private theorem box17503_9_gram319_checked : box17503_9_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram315_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram319_run box17503_9_gram319_left_eq box17503_9_gram319_right_eq box17503_9_gram320_checked box17503_9_gram321_checked

def box17503_9_gram315 : Tree 11 := .split 3 0x904140314381 8 10 (-135645544046629) box17503_9_gram316 box17503_9_gram319
private theorem box17503_9_gram315_checked : box17503_9_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram314_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram315_run box17503_9_gram315_left_eq box17503_9_gram315_right_eq box17503_9_gram316_checked box17503_9_gram319_checked

private def box17503_9_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram314_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram322_run0 : Option (Grid 11) := box17503_9_gram322_run0Rows.map Grid.ofRows
private theorem box17503_9_gram322_run0_eq : (box17503_9_gram314_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram322_run0 := by decide +kernel

private theorem box17503_9_gram322_run : box17503_9_gram314_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram322_run0 :=
  box17503_9_gram322_run0_eq

private def box17503_9_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram322_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram322_left : Option (Grid 11) := box17503_9_gram322_leftRows.map Grid.ofRows
private theorem box17503_9_gram322_left_eq : splitChild? row17503Orientation.signs box17503_9_gram322_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram322_left := by decide +kernel

private def box17503_9_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram322_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram322_right : Option (Grid 11) := box17503_9_gram322_rightRows.map Grid.ofRows
private theorem box17503_9_gram322_right_eq : splitChild? row17503Orientation.signs box17503_9_gram322_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram322_right := by decide +kernel

private def box17503_9_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram322_left.bind (run row17503Orientation.signs 6 0x97a1a94191a882a5a28584a1))).map Grid.toRows)
private def box17503_9_gram323_run0 : Option (Grid 11) := box17503_9_gram323_run0Rows.map Grid.ofRows
private theorem box17503_9_gram323_run0_eq : (box17503_9_gram322_left.bind (run row17503Orientation.signs 6 0x97a1a94191a882a5a28584a1)) = box17503_9_gram323_run0 := by decide +kernel

private theorem box17503_9_gram323_run : box17503_9_gram322_left.bind (run row17503Orientation.signs 6 0x97a1a94191a882a5a28584a1) = box17503_9_gram323_run0 :=
  box17503_9_gram323_run0_eq

private def box17503_9_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram323_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram323_left : Option (Grid 11) := box17503_9_gram323_leftRows.map Grid.ofRows
private theorem box17503_9_gram323_left_eq : splitChild? row17503Orientation.signs box17503_9_gram323_run0 0 0 1 8 (161932018082701) false = box17503_9_gram323_left := by decide +kernel

private def box17503_9_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram323_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram323_right : Option (Grid 11) := box17503_9_gram323_rightRows.map Grid.ofRows
private theorem box17503_9_gram323_right_eq : splitChild? row17503Orientation.signs box17503_9_gram323_run0 0 0 1 8 (161932018082701) true = box17503_9_gram323_right := by decide +kernel

private def box17503_9_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram323_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a0512050a84381a081a03153a884a1a3818031))).map Grid.toRows)
private def box17503_9_gram324_run0 : Option (Grid 11) := box17503_9_gram324_run0Rows.map Grid.ofRows
private theorem box17503_9_gram324_run0_eq : (box17503_9_gram323_left.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a0512050a84381a081a03153a884a1a3818031)) = box17503_9_gram324_run0 := by decide +kernel

private def box17503_9_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram324_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a05120))).map Grid.toRows)
private def box17503_9_gram324_run8 : Option (Grid 11) := box17503_9_gram324_run8Rows.map Grid.ofRows
private theorem box17503_9_gram324_run8_eq : (box17503_9_gram324_run0.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a05120)) = box17503_9_gram324_run8 := by decide +kernel

private def box17503_9_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram324_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a1))).map Grid.toRows)
private def box17503_9_gram324_run16 : Option (Grid 11) := box17503_9_gram324_run16Rows.map Grid.ofRows
private theorem box17503_9_gram324_run16_eq : (box17503_9_gram324_run8.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a1)) = box17503_9_gram324_run16 := by decide +kernel

private def box17503_9_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram324_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a251))).map Grid.toRows)
private def box17503_9_gram324_run24 : Option (Grid 11) := box17503_9_gram324_run24Rows.map Grid.ofRows
private theorem box17503_9_gram324_run24_eq : (box17503_9_gram324_run16.bind (run row17503Orientation.signs 8 0x217661946453659263729172976292a1a251)) = box17503_9_gram324_run24 := by decide +kernel

private def box17503_9_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram324_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_9_gram324_run32 : Option (Grid 11) := box17503_9_gram324_run32Rows.map Grid.ofRows
private theorem box17503_9_gram324_run32_eq : (box17503_9_gram324_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_9_gram324_run32 := by decide +kernel

private theorem box17503_9_gram324_run : box17503_9_gram323_left.bind (run row17503Orientation.signs 33 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a0512050a84381a081a03153a884a1a3818031) = box17503_9_gram324_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a0512050a84381a081a03153a884a1a3818031 box17503_9_gram324_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a05120 box17503_9_gram324_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a1 box17503_9_gram324_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x217661946453659263729172976292a1a251 box17503_9_gram324_run24_eq (box17503_9_gram324_run32_eq))))

def box17503_9_gram324 : Tree 11 := .close 33 0x217661946453659263729172976292a1a25172512130321032a87296927675a154a192a172a1a25121a051a8a28582a0512050a84381a081a03153a884a1a3818031
private theorem box17503_9_gram324_checked : box17503_9_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram323_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram324_run (by decide +kernel)

private def box17503_9_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram323_right.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_9_gram325_run0 : Option (Grid 11) := box17503_9_gram325_run0Rows.map Grid.ofRows
private theorem box17503_9_gram325_run0_eq : (box17503_9_gram323_right.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031)) = box17503_9_gram325_run0 := by decide +kernel

private def box17503_9_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a874837183))).map Grid.toRows)
private def box17503_9_gram325_run8 : Option (Grid 11) := box17503_9_gram325_run8Rows.map Grid.ofRows
private theorem box17503_9_gram325_run8_eq : (box17503_9_gram325_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a874837183)) = box17503_9_gram325_run8 := by decide +kernel

private def box17503_9_gram325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a19381))).map Grid.toRows)
private def box17503_9_gram325_run16 : Option (Grid 11) := box17503_9_gram325_run16Rows.map Grid.ofRows
private theorem box17503_9_gram325_run16_eq : (box17503_9_gram325_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a19381)) = box17503_9_gram325_run16 := by decide +kernel

private def box17503_9_gram325_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a0414031))).map Grid.toRows)
private def box17503_9_gram325_run24 : Option (Grid 11) := box17503_9_gram325_run24Rows.map Grid.ofRows
private theorem box17503_9_gram325_run24_eq : (box17503_9_gram325_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a0414031)) = box17503_9_gram325_run24 := by decide +kernel

private def box17503_9_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run24.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a051989543))).map Grid.toRows)
private def box17503_9_gram325_run32 : Option (Grid 11) := box17503_9_gram325_run32Rows.map Grid.ofRows
private theorem box17503_9_gram325_run32_eq : (box17503_9_gram325_run24.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a051989543)) = box17503_9_gram325_run32 := by decide +kernel

private def box17503_9_gram325_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run32.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a251))).map Grid.toRows)
private def box17503_9_gram325_run40 : Option (Grid 11) := box17503_9_gram325_run40Rows.map Grid.ofRows
private theorem box17503_9_gram325_run40_eq : (box17503_9_gram325_run32.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a251)) = box17503_9_gram325_run40 := by decide +kernel

private def box17503_9_gram325_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run40.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a1))).map Grid.toRows)
private def box17503_9_gram325_run48 : Option (Grid 11) := box17503_9_gram325_run48Rows.map Grid.ofRows
private theorem box17503_9_gram325_run48_eq : (box17503_9_gram325_run40.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a1)) = box17503_9_gram325_run48 := by decide +kernel

private def box17503_9_gram325_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run48.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251))).map Grid.toRows)
private def box17503_9_gram325_run56 : Option (Grid 11) := box17503_9_gram325_run56Rows.map Grid.ofRows
private theorem box17503_9_gram325_run56_eq : (box17503_9_gram325_run48.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251)) = box17503_9_gram325_run56 := by decide +kernel

private def box17503_9_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run56.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a042803210))).map Grid.toRows)
private def box17503_9_gram325_run64 : Option (Grid 11) := box17503_9_gram325_run64Rows.map Grid.ofRows
private theorem box17503_9_gram325_run64_eq : (box17503_9_gram325_run56.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a042803210)) = box17503_9_gram325_run64 := by decide +kernel

private def box17503_9_gram325_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run64.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a0))).map Grid.toRows)
private def box17503_9_gram325_run72 : Option (Grid 11) := box17503_9_gram325_run72Rows.map Grid.ofRows
private theorem box17503_9_gram325_run72_eq : (box17503_9_gram325_run64.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a0)) = box17503_9_gram325_run72 := by decide +kernel

private def box17503_9_gram325_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run72.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a9))).map Grid.toRows)
private def box17503_9_gram325_run80 : Option (Grid 11) := box17503_9_gram325_run80Rows.map Grid.ofRows
private theorem box17503_9_gram325_run80_eq : (box17503_9_gram325_run72.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121305120a210321032a9)) = box17503_9_gram325_run80 := by decide +kernel

private def box17503_9_gram325_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram325_run80.bind (run row17503Orientation.signs 5 0x9052953292a190a150a1))).map Grid.toRows)
private def box17503_9_gram325_run88 : Option (Grid 11) := box17503_9_gram325_run88Rows.map Grid.ofRows
private theorem box17503_9_gram325_run88_eq : (box17503_9_gram325_run80.bind (run row17503Orientation.signs 5 0x9052953292a190a150a1)) = box17503_9_gram325_run88 := by decide +kernel

private theorem box17503_9_gram325_run : box17503_9_gram323_right.bind (run row17503Orientation.signs 93 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031) = box17503_9_gram325_run88 :=
  run_from_eq row17503Orientation.signs 8 85 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031 box17503_9_gram325_run0_eq (run_from_eq row17503Orientation.signs 8 77 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a874837183 box17503_9_gram325_run8_eq (run_from_eq row17503Orientation.signs 8 69 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a19381 box17503_9_gram325_run16_eq (run_from_eq row17503Orientation.signs 8 61 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a0414031 box17503_9_gram325_run24_eq (run_from_eq row17503Orientation.signs 8 53 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a051989543 box17503_9_gram325_run32_eq (run_from_eq row17503Orientation.signs 8 45 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a251 box17503_9_gram325_run40_eq (run_from_eq row17503Orientation.signs 8 37 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a1 box17503_9_gram325_run48_eq (run_from_eq row17503Orientation.signs 8 29 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251 box17503_9_gram325_run56_eq (run_from_eq row17503Orientation.signs 8 21 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a042803210 box17503_9_gram325_run64_eq (run_from_eq row17503Orientation.signs 8 13 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a0 box17503_9_gram325_run72_eq (run_from_eq row17503Orientation.signs 8 5 0x9052953292a190a150a1a251a051502121305120a210321032a9 box17503_9_gram325_run80_eq (box17503_9_gram325_run88_eq)))))))))))

def box17503_9_gram325 : Tree 11 := .close 93 0x9052953292a190a150a1a251a051502121305120a210321032a921a99276a2858243905292a172a121a032104276a2858243725121a04280321072964276a28592a142a1a25172514251823121a03210519872969543504375a154a192a1a25121a05198954354a1a25121a05198954354a1a25121a05198954354a153a85198954354a1a341a041403153a8519864a7954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031
private theorem box17503_9_gram325_checked : box17503_9_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram323_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram325_run (by decide +kernel)

def box17503_9_gram323 : Tree 11 := .split 6 0x97a1a94191a882a5a28584a1 1 8 (161932018082701) box17503_9_gram324 box17503_9_gram325
private theorem box17503_9_gram323_checked : box17503_9_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram322_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram323_run box17503_9_gram323_left_eq box17503_9_gram323_right_eq box17503_9_gram324_checked box17503_9_gram325_checked

private def box17503_9_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram322_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_9_gram326_run0 : Option (Grid 11) := box17503_9_gram326_run0Rows.map Grid.ofRows
private theorem box17503_9_gram326_run0_eq : (box17503_9_gram322_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_9_gram326_run0 := by decide +kernel

private theorem box17503_9_gram326_run : box17503_9_gram322_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_9_gram326_run0 :=
  box17503_9_gram326_run0_eq

private def box17503_9_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram326_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram326_left : Option (Grid 11) := box17503_9_gram326_leftRows.map Grid.ofRows
private theorem box17503_9_gram326_left_eq : splitChild? row17503Orientation.signs box17503_9_gram326_run0 0 0 1 8 (161932018082701) false = box17503_9_gram326_left := by decide +kernel

private def box17503_9_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram326_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram326_right : Option (Grid 11) := box17503_9_gram326_rightRows.map Grid.ofRows
private theorem box17503_9_gram326_right_eq : splitChild? row17503Orientation.signs box17503_9_gram326_run0 0 0 1 8 (161932018082701) true = box17503_9_gram326_right := by decide +kernel

private def box17503_9_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram326_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a28590a1a98182a09184908384a19381a0818031))).map Grid.toRows)
private def box17503_9_gram327_run0 : Option (Grid 11) := box17503_9_gram327_run0Rows.map Grid.ofRows
private theorem box17503_9_gram327_run0_eq : (box17503_9_gram326_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a28590a1a98182a09184908384a19381a0818031)) = box17503_9_gram327_run0 := by decide +kernel

private def box17503_9_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram327_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a28590a1))).map Grid.toRows)
private def box17503_9_gram327_run8 : Option (Grid 11) := box17503_9_gram327_run8Rows.map Grid.ofRows
private theorem box17503_9_gram327_run8_eq : (box17503_9_gram327_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a28590a1)) = box17503_9_gram327_run8 := by decide +kernel

private def box17503_9_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram327_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_9_gram327_run16 : Option (Grid 11) := box17503_9_gram327_run16Rows.map Grid.ofRows
private theorem box17503_9_gram327_run16_eq : (box17503_9_gram327_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_9_gram327_run16 := by decide +kernel

private theorem box17503_9_gram327_run : box17503_9_gram326_left.bind (run row17503Orientation.signs 18 0x21a77296a28597a192a182a021a0a980a28590a1a98182a09184908384a19381a0818031) = box17503_9_gram327_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a28597a192a182a021a0a980a28590a1a98182a09184908384a19381a0818031 box17503_9_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28597a192a182a021a0a980a28590a1 box17503_9_gram327_run8_eq (box17503_9_gram327_run16_eq))

def box17503_9_gram327 : Tree 11 := .close 18 0x21a77296a28597a192a182a021a0a980a28590a1a98182a09184908384a19381a0818031
private theorem box17503_9_gram327_checked : box17503_9_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram326_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram327_run (by decide +kernel)

private def box17503_9_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram326_right.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a193814381a081a941a03191a884a1a3818031))).map Grid.toRows)
private def box17503_9_gram328_run0 : Option (Grid 11) := box17503_9_gram328_run0Rows.map Grid.ofRows
private theorem box17503_9_gram328_run0_eq : (box17503_9_gram326_right.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a193814381a081a941a03191a884a1a3818031)) = box17503_9_gram328_run0 := by decide +kernel

private def box17503_9_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram328_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a19381))).map Grid.toRows)
private def box17503_9_gram328_run8 : Option (Grid 11) := box17503_9_gram328_run8Rows.map Grid.ofRows
private theorem box17503_9_gram328_run8_eq : (box17503_9_gram328_run0.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a19381)) = box17503_9_gram328_run8 := by decide +kernel

private def box17503_9_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram328_run8.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a1))).map Grid.toRows)
private def box17503_9_gram328_run16 : Option (Grid 11) := box17503_9_gram328_run16Rows.map Grid.ofRows
private theorem box17503_9_gram328_run16_eq : (box17503_9_gram328_run8.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a1)) = box17503_9_gram328_run16 := by decide +kernel

private def box17503_9_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram328_run16.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a97296))).map Grid.toRows)
private def box17503_9_gram328_run24 : Option (Grid 11) := box17503_9_gram328_run24Rows.map Grid.ofRows
private theorem box17503_9_gram328_run24_eq : (box17503_9_gram328_run16.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a97296)) = box17503_9_gram328_run24 := by decide +kernel

private def box17503_9_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram328_run24.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a1))).map Grid.toRows)
private def box17503_9_gram328_run32 : Option (Grid 11) := box17503_9_gram328_run32Rows.map Grid.ofRows
private theorem box17503_9_gram328_run32_eq : (box17503_9_gram328_run24.bind (run row17503Orientation.signs 8 0xa9212130321021a99276a285329491a292a1)) = box17503_9_gram328_run32 := by decide +kernel

private def box17503_9_gram328_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram328_run32.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_9_gram328_run40 : Option (Grid 11) := box17503_9_gram328_run40Rows.map Grid.ofRows
private theorem box17503_9_gram328_run40_eq : (box17503_9_gram328_run32.bind (run row17503Orientation.signs 1 0xa921)) = box17503_9_gram328_run40 := by decide +kernel

private theorem box17503_9_gram328_run : box17503_9_gram326_right.bind (run row17503Orientation.signs 41 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a193814381a081a941a03191a884a1a3818031) = box17503_9_gram328_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a193814381a081a941a03191a884a1a3818031 box17503_9_gram328_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a19381 box17503_9_gram328_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a1 box17503_9_gram328_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a97296 box17503_9_gram328_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa9212130321021a99276a285329491a292a1 box17503_9_gram328_run32_eq (box17503_9_gram328_run40_eq)))))

def box17503_9_gram328 : Tree 11 := .close 41 0xa9212130321021a99276a285329491a292a142a1a2517251823121a0321021a972964296927692a1a2517251425121a075a154a1a25151a821a0512050a897a193814381a081a941a03191a884a1a3818031
private theorem box17503_9_gram328_checked : box17503_9_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram326_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram328_run (by decide +kernel)

def box17503_9_gram326 : Tree 11 := .split 2 0xa031a381 1 8 (161932018082701) box17503_9_gram327 box17503_9_gram328
private theorem box17503_9_gram326_checked : box17503_9_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram322_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram326_run box17503_9_gram326_left_eq box17503_9_gram326_right_eq box17503_9_gram327_checked box17503_9_gram328_checked

def box17503_9_gram322 : Tree 11 := .split 2 0x91a451a4 8 10 (-135645544046629) box17503_9_gram323 box17503_9_gram326
private theorem box17503_9_gram322_checked : box17503_9_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram314_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram322_run box17503_9_gram322_left_eq box17503_9_gram322_right_eq box17503_9_gram323_checked box17503_9_gram326_checked

def box17503_9_gram314 : Tree 11 := .split 0 0x0 1 10 (85348871611685) box17503_9_gram315 box17503_9_gram322
private theorem box17503_9_gram314_checked : box17503_9_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram313_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram314_run box17503_9_gram314_left_eq box17503_9_gram314_right_eq box17503_9_gram315_checked box17503_9_gram322_checked

private def box17503_9_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram313_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_9_gram329_run0 : Option (Grid 11) := box17503_9_gram329_run0Rows.map Grid.ofRows
private theorem box17503_9_gram329_run0_eq : (box17503_9_gram313_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_9_gram329_run0 := by decide +kernel

private theorem box17503_9_gram329_run : box17503_9_gram313_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_9_gram329_run0 :=
  box17503_9_gram329_run0_eq

private def box17503_9_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram329_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram329_left : Option (Grid 11) := box17503_9_gram329_leftRows.map Grid.ofRows
private theorem box17503_9_gram329_left_eq : splitChild? row17503Orientation.signs box17503_9_gram329_run0 0 0 1 10 (85348871611685) false = box17503_9_gram329_left := by decide +kernel

private def box17503_9_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram329_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram329_right : Option (Grid 11) := box17503_9_gram329_rightRows.map Grid.ofRows
private theorem box17503_9_gram329_right_eq : splitChild? row17503Orientation.signs box17503_9_gram329_run0 0 0 1 10 (85348871611685) true = box17503_9_gram329_right := by decide +kernel

private def box17503_9_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram329_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_9_gram330_run0 : Option (Grid 11) := box17503_9_gram330_run0Rows.map Grid.ofRows
private theorem box17503_9_gram330_run0_eq : (box17503_9_gram329_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_9_gram330_run0 := by decide +kernel

private theorem box17503_9_gram330_run : box17503_9_gram329_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_9_gram330_run0 :=
  box17503_9_gram330_run0_eq

private def box17503_9_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram330_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram330_left : Option (Grid 11) := box17503_9_gram330_leftRows.map Grid.ofRows
private theorem box17503_9_gram330_left_eq : splitChild? row17503Orientation.signs box17503_9_gram330_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram330_left := by decide +kernel

private def box17503_9_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram330_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram330_right : Option (Grid 11) := box17503_9_gram330_rightRows.map Grid.ofRows
private theorem box17503_9_gram330_right_eq : splitChild? row17503Orientation.signs box17503_9_gram330_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram330_right := by decide +kernel

private def box17503_9_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram330_left.bind (run row17503Orientation.signs 8 0x321021a0a041403197a14381a94191a8a28584a1a081))).map Grid.toRows)
private def box17503_9_gram331_run0 : Option (Grid 11) := box17503_9_gram331_run0Rows.map Grid.ofRows
private theorem box17503_9_gram331_run0_eq : (box17503_9_gram330_left.bind (run row17503Orientation.signs 8 0x321021a0a041403197a14381a94191a8a28584a1a081)) = box17503_9_gram331_run0 := by decide +kernel

private def box17503_9_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram331_run0.bind (run row17503Orientation.signs 3 0x321021a0a041))).map Grid.toRows)
private def box17503_9_gram331_run8 : Option (Grid 11) := box17503_9_gram331_run8Rows.map Grid.ofRows
private theorem box17503_9_gram331_run8_eq : (box17503_9_gram331_run0.bind (run row17503Orientation.signs 3 0x321021a0a041)) = box17503_9_gram331_run8 := by decide +kernel

private theorem box17503_9_gram331_run : box17503_9_gram330_left.bind (run row17503Orientation.signs 11 0x321021a0a041403197a14381a94191a8a28584a1a081) = box17503_9_gram331_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321021a0a041403197a14381a94191a8a28584a1a081 box17503_9_gram331_run0_eq (box17503_9_gram331_run8_eq)

private def box17503_9_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram331_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram331_left : Option (Grid 11) := box17503_9_gram331_leftRows.map Grid.ofRows
private theorem box17503_9_gram331_left_eq : splitChild? row17503Orientation.signs box17503_9_gram331_run8 0 0 1 8 (186321595754437) false = box17503_9_gram331_left := by decide +kernel

private def box17503_9_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram331_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram331_right : Option (Grid 11) := box17503_9_gram331_rightRows.map Grid.ofRows
private theorem box17503_9_gram331_right_eq : splitChild? row17503Orientation.signs box17503_9_gram331_run8 0 0 1 8 (186321595754437) true = box17503_9_gram331_right := by decide +kernel

private def box17503_9_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram331_left.bind (run row17503Orientation.signs 8 0x715275a1512021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031))).map Grid.toRows)
private def box17503_9_gram332_run0 : Option (Grid 11) := box17503_9_gram332_run0Rows.map Grid.ofRows
private theorem box17503_9_gram332_run0_eq : (box17503_9_gram331_left.bind (run row17503Orientation.signs 8 0x715275a1512021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031)) = box17503_9_gram332_run0 := by decide +kernel

private def box17503_9_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram332_run0.bind (run row17503Orientation.signs 8 0x715275a1512021a950a821a772969276a28592a172a1a0418231))).map Grid.toRows)
private def box17503_9_gram332_run8 : Option (Grid 11) := box17503_9_gram332_run8Rows.map Grid.ofRows
private theorem box17503_9_gram332_run8_eq : (box17503_9_gram332_run0.bind (run row17503Orientation.signs 8 0x715275a1512021a950a821a772969276a28592a172a1a0418231)) = box17503_9_gram332_run8 := by decide +kernel

private def box17503_9_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram332_run8.bind (run row17503Orientation.signs 5 0x715275a1512021a950a8))).map Grid.toRows)
private def box17503_9_gram332_run16 : Option (Grid 11) := box17503_9_gram332_run16Rows.map Grid.ofRows
private theorem box17503_9_gram332_run16_eq : (box17503_9_gram332_run8.bind (run row17503Orientation.signs 5 0x715275a1512021a950a8)) = box17503_9_gram332_run16 := by decide +kernel

private theorem box17503_9_gram332_run : box17503_9_gram331_left.bind (run row17503Orientation.signs 21 0x715275a1512021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031) = box17503_9_gram332_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x715275a1512021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031 box17503_9_gram332_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x715275a1512021a950a821a772969276a28592a172a1a0418231 box17503_9_gram332_run8_eq (box17503_9_gram332_run16_eq))

def box17503_9_gram332 : Tree 11 := .close 21 0x715275a1512021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031
private theorem box17503_9_gram332_checked : box17503_9_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram331_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram332_run (by decide +kernel)

private def box17503_9_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram331_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031))).map Grid.toRows)
private def box17503_9_gram333_run0 : Option (Grid 11) := box17503_9_gram333_run0Rows.map Grid.ofRows
private theorem box17503_9_gram333_run0_eq : (box17503_9_gram331_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031)) = box17503_9_gram333_run0 := by decide +kernel

private def box17503_9_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram333_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_9_gram333_run8 : Option (Grid 11) := box17503_9_gram333_run8Rows.map Grid.ofRows
private theorem box17503_9_gram333_run8_eq : (box17503_9_gram333_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_9_gram333_run8 := by decide +kernel

private theorem box17503_9_gram333_run : box17503_9_gram331_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031) = box17503_9_gram333_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031 box17503_9_gram333_run0_eq (box17503_9_gram333_run8_eq)

def box17503_9_gram333 : Tree 11 := .close 15 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031
private theorem box17503_9_gram333_checked : box17503_9_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram331_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram333_run (by decide +kernel)

def box17503_9_gram331 : Tree 11 := .split 11 0x321021a0a041403197a14381a94191a8a28584a1a081 1 8 (186321595754437) box17503_9_gram332 box17503_9_gram333
private theorem box17503_9_gram331_checked : box17503_9_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram330_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram331_run box17503_9_gram331_left_eq box17503_9_gram331_right_eq box17503_9_gram332_checked box17503_9_gram333_checked

private def box17503_9_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram330_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_9_gram334_run0 : Option (Grid 11) := box17503_9_gram334_run0Rows.map Grid.ofRows
private theorem box17503_9_gram334_run0_eq : (box17503_9_gram330_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_9_gram334_run0 := by decide +kernel

private theorem box17503_9_gram334_run : box17503_9_gram330_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_9_gram334_run0 :=
  box17503_9_gram334_run0_eq

private def box17503_9_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram334_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram334_left : Option (Grid 11) := box17503_9_gram334_leftRows.map Grid.ofRows
private theorem box17503_9_gram334_left_eq : splitChild? row17503Orientation.signs box17503_9_gram334_run0 0 0 1 8 (186321595754437) false = box17503_9_gram334_left := by decide +kernel

private def box17503_9_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram334_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram334_right : Option (Grid 11) := box17503_9_gram334_rightRows.map Grid.ofRows
private theorem box17503_9_gram334_right_eq : splitChild? row17503Orientation.signs box17503_9_gram334_run0 0 0 1 8 (186321595754437) true = box17503_9_gram334_right := by decide +kernel

private def box17503_9_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram334_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1512053a851a850a8a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram335_run0 : Option (Grid 11) := box17503_9_gram335_run0Rows.map Grid.ofRows
private theorem box17503_9_gram335_run0_eq : (box17503_9_gram334_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1512053a851a850a8a38193814381a0818031)) = box17503_9_gram335_run0 := by decide +kernel

private def box17503_9_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram335_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a15120))).map Grid.toRows)
private def box17503_9_gram335_run8 : Option (Grid 11) := box17503_9_gram335_run8Rows.map Grid.ofRows
private theorem box17503_9_gram335_run8_eq : (box17503_9_gram335_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a15120)) = box17503_9_gram335_run8 := by decide +kernel

private def box17503_9_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram335_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a0))).map Grid.toRows)
private def box17503_9_gram335_run16 : Option (Grid 11) := box17503_9_gram335_run16Rows.map Grid.ofRows
private theorem box17503_9_gram335_run16_eq : (box17503_9_gram335_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a0)) = box17503_9_gram335_run16 := by decide +kernel

private def box17503_9_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram335_run16.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_9_gram335_run24 : Option (Grid 11) := box17503_9_gram335_run24Rows.map Grid.ofRows
private theorem box17503_9_gram335_run24_eq : (box17503_9_gram335_run16.bind (run row17503Orientation.signs 1 0xa521)) = box17503_9_gram335_run24 := by decide +kernel

private theorem box17503_9_gram335_run : box17503_9_gram334_left.bind (run row17503Orientation.signs 25 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1512053a851a850a8a38193814381a0818031) = box17503_9_gram335_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1512053a851a850a8a38193814381a0818031 box17503_9_gram335_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a15120 box17503_9_gram335_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121a05120a21021a99276a251725121a0 box17503_9_gram335_run16_eq (box17503_9_gram335_run24_eq)))

def box17503_9_gram335 : Tree 11 := .close 25 0xa52121a05120a21021a99276a251725121a075a1a25121a051a85198954354a1512053a851a850a8a38193814381a0818031
private theorem box17503_9_gram335_checked : box17503_9_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram334_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram335_run (by decide +kernel)

private def box17503_9_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram334_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_9_gram336_run0 : Option (Grid 11) := box17503_9_gram336_run0Rows.map Grid.ofRows
private theorem box17503_9_gram336_run0_eq : (box17503_9_gram334_right.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031)) = box17503_9_gram336_run0 := by decide +kernel

private def box17503_9_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram336_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram336_run8 : Option (Grid 11) := box17503_9_gram336_run8Rows.map Grid.ofRows
private theorem box17503_9_gram336_run8_eq : (box17503_9_gram336_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8)) = box17503_9_gram336_run8 := by decide +kernel

private def box17503_9_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram336_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941))).map Grid.toRows)
private def box17503_9_gram336_run16 : Option (Grid 11) := box17503_9_gram336_run16Rows.map Grid.ofRows
private theorem box17503_9_gram336_run16_eq : (box17503_9_gram336_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941)) = box17503_9_gram336_run16 := by decide +kernel

private def box17503_9_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram336_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a2518231))).map Grid.toRows)
private def box17503_9_gram336_run24 : Option (Grid 11) := box17503_9_gram336_run24Rows.map Grid.ofRows
private theorem box17503_9_gram336_run24_eq : (box17503_9_gram336_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a1a2518231)) = box17503_9_gram336_run24 := by decide +kernel

private theorem box17503_9_gram336_run : box17503_9_gram334_right.bind (run row17503Orientation.signs 32 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031) = box17503_9_gram336_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031 box17503_9_gram336_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8 box17503_9_gram336_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941 box17503_9_gram336_run16_eq (box17503_9_gram336_run24_eq)))

def box17503_9_gram336 : Tree 11 := .close 32 0x21a772969276a28592a172a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a89384918484a1a3814381a08184318031
private theorem box17503_9_gram336_checked : box17503_9_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram334_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram336_run (by decide +kernel)

def box17503_9_gram334 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (186321595754437) box17503_9_gram335 box17503_9_gram336
private theorem box17503_9_gram334_checked : box17503_9_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram330_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram334_run box17503_9_gram334_left_eq box17503_9_gram334_right_eq box17503_9_gram335_checked box17503_9_gram336_checked

def box17503_9_gram330 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-135645544046629) box17503_9_gram331 box17503_9_gram334
private theorem box17503_9_gram330_checked : box17503_9_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram329_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram330_run box17503_9_gram330_left_eq box17503_9_gram330_right_eq box17503_9_gram331_checked box17503_9_gram334_checked

private def box17503_9_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram329_right.bind (run row17503Orientation.signs 8 0xa341a041403197a14381a941a31091a891a451a484a1a081))).map Grid.toRows)
private def box17503_9_gram337_run0 : Option (Grid 11) := box17503_9_gram337_run0Rows.map Grid.ofRows
private theorem box17503_9_gram337_run0_eq : (box17503_9_gram329_right.bind (run row17503Orientation.signs 8 0xa341a041403197a14381a941a31091a891a451a484a1a081)) = box17503_9_gram337_run0 := by decide +kernel

private def box17503_9_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram337_run0.bind (run row17503Orientation.signs 4 0xa341a041403197a1))).map Grid.toRows)
private def box17503_9_gram337_run8 : Option (Grid 11) := box17503_9_gram337_run8Rows.map Grid.ofRows
private theorem box17503_9_gram337_run8_eq : (box17503_9_gram337_run0.bind (run row17503Orientation.signs 4 0xa341a041403197a1)) = box17503_9_gram337_run8 := by decide +kernel

private theorem box17503_9_gram337_run : box17503_9_gram329_right.bind (run row17503Orientation.signs 12 0xa341a041403197a14381a941a31091a891a451a484a1a081) = box17503_9_gram337_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa341a041403197a14381a941a31091a891a451a484a1a081 box17503_9_gram337_run0_eq (box17503_9_gram337_run8_eq)

private def box17503_9_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram337_run8 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram337_left : Option (Grid 11) := box17503_9_gram337_leftRows.map Grid.ofRows
private theorem box17503_9_gram337_left_eq : splitChild? row17503Orientation.signs box17503_9_gram337_run8 0 0 8 10 (-135645544046629) false = box17503_9_gram337_left := by decide +kernel

private def box17503_9_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram337_run8 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram337_right : Option (Grid 11) := box17503_9_gram337_rightRows.map Grid.ofRows
private theorem box17503_9_gram337_right_eq : splitChild? row17503Orientation.signs box17503_9_gram337_run8 0 0 8 10 (-135645544046629) true = box17503_9_gram337_right := by decide +kernel

private def box17503_9_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram337_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381a94121a0a31091a851a8a28584a1a081))).map Grid.toRows)
private def box17503_9_gram338_run0 : Option (Grid 11) := box17503_9_gram338_run0Rows.map Grid.ofRows
private theorem box17503_9_gram338_run0_eq : (box17503_9_gram337_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381a94121a0a31091a851a8a28584a1a081)) = box17503_9_gram338_run0 := by decide +kernel

private def box17503_9_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram338_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381))).map Grid.toRows)
private def box17503_9_gram338_run8 : Option (Grid 11) := box17503_9_gram338_run8Rows.map Grid.ofRows
private theorem box17503_9_gram338_run8_eq : (box17503_9_gram338_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381)) = box17503_9_gram338_run8 := by decide +kernel

private def box17503_9_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram338_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_9_gram338_run16 : Option (Grid 11) := box17503_9_gram338_run16Rows.map Grid.ofRows
private theorem box17503_9_gram338_run16_eq : (box17503_9_gram338_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198)) = box17503_9_gram338_run16 := by decide +kernel

private def box17503_9_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram338_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_9_gram338_run24 : Option (Grid 11) := box17503_9_gram338_run24Rows.map Grid.ofRows
private theorem box17503_9_gram338_run24_eq : (box17503_9_gram338_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a151989543)) = box17503_9_gram338_run24 := by decide +kernel

private theorem box17503_9_gram338_run : box17503_9_gram337_left.bind (run row17503Orientation.signs 32 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381a94121a0a31091a851a8a28584a1a081) = box17503_9_gram338_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381a94121a0a31091a851a8a28584a1a081 box17503_9_gram338_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381 box17503_9_gram338_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198 box17503_9_gram338_run16_eq (box17503_9_gram338_run24_eq)))

private def box17503_9_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram338_run24 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram338_left : Option (Grid 11) := box17503_9_gram338_leftRows.map Grid.ofRows
private theorem box17503_9_gram338_left_eq : splitChild? row17503Orientation.signs box17503_9_gram338_run24 0 0 1 8 (186321595754437) false = box17503_9_gram338_left := by decide +kernel

private def box17503_9_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram338_run24 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram338_right : Option (Grid 11) := box17503_9_gram338_rightRows.map Grid.ofRows
private theorem box17503_9_gram338_right_eq : splitChild? row17503Orientation.signs box17503_9_gram338_run24 0 0 1 8 (186321595754437) true = box17503_9_gram338_right := by decide +kernel

private def box17503_9_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram338_left.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a851987183954387a184a154a140a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram339_run0 : Option (Grid 11) := box17503_9_gram339_run0Rows.map Grid.ofRows
private theorem box17503_9_gram339_run0_eq : (box17503_9_gram338_left.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a851987183954387a184a154a140a193814381a0818031)) = box17503_9_gram339_run0 := by decide +kernel

private def box17503_9_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram339_run0.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a8519871839543))).map Grid.toRows)
private def box17503_9_gram339_run8 : Option (Grid 11) := box17503_9_gram339_run8Rows.map Grid.ofRows
private theorem box17503_9_gram339_run8_eq : (box17503_9_gram339_run0.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a8519871839543)) = box17503_9_gram339_run8 := by decide +kernel

private def box17503_9_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram339_run8.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a341))).map Grid.toRows)
private def box17503_9_gram339_run16 : Option (Grid 11) := box17503_9_gram339_run16Rows.map Grid.ofRows
private theorem box17503_9_gram339_run16_eq : (box17503_9_gram339_run8.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a341)) = box17503_9_gram339_run16 := by decide +kernel

private def box17503_9_gram339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram339_run16.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a2858243))).map Grid.toRows)
private def box17503_9_gram339_run24 : Option (Grid 11) := box17503_9_gram339_run24Rows.map Grid.ofRows
private theorem box17503_9_gram339_run24_eq : (box17503_9_gram339_run16.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a2858243)) = box17503_9_gram339_run24 := by decide +kernel

private def box17503_9_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram339_run24.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a0418231403121303210))).map Grid.toRows)
private def box17503_9_gram339_run32 : Option (Grid 11) := box17503_9_gram339_run32Rows.map Grid.ofRows
private theorem box17503_9_gram339_run32_eq : (box17503_9_gram339_run24.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a0418231403121303210)) = box17503_9_gram339_run32 := by decide +kernel

private def box17503_9_gram339_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram339_run32.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a1))).map Grid.toRows)
private def box17503_9_gram339_run40 : Option (Grid 11) := box17503_9_gram339_run40Rows.map Grid.ofRows
private theorem box17503_9_gram339_run40_eq : (box17503_9_gram339_run32.bind (run row17503Orientation.signs 8 0x80646493645386438692659295829372637260729762703292a172a170a1)) = box17503_9_gram339_run40 := by decide +kernel

private def box17503_9_gram339_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram339_run40.bind (run row17503Orientation.signs 7 0x8064649364538643869265929582))).map Grid.toRows)
private def box17503_9_gram339_run48 : Option (Grid 11) := box17503_9_gram339_run48Rows.map Grid.ofRows
private theorem box17503_9_gram339_run48_eq : (box17503_9_gram339_run40.bind (run row17503Orientation.signs 7 0x8064649364538643869265929582)) = box17503_9_gram339_run48 := by decide +kernel

private theorem box17503_9_gram339_run : box17503_9_gram338_left.bind (run row17503Orientation.signs 55 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a851987183954387a184a154a140a193814381a0818031) = box17503_9_gram339_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a851987183954387a184a154a140a193814381a0818031 box17503_9_gram339_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a8519871839543 box17503_9_gram339_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a341 box17503_9_gram339_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a2858243 box17503_9_gram339_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a0418231403121303210 box17503_9_gram339_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x80646493645386438692659295829372637260729762703292a172a170a1 box17503_9_gram339_run40_eq (box17503_9_gram339_run48_eq))))))

def box17503_9_gram339 : Tree 11 := .close 55 0x80646493645386438692659295829372637260729762703292a172a170a13281a271a251a041823140312130321053a832a851987296927682a5a285824397a192a172a142a14381a2514251a34121a0a210421095a851a851987183954387a184a154a140a193814381a0818031
private theorem box17503_9_gram339_checked : box17503_9_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram338_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram339_run (by decide +kernel)

private def box17503_9_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram338_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_9_gram340_run0 : Option (Grid 11) := box17503_9_gram340_run0Rows.map Grid.ofRows
private theorem box17503_9_gram340_run0_eq : (box17503_9_gram338_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_9_gram340_run0 := by decide +kernel

private theorem box17503_9_gram340_run : box17503_9_gram338_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_9_gram340_run0 :=
  box17503_9_gram340_run0_eq

def box17503_9_gram340 : Tree 11 := .close 2 0x41a88431
private theorem box17503_9_gram340_checked : box17503_9_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram338_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram340_run (by decide +kernel)

def box17503_9_gram338 : Tree 11 := .split 32 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a0414031321053a893814381a94121a0a31091a851a8a28584a1a081 1 8 (186321595754437) box17503_9_gram339 box17503_9_gram340
private theorem box17503_9_gram338_checked : box17503_9_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram337_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram338_run box17503_9_gram338_left_eq box17503_9_gram338_right_eq box17503_9_gram339_checked box17503_9_gram340_checked

private def box17503_9_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram337_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_9_gram341_run0 : Option (Grid 11) := box17503_9_gram341_run0Rows.map Grid.ofRows
private theorem box17503_9_gram341_run0_eq : (box17503_9_gram337_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_9_gram341_run0 := by decide +kernel

private theorem box17503_9_gram341_run : box17503_9_gram337_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_9_gram341_run0 :=
  box17503_9_gram341_run0_eq

private def box17503_9_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram341_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram341_left : Option (Grid 11) := box17503_9_gram341_leftRows.map Grid.ofRows
private theorem box17503_9_gram341_left_eq : splitChild? row17503Orientation.signs box17503_9_gram341_run0 0 0 1 8 (186321595754437) false = box17503_9_gram341_left := by decide +kernel

private def box17503_9_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram341_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram341_right : Option (Grid 11) := box17503_9_gram341_rightRows.map Grid.ofRows
private theorem box17503_9_gram341_right_eq : splitChild? row17503Orientation.signs box17503_9_gram341_run0 0 0 1 8 (186321595754437) true = box17503_9_gram341_right := by decide +kernel

private def box17503_9_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram341_left.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram342_run0 : Option (Grid 11) := box17503_9_gram342_run0Rows.map Grid.ofRows
private theorem box17503_9_gram342_run0_eq : (box17503_9_gram341_left.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483954387a184a1a38193814381a0818031)) = box17503_9_gram342_run0 := by decide +kernel

private def box17503_9_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run0.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483))).map Grid.toRows)
private def box17503_9_gram342_run8 : Option (Grid 11) := box17503_9_gram342_run8Rows.map Grid.ofRows
private theorem box17503_9_gram342_run8_eq : (box17503_9_gram342_run0.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483)) = box17503_9_gram342_run8 := by decide +kernel

private def box17503_9_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run8.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a1))).map Grid.toRows)
private def box17503_9_gram342_run16 : Option (Grid 11) := box17503_9_gram342_run16Rows.map Grid.ofRows
private theorem box17503_9_gram342_run16_eq : (box17503_9_gram342_run8.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a1)) = box17503_9_gram342_run16 := by decide +kernel

private def box17503_9_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run16.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341))).map Grid.toRows)
private def box17503_9_gram342_run24 : Option (Grid 11) := box17503_9_gram342_run24Rows.map Grid.ofRows
private theorem box17503_9_gram342_run24_eq : (box17503_9_gram342_run16.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341)) = box17503_9_gram342_run24 := by decide +kernel

private def box17503_9_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run24.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a2514251))).map Grid.toRows)
private def box17503_9_gram342_run32 : Option (Grid 11) := box17503_9_gram342_run32Rows.map Grid.ofRows
private theorem box17503_9_gram342_run32_eq : (box17503_9_gram342_run24.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a2514251)) = box17503_9_gram342_run32 := by decide +kernel

private def box17503_9_gram342_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run32.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a2858231))).map Grid.toRows)
private def box17503_9_gram342_run40 : Option (Grid 11) := box17503_9_gram342_run40Rows.map Grid.ofRows
private theorem box17503_9_gram342_run40_eq : (box17503_9_gram342_run32.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a2858231)) = box17503_9_gram342_run40 := by decide +kernel

private def box17503_9_gram342_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run40.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a2858231))).map Grid.toRows)
private def box17503_9_gram342_run48 : Option (Grid 11) := box17503_9_gram342_run48Rows.map Grid.ofRows
private theorem box17503_9_gram342_run48_eq : (box17503_9_gram342_run40.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a2858231)) = box17503_9_gram342_run48 := by decide +kernel

private def box17503_9_gram342_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run48.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a03210))).map Grid.toRows)
private def box17503_9_gram342_run56 : Option (Grid 11) := box17503_9_gram342_run56Rows.map Grid.ofRows
private theorem box17503_9_gram342_run56_eq : (box17503_9_gram342_run48.bind (run row17503Orientation.signs 8 0x32a882a5a285824342a1a271321072964276a28592a1823121a03210)) = box17503_9_gram342_run56 := by decide +kernel

private def box17503_9_gram342_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_run56.bind (run row17503Orientation.signs 6 0x32a882a5a285824342a1a271))).map Grid.toRows)
private def box17503_9_gram342_run64 : Option (Grid 11) := box17503_9_gram342_run64Rows.map Grid.ofRows
private theorem box17503_9_gram342_run64_eq : (box17503_9_gram342_run56.bind (run row17503Orientation.signs 6 0x32a882a5a285824342a1a271)) = box17503_9_gram342_run64 := by decide +kernel

private theorem box17503_9_gram342_run : box17503_9_gram341_left.bind (run row17503Orientation.signs 70 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483954387a184a1a38193814381a0818031) = box17503_9_gram342_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483954387a184a1a38193814381a0818031 box17503_9_gram342_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483 box17503_9_gram342_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a1 box17503_9_gram342_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341 box17503_9_gram342_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a2514251 box17503_9_gram342_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a2858231 box17503_9_gram342_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a2858231 box17503_9_gram342_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x32a882a5a285824342a1a271321072964276a28592a1823121a03210 box17503_9_gram342_run56_eq (box17503_9_gram342_run64_eq))))))))

private def box17503_9_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram342_run64 0 0 1 10 (91635955666053) false).map Grid.toRows)
private def box17503_9_gram342_left : Option (Grid 11) := box17503_9_gram342_leftRows.map Grid.ofRows
private theorem box17503_9_gram342_left_eq : splitChild? row17503Orientation.signs box17503_9_gram342_run64 0 0 1 10 (91635955666053) false = box17503_9_gram342_left := by decide +kernel

private def box17503_9_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram342_run64 0 0 1 10 (91635955666053) true).map Grid.toRows)
private def box17503_9_gram342_right : Option (Grid 11) := box17503_9_gram342_rightRows.map Grid.ofRows
private theorem box17503_9_gram342_right_eq : splitChild? row17503Orientation.signs box17503_9_gram342_run64 0 0 1 10 (91635955666053) true = box17503_9_gram342_right := by decide +kernel

private def box17503_9_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_left.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a182312130))).map Grid.toRows)
private def box17503_9_gram343_run0 : Option (Grid 11) := box17503_9_gram343_run0Rows.map Grid.ofRows
private theorem box17503_9_gram343_run0_eq : (box17503_9_gram342_left.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a182312130)) = box17503_9_gram343_run0 := by decide +kernel

private theorem box17503_9_gram343_run : box17503_9_gram342_left.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a182312130) = box17503_9_gram343_run0 :=
  box17503_9_gram343_run0_eq

def box17503_9_gram343 : Tree 11 := .close 7 0x21a77296a28597a192a182312130
private theorem box17503_9_gram343_checked : box17503_9_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram342_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram343_run (by decide +kernel)

private def box17503_9_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram342_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28591a497a192a172a1a94182312130))).map Grid.toRows)
private def box17503_9_gram344_run0 : Option (Grid 11) := box17503_9_gram344_run0Rows.map Grid.ofRows
private theorem box17503_9_gram344_run0_eq : (box17503_9_gram342_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28591a497a192a172a1a94182312130)) = box17503_9_gram344_run0 := by decide +kernel

private def box17503_9_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram344_run0.bind (run row17503Orientation.signs 4 0x21a921a772969276))).map Grid.toRows)
private def box17503_9_gram344_run8 : Option (Grid 11) := box17503_9_gram344_run8Rows.map Grid.ofRows
private theorem box17503_9_gram344_run8_eq : (box17503_9_gram344_run0.bind (run row17503Orientation.signs 4 0x21a921a772969276)) = box17503_9_gram344_run8 := by decide +kernel

private theorem box17503_9_gram344_run : box17503_9_gram342_right.bind (run row17503Orientation.signs 12 0x21a921a772969276a28591a497a192a172a1a94182312130) = box17503_9_gram344_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a921a772969276a28591a497a192a172a1a94182312130 box17503_9_gram344_run0_eq (box17503_9_gram344_run8_eq)

def box17503_9_gram344 : Tree 11 := .close 12 0x21a921a772969276a28591a497a192a172a1a94182312130
private theorem box17503_9_gram344_checked : box17503_9_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram342_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram344_run (by decide +kernel)

def box17503_9_gram342 : Tree 11 := .split 70 0x32a882a5a285824342a1a271321072964276a28592a1823121a032107296a28592a1823121a03210a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a0a25121a05198954354a1a251a341a041403121a053a85198954374a154a14381a341a041403153a851a851987483954387a184a1a38193814381a0818031 1 10 (91635955666053) box17503_9_gram343 box17503_9_gram344
private theorem box17503_9_gram342_checked : box17503_9_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram341_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram342_run box17503_9_gram342_left_eq box17503_9_gram342_right_eq box17503_9_gram343_checked box17503_9_gram344_checked

private def box17503_9_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram341_right.bind (run row17503Orientation.signs 8 0x32808230321032a882a5824342a14381a251a34142a021a0a210421051989184954384a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_9_gram345_run0 : Option (Grid 11) := box17503_9_gram345_run0Rows.map Grid.ofRows
private theorem box17503_9_gram345_run0_eq : (box17503_9_gram341_right.bind (run row17503Orientation.signs 8 0x32808230321032a882a5824342a14381a251a34142a021a0a210421051989184954384a140a1a38193814381a08184318031)) = box17503_9_gram345_run0 := by decide +kernel

private def box17503_9_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram345_run0.bind (run row17503Orientation.signs 8 0x32808230321032a882a5824342a14381a251a34142a021a0a2104210519891849543))).map Grid.toRows)
private def box17503_9_gram345_run8 : Option (Grid 11) := box17503_9_gram345_run8Rows.map Grid.ofRows
private theorem box17503_9_gram345_run8_eq : (box17503_9_gram345_run0.bind (run row17503Orientation.signs 8 0x32808230321032a882a5824342a14381a251a34142a021a0a2104210519891849543)) = box17503_9_gram345_run8 := by decide +kernel

private def box17503_9_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram345_run8.bind (run row17503Orientation.signs 8 0x32808230321032a882a5824342a14381a251))).map Grid.toRows)
private def box17503_9_gram345_run16 : Option (Grid 11) := box17503_9_gram345_run16Rows.map Grid.ofRows
private theorem box17503_9_gram345_run16_eq : (box17503_9_gram345_run8.bind (run row17503Orientation.signs 8 0x32808230321032a882a5824342a14381a251)) = box17503_9_gram345_run16 := by decide +kernel

private def box17503_9_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram345_run16.bind (run row17503Orientation.signs 1 0x3280))).map Grid.toRows)
private def box17503_9_gram345_run24 : Option (Grid 11) := box17503_9_gram345_run24Rows.map Grid.ofRows
private theorem box17503_9_gram345_run24_eq : (box17503_9_gram345_run16.bind (run row17503Orientation.signs 1 0x3280)) = box17503_9_gram345_run24 := by decide +kernel

private theorem box17503_9_gram345_run : box17503_9_gram341_right.bind (run row17503Orientation.signs 25 0x32808230321032a882a5824342a14381a251a34142a021a0a210421051989184954384a140a1a38193814381a08184318031) = box17503_9_gram345_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x32808230321032a882a5824342a14381a251a34142a021a0a210421051989184954384a140a1a38193814381a08184318031 box17503_9_gram345_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x32808230321032a882a5824342a14381a251a34142a021a0a2104210519891849543 box17503_9_gram345_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x32808230321032a882a5824342a14381a251 box17503_9_gram345_run16_eq (box17503_9_gram345_run24_eq)))

def box17503_9_gram345 : Tree 11 := .close 25 0x32808230321032a882a5824342a14381a251a34142a021a0a210421051989184954384a140a1a38193814381a08184318031
private theorem box17503_9_gram345_checked : box17503_9_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram341_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram345_run (by decide +kernel)

def box17503_9_gram341 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (186321595754437) box17503_9_gram342 box17503_9_gram345
private theorem box17503_9_gram341_checked : box17503_9_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram341_run box17503_9_gram341_left_eq box17503_9_gram341_right_eq box17503_9_gram342_checked box17503_9_gram345_checked

def box17503_9_gram337 : Tree 11 := .split 12 0xa341a041403197a14381a941a31091a891a451a484a1a081 8 10 (-135645544046629) box17503_9_gram338 box17503_9_gram341
private theorem box17503_9_gram337_checked : box17503_9_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram329_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram337_run box17503_9_gram337_left_eq box17503_9_gram337_right_eq box17503_9_gram338_checked box17503_9_gram341_checked

def box17503_9_gram329 : Tree 11 := .split 1 0x8431 1 10 (85348871611685) box17503_9_gram330 box17503_9_gram337
private theorem box17503_9_gram329_checked : box17503_9_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram313_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram329_run box17503_9_gram329_left_eq box17503_9_gram329_right_eq box17503_9_gram330_checked box17503_9_gram337_checked

def box17503_9_gram313 : Tree 11 := .split 1 0xa285 1 8 (174126806918569) box17503_9_gram314 box17503_9_gram329
theorem box17503_9_gram313_checked : box17503_9_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram312_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram313_run box17503_9_gram313_left_eq box17503_9_gram313_right_eq box17503_9_gram314_checked box17503_9_gram329_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
