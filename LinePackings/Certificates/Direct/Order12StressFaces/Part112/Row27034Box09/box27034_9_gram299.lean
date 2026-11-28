module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_9_gram299_run : box27034_9_gram219_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram219_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram219_right

private def box27034_9_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram219_right 0 0 0 11 (66498250251276) false).map Grid.toRows)
private def box27034_9_gram299_left : Option (Grid 12) := box27034_9_gram299_leftRows.map Grid.ofRows
private theorem box27034_9_gram299_left_eq : splitChild? row27034Orientation.signs box27034_9_gram219_right 0 0 0 11 (66498250251276) false = box27034_9_gram299_left := by decide +kernel

private def box27034_9_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram219_right 0 0 0 11 (66498250251276) true).map Grid.toRows)
private def box27034_9_gram299_right : Option (Grid 12) := box27034_9_gram299_rightRows.map Grid.ofRows
private theorem box27034_9_gram299_right_eq : splitChild? row27034Orientation.signs box27034_9_gram219_right 0 0 0 11 (66498250251276) true = box27034_9_gram299_right := by decide +kernel

private theorem box27034_9_gram300_run : box27034_9_gram299_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram299_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram299_left

private def box27034_9_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram299_left 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram300_left : Option (Grid 12) := box27034_9_gram300_leftRows.map Grid.ofRows
private theorem box27034_9_gram300_left_eq : splitChild? row27034Orientation.signs box27034_9_gram299_left 0 0 0 6 (161441033371359) false = box27034_9_gram300_left := by decide +kernel

private def box27034_9_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram299_left 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram300_right : Option (Grid 12) := box27034_9_gram300_rightRows.map Grid.ofRows
private theorem box27034_9_gram300_right_eq : splitChild? row27034Orientation.signs box27034_9_gram299_left 0 0 0 6 (161441033371359) true = box27034_9_gram300_right := by decide +kernel

private theorem box27034_9_gram301_run : box27034_9_gram300_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram300_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram300_left

private def box27034_9_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram300_left 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram301_left : Option (Grid 12) := box27034_9_gram301_leftRows.map Grid.ofRows
private theorem box27034_9_gram301_left_eq : splitChild? row27034Orientation.signs box27034_9_gram300_left 0 0 4 6 (-69358615698396) false = box27034_9_gram301_left := by decide +kernel

private def box27034_9_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram300_left 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram301_right : Option (Grid 12) := box27034_9_gram301_rightRows.map Grid.ofRows
private theorem box27034_9_gram301_right_eq : splitChild? row27034Orientation.signs box27034_9_gram300_left 0 0 4 6 (-69358615698396) true = box27034_9_gram301_right := by decide +kernel

private theorem box27034_9_gram302_run : box27034_9_gram301_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram301_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram301_left

private def box27034_9_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram301_left 0 0 0 11 (43000918258515) false).map Grid.toRows)
private def box27034_9_gram302_left : Option (Grid 12) := box27034_9_gram302_leftRows.map Grid.ofRows
private theorem box27034_9_gram302_left_eq : splitChild? row27034Orientation.signs box27034_9_gram301_left 0 0 0 11 (43000918258515) false = box27034_9_gram302_left := by decide +kernel

private def box27034_9_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram301_left 0 0 0 11 (43000918258515) true).map Grid.toRows)
private def box27034_9_gram302_right : Option (Grid 12) := box27034_9_gram302_rightRows.map Grid.ofRows
private theorem box27034_9_gram302_right_eq : splitChild? row27034Orientation.signs box27034_9_gram301_left 0 0 0 11 (43000918258515) true = box27034_9_gram302_right := by decide +kernel

private def box27034_9_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram302_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram303_run0 : Option (Grid 12) := box27034_9_gram303_run0Rows.map Grid.ofRows
private theorem box27034_9_gram303_run0_eq : (box27034_9_gram302_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram303_run0 := by decide +kernel

private theorem box27034_9_gram303_run : box27034_9_gram302_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram303_run0 :=
  box27034_9_gram303_run0_eq

private def box27034_9_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram303_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram303_left : Option (Grid 12) := box27034_9_gram303_leftRows.map Grid.ofRows
private theorem box27034_9_gram303_left_eq : splitChild? row27034Orientation.signs box27034_9_gram303_run0 0 0 0 6 (138420428953118) false = box27034_9_gram303_left := by decide +kernel

private def box27034_9_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram303_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram303_right : Option (Grid 12) := box27034_9_gram303_rightRows.map Grid.ofRows
private theorem box27034_9_gram303_right_eq : splitChild? row27034Orientation.signs box27034_9_gram303_run0 0 0 0 6 (138420428953118) true = box27034_9_gram303_right := by decide +kernel

private def box27034_9_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram303_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_9_gram304_run0 : Option (Grid 12) := box27034_9_gram304_run0Rows.map Grid.ofRows
private theorem box27034_9_gram304_run0_eq : (box27034_9_gram303_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_9_gram304_run0 := by decide +kernel

private theorem box27034_9_gram304_run : box27034_9_gram303_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_9_gram304_run0 :=
  box27034_9_gram304_run0_eq

def box27034_9_gram304 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_9_gram304_checked : box27034_9_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram303_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram304_run (by decide +kernel)

private def box27034_9_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram303_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_9_gram305_run0 : Option (Grid 12) := box27034_9_gram305_run0Rows.map Grid.ofRows
private theorem box27034_9_gram305_run0_eq : (box27034_9_gram303_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_9_gram305_run0 := by decide +kernel

private theorem box27034_9_gram305_run : box27034_9_gram303_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_9_gram305_run0 :=
  box27034_9_gram305_run0_eq

def box27034_9_gram305 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_9_gram305_checked : box27034_9_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram303_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram305_run (by decide +kernel)

def box27034_9_gram303 : Tree 12 := .split 1 0xb410 0 6 (138420428953118) box27034_9_gram304 box27034_9_gram305
private theorem box27034_9_gram303_checked : box27034_9_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram302_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram303_run box27034_9_gram303_left_eq box27034_9_gram303_right_eq box27034_9_gram304_checked box27034_9_gram305_checked

private def box27034_9_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram302_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_9_gram306_run0 : Option (Grid 12) := box27034_9_gram306_run0Rows.map Grid.ofRows
private theorem box27034_9_gram306_run0_eq : (box27034_9_gram302_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_9_gram306_run0 := by decide +kernel

private theorem box27034_9_gram306_run : box27034_9_gram302_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_9_gram306_run0 :=
  box27034_9_gram306_run0_eq

private def box27034_9_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram306_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram306_left : Option (Grid 12) := box27034_9_gram306_leftRows.map Grid.ofRows
private theorem box27034_9_gram306_left_eq : splitChild? row27034Orientation.signs box27034_9_gram306_run0 0 0 0 6 (138420428953118) false = box27034_9_gram306_left := by decide +kernel

private def box27034_9_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram306_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram306_right : Option (Grid 12) := box27034_9_gram306_rightRows.map Grid.ofRows
private theorem box27034_9_gram306_right_eq : splitChild? row27034Orientation.signs box27034_9_gram306_run0 0 0 0 6 (138420428953118) true = box27034_9_gram306_right := by decide +kernel

private def box27034_9_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram306_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_9_gram307_run0 : Option (Grid 12) := box27034_9_gram307_run0Rows.map Grid.ofRows
private theorem box27034_9_gram307_run0_eq : (box27034_9_gram306_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_9_gram307_run0 := by decide +kernel

private theorem box27034_9_gram307_run : box27034_9_gram306_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_9_gram307_run0 :=
  box27034_9_gram307_run0_eq

def box27034_9_gram307 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_9_gram307_checked : box27034_9_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram306_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram307_run (by decide +kernel)

private def box27034_9_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram306_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_9_gram308_run0 : Option (Grid 12) := box27034_9_gram308_run0Rows.map Grid.ofRows
private theorem box27034_9_gram308_run0_eq : (box27034_9_gram306_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_9_gram308_run0 := by decide +kernel

private theorem box27034_9_gram308_run : box27034_9_gram306_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_9_gram308_run0 :=
  box27034_9_gram308_run0_eq

def box27034_9_gram308 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_9_gram308_checked : box27034_9_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram306_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram308_run (by decide +kernel)

def box27034_9_gram306 : Tree 12 := .split 2 0xb430b410 0 6 (138420428953118) box27034_9_gram307 box27034_9_gram308
private theorem box27034_9_gram306_checked : box27034_9_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram302_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram306_run box27034_9_gram306_left_eq box27034_9_gram306_right_eq box27034_9_gram307_checked box27034_9_gram308_checked

def box27034_9_gram302 : Tree 12 := .split 0 0x0 0 11 (43000918258515) box27034_9_gram303 box27034_9_gram306
private theorem box27034_9_gram302_checked : box27034_9_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram301_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram302_run box27034_9_gram302_left_eq box27034_9_gram302_right_eq box27034_9_gram303_checked box27034_9_gram306_checked

private theorem box27034_9_gram309_run : box27034_9_gram301_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram301_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram301_right

private def box27034_9_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram301_right 0 0 0 11 (43000918258515) false).map Grid.toRows)
private def box27034_9_gram309_left : Option (Grid 12) := box27034_9_gram309_leftRows.map Grid.ofRows
private theorem box27034_9_gram309_left_eq : splitChild? row27034Orientation.signs box27034_9_gram301_right 0 0 0 11 (43000918258515) false = box27034_9_gram309_left := by decide +kernel

private def box27034_9_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram301_right 0 0 0 11 (43000918258515) true).map Grid.toRows)
private def box27034_9_gram309_right : Option (Grid 12) := box27034_9_gram309_rightRows.map Grid.ofRows
private theorem box27034_9_gram309_right_eq : splitChild? row27034Orientation.signs box27034_9_gram301_right 0 0 0 11 (43000918258515) true = box27034_9_gram309_right := by decide +kernel

private def box27034_9_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram309_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310))).map Grid.toRows)
private def box27034_9_gram310_run0 : Option (Grid 12) := box27034_9_gram310_run0Rows.map Grid.ofRows
private theorem box27034_9_gram310_run0_eq : (box27034_9_gram309_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310)) = box27034_9_gram310_run0 := by decide +kernel

private theorem box27034_9_gram310_run : box27034_9_gram309_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310) = box27034_9_gram310_run0 :=
  box27034_9_gram310_run0_eq

private def box27034_9_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram310_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram310_left : Option (Grid 12) := box27034_9_gram310_leftRows.map Grid.ofRows
private theorem box27034_9_gram310_left_eq : splitChild? row27034Orientation.signs box27034_9_gram310_run0 0 0 0 6 (138420428953118) false = box27034_9_gram310_left := by decide +kernel

private def box27034_9_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram310_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram310_right : Option (Grid 12) := box27034_9_gram310_rightRows.map Grid.ofRows
private theorem box27034_9_gram310_right_eq : splitChild? row27034Orientation.signs box27034_9_gram310_run0 0 0 0 6 (138420428953118) true = box27034_9_gram310_right := by decide +kernel

private def box27034_9_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram310_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310))).map Grid.toRows)
private def box27034_9_gram311_run0 : Option (Grid 12) := box27034_9_gram311_run0Rows.map Grid.ofRows
private theorem box27034_9_gram311_run0_eq : (box27034_9_gram310_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310)) = box27034_9_gram311_run0 := by decide +kernel

private theorem box27034_9_gram311_run : box27034_9_gram310_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310) = box27034_9_gram311_run0 :=
  box27034_9_gram311_run0_eq

def box27034_9_gram311 : Tree 12 := .close 10 0xb05450b3504154b0b340546365b0b46063406310
private theorem box27034_9_gram311_checked : box27034_9_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram310_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram311_run (by decide +kernel)

private def box27034_9_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram310_right.bind (run row27034Orientation.signs 24 0xb094b9649064906264b092b0b45090b6b9649062504154b050b1b460b16061409264b46361436340631042b0b2606120))).map Grid.toRows)
private def box27034_9_gram312_run0 : Option (Grid 12) := box27034_9_gram312_run0Rows.map Grid.ofRows
private theorem box27034_9_gram312_run0_eq : (box27034_9_gram310_right.bind (run row27034Orientation.signs 24 0xb094b9649064906264b092b0b45090b6b9649062504154b050b1b460b16061409264b46361436340631042b0b2606120)) = box27034_9_gram312_run0 := by decide +kernel

private theorem box27034_9_gram312_run : box27034_9_gram310_right.bind (run row27034Orientation.signs 24 0xb094b9649064906264b092b0b45090b6b9649062504154b050b1b460b16061409264b46361436340631042b0b2606120) = box27034_9_gram312_run0 :=
  box27034_9_gram312_run0_eq

def box27034_9_gram312 : Tree 12 := .close 24 0xb094b9649064906264b092b0b45090b6b9649062504154b050b1b460b16061409264b46361436340631042b0b2606120
private theorem box27034_9_gram312_checked : box27034_9_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram310_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram312_run (by decide +kernel)

def box27034_9_gram310 : Tree 12 := .split 5 0x50b1b430b130b410b310 0 6 (138420428953118) box27034_9_gram311 box27034_9_gram312
private theorem box27034_9_gram310_checked : box27034_9_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram309_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram310_run box27034_9_gram310_left_eq box27034_9_gram310_right_eq box27034_9_gram311_checked box27034_9_gram312_checked

private def box27034_9_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram309_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_9_gram313_run0 : Option (Grid 12) := box27034_9_gram313_run0Rows.map Grid.ofRows
private theorem box27034_9_gram313_run0_eq : (box27034_9_gram309_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_9_gram313_run0 := by decide +kernel

private theorem box27034_9_gram313_run : box27034_9_gram309_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_9_gram313_run0 :=
  box27034_9_gram313_run0_eq

private def box27034_9_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram313_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram313_left : Option (Grid 12) := box27034_9_gram313_leftRows.map Grid.ofRows
private theorem box27034_9_gram313_left_eq : splitChild? row27034Orientation.signs box27034_9_gram313_run0 0 0 0 6 (138420428953118) false = box27034_9_gram313_left := by decide +kernel

private def box27034_9_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram313_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram313_right : Option (Grid 12) := box27034_9_gram313_rightRows.map Grid.ofRows
private theorem box27034_9_gram313_right_eq : splitChild? row27034Orientation.signs box27034_9_gram313_run0 0 0 0 6 (138420428953118) true = box27034_9_gram313_right := by decide +kernel

private def box27034_9_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram313_left.bind (run row27034Orientation.signs 15 0xb0545463b04365b150b161b0b460b1606140b130b064b463614363406310))).map Grid.toRows)
private def box27034_9_gram314_run0 : Option (Grid 12) := box27034_9_gram314_run0Rows.map Grid.ofRows
private theorem box27034_9_gram314_run0_eq : (box27034_9_gram313_left.bind (run row27034Orientation.signs 15 0xb0545463b04365b150b161b0b460b1606140b130b064b463614363406310)) = box27034_9_gram314_run0 := by decide +kernel

private theorem box27034_9_gram314_run : box27034_9_gram313_left.bind (run row27034Orientation.signs 15 0xb0545463b04365b150b161b0b460b1606140b130b064b463614363406310) = box27034_9_gram314_run0 :=
  box27034_9_gram314_run0_eq

def box27034_9_gram314 : Tree 12 := .close 15 0xb0545463b04365b150b161b0b460b1606140b130b064b463614363406310
private theorem box27034_9_gram314_checked : box27034_9_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram313_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram314_run (by decide +kernel)

private def box27034_9_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram313_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_9_gram315_run0 : Option (Grid 12) := box27034_9_gram315_run0Rows.map Grid.ofRows
private theorem box27034_9_gram315_run0_eq : (box27034_9_gram313_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120)) = box27034_9_gram315_run0 := by decide +kernel

private theorem box27034_9_gram315_run : box27034_9_gram313_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120) = box27034_9_gram315_run0 :=
  box27034_9_gram315_run0_eq

def box27034_9_gram315 : Tree 12 := .close 11 0x64204296926464b042b0b460b46363406310b2606120
private theorem box27034_9_gram315_checked : box27034_9_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram313_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram315_run (by decide +kernel)

def box27034_9_gram313 : Tree 12 := .split 2 0xb430b310 0 6 (138420428953118) box27034_9_gram314 box27034_9_gram315
private theorem box27034_9_gram313_checked : box27034_9_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram309_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram313_run box27034_9_gram313_left_eq box27034_9_gram313_right_eq box27034_9_gram314_checked box27034_9_gram315_checked

def box27034_9_gram309 : Tree 12 := .split 0 0x0 0 11 (43000918258515) box27034_9_gram310 box27034_9_gram313
private theorem box27034_9_gram309_checked : box27034_9_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram301_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram309_run box27034_9_gram309_left_eq box27034_9_gram309_right_eq box27034_9_gram310_checked box27034_9_gram313_checked

def box27034_9_gram301 : Tree 12 := .split 0 0x0 4 6 (-69358615698396) box27034_9_gram302 box27034_9_gram309
private theorem box27034_9_gram301_checked : box27034_9_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram300_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram301_run box27034_9_gram301_left_eq box27034_9_gram301_right_eq box27034_9_gram302_checked box27034_9_gram309_checked

private def box27034_9_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram300_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_9_gram316_run0 : Option (Grid 12) := box27034_9_gram316_run0Rows.map Grid.ofRows
private theorem box27034_9_gram316_run0_eq : (box27034_9_gram300_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_9_gram316_run0 := by decide +kernel

private theorem box27034_9_gram316_run : box27034_9_gram300_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_9_gram316_run0 :=
  box27034_9_gram316_run0_eq

private def box27034_9_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram316_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram316_left : Option (Grid 12) := box27034_9_gram316_leftRows.map Grid.ofRows
private theorem box27034_9_gram316_left_eq : splitChild? row27034Orientation.signs box27034_9_gram316_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram316_left := by decide +kernel

private def box27034_9_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram316_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram316_right : Option (Grid 12) := box27034_9_gram316_rightRows.map Grid.ofRows
private theorem box27034_9_gram316_right_eq : splitChild? row27034Orientation.signs box27034_9_gram316_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram316_right := by decide +kernel

private def box27034_9_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram316_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_9_gram317_run0 : Option (Grid 12) := box27034_9_gram317_run0Rows.map Grid.ofRows
private theorem box27034_9_gram317_run0_eq : (box27034_9_gram316_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_9_gram317_run0 := by decide +kernel

private theorem box27034_9_gram317_run : box27034_9_gram316_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_9_gram317_run0 :=
  box27034_9_gram317_run0_eq

private def box27034_9_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram317_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram317_left : Option (Grid 12) := box27034_9_gram317_leftRows.map Grid.ofRows
private theorem box27034_9_gram317_left_eq : splitChild? row27034Orientation.signs box27034_9_gram317_run0 0 0 0 6 (184461637789600) false = box27034_9_gram317_left := by decide +kernel

private def box27034_9_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram317_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram317_right : Option (Grid 12) := box27034_9_gram317_rightRows.map Grid.ofRows
private theorem box27034_9_gram317_right_eq : splitChild? row27034Orientation.signs box27034_9_gram317_run0 0 0 0 6 (184461637789600) true = box27034_9_gram317_right := by decide +kernel

private def box27034_9_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram317_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_9_gram318_run0 : Option (Grid 12) := box27034_9_gram318_run0Rows.map Grid.ofRows
private theorem box27034_9_gram318_run0_eq : (box27034_9_gram317_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_9_gram318_run0 := by decide +kernel

private theorem box27034_9_gram318_run : box27034_9_gram317_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_9_gram318_run0 :=
  box27034_9_gram318_run0_eq

private def box27034_9_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram318_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27034_9_gram318_left : Option (Grid 12) := box27034_9_gram318_leftRows.map Grid.ofRows
private theorem box27034_9_gram318_left_eq : splitChild? row27034Orientation.signs box27034_9_gram318_run0 0 0 4 6 (-92379220116637) false = box27034_9_gram318_left := by decide +kernel

private def box27034_9_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram318_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27034_9_gram318_right : Option (Grid 12) := box27034_9_gram318_rightRows.map Grid.ofRows
private theorem box27034_9_gram318_right_eq : splitChild? row27034Orientation.signs box27034_9_gram318_run0 0 0 4 6 (-92379220116637) true = box27034_9_gram318_right := by decide +kernel

private def box27034_9_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram318_left.bind (run row27034Orientation.signs 4 0x6240429692644260))).map Grid.toRows)
private def box27034_9_gram319_run0 : Option (Grid 12) := box27034_9_gram319_run0Rows.map Grid.ofRows
private theorem box27034_9_gram319_run0_eq : (box27034_9_gram318_left.bind (run row27034Orientation.signs 4 0x6240429692644260)) = box27034_9_gram319_run0 := by decide +kernel

private theorem box27034_9_gram319_run : box27034_9_gram318_left.bind (run row27034Orientation.signs 4 0x6240429692644260) = box27034_9_gram319_run0 :=
  box27034_9_gram319_run0_eq

def box27034_9_gram319 : Tree 12 := .close 4 0x6240429692644260
private theorem box27034_9_gram319_checked : box27034_9_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram318_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram319_run (by decide +kernel)

private def box27034_9_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram318_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_9_gram320_run0 : Option (Grid 12) := box27034_9_gram320_run0Rows.map Grid.ofRows
private theorem box27034_9_gram320_run0_eq : (box27034_9_gram318_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_9_gram320_run0 := by decide +kernel

private theorem box27034_9_gram320_run : box27034_9_gram318_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_9_gram320_run0 :=
  box27034_9_gram320_run0_eq

def box27034_9_gram320 : Tree 12 := .close 3 0x429692644260
private theorem box27034_9_gram320_checked : box27034_9_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram318_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram320_run (by decide +kernel)

def box27034_9_gram318 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-92379220116637) box27034_9_gram319 box27034_9_gram320
private theorem box27034_9_gram318_checked : box27034_9_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram317_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram318_run box27034_9_gram318_left_eq box27034_9_gram318_right_eq box27034_9_gram319_checked box27034_9_gram320_checked

private def box27034_9_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram317_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120))).map Grid.toRows)
private def box27034_9_gram321_run0 : Option (Grid 12) := box27034_9_gram321_run0Rows.map Grid.ofRows
private theorem box27034_9_gram321_run0_eq : (box27034_9_gram317_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120)) = box27034_9_gram321_run0 := by decide +kernel

private theorem box27034_9_gram321_run : box27034_9_gram317_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120) = box27034_9_gram321_run0 :=
  box27034_9_gram321_run0_eq

def box27034_9_gram321 : Tree 12 := .close 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120
private theorem box27034_9_gram321_checked : box27034_9_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram317_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram321_run (by decide +kernel)

def box27034_9_gram317 : Tree 12 := .split 1 0x4296 0 6 (184461637789600) box27034_9_gram318 box27034_9_gram321
private theorem box27034_9_gram317_checked : box27034_9_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram316_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram317_run box27034_9_gram317_left_eq box27034_9_gram317_right_eq box27034_9_gram318_checked box27034_9_gram321_checked

private theorem box27034_9_gram322_run : box27034_9_gram316_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram316_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram316_right

private def box27034_9_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram316_right 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram322_left : Option (Grid 12) := box27034_9_gram322_leftRows.map Grid.ofRows
private theorem box27034_9_gram322_left_eq : splitChild? row27034Orientation.signs box27034_9_gram316_right 0 0 0 6 (184461637789600) false = box27034_9_gram322_left := by decide +kernel

private def box27034_9_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram316_right 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram322_right : Option (Grid 12) := box27034_9_gram322_rightRows.map Grid.ofRows
private theorem box27034_9_gram322_right_eq : splitChild? row27034Orientation.signs box27034_9_gram316_right 0 0 0 6 (184461637789600) true = box27034_9_gram322_right := by decide +kernel

private def box27034_9_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram322_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_9_gram323_run0 : Option (Grid 12) := box27034_9_gram323_run0Rows.map Grid.ofRows
private theorem box27034_9_gram323_run0_eq : (box27034_9_gram322_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_9_gram323_run0 := by decide +kernel

private theorem box27034_9_gram323_run : box27034_9_gram322_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_9_gram323_run0 :=
  box27034_9_gram323_run0_eq

private def box27034_9_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram323_run0 0 0 4 6 (-46338011280155) false).map Grid.toRows)
private def box27034_9_gram323_left : Option (Grid 12) := box27034_9_gram323_leftRows.map Grid.ofRows
private theorem box27034_9_gram323_left_eq : splitChild? row27034Orientation.signs box27034_9_gram323_run0 0 0 4 6 (-46338011280155) false = box27034_9_gram323_left := by decide +kernel

private def box27034_9_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram323_run0 0 0 4 6 (-46338011280155) true).map Grid.toRows)
private def box27034_9_gram323_right : Option (Grid 12) := box27034_9_gram323_rightRows.map Grid.ofRows
private theorem box27034_9_gram323_right_eq : splitChild? row27034Orientation.signs box27034_9_gram323_run0 0 0 4 6 (-46338011280155) true = box27034_9_gram323_right := by decide +kernel

private def box27034_9_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram323_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_9_gram324_run0 : Option (Grid 12) := box27034_9_gram324_run0Rows.map Grid.ofRows
private theorem box27034_9_gram324_run0_eq : (box27034_9_gram323_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_9_gram324_run0 := by decide +kernel

private theorem box27034_9_gram324_run : box27034_9_gram323_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_9_gram324_run0 :=
  box27034_9_gram324_run0_eq

def box27034_9_gram324 : Tree 12 := .close 3 0x429692644260
private theorem box27034_9_gram324_checked : box27034_9_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram323_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram324_run (by decide +kernel)

private def box27034_9_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram323_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_9_gram325_run0 : Option (Grid 12) := box27034_9_gram325_run0Rows.map Grid.ofRows
private theorem box27034_9_gram325_run0_eq : (box27034_9_gram323_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_9_gram325_run0 := by decide +kernel

private theorem box27034_9_gram325_run : box27034_9_gram323_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_9_gram325_run0 :=
  box27034_9_gram325_run0_eq

def box27034_9_gram325 : Tree 12 := .close 2 0x64204296
private theorem box27034_9_gram325_checked : box27034_9_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram323_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram325_run (by decide +kernel)

def box27034_9_gram323 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-46338011280155) box27034_9_gram324 box27034_9_gram325
private theorem box27034_9_gram323_checked : box27034_9_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram322_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram323_run box27034_9_gram323_left_eq box27034_9_gram323_right_eq box27034_9_gram324_checked box27034_9_gram325_checked

private def box27034_9_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram322_right.bind (run row27034Orientation.signs 32 0x309493649064904360b29362906264b032b0b260b450b34063109364926460b2b062504154b042b0b460b26063406140b41060b2b06250b1b260b1606140b13060b2b062b2606120))).map Grid.toRows)
private def box27034_9_gram326_run0 : Option (Grid 12) := box27034_9_gram326_run0Rows.map Grid.ofRows
private theorem box27034_9_gram326_run0_eq : (box27034_9_gram322_right.bind (run row27034Orientation.signs 32 0x309493649064904360b29362906264b032b0b260b450b34063109364926460b2b062504154b042b0b460b26063406140b41060b2b06250b1b260b1606140b13060b2b062b2606120)) = box27034_9_gram326_run0 := by decide +kernel

private def box27034_9_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram326_run0.bind (run row27034Orientation.signs 4 0x3094936490649043))).map Grid.toRows)
private def box27034_9_gram326_run32 : Option (Grid 12) := box27034_9_gram326_run32Rows.map Grid.ofRows
private theorem box27034_9_gram326_run32_eq : (box27034_9_gram326_run0.bind (run row27034Orientation.signs 4 0x3094936490649043)) = box27034_9_gram326_run32 := by decide +kernel

private theorem box27034_9_gram326_run : box27034_9_gram322_right.bind (run row27034Orientation.signs 36 0x309493649064904360b29362906264b032b0b260b450b34063109364926460b2b062504154b042b0b460b26063406140b41060b2b06250b1b260b1606140b13060b2b062b2606120) = box27034_9_gram326_run32 :=
  run_from_eq row27034Orientation.signs 32 4 0x309493649064904360b29362906264b032b0b260b450b34063109364926460b2b062504154b042b0b460b26063406140b41060b2b06250b1b260b1606140b13060b2b062b2606120 box27034_9_gram326_run0_eq (box27034_9_gram326_run32_eq)

def box27034_9_gram326 : Tree 12 := .close 36 0x309493649064904360b29362906264b032b0b260b450b34063109364926460b2b062504154b042b0b460b26063406140b41060b2b06250b1b260b1606140b13060b2b062b2606120
private theorem box27034_9_gram326_checked : box27034_9_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram322_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram326_run (by decide +kernel)

def box27034_9_gram322 : Tree 12 := .split 0 0x0 0 6 (184461637789600) box27034_9_gram323 box27034_9_gram326
private theorem box27034_9_gram322_checked : box27034_9_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram316_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram322_run box27034_9_gram322_left_eq box27034_9_gram322_right_eq box27034_9_gram323_checked box27034_9_gram326_checked

def box27034_9_gram316 : Tree 12 := .split 1 0x6120 4 6 (-69358615698396) box27034_9_gram317 box27034_9_gram322
private theorem box27034_9_gram316_checked : box27034_9_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram300_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram316_run box27034_9_gram316_left_eq box27034_9_gram316_right_eq box27034_9_gram317_checked box27034_9_gram322_checked

def box27034_9_gram300 : Tree 12 := .split 0 0x0 0 6 (161441033371359) box27034_9_gram301 box27034_9_gram316
private theorem box27034_9_gram300_checked : box27034_9_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram299_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram300_run box27034_9_gram300_left_eq box27034_9_gram300_right_eq box27034_9_gram301_checked box27034_9_gram316_checked

private theorem box27034_9_gram327_run : box27034_9_gram299_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram299_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram299_right

private def box27034_9_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram299_right 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27034_9_gram327_left : Option (Grid 12) := box27034_9_gram327_leftRows.map Grid.ofRows
private theorem box27034_9_gram327_left_eq : splitChild? row27034Orientation.signs box27034_9_gram299_right 0 0 0 6 (161441033371359) false = box27034_9_gram327_left := by decide +kernel

private def box27034_9_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram299_right 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27034_9_gram327_right : Option (Grid 12) := box27034_9_gram327_rightRows.map Grid.ofRows
private theorem box27034_9_gram327_right_eq : splitChild? row27034Orientation.signs box27034_9_gram299_right 0 0 0 6 (161441033371359) true = box27034_9_gram327_right := by decide +kernel

private theorem box27034_9_gram328_run : box27034_9_gram327_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram327_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram327_left

private def box27034_9_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram327_left 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram328_left : Option (Grid 12) := box27034_9_gram328_leftRows.map Grid.ofRows
private theorem box27034_9_gram328_left_eq : splitChild? row27034Orientation.signs box27034_9_gram327_left 0 0 4 6 (-69358615698396) false = box27034_9_gram328_left := by decide +kernel

private def box27034_9_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram327_left 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram328_right : Option (Grid 12) := box27034_9_gram328_rightRows.map Grid.ofRows
private theorem box27034_9_gram328_right_eq : splitChild? row27034Orientation.signs box27034_9_gram327_left 0 0 4 6 (-69358615698396) true = box27034_9_gram328_right := by decide +kernel

private def box27034_9_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram328_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_9_gram329_run0 : Option (Grid 12) := box27034_9_gram329_run0Rows.map Grid.ofRows
private theorem box27034_9_gram329_run0_eq : (box27034_9_gram328_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_9_gram329_run0 := by decide +kernel

private theorem box27034_9_gram329_run : box27034_9_gram328_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_9_gram329_run0 :=
  box27034_9_gram329_run0_eq

private def box27034_9_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram329_run0 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram329_left : Option (Grid 12) := box27034_9_gram329_leftRows.map Grid.ofRows
private theorem box27034_9_gram329_left_eq : splitChild? row27034Orientation.signs box27034_9_gram329_run0 0 0 0 11 (89995582244037) false = box27034_9_gram329_left := by decide +kernel

private def box27034_9_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram329_run0 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram329_right : Option (Grid 12) := box27034_9_gram329_rightRows.map Grid.ofRows
private theorem box27034_9_gram329_right_eq : splitChild? row27034Orientation.signs box27034_9_gram329_run0 0 0 0 11 (89995582244037) true = box27034_9_gram329_right := by decide +kernel

private def box27034_9_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram329_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_9_gram330_run0 : Option (Grid 12) := box27034_9_gram330_run0Rows.map Grid.ofRows
private theorem box27034_9_gram330_run0_eq : (box27034_9_gram329_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_9_gram330_run0 := by decide +kernel

private theorem box27034_9_gram330_run : box27034_9_gram329_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_9_gram330_run0 :=
  box27034_9_gram330_run0_eq

private def box27034_9_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram330_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram330_left : Option (Grid 12) := box27034_9_gram330_leftRows.map Grid.ofRows
private theorem box27034_9_gram330_left_eq : splitChild? row27034Orientation.signs box27034_9_gram330_run0 0 0 0 6 (138420428953118) false = box27034_9_gram330_left := by decide +kernel

private def box27034_9_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram330_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram330_right : Option (Grid 12) := box27034_9_gram330_rightRows.map Grid.ofRows
private theorem box27034_9_gram330_right_eq : splitChild? row27034Orientation.signs box27034_9_gram330_run0 0 0 0 6 (138420428953118) true = box27034_9_gram330_right := by decide +kernel

private def box27034_9_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram330_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310))).map Grid.toRows)
private def box27034_9_gram331_run0 : Option (Grid 12) := box27034_9_gram331_run0Rows.map Grid.ofRows
private theorem box27034_9_gram331_run0_eq : (box27034_9_gram330_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310)) = box27034_9_gram331_run0 := by decide +kernel

private theorem box27034_9_gram331_run : box27034_9_gram330_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310) = box27034_9_gram331_run0 :=
  box27034_9_gram331_run0_eq

def box27034_9_gram331 : Tree 12 := .close 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310
private theorem box27034_9_gram331_checked : box27034_9_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram330_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram331_run (by decide +kernel)

private def box27034_9_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram330_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_9_gram332_run0 : Option (Grid 12) := box27034_9_gram332_run0Rows.map Grid.ofRows
private theorem box27034_9_gram332_run0_eq : (box27034_9_gram330_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120)) = box27034_9_gram332_run0 := by decide +kernel

private theorem box27034_9_gram332_run : box27034_9_gram330_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120) = box27034_9_gram332_run0 :=
  box27034_9_gram332_run0_eq

def box27034_9_gram332 : Tree 12 := .close 9 0x4296926442b0b460b46363406310b2606120
private theorem box27034_9_gram332_checked : box27034_9_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram330_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram332_run (by decide +kernel)

def box27034_9_gram330 : Tree 12 := .split 2 0xb430b310 0 6 (138420428953118) box27034_9_gram331 box27034_9_gram332
private theorem box27034_9_gram330_checked : box27034_9_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram329_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram330_run box27034_9_gram330_left_eq box27034_9_gram330_right_eq box27034_9_gram331_checked box27034_9_gram332_checked

private def box27034_9_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram329_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_9_gram333_run0 : Option (Grid 12) := box27034_9_gram333_run0Rows.map Grid.ofRows
private theorem box27034_9_gram333_run0_eq : (box27034_9_gram329_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_9_gram333_run0 := by decide +kernel

private theorem box27034_9_gram333_run : box27034_9_gram329_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_9_gram333_run0 :=
  box27034_9_gram333_run0_eq

private def box27034_9_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram333_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram333_left : Option (Grid 12) := box27034_9_gram333_leftRows.map Grid.ofRows
private theorem box27034_9_gram333_left_eq : splitChild? row27034Orientation.signs box27034_9_gram333_run0 0 0 0 6 (138420428953118) false = box27034_9_gram333_left := by decide +kernel

private def box27034_9_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram333_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram333_right : Option (Grid 12) := box27034_9_gram333_rightRows.map Grid.ofRows
private theorem box27034_9_gram333_right_eq : splitChild? row27034Orientation.signs box27034_9_gram333_run0 0 0 0 6 (138420428953118) true = box27034_9_gram333_right := by decide +kernel

private def box27034_9_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram333_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_9_gram334_run0 : Option (Grid 12) := box27034_9_gram334_run0Rows.map Grid.ofRows
private theorem box27034_9_gram334_run0_eq : (box27034_9_gram333_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_9_gram334_run0 := by decide +kernel

private theorem box27034_9_gram334_run : box27034_9_gram333_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_9_gram334_run0 :=
  box27034_9_gram334_run0_eq

def box27034_9_gram334 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_9_gram334_checked : box27034_9_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram333_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram334_run (by decide +kernel)

private def box27034_9_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram333_right.bind (run row27034Orientation.signs 11 0xb294b964926464b042b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_9_gram335_run0 : Option (Grid 12) := box27034_9_gram335_run0Rows.map Grid.ofRows
private theorem box27034_9_gram335_run0_eq : (box27034_9_gram333_right.bind (run row27034Orientation.signs 11 0xb294b964926464b042b0b460b46363406310b2606120)) = box27034_9_gram335_run0 := by decide +kernel

private theorem box27034_9_gram335_run : box27034_9_gram333_right.bind (run row27034Orientation.signs 11 0xb294b964926464b042b0b460b46363406310b2606120) = box27034_9_gram335_run0 :=
  box27034_9_gram335_run0_eq

def box27034_9_gram335 : Tree 12 := .close 11 0xb294b964926464b042b0b460b46363406310b2606120
private theorem box27034_9_gram335_checked : box27034_9_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram333_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram335_run (by decide +kernel)

def box27034_9_gram333 : Tree 12 := .split 2 0xb430b310 0 6 (138420428953118) box27034_9_gram334 box27034_9_gram335
private theorem box27034_9_gram333_checked : box27034_9_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram329_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram333_run box27034_9_gram333_left_eq box27034_9_gram333_right_eq box27034_9_gram334_checked box27034_9_gram335_checked

def box27034_9_gram329 : Tree 12 := .split 1 0x6140 0 11 (89995582244037) box27034_9_gram330 box27034_9_gram333
private theorem box27034_9_gram329_checked : box27034_9_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram329_run box27034_9_gram329_left_eq box27034_9_gram329_right_eq box27034_9_gram330_checked box27034_9_gram333_checked

private theorem box27034_9_gram336_run : box27034_9_gram328_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram328_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram328_right

private def box27034_9_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram328_right 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram336_left : Option (Grid 12) := box27034_9_gram336_leftRows.map Grid.ofRows
private theorem box27034_9_gram336_left_eq : splitChild? row27034Orientation.signs box27034_9_gram328_right 0 0 0 11 (89995582244037) false = box27034_9_gram336_left := by decide +kernel

private def box27034_9_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram328_right 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram336_right : Option (Grid 12) := box27034_9_gram336_rightRows.map Grid.ofRows
private theorem box27034_9_gram336_right_eq : splitChild? row27034Orientation.signs box27034_9_gram328_right 0 0 0 11 (89995582244037) true = box27034_9_gram336_right := by decide +kernel

private def box27034_9_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram336_left.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_9_gram337_run0 : Option (Grid 12) := box27034_9_gram337_run0Rows.map Grid.ofRows
private theorem box27034_9_gram337_run0_eq : (box27034_9_gram336_left.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310)) = box27034_9_gram337_run0 := by decide +kernel

private theorem box27034_9_gram337_run : box27034_9_gram336_left.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310) = box27034_9_gram337_run0 :=
  box27034_9_gram337_run0_eq

private def box27034_9_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram337_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27034_9_gram337_left : Option (Grid 12) := box27034_9_gram337_leftRows.map Grid.ofRows
private theorem box27034_9_gram337_left_eq : splitChild? row27034Orientation.signs box27034_9_gram337_run0 0 0 0 6 (138420428953118) false = box27034_9_gram337_left := by decide +kernel

private def box27034_9_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram337_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27034_9_gram337_right : Option (Grid 12) := box27034_9_gram337_rightRows.map Grid.ofRows
private theorem box27034_9_gram337_right_eq : splitChild? row27034Orientation.signs box27034_9_gram337_run0 0 0 0 6 (138420428953118) true = box27034_9_gram337_right := by decide +kernel

private def box27034_9_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram337_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_9_gram338_run0 : Option (Grid 12) := box27034_9_gram338_run0Rows.map Grid.ofRows
private theorem box27034_9_gram338_run0_eq : (box27034_9_gram337_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_9_gram338_run0 := by decide +kernel

private theorem box27034_9_gram338_run : box27034_9_gram337_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_9_gram338_run0 :=
  box27034_9_gram338_run0_eq

def box27034_9_gram338 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_9_gram338_checked : box27034_9_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram337_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram338_run (by decide +kernel)

private def box27034_9_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram337_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_9_gram339_run0 : Option (Grid 12) := box27034_9_gram339_run0Rows.map Grid.ofRows
private theorem box27034_9_gram339_run0_eq : (box27034_9_gram337_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_9_gram339_run0 := by decide +kernel

private theorem box27034_9_gram339_run : box27034_9_gram337_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_9_gram339_run0 :=
  box27034_9_gram339_run0_eq

def box27034_9_gram339 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_9_gram339_checked : box27034_9_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram337_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram339_run (by decide +kernel)

def box27034_9_gram337 : Tree 12 := .split 8 0x6320321021b0b260b430b130b410b310 0 6 (138420428953118) box27034_9_gram338 box27034_9_gram339
private theorem box27034_9_gram337_checked : box27034_9_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram336_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram337_run box27034_9_gram337_left_eq box27034_9_gram337_right_eq box27034_9_gram338_checked box27034_9_gram339_checked

private def box27034_9_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram336_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_9_gram340_run0 : Option (Grid 12) := box27034_9_gram340_run0Rows.map Grid.ofRows
private theorem box27034_9_gram340_run0_eq : (box27034_9_gram336_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130)) = box27034_9_gram340_run0 := by decide +kernel

private theorem box27034_9_gram340_run : box27034_9_gram336_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130) = box27034_9_gram340_run0 :=
  box27034_9_gram340_run0_eq

def box27034_9_gram340 : Tree 12 := .close 8 0x6420421042b621b0b460b260b430b130
private theorem box27034_9_gram340_checked : box27034_9_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram336_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram340_run (by decide +kernel)

def box27034_9_gram336 : Tree 12 := .split 0 0x0 0 11 (89995582244037) box27034_9_gram337 box27034_9_gram340
private theorem box27034_9_gram336_checked : box27034_9_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram328_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram336_run box27034_9_gram336_left_eq box27034_9_gram336_right_eq box27034_9_gram337_checked box27034_9_gram340_checked

def box27034_9_gram328 : Tree 12 := .split 0 0x0 4 6 (-69358615698396) box27034_9_gram329 box27034_9_gram336
private theorem box27034_9_gram328_checked : box27034_9_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram327_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram328_run box27034_9_gram328_left_eq box27034_9_gram328_right_eq box27034_9_gram329_checked box27034_9_gram336_checked

private def box27034_9_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram327_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_9_gram341_run0 : Option (Grid 12) := box27034_9_gram341_run0Rows.map Grid.ofRows
private theorem box27034_9_gram341_run0_eq : (box27034_9_gram327_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_9_gram341_run0 := by decide +kernel

private theorem box27034_9_gram341_run : box27034_9_gram327_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_9_gram341_run0 :=
  box27034_9_gram341_run0_eq

private def box27034_9_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram341_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram341_left : Option (Grid 12) := box27034_9_gram341_leftRows.map Grid.ofRows
private theorem box27034_9_gram341_left_eq : splitChild? row27034Orientation.signs box27034_9_gram341_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram341_left := by decide +kernel

private def box27034_9_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram341_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram341_right : Option (Grid 12) := box27034_9_gram341_rightRows.map Grid.ofRows
private theorem box27034_9_gram341_right_eq : splitChild? row27034Orientation.signs box27034_9_gram341_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram341_right := by decide +kernel

private def box27034_9_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram341_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_9_gram342_run0 : Option (Grid 12) := box27034_9_gram342_run0Rows.map Grid.ofRows
private theorem box27034_9_gram342_run0_eq : (box27034_9_gram341_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_9_gram342_run0 := by decide +kernel

private theorem box27034_9_gram342_run : box27034_9_gram341_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_9_gram342_run0 :=
  box27034_9_gram342_run0_eq

private def box27034_9_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram342_run0 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram342_left : Option (Grid 12) := box27034_9_gram342_leftRows.map Grid.ofRows
private theorem box27034_9_gram342_left_eq : splitChild? row27034Orientation.signs box27034_9_gram342_run0 0 0 0 11 (89995582244037) false = box27034_9_gram342_left := by decide +kernel

private def box27034_9_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram342_run0 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram342_right : Option (Grid 12) := box27034_9_gram342_rightRows.map Grid.ofRows
private theorem box27034_9_gram342_right_eq : splitChild? row27034Orientation.signs box27034_9_gram342_run0 0 0 0 11 (89995582244037) true = box27034_9_gram342_right := by decide +kernel

private def box27034_9_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram342_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130))).map Grid.toRows)
private def box27034_9_gram343_run0 : Option (Grid 12) := box27034_9_gram343_run0Rows.map Grid.ofRows
private theorem box27034_9_gram343_run0_eq : (box27034_9_gram342_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130)) = box27034_9_gram343_run0 := by decide +kernel

private theorem box27034_9_gram343_run : box27034_9_gram342_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130) = box27034_9_gram343_run0 :=
  box27034_9_gram343_run0_eq

private def box27034_9_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram343_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram343_left : Option (Grid 12) := box27034_9_gram343_leftRows.map Grid.ofRows
private theorem box27034_9_gram343_left_eq : splitChild? row27034Orientation.signs box27034_9_gram343_run0 0 0 0 6 (184461637789600) false = box27034_9_gram343_left := by decide +kernel

private def box27034_9_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram343_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram343_right : Option (Grid 12) := box27034_9_gram343_rightRows.map Grid.ofRows
private theorem box27034_9_gram343_right_eq : splitChild? row27034Orientation.signs box27034_9_gram343_run0 0 0 0 6 (184461637789600) true = box27034_9_gram343_right := by decide +kernel

private def box27034_9_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram343_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b3109364b260b160634061406310))).map Grid.toRows)
private def box27034_9_gram344_run0 : Option (Grid 12) := box27034_9_gram344_run0Rows.map Grid.ofRows
private theorem box27034_9_gram344_run0_eq : (box27034_9_gram343_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b3109364b260b160634061406310)) = box27034_9_gram344_run0 := by decide +kernel

private theorem box27034_9_gram344_run : box27034_9_gram343_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b3109364b260b160634061406310) = box27034_9_gram344_run0 :=
  box27034_9_gram344_run0_eq

def box27034_9_gram344 : Tree 12 := .close 13 0x429692b3b96342b0b460b410b3109364b260b160634061406310
private theorem box27034_9_gram344_checked : box27034_9_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram343_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram344_run (by decide +kernel)

private def box27034_9_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram343_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120))).map Grid.toRows)
private def box27034_9_gram345_run0 : Option (Grid 12) := box27034_9_gram345_run0Rows.map Grid.ofRows
private theorem box27034_9_gram345_run0_eq : (box27034_9_gram343_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120)) = box27034_9_gram345_run0 := by decide +kernel

private theorem box27034_9_gram345_run : box27034_9_gram343_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120) = box27034_9_gram345_run0 :=
  box27034_9_gram345_run0_eq

private def box27034_9_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram345_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27034_9_gram345_left : Option (Grid 12) := box27034_9_gram345_leftRows.map Grid.ofRows
private theorem box27034_9_gram345_left_eq : splitChild? row27034Orientation.signs box27034_9_gram345_run0 0 0 4 6 (-92379220116637) false = box27034_9_gram345_left := by decide +kernel

private def box27034_9_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram345_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27034_9_gram345_right : Option (Grid 12) := box27034_9_gram345_rightRows.map Grid.ofRows
private theorem box27034_9_gram345_right_eq : splitChild? row27034Orientation.signs box27034_9_gram345_run0 0 0 4 6 (-92379220116637) true = box27034_9_gram345_right := by decide +kernel

private def box27034_9_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram345_left.bind (run row27034Orientation.signs 9 0x624042969231321093649164426021606140))).map Grid.toRows)
private def box27034_9_gram346_run0 : Option (Grid 12) := box27034_9_gram346_run0Rows.map Grid.ofRows
private theorem box27034_9_gram346_run0_eq : (box27034_9_gram345_left.bind (run row27034Orientation.signs 9 0x624042969231321093649164426021606140)) = box27034_9_gram346_run0 := by decide +kernel

private theorem box27034_9_gram346_run : box27034_9_gram345_left.bind (run row27034Orientation.signs 9 0x624042969231321093649164426021606140) = box27034_9_gram346_run0 :=
  box27034_9_gram346_run0_eq

def box27034_9_gram346 : Tree 12 := .close 9 0x624042969231321093649164426021606140
private theorem box27034_9_gram346_checked : box27034_9_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram345_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram346_run (by decide +kernel)

private def box27034_9_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram345_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_9_gram347_run0 : Option (Grid 12) := box27034_9_gram347_run0Rows.map Grid.ofRows
private theorem box27034_9_gram347_run0_eq : (box27034_9_gram345_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_9_gram347_run0 := by decide +kernel

private theorem box27034_9_gram347_run : box27034_9_gram345_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_9_gram347_run0 :=
  box27034_9_gram347_run0_eq

def box27034_9_gram347 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_9_gram347_checked : box27034_9_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram345_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram347_run (by decide +kernel)

def box27034_9_gram345 : Tree 12 := .split 5 0x631060b2b26061406120 4 6 (-92379220116637) box27034_9_gram346 box27034_9_gram347
private theorem box27034_9_gram345_checked : box27034_9_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram343_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram345_run box27034_9_gram345_left_eq box27034_9_gram345_right_eq box27034_9_gram346_checked box27034_9_gram347_checked

def box27034_9_gram343 : Tree 12 := .split 6 0x42314210321021b0b260b130 0 6 (184461637789600) box27034_9_gram344 box27034_9_gram345
private theorem box27034_9_gram343_checked : box27034_9_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram342_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram343_run box27034_9_gram343_left_eq box27034_9_gram343_right_eq box27034_9_gram344_checked box27034_9_gram345_checked

private def box27034_9_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram342_right.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_9_gram348_run0 : Option (Grid 12) := box27034_9_gram348_run0Rows.map Grid.ofRows
private theorem box27034_9_gram348_run0_eq : (box27034_9_gram342_right.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_9_gram348_run0 := by decide +kernel

private theorem box27034_9_gram348_run : box27034_9_gram342_right.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_9_gram348_run0 :=
  box27034_9_gram348_run0_eq

private def box27034_9_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram348_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram348_left : Option (Grid 12) := box27034_9_gram348_leftRows.map Grid.ofRows
private theorem box27034_9_gram348_left_eq : splitChild? row27034Orientation.signs box27034_9_gram348_run0 0 0 0 6 (184461637789600) false = box27034_9_gram348_left := by decide +kernel

private def box27034_9_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram348_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram348_right : Option (Grid 12) := box27034_9_gram348_rightRows.map Grid.ofRows
private theorem box27034_9_gram348_right_eq : splitChild? row27034Orientation.signs box27034_9_gram348_run0 0 0 0 6 (184461637789600) true = box27034_9_gram348_right := by decide +kernel

private def box27034_9_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram348_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b460b410b31032109364b463b160634061406310))).map Grid.toRows)
private def box27034_9_gram349_run0 : Option (Grid 12) := box27034_9_gram349_run0Rows.map Grid.ofRows
private theorem box27034_9_gram349_run0_eq : (box27034_9_gram348_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b460b410b31032109364b463b160634061406310)) = box27034_9_gram349_run0 := by decide +kernel

private theorem box27034_9_gram349_run : box27034_9_gram348_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b460b410b31032109364b463b160634061406310) = box27034_9_gram349_run0 :=
  box27034_9_gram349_run0_eq

def box27034_9_gram349 : Tree 12 := .close 14 0x429692b3b96342b0b460b410b31032109364b463b160634061406310
private theorem box27034_9_gram349_checked : box27034_9_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram348_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram349_run (by decide +kernel)

private def box27034_9_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram348_right.bind (run row27034Orientation.signs 9 0x4231b310321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_9_gram350_run0 : Option (Grid 12) := box27034_9_gram350_run0Rows.map Grid.ofRows
private theorem box27034_9_gram350_run0_eq : (box27034_9_gram348_right.bind (run row27034Orientation.signs 9 0x4231b310321021b0b1206310b26061406120)) = box27034_9_gram350_run0 := by decide +kernel

private theorem box27034_9_gram350_run : box27034_9_gram348_right.bind (run row27034Orientation.signs 9 0x4231b310321021b0b1206310b26061406120) = box27034_9_gram350_run0 :=
  box27034_9_gram350_run0_eq

private def box27034_9_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram350_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27034_9_gram350_left : Option (Grid 12) := box27034_9_gram350_leftRows.map Grid.ofRows
private theorem box27034_9_gram350_left_eq : splitChild? row27034Orientation.signs box27034_9_gram350_run0 0 0 4 6 (-92379220116637) false = box27034_9_gram350_left := by decide +kernel

private def box27034_9_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram350_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27034_9_gram350_right : Option (Grid 12) := box27034_9_gram350_rightRows.map Grid.ofRows
private theorem box27034_9_gram350_right_eq : splitChild? row27034Orientation.signs box27034_9_gram350_run0 0 0 4 6 (-92379220116637) true = box27034_9_gram350_right := by decide +kernel

private def box27034_9_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram350_left.bind (run row27034Orientation.signs 5 0x6240429692b393646340))).map Grid.toRows)
private def box27034_9_gram351_run0 : Option (Grid 12) := box27034_9_gram351_run0Rows.map Grid.ofRows
private theorem box27034_9_gram351_run0_eq : (box27034_9_gram350_left.bind (run row27034Orientation.signs 5 0x6240429692b393646340)) = box27034_9_gram351_run0 := by decide +kernel

private theorem box27034_9_gram351_run : box27034_9_gram350_left.bind (run row27034Orientation.signs 5 0x6240429692b393646340) = box27034_9_gram351_run0 :=
  box27034_9_gram351_run0_eq

def box27034_9_gram351 : Tree 12 := .close 5 0x6240429692b393646340
private theorem box27034_9_gram351_checked : box27034_9_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram350_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram351_run (by decide +kernel)

private def box27034_9_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram350_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_9_gram352_run0 : Option (Grid 12) := box27034_9_gram352_run0Rows.map Grid.ofRows
private theorem box27034_9_gram352_run0_eq : (box27034_9_gram350_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_9_gram352_run0 := by decide +kernel

private theorem box27034_9_gram352_run : box27034_9_gram350_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_9_gram352_run0 :=
  box27034_9_gram352_run0_eq

def box27034_9_gram352 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_9_gram352_checked : box27034_9_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram350_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram352_run (by decide +kernel)

def box27034_9_gram350 : Tree 12 := .split 9 0x4231b310321021b0b1206310b26061406120 4 6 (-92379220116637) box27034_9_gram351 box27034_9_gram352
private theorem box27034_9_gram350_checked : box27034_9_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram348_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram350_run box27034_9_gram350_left_eq box27034_9_gram350_right_eq box27034_9_gram351_checked box27034_9_gram352_checked

def box27034_9_gram348 : Tree 12 := .split 3 0x421021b0b260 0 6 (184461637789600) box27034_9_gram349 box27034_9_gram350
private theorem box27034_9_gram348_checked : box27034_9_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram342_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram348_run box27034_9_gram348_left_eq box27034_9_gram348_right_eq box27034_9_gram349_checked box27034_9_gram350_checked

def box27034_9_gram342 : Tree 12 := .split 1 0x6140 0 11 (89995582244037) box27034_9_gram343 box27034_9_gram348
private theorem box27034_9_gram342_checked : box27034_9_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram341_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram342_run box27034_9_gram342_left_eq box27034_9_gram342_right_eq box27034_9_gram343_checked box27034_9_gram348_checked

private theorem box27034_9_gram353_run : box27034_9_gram341_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram341_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram341_right

private def box27034_9_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram341_right 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram353_left : Option (Grid 12) := box27034_9_gram353_leftRows.map Grid.ofRows
private theorem box27034_9_gram353_left_eq : splitChild? row27034Orientation.signs box27034_9_gram341_right 0 0 0 11 (89995582244037) false = box27034_9_gram353_left := by decide +kernel

private def box27034_9_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram341_right 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram353_right : Option (Grid 12) := box27034_9_gram353_rightRows.map Grid.ofRows
private theorem box27034_9_gram353_right_eq : splitChild? row27034Orientation.signs box27034_9_gram341_right 0 0 0 11 (89995582244037) true = box27034_9_gram353_right := by decide +kernel

private def box27034_9_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram353_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_9_gram354_run0 : Option (Grid 12) := box27034_9_gram354_run0Rows.map Grid.ofRows
private theorem box27034_9_gram354_run0_eq : (box27034_9_gram353_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_9_gram354_run0 := by decide +kernel

private theorem box27034_9_gram354_run : box27034_9_gram353_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_9_gram354_run0 :=
  box27034_9_gram354_run0_eq

private def box27034_9_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram354_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram354_left : Option (Grid 12) := box27034_9_gram354_leftRows.map Grid.ofRows
private theorem box27034_9_gram354_left_eq : splitChild? row27034Orientation.signs box27034_9_gram354_run0 0 0 0 6 (184461637789600) false = box27034_9_gram354_left := by decide +kernel

private def box27034_9_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram354_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram354_right : Option (Grid 12) := box27034_9_gram354_rightRows.map Grid.ofRows
private theorem box27034_9_gram354_right_eq : splitChild? row27034Orientation.signs box27034_9_gram354_run0 0 0 0 6 (184461637789600) true = box27034_9_gram354_right := by decide +kernel

private def box27034_9_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram354_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_9_gram355_run0 : Option (Grid 12) := box27034_9_gram355_run0Rows.map Grid.ofRows
private theorem box27034_9_gram355_run0_eq : (box27034_9_gram354_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_9_gram355_run0 := by decide +kernel

private theorem box27034_9_gram355_run : box27034_9_gram354_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_9_gram355_run0 :=
  box27034_9_gram355_run0_eq

def box27034_9_gram355 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_9_gram355_checked : box27034_9_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram354_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram355_run (by decide +kernel)

private def box27034_9_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram354_right.bind (run row27034Orientation.signs 6 0x42b0b260b410b16061406120))).map Grid.toRows)
private def box27034_9_gram356_run0 : Option (Grid 12) := box27034_9_gram356_run0Rows.map Grid.ofRows
private theorem box27034_9_gram356_run0_eq : (box27034_9_gram354_right.bind (run row27034Orientation.signs 6 0x42b0b260b410b16061406120)) = box27034_9_gram356_run0 := by decide +kernel

private theorem box27034_9_gram356_run : box27034_9_gram354_right.bind (run row27034Orientation.signs 6 0x42b0b260b410b16061406120) = box27034_9_gram356_run0 :=
  box27034_9_gram356_run0_eq

private def box27034_9_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram356_run0 0 0 4 6 (-46338011280155) false).map Grid.toRows)
private def box27034_9_gram356_left : Option (Grid 12) := box27034_9_gram356_leftRows.map Grid.ofRows
private theorem box27034_9_gram356_left_eq : splitChild? row27034Orientation.signs box27034_9_gram356_run0 0 0 4 6 (-46338011280155) false = box27034_9_gram356_left := by decide +kernel

private def box27034_9_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram356_run0 0 0 4 6 (-46338011280155) true).map Grid.toRows)
private def box27034_9_gram356_right : Option (Grid 12) := box27034_9_gram356_rightRows.map Grid.ofRows
private theorem box27034_9_gram356_right_eq : splitChild? row27034Orientation.signs box27034_9_gram356_run0 0 0 4 6 (-46338011280155) true = box27034_9_gram356_right := by decide +kernel

private def box27034_9_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram356_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_9_gram357_run0 : Option (Grid 12) := box27034_9_gram357_run0Rows.map Grid.ofRows
private theorem box27034_9_gram357_run0_eq : (box27034_9_gram356_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_9_gram357_run0 := by decide +kernel

private theorem box27034_9_gram357_run : box27034_9_gram356_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_9_gram357_run0 :=
  box27034_9_gram357_run0_eq

def box27034_9_gram357 : Tree 12 := .close 2 0x42969264
private theorem box27034_9_gram357_checked : box27034_9_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram356_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram357_run (by decide +kernel)

private def box27034_9_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram356_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_9_gram358_run0 : Option (Grid 12) := box27034_9_gram358_run0Rows.map Grid.ofRows
private theorem box27034_9_gram358_run0_eq : (box27034_9_gram356_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_9_gram358_run0 := by decide +kernel

private theorem box27034_9_gram358_run : box27034_9_gram356_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_9_gram358_run0 :=
  box27034_9_gram358_run0_eq

def box27034_9_gram358 : Tree 12 := .close 2 0x64204296
private theorem box27034_9_gram358_checked : box27034_9_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram356_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram358_run (by decide +kernel)

def box27034_9_gram356 : Tree 12 := .split 6 0x42b0b260b410b16061406120 4 6 (-46338011280155) box27034_9_gram357 box27034_9_gram358
private theorem box27034_9_gram356_checked : box27034_9_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram354_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram356_run box27034_9_gram356_left_eq box27034_9_gram356_right_eq box27034_9_gram357_checked box27034_9_gram358_checked

def box27034_9_gram354 : Tree 12 := .split 2 0xb430b310 0 6 (184461637789600) box27034_9_gram355 box27034_9_gram356
private theorem box27034_9_gram354_checked : box27034_9_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram353_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram354_run box27034_9_gram354_left_eq box27034_9_gram354_right_eq box27034_9_gram355_checked box27034_9_gram356_checked

private def box27034_9_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram353_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430))).map Grid.toRows)
private def box27034_9_gram359_run0 : Option (Grid 12) := box27034_9_gram359_run0Rows.map Grid.ofRows
private theorem box27034_9_gram359_run0_eq : (box27034_9_gram353_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430)) = box27034_9_gram359_run0 := by decide +kernel

private theorem box27034_9_gram359_run : box27034_9_gram353_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430) = box27034_9_gram359_run0 :=
  box27034_9_gram359_run0_eq

private def box27034_9_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram359_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27034_9_gram359_left : Option (Grid 12) := box27034_9_gram359_leftRows.map Grid.ofRows
private theorem box27034_9_gram359_left_eq : splitChild? row27034Orientation.signs box27034_9_gram359_run0 0 0 0 6 (184461637789600) false = box27034_9_gram359_left := by decide +kernel

private def box27034_9_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram359_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27034_9_gram359_right : Option (Grid 12) := box27034_9_gram359_rightRows.map Grid.ofRows
private theorem box27034_9_gram359_right_eq : splitChild? row27034Orientation.signs box27034_9_gram359_run0 0 0 0 6 (184461637789600) true = box27034_9_gram359_right := by decide +kernel

private def box27034_9_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram359_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_9_gram360_run0 : Option (Grid 12) := box27034_9_gram360_run0Rows.map Grid.ofRows
private theorem box27034_9_gram360_run0_eq : (box27034_9_gram359_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_9_gram360_run0 := by decide +kernel

private theorem box27034_9_gram360_run : box27034_9_gram359_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_9_gram360_run0 :=
  box27034_9_gram360_run0_eq

def box27034_9_gram360 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_9_gram360_checked : box27034_9_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram360_run (by decide +kernel)

private def box27034_9_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram359_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_9_gram361_run0 : Option (Grid 12) := box27034_9_gram361_run0Rows.map Grid.ofRows
private theorem box27034_9_gram361_run0_eq : (box27034_9_gram359_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120)) = box27034_9_gram361_run0 := by decide +kernel

private theorem box27034_9_gram361_run : box27034_9_gram359_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120) = box27034_9_gram361_run0 :=
  box27034_9_gram361_run0_eq

def box27034_9_gram361 : Tree 12 := .close 9 0x4296926464b042b0b460b410b16061406120
private theorem box27034_9_gram361_checked : box27034_9_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram361_run (by decide +kernel)

def box27034_9_gram359 : Tree 12 := .split 4 0x421021b0b260b430 0 6 (184461637789600) box27034_9_gram360 box27034_9_gram361
private theorem box27034_9_gram359_checked : box27034_9_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram353_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram359_run box27034_9_gram359_left_eq box27034_9_gram359_right_eq box27034_9_gram360_checked box27034_9_gram361_checked

def box27034_9_gram353 : Tree 12 := .split 0 0x0 0 11 (89995582244037) box27034_9_gram354 box27034_9_gram359
private theorem box27034_9_gram353_checked : box27034_9_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram341_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram353_run box27034_9_gram353_left_eq box27034_9_gram353_right_eq box27034_9_gram354_checked box27034_9_gram359_checked

def box27034_9_gram341 : Tree 12 := .split 1 0x6120 4 6 (-69358615698396) box27034_9_gram342 box27034_9_gram353
private theorem box27034_9_gram341_checked : box27034_9_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram327_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram341_run box27034_9_gram341_left_eq box27034_9_gram341_right_eq box27034_9_gram342_checked box27034_9_gram353_checked

def box27034_9_gram327 : Tree 12 := .split 0 0x0 0 6 (161441033371359) box27034_9_gram328 box27034_9_gram341
private theorem box27034_9_gram327_checked : box27034_9_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram299_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram327_run box27034_9_gram327_left_eq box27034_9_gram327_right_eq box27034_9_gram328_checked box27034_9_gram341_checked

def box27034_9_gram299 : Tree 12 := .split 0 0x0 0 11 (66498250251276) box27034_9_gram300 box27034_9_gram327
theorem box27034_9_gram299_checked : box27034_9_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram219_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram299_run box27034_9_gram299_left_eq box27034_9_gram299_right_eq box27034_9_gram300_checked box27034_9_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
