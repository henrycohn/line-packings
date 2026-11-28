module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_2_gram7_run : box27034_2_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram1_right

private def box27034_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram1_right 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box27034_2_gram7_left : Option (Grid 12) := box27034_2_gram7_leftRows.map Grid.ofRows
private theorem box27034_2_gram7_left_eq : splitChild? row27034Orientation.signs box27034_2_gram1_right 0 0 4 6 (-110324860391599) false = box27034_2_gram7_left := by decide +kernel

private def box27034_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram1_right 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box27034_2_gram7_right : Option (Grid 12) := box27034_2_gram7_rightRows.map Grid.ofRows
private theorem box27034_2_gram7_right_eq : splitChild? row27034Orientation.signs box27034_2_gram1_right 0 0 4 6 (-110324860391599) true = box27034_2_gram7_right := by decide +kernel

private def box27034_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram7_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_2_gram8_run0 : Option (Grid 12) := box27034_2_gram8_run0Rows.map Grid.ofRows
private theorem box27034_2_gram8_run0_eq : (box27034_2_gram7_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_2_gram8_run0 := by decide +kernel

private theorem box27034_2_gram8_run : box27034_2_gram7_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_2_gram8_run0 :=
  box27034_2_gram8_run0_eq

private def box27034_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram8_run0 0 0 0 6 (84406824437179) false).map Grid.toRows)
private def box27034_2_gram8_left : Option (Grid 12) := box27034_2_gram8_leftRows.map Grid.ofRows
private theorem box27034_2_gram8_left_eq : splitChild? row27034Orientation.signs box27034_2_gram8_run0 0 0 0 6 (84406824437179) false = box27034_2_gram8_left := by decide +kernel

private def box27034_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram8_run0 0 0 0 6 (84406824437179) true).map Grid.toRows)
private def box27034_2_gram8_right : Option (Grid 12) := box27034_2_gram8_rightRows.map Grid.ofRows
private theorem box27034_2_gram8_right_eq : splitChild? row27034Orientation.signs box27034_2_gram8_run0 0 0 0 6 (84406824437179) true = box27034_2_gram8_right := by decide +kernel

private def box27034_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram8_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_2_gram9_run0 : Option (Grid 12) := box27034_2_gram9_run0Rows.map Grid.ofRows
private theorem box27034_2_gram9_run0_eq : (box27034_2_gram8_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_2_gram9_run0 := by decide +kernel

private theorem box27034_2_gram9_run : box27034_2_gram8_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_2_gram9_run0 :=
  box27034_2_gram9_run0_eq

private def box27034_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram9_run0 0 0 0 11 (-33573543856892) false).map Grid.toRows)
private def box27034_2_gram9_left : Option (Grid 12) := box27034_2_gram9_leftRows.map Grid.ofRows
private theorem box27034_2_gram9_left_eq : splitChild? row27034Orientation.signs box27034_2_gram9_run0 0 0 0 11 (-33573543856892) false = box27034_2_gram9_left := by decide +kernel

private def box27034_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram9_run0 0 0 0 11 (-33573543856892) true).map Grid.toRows)
private def box27034_2_gram9_right : Option (Grid 12) := box27034_2_gram9_rightRows.map Grid.ofRows
private theorem box27034_2_gram9_right_eq : splitChild? row27034Orientation.signs box27034_2_gram9_run0 0 0 0 11 (-33573543856892) true = box27034_2_gram9_right := by decide +kernel

private def box27034_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_2_gram10_run0 : Option (Grid 12) := box27034_2_gram10_run0Rows.map Grid.ofRows
private theorem box27034_2_gram10_run0_eq : (box27034_2_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_2_gram10_run0 := by decide +kernel

private theorem box27034_2_gram10_run : box27034_2_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_2_gram10_run0 :=
  box27034_2_gram10_run0_eq

private def box27034_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram10_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram10_left : Option (Grid 12) := box27034_2_gram10_leftRows.map Grid.ofRows
private theorem box27034_2_gram10_left_eq : splitChild? row27034Orientation.signs box27034_2_gram10_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram10_left := by decide +kernel

private def box27034_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram10_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram10_right : Option (Grid 12) := box27034_2_gram10_rightRows.map Grid.ofRows
private theorem box27034_2_gram10_right_eq : splitChild? row27034Orientation.signs box27034_2_gram10_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram10_right := by decide +kernel

private def box27034_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram10_left.bind (run row27034Orientation.signs 32 0xb09690b46094b084b960b94090b49083b964986486b161b0b140b41098b486b4b084b964b480843080b4843080b4843080b484b3b340b3109364b140b49663946140))).map Grid.toRows)
private def box27034_2_gram11_run0 : Option (Grid 12) := box27034_2_gram11_run0Rows.map Grid.ofRows
private theorem box27034_2_gram11_run0_eq : (box27034_2_gram10_left.bind (run row27034Orientation.signs 32 0xb09690b46094b084b960b94090b49083b964986486b161b0b140b41098b486b4b084b964b480843080b4843080b4843080b484b3b340b3109364b140b49663946140)) = box27034_2_gram11_run0 := by decide +kernel

private def box27034_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram11_run0.bind (run row27034Orientation.signs 1 0xb096))).map Grid.toRows)
private def box27034_2_gram11_run32 : Option (Grid 12) := box27034_2_gram11_run32Rows.map Grid.ofRows
private theorem box27034_2_gram11_run32_eq : (box27034_2_gram11_run0.bind (run row27034Orientation.signs 1 0xb096)) = box27034_2_gram11_run32 := by decide +kernel

private theorem box27034_2_gram11_run : box27034_2_gram10_left.bind (run row27034Orientation.signs 33 0xb09690b46094b084b960b94090b49083b964986486b161b0b140b41098b486b4b084b964b480843080b4843080b4843080b484b3b340b3109364b140b49663946140) = box27034_2_gram11_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0xb09690b46094b084b960b94090b49083b964986486b161b0b140b41098b486b4b084b964b480843080b4843080b4843080b484b3b340b3109364b140b49663946140 box27034_2_gram11_run0_eq (box27034_2_gram11_run32_eq)

def box27034_2_gram11 : Tree 12 := .close 33 0xb09690b46094b084b960b94090b49083b964986486b161b0b140b41098b486b4b084b964b480843080b4843080b4843080b484b3b340b3109364b140b49663946140
private theorem box27034_2_gram11_checked : box27034_2_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram11_run (by decide +kernel)

private def box27034_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram10_right.bind (run row27034Orientation.signs 2 0xb340b460))).map Grid.toRows)
private def box27034_2_gram12_run0 : Option (Grid 12) := box27034_2_gram12_run0Rows.map Grid.ofRows
private theorem box27034_2_gram12_run0_eq : (box27034_2_gram10_right.bind (run row27034Orientation.signs 2 0xb340b460)) = box27034_2_gram12_run0 := by decide +kernel

private theorem box27034_2_gram12_run : box27034_2_gram10_right.bind (run row27034Orientation.signs 2 0xb340b460) = box27034_2_gram12_run0 :=
  box27034_2_gram12_run0_eq

private def box27034_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram12_run0 0 0 0 6 (50080177180532) false).map Grid.toRows)
private def box27034_2_gram12_left : Option (Grid 12) := box27034_2_gram12_leftRows.map Grid.ofRows
private theorem box27034_2_gram12_left_eq : splitChild? row27034Orientation.signs box27034_2_gram12_run0 0 0 0 6 (50080177180532) false = box27034_2_gram12_left := by decide +kernel

private def box27034_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram12_run0 0 0 0 6 (50080177180532) true).map Grid.toRows)
private def box27034_2_gram12_right : Option (Grid 12) := box27034_2_gram12_rightRows.map Grid.ofRows
private theorem box27034_2_gram12_right_eq : splitChild? row27034Orientation.signs box27034_2_gram12_run0 0 0 0 6 (50080177180532) true = box27034_2_gram12_right := by decide +kernel

private def box27034_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram12_left.bind (run row27034Orientation.signs 16 0xb084804384b0b480843080b4843080b4843080b4843080b484b38061b4606140))).map Grid.toRows)
private def box27034_2_gram13_run0 : Option (Grid 12) := box27034_2_gram13_run0Rows.map Grid.ofRows
private theorem box27034_2_gram13_run0_eq : (box27034_2_gram12_left.bind (run row27034Orientation.signs 16 0xb084804384b0b480843080b4843080b4843080b4843080b484b38061b4606140)) = box27034_2_gram13_run0 := by decide +kernel

private theorem box27034_2_gram13_run : box27034_2_gram12_left.bind (run row27034Orientation.signs 16 0xb084804384b0b480843080b4843080b4843080b4843080b484b38061b4606140) = box27034_2_gram13_run0 :=
  box27034_2_gram13_run0_eq

def box27034_2_gram13 : Tree 12 := .close 16 0xb084804384b0b480843080b4843080b4843080b4843080b484b38061b4606140
private theorem box27034_2_gram13_checked : box27034_2_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram13_run (by decide +kernel)

private def box27034_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram12_right.bind (run row27034Orientation.signs 5 0x90439364426063406310))).map Grid.toRows)
private def box27034_2_gram14_run0 : Option (Grid 12) := box27034_2_gram14_run0Rows.map Grid.ofRows
private theorem box27034_2_gram14_run0_eq : (box27034_2_gram12_right.bind (run row27034Orientation.signs 5 0x90439364426063406310)) = box27034_2_gram14_run0 := by decide +kernel

private theorem box27034_2_gram14_run : box27034_2_gram12_right.bind (run row27034Orientation.signs 5 0x90439364426063406310) = box27034_2_gram14_run0 :=
  box27034_2_gram14_run0_eq

private def box27034_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram14_run0 0 0 0 11 (-57420517328513) false).map Grid.toRows)
private def box27034_2_gram14_left : Option (Grid 12) := box27034_2_gram14_leftRows.map Grid.ofRows
private theorem box27034_2_gram14_left_eq : splitChild? row27034Orientation.signs box27034_2_gram14_run0 0 0 0 11 (-57420517328513) false = box27034_2_gram14_left := by decide +kernel

private def box27034_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram14_run0 0 0 0 11 (-57420517328513) true).map Grid.toRows)
private def box27034_2_gram14_right : Option (Grid 12) := box27034_2_gram14_rightRows.map Grid.ofRows
private theorem box27034_2_gram14_right_eq : splitChild? row27034Orientation.signs box27034_2_gram14_run0 0 0 0 11 (-57420517328513) true = box27034_2_gram14_right := by decide +kernel

private def box27034_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram14_left.bind (run row27034Orientation.signs 24 0x84b1b48184b0b460b14084306420429680b484b3b4838043b34092b6b96484b3b4834260b340b48342b0b260b340b310))).map Grid.toRows)
private def box27034_2_gram15_run0 : Option (Grid 12) := box27034_2_gram15_run0Rows.map Grid.ofRows
private theorem box27034_2_gram15_run0_eq : (box27034_2_gram14_left.bind (run row27034Orientation.signs 24 0x84b1b48184b0b460b14084306420429680b484b3b4838043b34092b6b96484b3b4834260b340b48342b0b260b340b310)) = box27034_2_gram15_run0 := by decide +kernel

private theorem box27034_2_gram15_run : box27034_2_gram14_left.bind (run row27034Orientation.signs 24 0x84b1b48184b0b460b14084306420429680b484b3b4838043b34092b6b96484b3b4834260b340b48342b0b260b340b310) = box27034_2_gram15_run0 :=
  box27034_2_gram15_run0_eq

def box27034_2_gram15 : Tree 12 := .close 24 0x84b1b48184b0b460b14084306420429680b484b3b4838043b34092b6b96484b3b4834260b340b48342b0b260b340b310
private theorem box27034_2_gram15_checked : box27034_2_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram15_run (by decide +kernel)

private def box27034_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram14_right.bind (run row27034Orientation.signs 7 0x80b484b38043b34084b3b460b260))).map Grid.toRows)
private def box27034_2_gram16_run0 : Option (Grid 12) := box27034_2_gram16_run0Rows.map Grid.ofRows
private theorem box27034_2_gram16_run0_eq : (box27034_2_gram14_right.bind (run row27034Orientation.signs 7 0x80b484b38043b34084b3b460b260)) = box27034_2_gram16_run0 := by decide +kernel

private theorem box27034_2_gram16_run : box27034_2_gram14_right.bind (run row27034Orientation.signs 7 0x80b484b38043b34084b3b460b260) = box27034_2_gram16_run0 :=
  box27034_2_gram16_run0_eq

private def box27034_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram16_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram16_left : Option (Grid 12) := box27034_2_gram16_leftRows.map Grid.ofRows
private theorem box27034_2_gram16_left_eq : splitChild? row27034Orientation.signs box27034_2_gram16_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram16_left := by decide +kernel

private def box27034_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram16_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram16_right : Option (Grid 12) := box27034_2_gram16_rightRows.map Grid.ofRows
private theorem box27034_2_gram16_right_eq : splitChild? row27034Orientation.signs box27034_2_gram16_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram16_right := by decide +kernel

private def box27034_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram16_left.bind (run row27034Orientation.signs 10 0xb083804384b0b490b960b34090b480b4b964b460))).map Grid.toRows)
private def box27034_2_gram17_run0 : Option (Grid 12) := box27034_2_gram17_run0Rows.map Grid.ofRows
private theorem box27034_2_gram17_run0_eq : (box27034_2_gram16_left.bind (run row27034Orientation.signs 10 0xb083804384b0b490b960b34090b480b4b964b460)) = box27034_2_gram17_run0 := by decide +kernel

private theorem box27034_2_gram17_run : box27034_2_gram16_left.bind (run row27034Orientation.signs 10 0xb083804384b0b490b960b34090b480b4b964b460) = box27034_2_gram17_run0 :=
  box27034_2_gram17_run0_eq

def box27034_2_gram17 : Tree 12 := .close 10 0xb083804384b0b490b960b34090b480b4b964b460
private theorem box27034_2_gram17_checked : box27034_2_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram17_run (by decide +kernel)

private def box27034_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram16_right.bind (run row27034Orientation.signs 7 0xb92092b690b4b964b48384b0b460))).map Grid.toRows)
private def box27034_2_gram18_run0 : Option (Grid 12) := box27034_2_gram18_run0Rows.map Grid.ofRows
private theorem box27034_2_gram18_run0_eq : (box27034_2_gram16_right.bind (run row27034Orientation.signs 7 0xb92092b690b4b964b48384b0b460)) = box27034_2_gram18_run0 := by decide +kernel

private theorem box27034_2_gram18_run : box27034_2_gram16_right.bind (run row27034Orientation.signs 7 0xb92092b690b4b964b48384b0b460) = box27034_2_gram18_run0 :=
  box27034_2_gram18_run0_eq

def box27034_2_gram18 : Tree 12 := .close 7 0xb92092b690b4b964b48384b0b460
private theorem box27034_2_gram18_checked : box27034_2_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram18_run (by decide +kernel)

def box27034_2_gram16 : Tree 12 := .split 7 0x80b484b38043b34084b3b460b260 4 6 (-133967693008528) box27034_2_gram17 box27034_2_gram18
private theorem box27034_2_gram16_checked : box27034_2_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram16_run box27034_2_gram16_left_eq box27034_2_gram16_right_eq box27034_2_gram17_checked box27034_2_gram18_checked

def box27034_2_gram14 : Tree 12 := .split 5 0x90439364426063406310 0 11 (-57420517328513) box27034_2_gram15 box27034_2_gram16
private theorem box27034_2_gram14_checked : box27034_2_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram14_run box27034_2_gram14_left_eq box27034_2_gram14_right_eq box27034_2_gram15_checked box27034_2_gram16_checked

def box27034_2_gram12 : Tree 12 := .split 2 0xb340b460 0 6 (50080177180532) box27034_2_gram13 box27034_2_gram14
private theorem box27034_2_gram12_checked : box27034_2_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram12_run box27034_2_gram12_left_eq box27034_2_gram12_right_eq box27034_2_gram13_checked box27034_2_gram14_checked

def box27034_2_gram10 : Tree 12 := .split 2 0x61b0b410 4 6 (-157610525625456) box27034_2_gram11 box27034_2_gram12
private theorem box27034_2_gram10_checked : box27034_2_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram10_run box27034_2_gram10_left_eq box27034_2_gram10_right_eq box27034_2_gram11_checked box27034_2_gram12_checked

private def box27034_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram9_right.bind (run row27034Orientation.signs 3 0xb340b460b410))).map Grid.toRows)
private def box27034_2_gram19_run0 : Option (Grid 12) := box27034_2_gram19_run0Rows.map Grid.ofRows
private theorem box27034_2_gram19_run0_eq : (box27034_2_gram9_right.bind (run row27034Orientation.signs 3 0xb340b460b410)) = box27034_2_gram19_run0 := by decide +kernel

private theorem box27034_2_gram19_run : box27034_2_gram9_right.bind (run row27034Orientation.signs 3 0xb340b460b410) = box27034_2_gram19_run0 :=
  box27034_2_gram19_run0_eq

private def box27034_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram19_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram19_left : Option (Grid 12) := box27034_2_gram19_leftRows.map Grid.ofRows
private theorem box27034_2_gram19_left_eq : splitChild? row27034Orientation.signs box27034_2_gram19_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram19_left := by decide +kernel

private def box27034_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram19_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram19_right : Option (Grid 12) := box27034_2_gram19_rightRows.map Grid.ofRows
private theorem box27034_2_gram19_right_eq : splitChild? row27034Orientation.signs box27034_2_gram19_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram19_right := by decide +kernel

private def box27034_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram19_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_2_gram20_run0 : Option (Grid 12) := box27034_2_gram20_run0Rows.map Grid.ofRows
private theorem box27034_2_gram20_run0_eq : (box27034_2_gram19_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_2_gram20_run0 := by decide +kernel

private theorem box27034_2_gram20_run : box27034_2_gram19_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_2_gram20_run0 :=
  box27034_2_gram20_run0_eq

private def box27034_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram20_run0 0 0 0 6 (50080177180532) false).map Grid.toRows)
private def box27034_2_gram20_left : Option (Grid 12) := box27034_2_gram20_leftRows.map Grid.ofRows
private theorem box27034_2_gram20_left_eq : splitChild? row27034Orientation.signs box27034_2_gram20_run0 0 0 0 6 (50080177180532) false = box27034_2_gram20_left := by decide +kernel

private def box27034_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram20_run0 0 0 0 6 (50080177180532) true).map Grid.toRows)
private def box27034_2_gram20_right : Option (Grid 12) := box27034_2_gram20_rightRows.map Grid.ofRows
private theorem box27034_2_gram20_right_eq : splitChild? row27034Orientation.signs box27034_2_gram20_run0 0 0 0 6 (50080177180532) true = box27034_2_gram20_right := by decide +kernel

private def box27034_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram20_left.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460))).map Grid.toRows)
private def box27034_2_gram21_run0 : Option (Grid 12) := box27034_2_gram21_run0Rows.map Grid.ofRows
private theorem box27034_2_gram21_run0_eq : (box27034_2_gram20_left.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460)) = box27034_2_gram21_run0 := by decide +kernel

private theorem box27034_2_gram21_run : box27034_2_gram20_left.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460) = box27034_2_gram21_run0 :=
  box27034_2_gram21_run0_eq

def box27034_2_gram21 : Tree 12 := .close 9 0xb96464b0b94064b990b6b496b96464b0b460
private theorem box27034_2_gram21_checked : box27034_2_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram21_run (by decide +kernel)

private def box27034_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram20_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_2_gram22_run0 : Option (Grid 12) := box27034_2_gram22_run0Rows.map Grid.ofRows
private theorem box27034_2_gram22_run0_eq : (box27034_2_gram20_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_2_gram22_run0 := by decide +kernel

private theorem box27034_2_gram22_run : box27034_2_gram20_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_2_gram22_run0 :=
  box27034_2_gram22_run0_eq

private def box27034_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram22_run0 0 0 0 11 (-9726570385272) false).map Grid.toRows)
private def box27034_2_gram22_left : Option (Grid 12) := box27034_2_gram22_leftRows.map Grid.ofRows
private theorem box27034_2_gram22_left_eq : splitChild? row27034Orientation.signs box27034_2_gram22_run0 0 0 0 11 (-9726570385272) false = box27034_2_gram22_left := by decide +kernel

private def box27034_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram22_run0 0 0 0 11 (-9726570385272) true).map Grid.toRows)
private def box27034_2_gram22_right : Option (Grid 12) := box27034_2_gram22_rightRows.map Grid.ofRows
private theorem box27034_2_gram22_right_eq : splitChild? row27034Orientation.signs box27034_2_gram22_run0 0 0 0 11 (-9726570385272) true = box27034_2_gram22_right := by decide +kernel

private def box27034_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram22_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260))).map Grid.toRows)
private def box27034_2_gram23_run0 : Option (Grid 12) := box27034_2_gram23_run0Rows.map Grid.ofRows
private theorem box27034_2_gram23_run0_eq : (box27034_2_gram22_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260)) = box27034_2_gram23_run0 := by decide +kernel

private theorem box27034_2_gram23_run : box27034_2_gram22_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260) = box27034_2_gram23_run0 :=
  box27034_2_gram23_run0_eq

private def box27034_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram23_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram23_left : Option (Grid 12) := box27034_2_gram23_leftRows.map Grid.ofRows
private theorem box27034_2_gram23_left_eq : splitChild? row27034Orientation.signs box27034_2_gram23_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram23_left := by decide +kernel

private def box27034_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram23_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram23_right : Option (Grid 12) := box27034_2_gram23_rightRows.map Grid.ofRows
private theorem box27034_2_gram23_right_eq : splitChild? row27034Orientation.signs box27034_2_gram23_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram23_right := by decide +kernel

private def box27034_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram23_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964))).map Grid.toRows)
private def box27034_2_gram24_run0 : Option (Grid 12) := box27034_2_gram24_run0Rows.map Grid.ofRows
private theorem box27034_2_gram24_run0_eq : (box27034_2_gram23_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964)) = box27034_2_gram24_run0 := by decide +kernel

private theorem box27034_2_gram24_run : box27034_2_gram23_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964) = box27034_2_gram24_run0 :=
  box27034_2_gram24_run0_eq

def box27034_2_gram24 : Tree 12 := .close 6 0x9064906292b0b96090b4b964
private theorem box27034_2_gram24_checked : box27034_2_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram24_run (by decide +kernel)

private def box27034_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram23_right.bind (run row27034Orientation.signs 9 0x942042b992b642b690b4b294b96442b0b460))).map Grid.toRows)
private def box27034_2_gram25_run0 : Option (Grid 12) := box27034_2_gram25_run0Rows.map Grid.ofRows
private theorem box27034_2_gram25_run0_eq : (box27034_2_gram23_right.bind (run row27034Orientation.signs 9 0x942042b992b642b690b4b294b96442b0b460)) = box27034_2_gram25_run0 := by decide +kernel

private theorem box27034_2_gram25_run : box27034_2_gram23_right.bind (run row27034Orientation.signs 9 0x942042b992b642b690b4b294b96442b0b460) = box27034_2_gram25_run0 :=
  box27034_2_gram25_run0_eq

def box27034_2_gram25 : Tree 12 := .close 9 0x942042b992b642b690b4b294b96442b0b460
private theorem box27034_2_gram25_checked : box27034_2_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram25_run (by decide +kernel)

def box27034_2_gram23 : Tree 12 := .split 6 0x904393646340631061b0b260 4 6 (-181253358242384) box27034_2_gram24 box27034_2_gram25
private theorem box27034_2_gram23_checked : box27034_2_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram23_run box27034_2_gram23_left_eq box27034_2_gram23_right_eq box27034_2_gram24_checked box27034_2_gram25_checked

private def box27034_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram22_right.bind (run row27034Orientation.signs 3 0xb496b940b460))).map Grid.toRows)
private def box27034_2_gram26_run0 : Option (Grid 12) := box27034_2_gram26_run0Rows.map Grid.ofRows
private theorem box27034_2_gram26_run0_eq : (box27034_2_gram22_right.bind (run row27034Orientation.signs 3 0xb496b940b460)) = box27034_2_gram26_run0 := by decide +kernel

private theorem box27034_2_gram26_run : box27034_2_gram22_right.bind (run row27034Orientation.signs 3 0xb496b940b460) = box27034_2_gram26_run0 :=
  box27034_2_gram26_run0_eq

def box27034_2_gram26 : Tree 12 := .close 3 0xb496b940b460
private theorem box27034_2_gram26_checked : box27034_2_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram26_run (by decide +kernel)

def box27034_2_gram22 : Tree 12 := .split 1 0x6140 0 11 (-9726570385272) box27034_2_gram23 box27034_2_gram26
private theorem box27034_2_gram22_checked : box27034_2_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram22_run box27034_2_gram22_left_eq box27034_2_gram22_right_eq box27034_2_gram23_checked box27034_2_gram26_checked

def box27034_2_gram20 : Tree 12 := .split 1 0xb496 0 6 (50080177180532) box27034_2_gram21 box27034_2_gram22
private theorem box27034_2_gram20_checked : box27034_2_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram20_run box27034_2_gram20_left_eq box27034_2_gram20_right_eq box27034_2_gram21_checked box27034_2_gram22_checked

private def box27034_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram19_right.bind (run row27034Orientation.signs 12 0xb09690b4b964904364b0b940b4969364b94063b4b4606340))).map Grid.toRows)
private def box27034_2_gram27_run0 : Option (Grid 12) := box27034_2_gram27_run0Rows.map Grid.ofRows
private theorem box27034_2_gram27_run0_eq : (box27034_2_gram19_right.bind (run row27034Orientation.signs 12 0xb09690b4b964904364b0b940b4969364b94063b4b4606340)) = box27034_2_gram27_run0 := by decide +kernel

private theorem box27034_2_gram27_run : box27034_2_gram19_right.bind (run row27034Orientation.signs 12 0xb09690b4b964904364b0b940b4969364b94063b4b4606340) = box27034_2_gram27_run0 :=
  box27034_2_gram27_run0_eq

def box27034_2_gram27 : Tree 12 := .close 12 0xb09690b4b964904364b0b940b4969364b94063b4b4606340
private theorem box27034_2_gram27_checked : box27034_2_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram27_run (by decide +kernel)

def box27034_2_gram19 : Tree 12 := .split 3 0xb340b460b410 4 6 (-157610525625456) box27034_2_gram20 box27034_2_gram27
private theorem box27034_2_gram19_checked : box27034_2_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram19_run box27034_2_gram19_left_eq box27034_2_gram19_right_eq box27034_2_gram20_checked box27034_2_gram27_checked

def box27034_2_gram9 : Tree 12 := .split 2 0x90626140 0 11 (-33573543856892) box27034_2_gram10 box27034_2_gram19
private theorem box27034_2_gram9_checked : box27034_2_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram9_run box27034_2_gram9_left_eq box27034_2_gram9_right_eq box27034_2_gram10_checked box27034_2_gram19_checked

private theorem box27034_2_gram28_run : box27034_2_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram8_right

private def box27034_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram8_right 0 0 0 11 (-33573543856892) false).map Grid.toRows)
private def box27034_2_gram28_left : Option (Grid 12) := box27034_2_gram28_leftRows.map Grid.ofRows
private theorem box27034_2_gram28_left_eq : splitChild? row27034Orientation.signs box27034_2_gram8_right 0 0 0 11 (-33573543856892) false = box27034_2_gram28_left := by decide +kernel

private def box27034_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram8_right 0 0 0 11 (-33573543856892) true).map Grid.toRows)
private def box27034_2_gram28_right : Option (Grid 12) := box27034_2_gram28_rightRows.map Grid.ofRows
private theorem box27034_2_gram28_right_eq : splitChild? row27034Orientation.signs box27034_2_gram8_right 0 0 0 11 (-33573543856892) true = box27034_2_gram28_right := by decide +kernel

private def box27034_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram28_left.bind (run row27034Orientation.signs 9 0x631060b2b260614060b261b021b0b410b210))).map Grid.toRows)
private def box27034_2_gram29_run0 : Option (Grid 12) := box27034_2_gram29_run0Rows.map Grid.ofRows
private theorem box27034_2_gram29_run0_eq : (box27034_2_gram28_left.bind (run row27034Orientation.signs 9 0x631060b2b260614060b261b021b0b410b210)) = box27034_2_gram29_run0 := by decide +kernel

private theorem box27034_2_gram29_run : box27034_2_gram28_left.bind (run row27034Orientation.signs 9 0x631060b2b260614060b261b021b0b410b210) = box27034_2_gram29_run0 :=
  box27034_2_gram29_run0_eq

private def box27034_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram29_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram29_left : Option (Grid 12) := box27034_2_gram29_leftRows.map Grid.ofRows
private theorem box27034_2_gram29_left_eq : splitChild? row27034Orientation.signs box27034_2_gram29_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram29_left := by decide +kernel

private def box27034_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram29_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram29_right : Option (Grid 12) := box27034_2_gram29_rightRows.map Grid.ofRows
private theorem box27034_2_gram29_right_eq : splitChild? row27034Orientation.signs box27034_2_gram29_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram29_right := by decide +kernel

private def box27034_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram29_left.bind (run row27034Orientation.signs 32 0x906292b191b02160b940b98690b4b084b964986460b2906286b1b261b1408430b41092b698b480b4b084b96460b2b261b48021606140843080b4843080b484b360b2b261b340b140b320321090b6b964b46021606140))).map Grid.toRows)
private def box27034_2_gram30_run0 : Option (Grid 12) := box27034_2_gram30_run0Rows.map Grid.ofRows
private theorem box27034_2_gram30_run0_eq : (box27034_2_gram29_left.bind (run row27034Orientation.signs 32 0x906292b191b02160b940b98690b4b084b964986460b2906286b1b261b1408430b41092b698b480b4b084b96460b2b261b48021606140843080b4843080b484b360b2b261b340b140b320321090b6b964b46021606140)) = box27034_2_gram30_run0 := by decide +kernel

private def box27034_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram30_run0.bind (run row27034Orientation.signs 11 0x906292b191b02160b940b98690b4b084b964986460b2))).map Grid.toRows)
private def box27034_2_gram30_run32 : Option (Grid 12) := box27034_2_gram30_run32Rows.map Grid.ofRows
private theorem box27034_2_gram30_run32_eq : (box27034_2_gram30_run0.bind (run row27034Orientation.signs 11 0x906292b191b02160b940b98690b4b084b964986460b2)) = box27034_2_gram30_run32 := by decide +kernel

private theorem box27034_2_gram30_run : box27034_2_gram29_left.bind (run row27034Orientation.signs 43 0x906292b191b02160b940b98690b4b084b964986460b2906286b1b261b1408430b41092b698b480b4b084b96460b2b261b48021606140843080b4843080b484b360b2b261b340b140b320321090b6b964b46021606140) = box27034_2_gram30_run32 :=
  run_from_eq row27034Orientation.signs 32 11 0x906292b191b02160b940b98690b4b084b964986460b2906286b1b261b1408430b41092b698b480b4b084b96460b2b261b48021606140843080b4843080b484b360b2b261b340b140b320321090b6b964b46021606140 box27034_2_gram30_run0_eq (box27034_2_gram30_run32_eq)

def box27034_2_gram30 : Tree 12 := .close 43 0x906292b191b02160b940b98690b4b084b964986460b2906286b1b261b1408430b41092b698b480b4b084b96460b2b261b48021606140843080b4843080b484b360b2b261b340b140b320321090b6b964b46021606140
private theorem box27034_2_gram30_checked : box27034_2_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram30_run (by decide +kernel)

private def box27034_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram29_right.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_2_gram31_run0 : Option (Grid 12) := box27034_2_gram31_run0Rows.map Grid.ofRows
private theorem box27034_2_gram31_run0_eq : (box27034_2_gram29_right.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_2_gram31_run0 := by decide +kernel

private theorem box27034_2_gram31_run : box27034_2_gram29_right.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_2_gram31_run0 :=
  box27034_2_gram31_run0_eq

private def box27034_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram31_run0 0 0 0 11 (-57420517328513) false).map Grid.toRows)
private def box27034_2_gram31_left : Option (Grid 12) := box27034_2_gram31_leftRows.map Grid.ofRows
private theorem box27034_2_gram31_left_eq : splitChild? row27034Orientation.signs box27034_2_gram31_run0 0 0 0 11 (-57420517328513) false = box27034_2_gram31_left := by decide +kernel

private def box27034_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram31_run0 0 0 0 11 (-57420517328513) true).map Grid.toRows)
private def box27034_2_gram31_right : Option (Grid 12) := box27034_2_gram31_rightRows.map Grid.ofRows
private theorem box27034_2_gram31_right_eq : splitChild? row27034Orientation.signs box27034_2_gram31_run0 0 0 0 11 (-57420517328513) true = box27034_2_gram31_right := by decide +kernel

private def box27034_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram31_left.bind (run row27034Orientation.signs 10 0x6094906460b2906292b690b4b964b460b260b410))).map Grid.toRows)
private def box27034_2_gram32_run0 : Option (Grid 12) := box27034_2_gram32_run0Rows.map Grid.ofRows
private theorem box27034_2_gram32_run0_eq : (box27034_2_gram31_left.bind (run row27034Orientation.signs 10 0x6094906460b2906292b690b4b964b460b260b410)) = box27034_2_gram32_run0 := by decide +kernel

private theorem box27034_2_gram32_run : box27034_2_gram31_left.bind (run row27034Orientation.signs 10 0x6094906460b2906292b690b4b964b460b260b410) = box27034_2_gram32_run0 :=
  box27034_2_gram32_run0_eq

def box27034_2_gram32 : Tree 12 := .close 10 0x6094906460b2906292b690b4b964b460b260b410
private theorem box27034_2_gram32_checked : box27034_2_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram32_run (by decide +kernel)

private def box27034_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram31_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260))).map Grid.toRows)
private def box27034_2_gram33_run0 : Option (Grid 12) := box27034_2_gram33_run0Rows.map Grid.ofRows
private theorem box27034_2_gram33_run0_eq : (box27034_2_gram31_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260)) = box27034_2_gram33_run0 := by decide +kernel

private theorem box27034_2_gram33_run : box27034_2_gram31_right.bind (run row27034Orientation.signs 4 0x60b2b26060b2b260) = box27034_2_gram33_run0 :=
  box27034_2_gram33_run0_eq

private def box27034_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram33_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram33_left : Option (Grid 12) := box27034_2_gram33_leftRows.map Grid.ofRows
private theorem box27034_2_gram33_left_eq : splitChild? row27034Orientation.signs box27034_2_gram33_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram33_left := by decide +kernel

private def box27034_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram33_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram33_right : Option (Grid 12) := box27034_2_gram33_rightRows.map Grid.ofRows
private theorem box27034_2_gram33_right_eq : splitChild? row27034Orientation.signs box27034_2_gram33_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram33_right := by decide +kernel

private def box27034_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram33_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_2_gram34_run0 : Option (Grid 12) := box27034_2_gram34_run0Rows.map Grid.ofRows
private theorem box27034_2_gram34_run0_eq : (box27034_2_gram33_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_2_gram34_run0 := by decide +kernel

private theorem box27034_2_gram34_run : box27034_2_gram33_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_2_gram34_run0 :=
  box27034_2_gram34_run0_eq

def box27034_2_gram34 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_2_gram34_checked : box27034_2_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram34_run (by decide +kernel)

private def box27034_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram33_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_2_gram35_run0 : Option (Grid 12) := box27034_2_gram35_run0Rows.map Grid.ofRows
private theorem box27034_2_gram35_run0_eq : (box27034_2_gram33_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_2_gram35_run0 := by decide +kernel

private theorem box27034_2_gram35_run : box27034_2_gram33_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_2_gram35_run0 :=
  box27034_2_gram35_run0_eq

def box27034_2_gram35 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_2_gram35_checked : box27034_2_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram35_run (by decide +kernel)

def box27034_2_gram33 : Tree 12 := .split 4 0x60b2b26060b2b260 4 6 (-133967693008528) box27034_2_gram34 box27034_2_gram35
private theorem box27034_2_gram33_checked : box27034_2_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram33_run box27034_2_gram33_left_eq box27034_2_gram33_right_eq box27034_2_gram34_checked box27034_2_gram35_checked

def box27034_2_gram31 : Tree 12 := .split 3 0x904393646340 0 11 (-57420517328513) box27034_2_gram32 box27034_2_gram33
private theorem box27034_2_gram31_checked : box27034_2_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram31_run box27034_2_gram31_left_eq box27034_2_gram31_right_eq box27034_2_gram32_checked box27034_2_gram33_checked

def box27034_2_gram29 : Tree 12 := .split 9 0x631060b2b260614060b261b021b0b410b210 4 6 (-157610525625456) box27034_2_gram30 box27034_2_gram31
private theorem box27034_2_gram29_checked : box27034_2_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram29_run box27034_2_gram29_left_eq box27034_2_gram29_right_eq box27034_2_gram30_checked box27034_2_gram31_checked

private def box27034_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram28_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_2_gram36_run0 : Option (Grid 12) := box27034_2_gram36_run0Rows.map Grid.ofRows
private theorem box27034_2_gram36_run0_eq : (box27034_2_gram28_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_2_gram36_run0 := by decide +kernel

private theorem box27034_2_gram36_run : box27034_2_gram28_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_2_gram36_run0 :=
  box27034_2_gram36_run0_eq

private def box27034_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram36_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram36_left : Option (Grid 12) := box27034_2_gram36_leftRows.map Grid.ofRows
private theorem box27034_2_gram36_left_eq : splitChild? row27034Orientation.signs box27034_2_gram36_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram36_left := by decide +kernel

private def box27034_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram36_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram36_right : Option (Grid 12) := box27034_2_gram36_rightRows.map Grid.ofRows
private theorem box27034_2_gram36_right_eq : splitChild? row27034Orientation.signs box27034_2_gram36_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram36_right := by decide +kernel

private def box27034_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram36_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_2_gram37_run0 : Option (Grid 12) := box27034_2_gram37_run0Rows.map Grid.ofRows
private theorem box27034_2_gram37_run0_eq : (box27034_2_gram36_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_2_gram37_run0 := by decide +kernel

private theorem box27034_2_gram37_run : box27034_2_gram36_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_2_gram37_run0 :=
  box27034_2_gram37_run0_eq

private def box27034_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram37_run0 0 0 0 6 (118009117570237) false).map Grid.toRows)
private def box27034_2_gram37_left : Option (Grid 12) := box27034_2_gram37_leftRows.map Grid.ofRows
private theorem box27034_2_gram37_left_eq : splitChild? row27034Orientation.signs box27034_2_gram37_run0 0 0 0 6 (118009117570237) false = box27034_2_gram37_left := by decide +kernel

private def box27034_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram37_run0 0 0 0 6 (118009117570237) true).map Grid.toRows)
private def box27034_2_gram37_right : Option (Grid 12) := box27034_2_gram37_rightRows.map Grid.ofRows
private theorem box27034_2_gram37_right_eq : splitChild? row27034Orientation.signs box27034_2_gram37_run0 0 0 0 6 (118009117570237) true = box27034_2_gram37_right := by decide +kernel

private def box27034_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram37_left.bind (run row27034Orientation.signs 2 0x93649062))).map Grid.toRows)
private def box27034_2_gram38_run0 : Option (Grid 12) := box27034_2_gram38_run0Rows.map Grid.ofRows
private theorem box27034_2_gram38_run0_eq : (box27034_2_gram37_left.bind (run row27034Orientation.signs 2 0x93649062)) = box27034_2_gram38_run0 := by decide +kernel

private theorem box27034_2_gram38_run : box27034_2_gram37_left.bind (run row27034Orientation.signs 2 0x93649062) = box27034_2_gram38_run0 :=
  box27034_2_gram38_run0_eq

private def box27034_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram38_run0 0 0 0 11 (-9726570385272) false).map Grid.toRows)
private def box27034_2_gram38_left : Option (Grid 12) := box27034_2_gram38_leftRows.map Grid.ofRows
private theorem box27034_2_gram38_left_eq : splitChild? row27034Orientation.signs box27034_2_gram38_run0 0 0 0 11 (-9726570385272) false = box27034_2_gram38_left := by decide +kernel

private def box27034_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram38_run0 0 0 0 11 (-9726570385272) true).map Grid.toRows)
private def box27034_2_gram38_right : Option (Grid 12) := box27034_2_gram38_rightRows.map Grid.ofRows
private theorem box27034_2_gram38_right_eq : splitChild? row27034Orientation.signs box27034_2_gram38_run0 0 0 0 11 (-9726570385272) true = box27034_2_gram38_right := by decide +kernel

private def box27034_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram38_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410))).map Grid.toRows)
private def box27034_2_gram39_run0 : Option (Grid 12) := box27034_2_gram39_run0Rows.map Grid.ofRows
private theorem box27034_2_gram39_run0_eq : (box27034_2_gram38_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410)) = box27034_2_gram39_run0 := by decide +kernel

private theorem box27034_2_gram39_run : box27034_2_gram38_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410) = box27034_2_gram39_run0 :=
  box27034_2_gram39_run0_eq

private def box27034_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram39_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram39_left : Option (Grid 12) := box27034_2_gram39_leftRows.map Grid.ofRows
private theorem box27034_2_gram39_left_eq : splitChild? row27034Orientation.signs box27034_2_gram39_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram39_left := by decide +kernel

private def box27034_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram39_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram39_right : Option (Grid 12) := box27034_2_gram39_rightRows.map Grid.ofRows
private theorem box27034_2_gram39_right_eq : splitChild? row27034Orientation.signs box27034_2_gram39_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram39_right := by decide +kernel

private def box27034_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram39_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_2_gram40_run0 : Option (Grid 12) := box27034_2_gram40_run0Rows.map Grid.ofRows
private theorem box27034_2_gram40_run0_eq : (box27034_2_gram39_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460)) = box27034_2_gram40_run0 := by decide +kernel

private theorem box27034_2_gram40_run : box27034_2_gram39_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460) = box27034_2_gram40_run0 :=
  box27034_2_gram40_run0_eq

def box27034_2_gram40 : Tree 12 := .close 8 0x92b0b290b960b92092b690b4b964b460
private theorem box27034_2_gram40_checked : box27034_2_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram40_run (by decide +kernel)

private def box27034_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram39_right.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964))).map Grid.toRows)
private def box27034_2_gram41_run0 : Option (Grid 12) := box27034_2_gram41_run0Rows.map Grid.ofRows
private theorem box27034_2_gram41_run0_eq : (box27034_2_gram39_right.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964)) = box27034_2_gram41_run0 := by decide +kernel

private theorem box27034_2_gram41_run : box27034_2_gram39_right.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964) = box27034_2_gram41_run0 :=
  box27034_2_gram41_run0_eq

def box27034_2_gram41 : Tree 12 := .close 5 0x906292b0b96090b4b964
private theorem box27034_2_gram41_checked : box27034_2_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram41_run (by decide +kernel)

def box27034_2_gram39 : Tree 12 := .split 6 0x90439364631061b0b260b410 4 6 (-181253358242384) box27034_2_gram40 box27034_2_gram41
private theorem box27034_2_gram39_checked : box27034_2_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram39_run box27034_2_gram39_left_eq box27034_2_gram39_right_eq box27034_2_gram40_checked box27034_2_gram41_checked

private def box27034_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram38_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_2_gram42_run0 : Option (Grid 12) := box27034_2_gram42_run0Rows.map Grid.ofRows
private theorem box27034_2_gram42_run0_eq : (box27034_2_gram38_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_2_gram42_run0 := by decide +kernel

private theorem box27034_2_gram42_run : box27034_2_gram38_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_2_gram42_run0 :=
  box27034_2_gram42_run0_eq

private def box27034_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram42_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram42_left : Option (Grid 12) := box27034_2_gram42_leftRows.map Grid.ofRows
private theorem box27034_2_gram42_left_eq : splitChild? row27034Orientation.signs box27034_2_gram42_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram42_left := by decide +kernel

private def box27034_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram42_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram42_right : Option (Grid 12) := box27034_2_gram42_rightRows.map Grid.ofRows
private theorem box27034_2_gram42_right_eq : splitChild? row27034Orientation.signs box27034_2_gram42_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram42_right := by decide +kernel

private def box27034_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram42_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_2_gram43_run0 : Option (Grid 12) := box27034_2_gram43_run0Rows.map Grid.ofRows
private theorem box27034_2_gram43_run0_eq : (box27034_2_gram42_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460)) = box27034_2_gram43_run0 := by decide +kernel

private theorem box27034_2_gram43_run : box27034_2_gram42_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460) = box27034_2_gram43_run0 :=
  box27034_2_gram43_run0_eq

def box27034_2_gram43 : Tree 12 := .close 8 0xb094b964906292b690b6b496b964b460
private theorem box27034_2_gram43_checked : box27034_2_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram43_run (by decide +kernel)

private def box27034_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram42_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_2_gram44_run0 : Option (Grid 12) := box27034_2_gram44_run0Rows.map Grid.ofRows
private theorem box27034_2_gram44_run0_eq : (box27034_2_gram42_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340)) = box27034_2_gram44_run0 := by decide +kernel

private theorem box27034_2_gram44_run : box27034_2_gram42_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340) = box27034_2_gram44_run0 :=
  box27034_2_gram44_run0_eq

def box27034_2_gram44 : Tree 12 := .close 8 0xb960b92092b690b4b9649063b4606340
private theorem box27034_2_gram44_checked : box27034_2_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram44_run (by decide +kernel)

def box27034_2_gram42 : Tree 12 := .split 2 0xb260b410 4 6 (-181253358242384) box27034_2_gram43 box27034_2_gram44
private theorem box27034_2_gram42_checked : box27034_2_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram42_run box27034_2_gram42_left_eq box27034_2_gram42_right_eq box27034_2_gram43_checked box27034_2_gram44_checked

def box27034_2_gram38 : Tree 12 := .split 2 0x93649062 0 11 (-9726570385272) box27034_2_gram39 box27034_2_gram42
private theorem box27034_2_gram38_checked : box27034_2_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram38_run box27034_2_gram38_left_eq box27034_2_gram38_right_eq box27034_2_gram39_checked box27034_2_gram42_checked

private def box27034_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram37_right.bind (run row27034Orientation.signs 2 0x906260b2))).map Grid.toRows)
private def box27034_2_gram45_run0 : Option (Grid 12) := box27034_2_gram45_run0Rows.map Grid.ofRows
private theorem box27034_2_gram45_run0_eq : (box27034_2_gram37_right.bind (run row27034Orientation.signs 2 0x906260b2)) = box27034_2_gram45_run0 := by decide +kernel

private theorem box27034_2_gram45_run : box27034_2_gram37_right.bind (run row27034Orientation.signs 2 0x906260b2) = box27034_2_gram45_run0 :=
  box27034_2_gram45_run0_eq

private def box27034_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram45_run0 0 0 0 11 (-9726570385272) false).map Grid.toRows)
private def box27034_2_gram45_left : Option (Grid 12) := box27034_2_gram45_leftRows.map Grid.ofRows
private theorem box27034_2_gram45_left_eq : splitChild? row27034Orientation.signs box27034_2_gram45_run0 0 0 0 11 (-9726570385272) false = box27034_2_gram45_left := by decide +kernel

private def box27034_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram45_run0 0 0 0 11 (-9726570385272) true).map Grid.toRows)
private def box27034_2_gram45_right : Option (Grid 12) := box27034_2_gram45_rightRows.map Grid.ofRows
private theorem box27034_2_gram45_right_eq : splitChild? row27034Orientation.signs box27034_2_gram45_run0 0 0 0 11 (-9726570385272) true = box27034_2_gram45_right := by decide +kernel

private def box27034_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram45_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410))).map Grid.toRows)
private def box27034_2_gram46_run0 : Option (Grid 12) := box27034_2_gram46_run0Rows.map Grid.ofRows
private theorem box27034_2_gram46_run0_eq : (box27034_2_gram45_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410)) = box27034_2_gram46_run0 := by decide +kernel

private theorem box27034_2_gram46_run : box27034_2_gram45_left.bind (run row27034Orientation.signs 11 0x906292b0b960b26092b690b4b96460b2b460b260b410) = box27034_2_gram46_run0 :=
  box27034_2_gram46_run0_eq

def box27034_2_gram46 : Tree 12 := .close 11 0x906292b0b960b26092b690b4b96460b2b460b260b410
private theorem box27034_2_gram46_checked : box27034_2_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram46_run (by decide +kernel)

private def box27034_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram45_right.bind (run row27034Orientation.signs 3 0xb460b26090b6))).map Grid.toRows)
private def box27034_2_gram47_run0 : Option (Grid 12) := box27034_2_gram47_run0Rows.map Grid.ofRows
private theorem box27034_2_gram47_run0_eq : (box27034_2_gram45_right.bind (run row27034Orientation.signs 3 0xb460b26090b6)) = box27034_2_gram47_run0 := by decide +kernel

private theorem box27034_2_gram47_run : box27034_2_gram45_right.bind (run row27034Orientation.signs 3 0xb460b26090b6) = box27034_2_gram47_run0 :=
  box27034_2_gram47_run0_eq

private def box27034_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram47_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram47_left : Option (Grid 12) := box27034_2_gram47_leftRows.map Grid.ofRows
private theorem box27034_2_gram47_left_eq : splitChild? row27034Orientation.signs box27034_2_gram47_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram47_left := by decide +kernel

private def box27034_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram47_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram47_right : Option (Grid 12) := box27034_2_gram47_rightRows.map Grid.ofRows
private theorem box27034_2_gram47_right_eq : splitChild? row27034Orientation.signs box27034_2_gram47_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram47_right := by decide +kernel

private def box27034_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram47_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_2_gram48_run0 : Option (Grid 12) := box27034_2_gram48_run0Rows.map Grid.ofRows
private theorem box27034_2_gram48_run0_eq : (box27034_2_gram47_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460)) = box27034_2_gram48_run0 := by decide +kernel

private theorem box27034_2_gram48_run : box27034_2_gram47_left.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460) = box27034_2_gram48_run0 :=
  box27034_2_gram48_run0_eq

def box27034_2_gram48 : Tree 12 := .close 6 0x906292b092b690b4b964b460
private theorem box27034_2_gram48_checked : box27034_2_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram48_run (by decide +kernel)

private def box27034_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram47_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_2_gram49_run0 : Option (Grid 12) := box27034_2_gram49_run0Rows.map Grid.ofRows
private theorem box27034_2_gram49_run0_eq : (box27034_2_gram47_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_2_gram49_run0 := by decide +kernel

private theorem box27034_2_gram49_run : box27034_2_gram47_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_2_gram49_run0 :=
  box27034_2_gram49_run0_eq

def box27034_2_gram49 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_2_gram49_checked : box27034_2_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram49_run (by decide +kernel)

def box27034_2_gram47 : Tree 12 := .split 3 0xb460b26090b6 4 6 (-181253358242384) box27034_2_gram48 box27034_2_gram49
private theorem box27034_2_gram47_checked : box27034_2_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram47_run box27034_2_gram47_left_eq box27034_2_gram47_right_eq box27034_2_gram48_checked box27034_2_gram49_checked

def box27034_2_gram45 : Tree 12 := .split 2 0x906260b2 0 11 (-9726570385272) box27034_2_gram46 box27034_2_gram47
private theorem box27034_2_gram45_checked : box27034_2_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram45_run box27034_2_gram45_left_eq box27034_2_gram45_right_eq box27034_2_gram46_checked box27034_2_gram47_checked

def box27034_2_gram37 : Tree 12 := .split 2 0xb4966394 0 6 (118009117570237) box27034_2_gram38 box27034_2_gram45
private theorem box27034_2_gram37_checked : box27034_2_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram37_run box27034_2_gram37_left_eq box27034_2_gram37_right_eq box27034_2_gram38_checked box27034_2_gram45_checked

private theorem box27034_2_gram50_run : box27034_2_gram36_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram36_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram36_right

private def box27034_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram36_right 0 0 0 6 (118009117570237) false).map Grid.toRows)
private def box27034_2_gram50_left : Option (Grid 12) := box27034_2_gram50_leftRows.map Grid.ofRows
private theorem box27034_2_gram50_left_eq : splitChild? row27034Orientation.signs box27034_2_gram36_right 0 0 0 6 (118009117570237) false = box27034_2_gram50_left := by decide +kernel

private def box27034_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram36_right 0 0 0 6 (118009117570237) true).map Grid.toRows)
private def box27034_2_gram50_right : Option (Grid 12) := box27034_2_gram50_rightRows.map Grid.ofRows
private theorem box27034_2_gram50_right_eq : splitChild? row27034Orientation.signs box27034_2_gram36_right 0 0 0 6 (118009117570237) true = box27034_2_gram50_right := by decide +kernel

private def box27034_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram50_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140))).map Grid.toRows)
private def box27034_2_gram51_run0 : Option (Grid 12) := box27034_2_gram51_run0Rows.map Grid.ofRows
private theorem box27034_2_gram51_run0_eq : (box27034_2_gram50_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140)) = box27034_2_gram51_run0 := by decide +kernel

private theorem box27034_2_gram51_run : box27034_2_gram50_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140) = box27034_2_gram51_run0 :=
  box27034_2_gram51_run0_eq

private def box27034_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram51_run0 0 0 0 11 (-9726570385272) false).map Grid.toRows)
private def box27034_2_gram51_left : Option (Grid 12) := box27034_2_gram51_leftRows.map Grid.ofRows
private theorem box27034_2_gram51_left_eq : splitChild? row27034Orientation.signs box27034_2_gram51_run0 0 0 0 11 (-9726570385272) false = box27034_2_gram51_left := by decide +kernel

private def box27034_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram51_run0 0 0 0 11 (-9726570385272) true).map Grid.toRows)
private def box27034_2_gram51_right : Option (Grid 12) := box27034_2_gram51_rightRows.map Grid.ofRows
private theorem box27034_2_gram51_right_eq : splitChild? row27034Orientation.signs box27034_2_gram51_run0 0 0 0 11 (-9726570385272) true = box27034_2_gram51_right := by decide +kernel

private def box27034_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram51_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_2_gram52_run0 : Option (Grid 12) := box27034_2_gram52_run0Rows.map Grid.ofRows
private theorem box27034_2_gram52_run0_eq : (box27034_2_gram51_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_2_gram52_run0 := by decide +kernel

private theorem box27034_2_gram52_run : box27034_2_gram51_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_2_gram52_run0 :=
  box27034_2_gram52_run0_eq

private def box27034_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram52_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram52_left : Option (Grid 12) := box27034_2_gram52_leftRows.map Grid.ofRows
private theorem box27034_2_gram52_left_eq : splitChild? row27034Orientation.signs box27034_2_gram52_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram52_left := by decide +kernel

private def box27034_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram52_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram52_right : Option (Grid 12) := box27034_2_gram52_rightRows.map Grid.ofRows
private theorem box27034_2_gram52_right_eq : splitChild? row27034Orientation.signs box27034_2_gram52_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram52_right := by decide +kernel

private def box27034_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram52_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460))).map Grid.toRows)
private def box27034_2_gram53_run0 : Option (Grid 12) := box27034_2_gram53_run0Rows.map Grid.ofRows
private theorem box27034_2_gram53_run0_eq : (box27034_2_gram52_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460)) = box27034_2_gram53_run0 := by decide +kernel

private theorem box27034_2_gram53_run : box27034_2_gram52_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460) = box27034_2_gram53_run0 :=
  box27034_2_gram53_run0_eq

def box27034_2_gram53 : Tree 12 := .close 8 0x906292b0b960924090b4b96442b0b460
private theorem box27034_2_gram53_checked : box27034_2_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram53_run (by decide +kernel)

private def box27034_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram52_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_2_gram54_run0 : Option (Grid 12) := box27034_2_gram54_run0Rows.map Grid.ofRows
private theorem box27034_2_gram54_run0_eq : (box27034_2_gram52_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460)) = box27034_2_gram54_run0 := by decide +kernel

private theorem box27034_2_gram54_run : box27034_2_gram52_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b964b460) = box27034_2_gram54_run0 :=
  box27034_2_gram54_run0_eq

def box27034_2_gram54 : Tree 12 := .close 6 0x906292b092b690b4b964b460
private theorem box27034_2_gram54_checked : box27034_2_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram54_run (by decide +kernel)

def box27034_2_gram52 : Tree 12 := .split 1 0xb260 4 6 (-133967693008528) box27034_2_gram53 box27034_2_gram54
private theorem box27034_2_gram52_checked : box27034_2_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram52_run box27034_2_gram52_left_eq box27034_2_gram52_right_eq box27034_2_gram53_checked box27034_2_gram54_checked

private def box27034_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram51_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_2_gram55_run0 : Option (Grid 12) := box27034_2_gram55_run0Rows.map Grid.ofRows
private theorem box27034_2_gram55_run0_eq : (box27034_2_gram51_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260)) = box27034_2_gram55_run0 := by decide +kernel

private theorem box27034_2_gram55_run : box27034_2_gram51_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260) = box27034_2_gram55_run0 :=
  box27034_2_gram55_run0_eq

def box27034_2_gram55 : Tree 12 := .close 8 0x429692b3b96332b0b34042b0b460b260
private theorem box27034_2_gram55_checked : box27034_2_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram55_run (by decide +kernel)

def box27034_2_gram51 : Tree 12 := .split 6 0x904393646340631061b06140 0 11 (-9726570385272) box27034_2_gram52 box27034_2_gram55
private theorem box27034_2_gram51_checked : box27034_2_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram51_run box27034_2_gram51_left_eq box27034_2_gram51_right_eq box27034_2_gram52_checked box27034_2_gram55_checked

private def box27034_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram50_right.bind (run row27034Orientation.signs 2 0x60b26140))).map Grid.toRows)
private def box27034_2_gram56_run0 : Option (Grid 12) := box27034_2_gram56_run0Rows.map Grid.ofRows
private theorem box27034_2_gram56_run0_eq : (box27034_2_gram50_right.bind (run row27034Orientation.signs 2 0x60b26140)) = box27034_2_gram56_run0 := by decide +kernel

private theorem box27034_2_gram56_run : box27034_2_gram50_right.bind (run row27034Orientation.signs 2 0x60b26140) = box27034_2_gram56_run0 :=
  box27034_2_gram56_run0_eq

private def box27034_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram56_run0 0 0 0 11 (-9726570385272) false).map Grid.toRows)
private def box27034_2_gram56_left : Option (Grid 12) := box27034_2_gram56_leftRows.map Grid.ofRows
private theorem box27034_2_gram56_left_eq : splitChild? row27034Orientation.signs box27034_2_gram56_run0 0 0 0 11 (-9726570385272) false = box27034_2_gram56_left := by decide +kernel

private def box27034_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram56_run0 0 0 0 11 (-9726570385272) true).map Grid.toRows)
private def box27034_2_gram56_right : Option (Grid 12) := box27034_2_gram56_rightRows.map Grid.ofRows
private theorem box27034_2_gram56_right_eq : splitChild? row27034Orientation.signs box27034_2_gram56_run0 0 0 0 11 (-9726570385272) true = box27034_2_gram56_right := by decide +kernel

private def box27034_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram56_left.bind (run row27034Orientation.signs 17 0x609490649062923190313210906391439364216063406140631060b261b021b0b260))).map Grid.toRows)
private def box27034_2_gram57_run0 : Option (Grid 12) := box27034_2_gram57_run0Rows.map Grid.ofRows
private theorem box27034_2_gram57_run0_eq : (box27034_2_gram56_left.bind (run row27034Orientation.signs 17 0x609490649062923190313210906391439364216063406140631060b261b021b0b260)) = box27034_2_gram57_run0 := by decide +kernel

private theorem box27034_2_gram57_run : box27034_2_gram56_left.bind (run row27034Orientation.signs 17 0x609490649062923190313210906391439364216063406140631060b261b021b0b260) = box27034_2_gram57_run0 :=
  box27034_2_gram57_run0_eq

def box27034_2_gram57 : Tree 12 := .close 17 0x609490649062923190313210906391439364216063406140631060b261b021b0b260
private theorem box27034_2_gram57_checked : box27034_2_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram57_run (by decide +kernel)

private def box27034_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram56_right.bind (run row27034Orientation.signs 3 0xb26060b2b260))).map Grid.toRows)
private def box27034_2_gram58_run0 : Option (Grid 12) := box27034_2_gram58_run0Rows.map Grid.ofRows
private theorem box27034_2_gram58_run0_eq : (box27034_2_gram56_right.bind (run row27034Orientation.signs 3 0xb26060b2b260)) = box27034_2_gram58_run0 := by decide +kernel

private theorem box27034_2_gram58_run : box27034_2_gram56_right.bind (run row27034Orientation.signs 3 0xb26060b2b260) = box27034_2_gram58_run0 :=
  box27034_2_gram58_run0_eq

private def box27034_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram58_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram58_left : Option (Grid 12) := box27034_2_gram58_leftRows.map Grid.ofRows
private theorem box27034_2_gram58_left_eq : splitChild? row27034Orientation.signs box27034_2_gram58_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram58_left := by decide +kernel

private def box27034_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram58_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram58_right : Option (Grid 12) := box27034_2_gram58_rightRows.map Grid.ofRows
private theorem box27034_2_gram58_right_eq : splitChild? row27034Orientation.signs box27034_2_gram58_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram58_right := by decide +kernel

private def box27034_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram58_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_2_gram59_run0 : Option (Grid 12) := box27034_2_gram59_run0Rows.map Grid.ofRows
private theorem box27034_2_gram59_run0_eq : (box27034_2_gram58_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_2_gram59_run0 := by decide +kernel

private theorem box27034_2_gram59_run : box27034_2_gram58_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_2_gram59_run0 :=
  box27034_2_gram59_run0_eq

def box27034_2_gram59 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_2_gram59_checked : box27034_2_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram59_run (by decide +kernel)

private def box27034_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram58_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460))).map Grid.toRows)
private def box27034_2_gram60_run0 : Option (Grid 12) := box27034_2_gram60_run0Rows.map Grid.ofRows
private theorem box27034_2_gram60_run0_eq : (box27034_2_gram58_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460)) = box27034_2_gram60_run0 := by decide +kernel

private theorem box27034_2_gram60_run : box27034_2_gram58_right.bind (run row27034Orientation.signs 5 0x64204296926442b0b460) = box27034_2_gram60_run0 :=
  box27034_2_gram60_run0_eq

def box27034_2_gram60 : Tree 12 := .close 5 0x64204296926442b0b460
private theorem box27034_2_gram60_checked : box27034_2_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram60_run (by decide +kernel)

def box27034_2_gram58 : Tree 12 := .split 3 0xb26060b2b260 4 6 (-133967693008528) box27034_2_gram59 box27034_2_gram60
private theorem box27034_2_gram58_checked : box27034_2_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram56_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram58_run box27034_2_gram58_left_eq box27034_2_gram58_right_eq box27034_2_gram59_checked box27034_2_gram60_checked

def box27034_2_gram56 : Tree 12 := .split 2 0x60b26140 0 11 (-9726570385272) box27034_2_gram57 box27034_2_gram58
private theorem box27034_2_gram56_checked : box27034_2_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram56_run box27034_2_gram56_left_eq box27034_2_gram56_right_eq box27034_2_gram57_checked box27034_2_gram58_checked

def box27034_2_gram50 : Tree 12 := .split 0 0x0 0 6 (118009117570237) box27034_2_gram51 box27034_2_gram56
private theorem box27034_2_gram50_checked : box27034_2_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram50_run box27034_2_gram50_left_eq box27034_2_gram50_right_eq box27034_2_gram51_checked box27034_2_gram56_checked

def box27034_2_gram36 : Tree 12 := .split 1 0xb410 4 6 (-157610525625456) box27034_2_gram37 box27034_2_gram50
private theorem box27034_2_gram36_checked : box27034_2_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram36_run box27034_2_gram36_left_eq box27034_2_gram36_right_eq box27034_2_gram37_checked box27034_2_gram50_checked

def box27034_2_gram28 : Tree 12 := .split 0 0x0 0 11 (-33573543856892) box27034_2_gram29 box27034_2_gram36
private theorem box27034_2_gram28_checked : box27034_2_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram28_run box27034_2_gram28_left_eq box27034_2_gram28_right_eq box27034_2_gram29_checked box27034_2_gram36_checked

def box27034_2_gram8 : Tree 12 := .split 1 0xb496 0 6 (84406824437179) box27034_2_gram9 box27034_2_gram28
private theorem box27034_2_gram8_checked : box27034_2_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram8_run box27034_2_gram8_left_eq box27034_2_gram8_right_eq box27034_2_gram9_checked box27034_2_gram28_checked

private theorem box27034_2_gram61_run : box27034_2_gram7_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram7_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram7_right

private def box27034_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram7_right 0 0 0 6 (84406824437179) false).map Grid.toRows)
private def box27034_2_gram61_left : Option (Grid 12) := box27034_2_gram61_leftRows.map Grid.ofRows
private theorem box27034_2_gram61_left_eq : splitChild? row27034Orientation.signs box27034_2_gram7_right 0 0 0 6 (84406824437179) false = box27034_2_gram61_left := by decide +kernel

private def box27034_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram7_right 0 0 0 6 (84406824437179) true).map Grid.toRows)
private def box27034_2_gram61_right : Option (Grid 12) := box27034_2_gram61_rightRows.map Grid.ofRows
private theorem box27034_2_gram61_right_eq : splitChild? row27034Orientation.signs box27034_2_gram7_right 0 0 0 6 (84406824437179) true = box27034_2_gram61_right := by decide +kernel

private def box27034_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram61_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_2_gram62_run0 : Option (Grid 12) := box27034_2_gram62_run0Rows.map Grid.ofRows
private theorem box27034_2_gram62_run0_eq : (box27034_2_gram61_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_2_gram62_run0 := by decide +kernel

private theorem box27034_2_gram62_run : box27034_2_gram61_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_2_gram62_run0 :=
  box27034_2_gram62_run0_eq

private def box27034_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram62_run0 0 0 0 11 (-33573543856892) false).map Grid.toRows)
private def box27034_2_gram62_left : Option (Grid 12) := box27034_2_gram62_leftRows.map Grid.ofRows
private theorem box27034_2_gram62_left_eq : splitChild? row27034Orientation.signs box27034_2_gram62_run0 0 0 0 11 (-33573543856892) false = box27034_2_gram62_left := by decide +kernel

private def box27034_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram62_run0 0 0 0 11 (-33573543856892) true).map Grid.toRows)
private def box27034_2_gram62_right : Option (Grid 12) := box27034_2_gram62_rightRows.map Grid.ofRows
private theorem box27034_2_gram62_right_eq : splitChild? row27034Orientation.signs box27034_2_gram62_run0 0 0 0 11 (-33573543856892) true = box27034_2_gram62_right := by decide +kernel

private def box27034_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram62_left.bind (run row27034Orientation.signs 3 0x631061b0b410))).map Grid.toRows)
private def box27034_2_gram63_run0 : Option (Grid 12) := box27034_2_gram63_run0Rows.map Grid.ofRows
private theorem box27034_2_gram63_run0_eq : (box27034_2_gram62_left.bind (run row27034Orientation.signs 3 0x631061b0b410)) = box27034_2_gram63_run0 := by decide +kernel

private theorem box27034_2_gram63_run : box27034_2_gram62_left.bind (run row27034Orientation.signs 3 0x631061b0b410) = box27034_2_gram63_run0 :=
  box27034_2_gram63_run0_eq

private def box27034_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram63_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram63_left : Option (Grid 12) := box27034_2_gram63_leftRows.map Grid.ofRows
private theorem box27034_2_gram63_left_eq : splitChild? row27034Orientation.signs box27034_2_gram63_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram63_left := by decide +kernel

private def box27034_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram63_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram63_right : Option (Grid 12) := box27034_2_gram63_rightRows.map Grid.ofRows
private theorem box27034_2_gram63_right_eq : splitChild? row27034Orientation.signs box27034_2_gram63_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram63_right := by decide +kernel

private def box27034_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram63_left.bind (run row27034Orientation.signs 8 0x42303210213032102160614061436340))).map Grid.toRows)
private def box27034_2_gram64_run0 : Option (Grid 12) := box27034_2_gram64_run0Rows.map Grid.ofRows
private theorem box27034_2_gram64_run0_eq : (box27034_2_gram63_left.bind (run row27034Orientation.signs 8 0x42303210213032102160614061436340)) = box27034_2_gram64_run0 := by decide +kernel

private theorem box27034_2_gram64_run : box27034_2_gram63_left.bind (run row27034Orientation.signs 8 0x42303210213032102160614061436340) = box27034_2_gram64_run0 :=
  box27034_2_gram64_run0_eq

private def box27034_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram64_run0 0 0 0 6 (50080177180532) false).map Grid.toRows)
private def box27034_2_gram64_left : Option (Grid 12) := box27034_2_gram64_leftRows.map Grid.ofRows
private theorem box27034_2_gram64_left_eq : splitChild? row27034Orientation.signs box27034_2_gram64_run0 0 0 0 6 (50080177180532) false = box27034_2_gram64_left := by decide +kernel

private def box27034_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram64_run0 0 0 0 6 (50080177180532) true).map Grid.toRows)
private def box27034_2_gram64_right : Option (Grid 12) := box27034_2_gram64_rightRows.map Grid.ofRows
private theorem box27034_2_gram64_right_eq : splitChild? row27034Orientation.signs box27034_2_gram64_run0 0 0 0 6 (50080177180532) true = box27034_2_gram64_right := by decide +kernel

private def box27034_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram64_left.bind (run row27034Orientation.signs 15 0x429692767642423121306420421032104296926442312130321021606140))).map Grid.toRows)
private def box27034_2_gram65_run0 : Option (Grid 12) := box27034_2_gram65_run0Rows.map Grid.ofRows
private theorem box27034_2_gram65_run0_eq : (box27034_2_gram64_left.bind (run row27034Orientation.signs 15 0x429692767642423121306420421032104296926442312130321021606140)) = box27034_2_gram65_run0 := by decide +kernel

private theorem box27034_2_gram65_run : box27034_2_gram64_left.bind (run row27034Orientation.signs 15 0x429692767642423121306420421032104296926442312130321021606140) = box27034_2_gram65_run0 :=
  box27034_2_gram65_run0_eq

def box27034_2_gram65 : Tree 12 := .close 15 0x429692767642423121306420421032104296926442312130321021606140
private theorem box27034_2_gram65_checked : box27034_2_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram64_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram65_run (by decide +kernel)

private def box27034_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram64_right.bind (run row27034Orientation.signs 19 0x4210b48380432130b320321084b32130b320321042602130321093644231b460216063406140))).map Grid.toRows)
private def box27034_2_gram66_run0 : Option (Grid 12) := box27034_2_gram66_run0Rows.map Grid.ofRows
private theorem box27034_2_gram66_run0_eq : (box27034_2_gram64_right.bind (run row27034Orientation.signs 19 0x4210b48380432130b320321084b32130b320321042602130321093644231b460216063406140)) = box27034_2_gram66_run0 := by decide +kernel

private theorem box27034_2_gram66_run : box27034_2_gram64_right.bind (run row27034Orientation.signs 19 0x4210b48380432130b320321084b32130b320321042602130321093644231b460216063406140) = box27034_2_gram66_run0 :=
  box27034_2_gram66_run0_eq

private def box27034_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram66_run0 0 0 0 11 (-57420517328513) false).map Grid.toRows)
private def box27034_2_gram66_left : Option (Grid 12) := box27034_2_gram66_leftRows.map Grid.ofRows
private theorem box27034_2_gram66_left_eq : splitChild? row27034Orientation.signs box27034_2_gram66_run0 0 0 0 11 (-57420517328513) false = box27034_2_gram66_left := by decide +kernel

private def box27034_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram66_run0 0 0 0 11 (-57420517328513) true).map Grid.toRows)
private def box27034_2_gram66_right : Option (Grid 12) := box27034_2_gram66_rightRows.map Grid.ofRows
private theorem box27034_2_gram66_right_eq : splitChild? row27034Orientation.signs box27034_2_gram66_run0 0 0 0 11 (-57420517328513) true = box27034_2_gram66_right := by decide +kernel

private def box27034_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram66_left.bind (run row27034Orientation.signs 10 0xb084b4838043804184b0b34084b3b483b340b320))).map Grid.toRows)
private def box27034_2_gram67_run0 : Option (Grid 12) := box27034_2_gram67_run0Rows.map Grid.ofRows
private theorem box27034_2_gram67_run0_eq : (box27034_2_gram66_left.bind (run row27034Orientation.signs 10 0xb084b4838043804184b0b34084b3b483b340b320)) = box27034_2_gram67_run0 := by decide +kernel

private theorem box27034_2_gram67_run : box27034_2_gram66_left.bind (run row27034Orientation.signs 10 0xb084b4838043804184b0b34084b3b483b340b320) = box27034_2_gram67_run0 :=
  box27034_2_gram67_run0_eq

def box27034_2_gram67 : Tree 12 := .close 10 0xb084b4838043804184b0b34084b3b483b340b320
private theorem box27034_2_gram67_checked : box27034_2_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram66_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram67_run (by decide +kernel)

private def box27034_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram66_right.bind (run row27034Orientation.signs 32 0xb294b9649264b483b35252615231423165b0324061402140213064204210429692b32143504154b054603240429692b350b165b0b340b140b96450b1b460b260b140))).map Grid.toRows)
private def box27034_2_gram68_run0 : Option (Grid 12) := box27034_2_gram68_run0Rows.map Grid.ofRows
private theorem box27034_2_gram68_run0_eq : (box27034_2_gram66_right.bind (run row27034Orientation.signs 32 0xb294b9649264b483b35252615231423165b0324061402140213064204210429692b32143504154b054603240429692b350b165b0b340b140b96450b1b460b260b140)) = box27034_2_gram68_run0 := by decide +kernel

private def box27034_2_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram68_run0.bind (run row27034Orientation.signs 1 0xb294))).map Grid.toRows)
private def box27034_2_gram68_run32 : Option (Grid 12) := box27034_2_gram68_run32Rows.map Grid.ofRows
private theorem box27034_2_gram68_run32_eq : (box27034_2_gram68_run0.bind (run row27034Orientation.signs 1 0xb294)) = box27034_2_gram68_run32 := by decide +kernel

private theorem box27034_2_gram68_run : box27034_2_gram66_right.bind (run row27034Orientation.signs 33 0xb294b9649264b483b35252615231423165b0324061402140213064204210429692b32143504154b054603240429692b350b165b0b340b140b96450b1b460b260b140) = box27034_2_gram68_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0xb294b9649264b483b35252615231423165b0324061402140213064204210429692b32143504154b054603240429692b350b165b0b340b140b96450b1b460b260b140 box27034_2_gram68_run0_eq (box27034_2_gram68_run32_eq)

def box27034_2_gram68 : Tree 12 := .close 33 0xb294b9649264b483b35252615231423165b0324061402140213064204210429692b32143504154b054603240429692b350b165b0b340b140b96450b1b460b260b140
private theorem box27034_2_gram68_checked : box27034_2_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram68_run (by decide +kernel)

def box27034_2_gram66 : Tree 12 := .split 19 0x4210b48380432130b320321084b32130b320321042602130321093644231b460216063406140 0 11 (-57420517328513) box27034_2_gram67 box27034_2_gram68
private theorem box27034_2_gram66_checked : box27034_2_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram66_run box27034_2_gram66_left_eq box27034_2_gram66_right_eq box27034_2_gram67_checked box27034_2_gram68_checked

def box27034_2_gram64 : Tree 12 := .split 8 0x42303210213032102160614061436340 0 6 (50080177180532) box27034_2_gram65 box27034_2_gram66
private theorem box27034_2_gram64_checked : box27034_2_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram64_run box27034_2_gram64_left_eq box27034_2_gram64_right_eq box27034_2_gram65_checked box27034_2_gram66_checked

private def box27034_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram63_right.bind (run row27034Orientation.signs 22 0x9043934121303210914393412130321091439341903191439341904191439341914321606140936461436340))).map Grid.toRows)
private def box27034_2_gram69_run0 : Option (Grid 12) := box27034_2_gram69_run0Rows.map Grid.ofRows
private theorem box27034_2_gram69_run0_eq : (box27034_2_gram63_right.bind (run row27034Orientation.signs 22 0x9043934121303210914393412130321091439341903191439341904191439341914321606140936461436340)) = box27034_2_gram69_run0 := by decide +kernel

private theorem box27034_2_gram69_run : box27034_2_gram63_right.bind (run row27034Orientation.signs 22 0x9043934121303210914393412130321091439341903191439341904191439341914321606140936461436340) = box27034_2_gram69_run0 :=
  box27034_2_gram69_run0_eq

private def box27034_2_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram69_run0 0 0 0 6 (50080177180532) false).map Grid.toRows)
private def box27034_2_gram69_left : Option (Grid 12) := box27034_2_gram69_leftRows.map Grid.ofRows
private theorem box27034_2_gram69_left_eq : splitChild? row27034Orientation.signs box27034_2_gram69_run0 0 0 0 6 (50080177180532) false = box27034_2_gram69_left := by decide +kernel

private def box27034_2_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram69_run0 0 0 0 6 (50080177180532) true).map Grid.toRows)
private def box27034_2_gram69_right : Option (Grid 12) := box27034_2_gram69_rightRows.map Grid.ofRows
private theorem box27034_2_gram69_right_eq : splitChild? row27034Orientation.signs box27034_2_gram69_run0 0 0 0 6 (50080177180532) true = box27034_2_gram69_right := by decide +kernel

private def box27034_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram69_left.bind (run row27034Orientation.signs 5 0x60416021216061406120))).map Grid.toRows)
private def box27034_2_gram70_run0 : Option (Grid 12) := box27034_2_gram70_run0Rows.map Grid.ofRows
private theorem box27034_2_gram70_run0_eq : (box27034_2_gram69_left.bind (run row27034Orientation.signs 5 0x60416021216061406120)) = box27034_2_gram70_run0 := by decide +kernel

private theorem box27034_2_gram70_run : box27034_2_gram69_left.bind (run row27034Orientation.signs 5 0x60416021216061406120) = box27034_2_gram70_run0 :=
  box27034_2_gram70_run0_eq

def box27034_2_gram70 : Tree 12 := .close 5 0x60416021216061406120
private theorem box27034_2_gram70_checked : box27034_2_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram69_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram70_run (by decide +kernel)

private def box27034_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram69_right.bind (run row27034Orientation.signs 2 0x90629231))).map Grid.toRows)
private def box27034_2_gram71_run0 : Option (Grid 12) := box27034_2_gram71_run0Rows.map Grid.ofRows
private theorem box27034_2_gram71_run0_eq : (box27034_2_gram69_right.bind (run row27034Orientation.signs 2 0x90629231)) = box27034_2_gram71_run0 := by decide +kernel

private theorem box27034_2_gram71_run : box27034_2_gram69_right.bind (run row27034Orientation.signs 2 0x90629231) = box27034_2_gram71_run0 :=
  box27034_2_gram71_run0_eq

def box27034_2_gram71 : Tree 12 := .close 2 0x90629231
private theorem box27034_2_gram71_checked : box27034_2_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram69_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram71_run (by decide +kernel)

def box27034_2_gram69 : Tree 12 := .split 22 0x9043934121303210914393412130321091439341903191439341904191439341914321606140936461436340 0 6 (50080177180532) box27034_2_gram70 box27034_2_gram71
private theorem box27034_2_gram69_checked : box27034_2_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram69_run box27034_2_gram69_left_eq box27034_2_gram69_right_eq box27034_2_gram70_checked box27034_2_gram71_checked

def box27034_2_gram63 : Tree 12 := .split 3 0x631061b0b410 4 6 (-63039195157743) box27034_2_gram64 box27034_2_gram69
private theorem box27034_2_gram63_checked : box27034_2_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram62_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram63_run box27034_2_gram63_left_eq box27034_2_gram63_right_eq box27034_2_gram64_checked box27034_2_gram69_checked

private def box27034_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram62_right.bind (run row27034Orientation.signs 3 0x65b050b1b410))).map Grid.toRows)
private def box27034_2_gram72_run0 : Option (Grid 12) := box27034_2_gram72_run0Rows.map Grid.ofRows
private theorem box27034_2_gram72_run0_eq : (box27034_2_gram62_right.bind (run row27034Orientation.signs 3 0x65b050b1b410)) = box27034_2_gram72_run0 := by decide +kernel

private theorem box27034_2_gram72_run : box27034_2_gram62_right.bind (run row27034Orientation.signs 3 0x65b050b1b410) = box27034_2_gram72_run0 :=
  box27034_2_gram72_run0_eq

private def box27034_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram72_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram72_left : Option (Grid 12) := box27034_2_gram72_leftRows.map Grid.ofRows
private theorem box27034_2_gram72_left_eq : splitChild? row27034Orientation.signs box27034_2_gram72_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram72_left := by decide +kernel

private def box27034_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram72_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram72_right : Option (Grid 12) := box27034_2_gram72_rightRows.map Grid.ofRows
private theorem box27034_2_gram72_right_eq : splitChild? row27034Orientation.signs box27034_2_gram72_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram72_right := by decide +kernel

private def box27034_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram72_left.bind (run row27034Orientation.signs 15 0xb064b054504154b0b450504154b0b450504154b0546050b1b140b496b460))).map Grid.toRows)
private def box27034_2_gram73_run0 : Option (Grid 12) := box27034_2_gram73_run0Rows.map Grid.ofRows
private theorem box27034_2_gram73_run0_eq : (box27034_2_gram72_left.bind (run row27034Orientation.signs 15 0xb064b054504154b0b450504154b0b450504154b0546050b1b140b496b460)) = box27034_2_gram73_run0 := by decide +kernel

private theorem box27034_2_gram73_run : box27034_2_gram72_left.bind (run row27034Orientation.signs 15 0xb064b054504154b0b450504154b0b450504154b0546050b1b140b496b460) = box27034_2_gram73_run0 :=
  box27034_2_gram73_run0_eq

def box27034_2_gram73 : Tree 12 := .close 15 0xb064b054504154b0b450504154b0b450504154b0546050b1b140b496b460
private theorem box27034_2_gram73_checked : box27034_2_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram73_run (by decide +kernel)

private def box27034_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram72_right.bind (run row27034Orientation.signs 9 0xb0655064605465b054606540504154606540))).map Grid.toRows)
private def box27034_2_gram74_run0 : Option (Grid 12) := box27034_2_gram74_run0Rows.map Grid.ofRows
private theorem box27034_2_gram74_run0_eq : (box27034_2_gram72_right.bind (run row27034Orientation.signs 9 0xb0655064605465b054606540504154606540)) = box27034_2_gram74_run0 := by decide +kernel

private theorem box27034_2_gram74_run : box27034_2_gram72_right.bind (run row27034Orientation.signs 9 0xb0655064605465b054606540504154606540) = box27034_2_gram74_run0 :=
  box27034_2_gram74_run0_eq

def box27034_2_gram74 : Tree 12 := .close 9 0xb0655064605465b054606540504154606540
private theorem box27034_2_gram74_checked : box27034_2_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram74_run (by decide +kernel)

def box27034_2_gram72 : Tree 12 := .split 3 0x65b050b1b410 4 6 (-63039195157743) box27034_2_gram73 box27034_2_gram74
private theorem box27034_2_gram72_checked : box27034_2_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram62_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram72_run box27034_2_gram72_left_eq box27034_2_gram72_right_eq box27034_2_gram73_checked box27034_2_gram74_checked

def box27034_2_gram62 : Tree 12 := .split 1 0x6140 0 11 (-33573543856892) box27034_2_gram63 box27034_2_gram72
private theorem box27034_2_gram62_checked : box27034_2_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram61_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram62_run box27034_2_gram62_left_eq box27034_2_gram62_right_eq box27034_2_gram63_checked box27034_2_gram72_checked

private theorem box27034_2_gram75_run : box27034_2_gram61_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram61_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram61_right

private def box27034_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram61_right 0 0 0 11 (-33573543856892) false).map Grid.toRows)
private def box27034_2_gram75_left : Option (Grid 12) := box27034_2_gram75_leftRows.map Grid.ofRows
private theorem box27034_2_gram75_left_eq : splitChild? row27034Orientation.signs box27034_2_gram61_right 0 0 0 11 (-33573543856892) false = box27034_2_gram75_left := by decide +kernel

private def box27034_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram61_right 0 0 0 11 (-33573543856892) true).map Grid.toRows)
private def box27034_2_gram75_right : Option (Grid 12) := box27034_2_gram75_rightRows.map Grid.ofRows
private theorem box27034_2_gram75_right_eq : splitChild? row27034Orientation.signs box27034_2_gram61_right 0 0 0 11 (-33573543856892) true = box27034_2_gram75_right := by decide +kernel

private def box27034_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram75_left.bind (run row27034Orientation.signs 7 0x60b2b26060b2b260631060b261b0))).map Grid.toRows)
private def box27034_2_gram76_run0 : Option (Grid 12) := box27034_2_gram76_run0Rows.map Grid.ofRows
private theorem box27034_2_gram76_run0_eq : (box27034_2_gram75_left.bind (run row27034Orientation.signs 7 0x60b2b26060b2b260631060b261b0)) = box27034_2_gram76_run0 := by decide +kernel

private theorem box27034_2_gram76_run : box27034_2_gram75_left.bind (run row27034Orientation.signs 7 0x60b2b26060b2b260631060b261b0) = box27034_2_gram76_run0 :=
  box27034_2_gram76_run0_eq

private def box27034_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram76_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram76_left : Option (Grid 12) := box27034_2_gram76_leftRows.map Grid.ofRows
private theorem box27034_2_gram76_left_eq : splitChild? row27034Orientation.signs box27034_2_gram76_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram76_left := by decide +kernel

private def box27034_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram76_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram76_right : Option (Grid 12) := box27034_2_gram76_rightRows.map Grid.ofRows
private theorem box27034_2_gram76_right_eq : splitChild? row27034Orientation.signs box27034_2_gram76_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram76_right := by decide +kernel

private def box27034_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram76_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram77_run0 : Option (Grid 12) := box27034_2_gram77_run0Rows.map Grid.ofRows
private theorem box27034_2_gram77_run0_eq : (box27034_2_gram76_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram77_run0 := by decide +kernel

private theorem box27034_2_gram77_run : box27034_2_gram76_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram77_run0 :=
  box27034_2_gram77_run0_eq

private def box27034_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram77_run0 0 0 0 11 (-57420517328513) false).map Grid.toRows)
private def box27034_2_gram77_left : Option (Grid 12) := box27034_2_gram77_leftRows.map Grid.ofRows
private theorem box27034_2_gram77_left_eq : splitChild? row27034Orientation.signs box27034_2_gram77_run0 0 0 0 11 (-57420517328513) false = box27034_2_gram77_left := by decide +kernel

private def box27034_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram77_run0 0 0 0 11 (-57420517328513) true).map Grid.toRows)
private def box27034_2_gram77_right : Option (Grid 12) := box27034_2_gram77_rightRows.map Grid.ofRows
private theorem box27034_2_gram77_right_eq : splitChild? row27034Orientation.signs box27034_2_gram77_run0 0 0 0 11 (-57420517328513) true = box27034_2_gram77_right := by decide +kernel

private def box27034_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram77_left.bind (run row27034Orientation.signs 15 0x642042969264642042969264426060b24231b2604230321060b221b0b260))).map Grid.toRows)
private def box27034_2_gram78_run0 : Option (Grid 12) := box27034_2_gram78_run0Rows.map Grid.ofRows
private theorem box27034_2_gram78_run0_eq : (box27034_2_gram77_left.bind (run row27034Orientation.signs 15 0x642042969264642042969264426060b24231b2604230321060b221b0b260)) = box27034_2_gram78_run0 := by decide +kernel

private theorem box27034_2_gram78_run : box27034_2_gram77_left.bind (run row27034Orientation.signs 15 0x642042969264642042969264426060b24231b2604230321060b221b0b260) = box27034_2_gram78_run0 :=
  box27034_2_gram78_run0_eq

def box27034_2_gram78 : Tree 12 := .close 15 0x642042969264642042969264426060b24231b2604230321060b221b0b260
private theorem box27034_2_gram78_checked : box27034_2_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram77_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram78_run (by decide +kernel)

private def box27034_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram77_right.bind (run row27034Orientation.signs 8 0x60b242b0b460b2604230321021b0b410))).map Grid.toRows)
private def box27034_2_gram79_run0 : Option (Grid 12) := box27034_2_gram79_run0Rows.map Grid.ofRows
private theorem box27034_2_gram79_run0_eq : (box27034_2_gram77_right.bind (run row27034Orientation.signs 8 0x60b242b0b460b2604230321021b0b410)) = box27034_2_gram79_run0 := by decide +kernel

private theorem box27034_2_gram79_run : box27034_2_gram77_right.bind (run row27034Orientation.signs 8 0x60b242b0b460b2604230321021b0b410) = box27034_2_gram79_run0 :=
  box27034_2_gram79_run0_eq

private def box27034_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram79_run0 0 0 4 6 (-86682027774671) false).map Grid.toRows)
private def box27034_2_gram79_left : Option (Grid 12) := box27034_2_gram79_leftRows.map Grid.ofRows
private theorem box27034_2_gram79_left_eq : splitChild? row27034Orientation.signs box27034_2_gram79_run0 0 0 4 6 (-86682027774671) false = box27034_2_gram79_left := by decide +kernel

private def box27034_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram79_run0 0 0 4 6 (-86682027774671) true).map Grid.toRows)
private def box27034_2_gram79_right : Option (Grid 12) := box27034_2_gram79_rightRows.map Grid.ofRows
private theorem box27034_2_gram79_right_eq : splitChild? row27034Orientation.signs box27034_2_gram79_run0 0 0 4 6 (-86682027774671) true = box27034_2_gram79_right := by decide +kernel

private def box27034_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram79_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_2_gram80_run0 : Option (Grid 12) := box27034_2_gram80_run0Rows.map Grid.ofRows
private theorem box27034_2_gram80_run0_eq : (box27034_2_gram79_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_2_gram80_run0 := by decide +kernel

private theorem box27034_2_gram80_run : box27034_2_gram79_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_2_gram80_run0 :=
  box27034_2_gram80_run0_eq

def box27034_2_gram80 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_2_gram80_checked : box27034_2_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram79_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram80_run (by decide +kernel)

private def box27034_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram79_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_2_gram81_run0 : Option (Grid 12) := box27034_2_gram81_run0Rows.map Grid.ofRows
private theorem box27034_2_gram81_run0_eq : (box27034_2_gram79_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_2_gram81_run0 := by decide +kernel

private theorem box27034_2_gram81_run : box27034_2_gram79_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_2_gram81_run0 :=
  box27034_2_gram81_run0_eq

def box27034_2_gram81 : Tree 12 := .close 3 0x429692644260
private theorem box27034_2_gram81_checked : box27034_2_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram79_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram81_run (by decide +kernel)

def box27034_2_gram79 : Tree 12 := .split 8 0x60b242b0b460b2604230321021b0b410 4 6 (-86682027774671) box27034_2_gram80 box27034_2_gram81
private theorem box27034_2_gram79_checked : box27034_2_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram77_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram79_run box27034_2_gram79_left_eq box27034_2_gram79_right_eq box27034_2_gram80_checked box27034_2_gram81_checked

def box27034_2_gram77 : Tree 12 := .split 1 0x4296 0 11 (-57420517328513) box27034_2_gram78 box27034_2_gram79
private theorem box27034_2_gram77_checked : box27034_2_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram77_run box27034_2_gram77_left_eq box27034_2_gram77_right_eq box27034_2_gram78_checked box27034_2_gram79_checked

private def box27034_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram76_right.bind (run row27034Orientation.signs 8 0x21303210213032102160614061436340))).map Grid.toRows)
private def box27034_2_gram82_run0 : Option (Grid 12) := box27034_2_gram82_run0Rows.map Grid.ofRows
private theorem box27034_2_gram82_run0_eq : (box27034_2_gram76_right.bind (run row27034Orientation.signs 8 0x21303210213032102160614061436340)) = box27034_2_gram82_run0 := by decide +kernel

private theorem box27034_2_gram82_run : box27034_2_gram76_right.bind (run row27034Orientation.signs 8 0x21303210213032102160614061436340) = box27034_2_gram82_run0 :=
  box27034_2_gram82_run0_eq

private def box27034_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram82_run0 0 0 0 11 (-57420517328513) false).map Grid.toRows)
private def box27034_2_gram82_left : Option (Grid 12) := box27034_2_gram82_leftRows.map Grid.ofRows
private theorem box27034_2_gram82_left_eq : splitChild? row27034Orientation.signs box27034_2_gram82_run0 0 0 0 11 (-57420517328513) false = box27034_2_gram82_left := by decide +kernel

private def box27034_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram82_run0 0 0 0 11 (-57420517328513) true).map Grid.toRows)
private def box27034_2_gram82_right : Option (Grid 12) := box27034_2_gram82_rightRows.map Grid.ofRows
private theorem box27034_2_gram82_right_eq : splitChild? row27034Orientation.signs box27034_2_gram82_run0 0 0 0 11 (-57420517328513) true = box27034_2_gram82_right := by decide +kernel

private def box27034_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram82_left.bind (run row27034Orientation.signs 27 0xb481b480b140843080b484b3b48384b0b460b340b483804360b2b460b260b340b483846360b2b2606340b320321060b221b0b260b410))).map Grid.toRows)
private def box27034_2_gram83_run0 : Option (Grid 12) := box27034_2_gram83_run0Rows.map Grid.ofRows
private theorem box27034_2_gram83_run0_eq : (box27034_2_gram82_left.bind (run row27034Orientation.signs 27 0xb481b480b140843080b484b3b48384b0b460b340b483804360b2b460b260b340b483846360b2b2606340b320321060b221b0b260b410)) = box27034_2_gram83_run0 := by decide +kernel

private theorem box27034_2_gram83_run : box27034_2_gram82_left.bind (run row27034Orientation.signs 27 0xb481b480b140843080b484b3b48384b0b460b340b483804360b2b460b260b340b483846360b2b2606340b320321060b221b0b260b410) = box27034_2_gram83_run0 :=
  box27034_2_gram83_run0_eq

def box27034_2_gram83 : Tree 12 := .close 27 0xb481b480b140843080b484b3b48384b0b460b340b483804360b2b460b260b340b483846360b2b2606340b320321060b221b0b260b410
private theorem box27034_2_gram83_checked : box27034_2_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram82_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram83_run (by decide +kernel)

private def box27034_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram82_right.bind (run row27034Orientation.signs 8 0x60b24231b2604230321060b221b0b260))).map Grid.toRows)
private def box27034_2_gram84_run0 : Option (Grid 12) := box27034_2_gram84_run0Rows.map Grid.ofRows
private theorem box27034_2_gram84_run0_eq : (box27034_2_gram82_right.bind (run row27034Orientation.signs 8 0x60b24231b2604230321060b221b0b260)) = box27034_2_gram84_run0 := by decide +kernel

private theorem box27034_2_gram84_run : box27034_2_gram82_right.bind (run row27034Orientation.signs 8 0x60b24231b2604230321060b221b0b260) = box27034_2_gram84_run0 :=
  box27034_2_gram84_run0_eq

private def box27034_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram84_run0 0 0 4 6 (-39396362540815) false).map Grid.toRows)
private def box27034_2_gram84_left : Option (Grid 12) := box27034_2_gram84_leftRows.map Grid.ofRows
private theorem box27034_2_gram84_left_eq : splitChild? row27034Orientation.signs box27034_2_gram84_run0 0 0 4 6 (-39396362540815) false = box27034_2_gram84_left := by decide +kernel

private def box27034_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram84_run0 0 0 4 6 (-39396362540815) true).map Grid.toRows)
private def box27034_2_gram84_right : Option (Grid 12) := box27034_2_gram84_rightRows.map Grid.ofRows
private theorem box27034_2_gram84_right_eq : splitChild? row27034Orientation.signs box27034_2_gram84_run0 0 0 4 6 (-39396362540815) true = box27034_2_gram84_right := by decide +kernel

private def box27034_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram84_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_2_gram85_run0 : Option (Grid 12) := box27034_2_gram85_run0Rows.map Grid.ofRows
private theorem box27034_2_gram85_run0_eq : (box27034_2_gram84_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_2_gram85_run0 := by decide +kernel

private theorem box27034_2_gram85_run : box27034_2_gram84_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_2_gram85_run0 :=
  box27034_2_gram85_run0_eq

def box27034_2_gram85 : Tree 12 := .close 3 0x429692644260
private theorem box27034_2_gram85_checked : box27034_2_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram84_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram85_run (by decide +kernel)

private def box27034_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram84_right.bind (run row27034Orientation.signs 9 0x319493623240321042969264426021606140))).map Grid.toRows)
private def box27034_2_gram86_run0 : Option (Grid 12) := box27034_2_gram86_run0Rows.map Grid.ofRows
private theorem box27034_2_gram86_run0_eq : (box27034_2_gram84_right.bind (run row27034Orientation.signs 9 0x319493623240321042969264426021606140)) = box27034_2_gram86_run0 := by decide +kernel

private theorem box27034_2_gram86_run : box27034_2_gram84_right.bind (run row27034Orientation.signs 9 0x319493623240321042969264426021606140) = box27034_2_gram86_run0 :=
  box27034_2_gram86_run0_eq

def box27034_2_gram86 : Tree 12 := .close 9 0x319493623240321042969264426021606140
private theorem box27034_2_gram86_checked : box27034_2_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram84_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram86_run (by decide +kernel)

def box27034_2_gram84 : Tree 12 := .split 8 0x60b24231b2604230321060b221b0b260 4 6 (-39396362540815) box27034_2_gram85 box27034_2_gram86
private theorem box27034_2_gram84_checked : box27034_2_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram82_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram84_run box27034_2_gram84_left_eq box27034_2_gram84_right_eq box27034_2_gram85_checked box27034_2_gram86_checked

def box27034_2_gram82 : Tree 12 := .split 8 0x21303210213032102160614061436340 0 11 (-57420517328513) box27034_2_gram83 box27034_2_gram84
private theorem box27034_2_gram82_checked : box27034_2_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram76_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram82_run box27034_2_gram82_left_eq box27034_2_gram82_right_eq box27034_2_gram83_checked box27034_2_gram84_checked

def box27034_2_gram76 : Tree 12 := .split 7 0x60b2b26060b2b260631060b261b0 4 6 (-63039195157743) box27034_2_gram77 box27034_2_gram82
private theorem box27034_2_gram76_checked : box27034_2_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram75_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram76_run box27034_2_gram76_left_eq box27034_2_gram76_right_eq box27034_2_gram77_checked box27034_2_gram82_checked

private def box27034_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram75_right.bind (run row27034Orientation.signs 6 0x60b2b2606140632060b2b410))).map Grid.toRows)
private def box27034_2_gram87_run0 : Option (Grid 12) := box27034_2_gram87_run0Rows.map Grid.ofRows
private theorem box27034_2_gram87_run0_eq : (box27034_2_gram75_right.bind (run row27034Orientation.signs 6 0x60b2b2606140632060b2b410)) = box27034_2_gram87_run0 := by decide +kernel

private theorem box27034_2_gram87_run : box27034_2_gram75_right.bind (run row27034Orientation.signs 6 0x60b2b2606140632060b2b410) = box27034_2_gram87_run0 :=
  box27034_2_gram87_run0_eq

private def box27034_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram87_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram87_left : Option (Grid 12) := box27034_2_gram87_leftRows.map Grid.ofRows
private theorem box27034_2_gram87_left_eq : splitChild? row27034Orientation.signs box27034_2_gram87_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram87_left := by decide +kernel

private def box27034_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram87_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram87_right : Option (Grid 12) := box27034_2_gram87_rightRows.map Grid.ofRows
private theorem box27034_2_gram87_right_eq : splitChild? row27034Orientation.signs box27034_2_gram87_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram87_right := by decide +kernel

private def box27034_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram87_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_2_gram88_run0 : Option (Grid 12) := box27034_2_gram88_run0Rows.map Grid.ofRows
private theorem box27034_2_gram88_run0_eq : (box27034_2_gram87_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_2_gram88_run0 := by decide +kernel

private theorem box27034_2_gram88_run : box27034_2_gram87_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_2_gram88_run0 :=
  box27034_2_gram88_run0_eq

private def box27034_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram88_run0 0 0 0 6 (118009117570237) false).map Grid.toRows)
private def box27034_2_gram88_left : Option (Grid 12) := box27034_2_gram88_leftRows.map Grid.ofRows
private theorem box27034_2_gram88_left_eq : splitChild? row27034Orientation.signs box27034_2_gram88_run0 0 0 0 6 (118009117570237) false = box27034_2_gram88_left := by decide +kernel

private def box27034_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram88_run0 0 0 0 6 (118009117570237) true).map Grid.toRows)
private def box27034_2_gram88_right : Option (Grid 12) := box27034_2_gram88_rightRows.map Grid.ofRows
private theorem box27034_2_gram88_right_eq : splitChild? row27034Orientation.signs box27034_2_gram88_run0 0 0 0 6 (118009117570237) true = box27034_2_gram88_right := by decide +kernel

private def box27034_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram88_left.bind (run row27034Orientation.signs 14 0x4296926442606420429692644296926442969264426042b0b460b260))).map Grid.toRows)
private def box27034_2_gram89_run0 : Option (Grid 12) := box27034_2_gram89_run0Rows.map Grid.ofRows
private theorem box27034_2_gram89_run0_eq : (box27034_2_gram88_left.bind (run row27034Orientation.signs 14 0x4296926442606420429692644296926442969264426042b0b460b260)) = box27034_2_gram89_run0 := by decide +kernel

private theorem box27034_2_gram89_run : box27034_2_gram88_left.bind (run row27034Orientation.signs 14 0x4296926442606420429692644296926442969264426042b0b460b260) = box27034_2_gram89_run0 :=
  box27034_2_gram89_run0_eq

def box27034_2_gram89 : Tree 12 := .close 14 0x4296926442606420429692644296926442969264426042b0b460b260
private theorem box27034_2_gram89_checked : box27034_2_gram89.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram88_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram89_run (by decide +kernel)

private def box27034_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram88_right.bind (run row27034Orientation.signs 14 0x64204296926442604231421060b2b260216061436340631061b06140))).map Grid.toRows)
private def box27034_2_gram90_run0 : Option (Grid 12) := box27034_2_gram90_run0Rows.map Grid.ofRows
private theorem box27034_2_gram90_run0_eq : (box27034_2_gram88_right.bind (run row27034Orientation.signs 14 0x64204296926442604231421060b2b260216061436340631061b06140)) = box27034_2_gram90_run0 := by decide +kernel

private theorem box27034_2_gram90_run : box27034_2_gram88_right.bind (run row27034Orientation.signs 14 0x64204296926442604231421060b2b260216061436340631061b06140) = box27034_2_gram90_run0 :=
  box27034_2_gram90_run0_eq

def box27034_2_gram90 : Tree 12 := .close 14 0x64204296926442604231421060b2b260216061436340631061b06140
private theorem box27034_2_gram90_checked : box27034_2_gram90.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram88_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram90_run (by decide +kernel)

def box27034_2_gram88 : Tree 12 := .split 1 0x4296 0 6 (118009117570237) box27034_2_gram89 box27034_2_gram90
private theorem box27034_2_gram88_checked : box27034_2_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram87_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram88_run box27034_2_gram88_left_eq box27034_2_gram88_right_eq box27034_2_gram89_checked box27034_2_gram90_checked

private def box27034_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram87_right.bind (run row27034Orientation.signs 9 0x614363406310614363106143631061436340))).map Grid.toRows)
private def box27034_2_gram91_run0 : Option (Grid 12) := box27034_2_gram91_run0Rows.map Grid.ofRows
private theorem box27034_2_gram91_run0_eq : (box27034_2_gram87_right.bind (run row27034Orientation.signs 9 0x614363406310614363106143631061436340)) = box27034_2_gram91_run0 := by decide +kernel

private theorem box27034_2_gram91_run : box27034_2_gram87_right.bind (run row27034Orientation.signs 9 0x614363406310614363106143631061436340) = box27034_2_gram91_run0 :=
  box27034_2_gram91_run0_eq

private def box27034_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram91_run0 0 0 0 6 (118009117570237) false).map Grid.toRows)
private def box27034_2_gram91_left : Option (Grid 12) := box27034_2_gram91_leftRows.map Grid.ofRows
private theorem box27034_2_gram91_left_eq : splitChild? row27034Orientation.signs box27034_2_gram91_run0 0 0 0 6 (118009117570237) false = box27034_2_gram91_left := by decide +kernel

private def box27034_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram91_run0 0 0 0 6 (118009117570237) true).map Grid.toRows)
private def box27034_2_gram91_right : Option (Grid 12) := box27034_2_gram91_rightRows.map Grid.ofRows
private theorem box27034_2_gram91_right_eq : splitChild? row27034Orientation.signs box27034_2_gram91_run0 0 0 0 6 (118009117570237) true = box27034_2_gram91_right := by decide +kernel

private def box27034_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram91_left.bind (run row27034Orientation.signs 15 0x40b5b451504154b0b14054635061b45165b0b4605460b4105061b1606140))).map Grid.toRows)
private def box27034_2_gram92_run0 : Option (Grid 12) := box27034_2_gram92_run0Rows.map Grid.ofRows
private theorem box27034_2_gram92_run0_eq : (box27034_2_gram91_left.bind (run row27034Orientation.signs 15 0x40b5b451504154b0b14054635061b45165b0b4605460b4105061b1606140)) = box27034_2_gram92_run0 := by decide +kernel

private theorem box27034_2_gram92_run : box27034_2_gram91_left.bind (run row27034Orientation.signs 15 0x40b5b451504154b0b14054635061b45165b0b4605460b4105061b1606140) = box27034_2_gram92_run0 :=
  box27034_2_gram92_run0_eq

def box27034_2_gram92 : Tree 12 := .close 15 0x40b5b451504154b0b14054635061b45165b0b4605460b4105061b1606140
private theorem box27034_2_gram92_checked : box27034_2_gram92.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram92_run (by decide +kernel)

private def box27034_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram91_right.bind (run row27034Orientation.signs 5 0x42109064506121606140))).map Grid.toRows)
private def box27034_2_gram93_run0 : Option (Grid 12) := box27034_2_gram93_run0Rows.map Grid.ofRows
private theorem box27034_2_gram93_run0_eq : (box27034_2_gram91_right.bind (run row27034Orientation.signs 5 0x42109064506121606140)) = box27034_2_gram93_run0 := by decide +kernel

private theorem box27034_2_gram93_run : box27034_2_gram91_right.bind (run row27034Orientation.signs 5 0x42109064506121606140) = box27034_2_gram93_run0 :=
  box27034_2_gram93_run0_eq

private def box27034_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram93_run0 0 0 0 11 (-9726570385272) false).map Grid.toRows)
private def box27034_2_gram93_left : Option (Grid 12) := box27034_2_gram93_leftRows.map Grid.ofRows
private theorem box27034_2_gram93_left_eq : splitChild? row27034Orientation.signs box27034_2_gram93_run0 0 0 0 11 (-9726570385272) false = box27034_2_gram93_left := by decide +kernel

private def box27034_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram93_run0 0 0 0 11 (-9726570385272) true).map Grid.toRows)
private def box27034_2_gram93_right : Option (Grid 12) := box27034_2_gram93_rightRows.map Grid.ofRows
private theorem box27034_2_gram93_right_eq : splitChild? row27034Orientation.signs box27034_2_gram93_run0 0 0 0 11 (-9726570385272) true = box27034_2_gram93_right := by decide +kernel

private def box27034_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram93_left.bind (run row27034Orientation.signs 21 0x90439362906293419031926491439362934132b04260b3409264916442b0b460b260634060b2b260b410))).map Grid.toRows)
private def box27034_2_gram94_run0 : Option (Grid 12) := box27034_2_gram94_run0Rows.map Grid.ofRows
private theorem box27034_2_gram94_run0_eq : (box27034_2_gram93_left.bind (run row27034Orientation.signs 21 0x90439362906293419031926491439362934132b04260b3409264916442b0b460b260634060b2b260b410)) = box27034_2_gram94_run0 := by decide +kernel

private theorem box27034_2_gram94_run : box27034_2_gram93_left.bind (run row27034Orientation.signs 21 0x90439362906293419031926491439362934132b04260b3409264916442b0b460b260634060b2b260b410) = box27034_2_gram94_run0 :=
  box27034_2_gram94_run0_eq

def box27034_2_gram94 : Tree 12 := .close 21 0x90439362906293419031926491439362934132b04260b3409264916442b0b460b260634060b2b260b410
private theorem box27034_2_gram94_checked : box27034_2_gram94.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram93_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram94_run (by decide +kernel)

private def box27034_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram93_right.bind (run row27034Orientation.signs 29 0x30949364906490549362954164b054b092b032b0b450b3406340b96491649062504154b0b460b4109264546360b2506165b042b0b260b160b430))).map Grid.toRows)
private def box27034_2_gram95_run0 : Option (Grid 12) := box27034_2_gram95_run0Rows.map Grid.ofRows
private theorem box27034_2_gram95_run0_eq : (box27034_2_gram93_right.bind (run row27034Orientation.signs 29 0x30949364906490549362954164b054b092b032b0b450b3406340b96491649062504154b0b460b4109264546360b2506165b042b0b260b160b430)) = box27034_2_gram95_run0 := by decide +kernel

private theorem box27034_2_gram95_run : box27034_2_gram93_right.bind (run row27034Orientation.signs 29 0x30949364906490549362954164b054b092b032b0b450b3406340b96491649062504154b0b460b4109264546360b2506165b042b0b260b160b430) = box27034_2_gram95_run0 :=
  box27034_2_gram95_run0_eq

def box27034_2_gram95 : Tree 12 := .close 29 0x30949364906490549362954164b054b092b032b0b450b3406340b96491649062504154b0b460b4109264546360b2506165b042b0b260b160b430
private theorem box27034_2_gram95_checked : box27034_2_gram95.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram93_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram95_run (by decide +kernel)

def box27034_2_gram93 : Tree 12 := .split 5 0x42109064506121606140 0 11 (-9726570385272) box27034_2_gram94 box27034_2_gram95
private theorem box27034_2_gram93_checked : box27034_2_gram93.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram91_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram93_run box27034_2_gram93_left_eq box27034_2_gram93_right_eq box27034_2_gram94_checked box27034_2_gram95_checked

def box27034_2_gram91 : Tree 12 := .split 9 0x614363406310614363106143631061436340 0 6 (118009117570237) box27034_2_gram92 box27034_2_gram93
private theorem box27034_2_gram91_checked : box27034_2_gram91.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram87_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram91_run box27034_2_gram91_left_eq box27034_2_gram91_right_eq box27034_2_gram92_checked box27034_2_gram93_checked

def box27034_2_gram87 : Tree 12 := .split 6 0x60b2b2606140632060b2b410 4 6 (-63039195157743) box27034_2_gram88 box27034_2_gram91
private theorem box27034_2_gram87_checked : box27034_2_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram75_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram87_run box27034_2_gram87_left_eq box27034_2_gram87_right_eq box27034_2_gram88_checked box27034_2_gram91_checked

def box27034_2_gram75 : Tree 12 := .split 0 0x0 0 11 (-33573543856892) box27034_2_gram76 box27034_2_gram87
private theorem box27034_2_gram75_checked : box27034_2_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram61_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram75_run box27034_2_gram75_left_eq box27034_2_gram75_right_eq box27034_2_gram76_checked box27034_2_gram87_checked

def box27034_2_gram61 : Tree 12 := .split 0 0x0 0 6 (84406824437179) box27034_2_gram62 box27034_2_gram75
private theorem box27034_2_gram61_checked : box27034_2_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram61_run box27034_2_gram61_left_eq box27034_2_gram61_right_eq box27034_2_gram62_checked box27034_2_gram75_checked

def box27034_2_gram7 : Tree 12 := .split 0 0x0 4 6 (-110324860391599) box27034_2_gram8 box27034_2_gram61
theorem box27034_2_gram7_checked : box27034_2_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram7_run box27034_2_gram7_left_eq box27034_2_gram7_right_eq box27034_2_gram8_checked box27034_2_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
