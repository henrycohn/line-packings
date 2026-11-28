module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram7_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_3_gram8_run0 : Option (Grid 12) := box27034_3_gram8_run0Rows.map Grid.ofRows
private theorem box27034_3_gram8_run0_eq : (box27034_3_gram7_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_3_gram8_run0 := by decide +kernel

private theorem box27034_3_gram8_run : box27034_3_gram7_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_3_gram8_run0 :=
  box27034_3_gram8_run0_eq

private def box27034_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram8_run0 0 0 0 6 (85181993922612) false).map Grid.toRows)
private def box27034_3_gram8_left : Option (Grid 12) := box27034_3_gram8_leftRows.map Grid.ofRows
private theorem box27034_3_gram8_left_eq : splitChild? row27034Orientation.signs box27034_3_gram8_run0 0 0 0 6 (85181993922612) false = box27034_3_gram8_left := by decide +kernel

private def box27034_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram8_run0 0 0 0 6 (85181993922612) true).map Grid.toRows)
private def box27034_3_gram8_right : Option (Grid 12) := box27034_3_gram8_rightRows.map Grid.ofRows
private theorem box27034_3_gram8_right_eq : splitChild? row27034Orientation.signs box27034_3_gram8_run0 0 0 0 6 (85181993922612) true = box27034_3_gram8_right := by decide +kernel

private def box27034_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram8_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_3_gram9_run0 : Option (Grid 12) := box27034_3_gram9_run0Rows.map Grid.ofRows
private theorem box27034_3_gram9_run0_eq : (box27034_3_gram8_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_3_gram9_run0 := by decide +kernel

private theorem box27034_3_gram9_run : box27034_3_gram8_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_3_gram9_run0 :=
  box27034_3_gram9_run0_eq

private def box27034_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram9_run0 0 0 0 11 (-32721792207815) false).map Grid.toRows)
private def box27034_3_gram9_left : Option (Grid 12) := box27034_3_gram9_leftRows.map Grid.ofRows
private theorem box27034_3_gram9_left_eq : splitChild? row27034Orientation.signs box27034_3_gram9_run0 0 0 0 11 (-32721792207815) false = box27034_3_gram9_left := by decide +kernel

private def box27034_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram9_run0 0 0 0 11 (-32721792207815) true).map Grid.toRows)
private def box27034_3_gram9_right : Option (Grid 12) := box27034_3_gram9_rightRows.map Grid.ofRows
private theorem box27034_3_gram9_right_eq : splitChild? row27034Orientation.signs box27034_3_gram9_run0 0 0 0 11 (-32721792207815) true = box27034_3_gram9_right := by decide +kernel

private def box27034_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_3_gram10_run0 : Option (Grid 12) := box27034_3_gram10_run0Rows.map Grid.ofRows
private theorem box27034_3_gram10_run0_eq : (box27034_3_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_3_gram10_run0 := by decide +kernel

private theorem box27034_3_gram10_run : box27034_3_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_3_gram10_run0 :=
  box27034_3_gram10_run0_eq

private def box27034_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram10_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram10_left : Option (Grid 12) := box27034_3_gram10_leftRows.map Grid.ofRows
private theorem box27034_3_gram10_left_eq : splitChild? row27034Orientation.signs box27034_3_gram10_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram10_left := by decide +kernel

private def box27034_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram10_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram10_right : Option (Grid 12) := box27034_3_gram10_rightRows.map Grid.ofRows
private theorem box27034_3_gram10_right_eq : splitChild? row27034Orientation.signs box27034_3_gram10_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram10_right := by decide +kernel

private def box27034_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram10_left.bind (run row27034Orientation.signs 32 0x90b49083b964986486b161b086b4b480b1408430b41098b480b4b084b4808430b41080b4b0848430b41080b4b084b964b4808430b41080b4b084843080b4b480843080b4843080b484b3b340b3109364b140b49663946140))).map Grid.toRows)
private def box27034_3_gram11_run0 : Option (Grid 12) := box27034_3_gram11_run0Rows.map Grid.ofRows
private theorem box27034_3_gram11_run0_eq : (box27034_3_gram10_left.bind (run row27034Orientation.signs 32 0x90b49083b964986486b161b086b4b480b1408430b41098b480b4b084b4808430b41080b4b0848430b41080b4b084b964b4808430b41080b4b084843080b4b480843080b4843080b484b3b340b3109364b140b49663946140)) = box27034_3_gram11_run0 := by decide +kernel

private def box27034_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram11_run0.bind (run row27034Orientation.signs 12 0x90b49083b964986486b161b086b4b480b1408430b41098b4))).map Grid.toRows)
private def box27034_3_gram11_run32 : Option (Grid 12) := box27034_3_gram11_run32Rows.map Grid.ofRows
private theorem box27034_3_gram11_run32_eq : (box27034_3_gram11_run0.bind (run row27034Orientation.signs 12 0x90b49083b964986486b161b086b4b480b1408430b41098b4)) = box27034_3_gram11_run32 := by decide +kernel

private theorem box27034_3_gram11_run : box27034_3_gram10_left.bind (run row27034Orientation.signs 44 0x90b49083b964986486b161b086b4b480b1408430b41098b480b4b084b4808430b41080b4b0848430b41080b4b084b964b4808430b41080b4b084843080b4b480843080b4843080b484b3b340b3109364b140b49663946140) = box27034_3_gram11_run32 :=
  run_from_eq row27034Orientation.signs 32 12 0x90b49083b964986486b161b086b4b480b1408430b41098b480b4b084b4808430b41080b4b0848430b41080b4b084b964b4808430b41080b4b084843080b4b480843080b4843080b484b3b340b3109364b140b49663946140 box27034_3_gram11_run0_eq (box27034_3_gram11_run32_eq)

private def box27034_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram11_run32 0 0 0 6 (51005129539627) false).map Grid.toRows)
private def box27034_3_gram11_left : Option (Grid 12) := box27034_3_gram11_leftRows.map Grid.ofRows
private theorem box27034_3_gram11_left_eq : splitChild? row27034Orientation.signs box27034_3_gram11_run32 0 0 0 6 (51005129539627) false = box27034_3_gram11_left := by decide +kernel

private def box27034_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram11_run32 0 0 0 6 (51005129539627) true).map Grid.toRows)
private def box27034_3_gram11_right : Option (Grid 12) := box27034_3_gram11_rightRows.map Grid.ofRows
private theorem box27034_3_gram11_right_eq : splitChild? row27034Orientation.signs box27034_3_gram11_run32 0 0 0 6 (51005129539627) true = box27034_3_gram11_right := by decide +kernel

private def box27034_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram11_left.bind (run row27034Orientation.signs 5 0xb08484b0b490b960b940))).map Grid.toRows)
private def box27034_3_gram12_run0 : Option (Grid 12) := box27034_3_gram12_run0Rows.map Grid.ofRows
private theorem box27034_3_gram12_run0_eq : (box27034_3_gram11_left.bind (run row27034Orientation.signs 5 0xb08484b0b490b960b940)) = box27034_3_gram12_run0 := by decide +kernel

private theorem box27034_3_gram12_run : box27034_3_gram11_left.bind (run row27034Orientation.signs 5 0xb08484b0b490b960b940) = box27034_3_gram12_run0 :=
  box27034_3_gram12_run0_eq

def box27034_3_gram12 : Tree 12 := .close 5 0xb08484b0b490b960b940
private theorem box27034_3_gram12_checked : box27034_3_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram12_run (by decide +kernel)

private def box27034_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram11_right.bind (run row27034Orientation.signs 3 0x609490629260))).map Grid.toRows)
private def box27034_3_gram13_run0 : Option (Grid 12) := box27034_3_gram13_run0Rows.map Grid.ofRows
private theorem box27034_3_gram13_run0_eq : (box27034_3_gram11_right.bind (run row27034Orientation.signs 3 0x609490629260)) = box27034_3_gram13_run0 := by decide +kernel

private theorem box27034_3_gram13_run : box27034_3_gram11_right.bind (run row27034Orientation.signs 3 0x609490629260) = box27034_3_gram13_run0 :=
  box27034_3_gram13_run0_eq

def box27034_3_gram13 : Tree 12 := .close 3 0x609490629260
private theorem box27034_3_gram13_checked : box27034_3_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram13_run (by decide +kernel)

def box27034_3_gram11 : Tree 12 := .split 44 0x90b49083b964986486b161b086b4b480b1408430b41098b480b4b084b4808430b41080b4b0848430b41080b4b084b964b4808430b41080b4b084843080b4b480843080b4843080b484b3b340b3109364b140b49663946140 0 6 (51005129539627) box27034_3_gram12 box27034_3_gram13
private theorem box27034_3_gram11_checked : box27034_3_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram11_run box27034_3_gram11_left_eq box27034_3_gram11_right_eq box27034_3_gram12_checked box27034_3_gram13_checked

private def box27034_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram10_right.bind (run row27034Orientation.signs 2 0xb340b460))).map Grid.toRows)
private def box27034_3_gram14_run0 : Option (Grid 12) := box27034_3_gram14_run0Rows.map Grid.ofRows
private theorem box27034_3_gram14_run0_eq : (box27034_3_gram10_right.bind (run row27034Orientation.signs 2 0xb340b460)) = box27034_3_gram14_run0 := by decide +kernel

private theorem box27034_3_gram14_run : box27034_3_gram10_right.bind (run row27034Orientation.signs 2 0xb340b460) = box27034_3_gram14_run0 :=
  box27034_3_gram14_run0_eq

private def box27034_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram14_run0 0 0 0 6 (51005129539627) false).map Grid.toRows)
private def box27034_3_gram14_left : Option (Grid 12) := box27034_3_gram14_leftRows.map Grid.ofRows
private theorem box27034_3_gram14_left_eq : splitChild? row27034Orientation.signs box27034_3_gram14_run0 0 0 0 6 (51005129539627) false = box27034_3_gram14_left := by decide +kernel

private def box27034_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram14_run0 0 0 0 6 (51005129539627) true).map Grid.toRows)
private def box27034_3_gram14_right : Option (Grid 12) := box27034_3_gram14_rightRows.map Grid.ofRows
private theorem box27034_3_gram14_right_eq : splitChild? row27034Orientation.signs box27034_3_gram14_run0 0 0 0 6 (51005129539627) true = box27034_3_gram14_right := by decide +kernel

private def box27034_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram14_left.bind (run row27034Orientation.signs 20 0xb084b483804384b0b480b46080b4b084843080b4843080b4843080b4843080b484b38061b4606140))).map Grid.toRows)
private def box27034_3_gram15_run0 : Option (Grid 12) := box27034_3_gram15_run0Rows.map Grid.ofRows
private theorem box27034_3_gram15_run0_eq : (box27034_3_gram14_left.bind (run row27034Orientation.signs 20 0xb084b483804384b0b480b46080b4b084843080b4843080b4843080b4843080b484b38061b4606140)) = box27034_3_gram15_run0 := by decide +kernel

private theorem box27034_3_gram15_run : box27034_3_gram14_left.bind (run row27034Orientation.signs 20 0xb084b483804384b0b480b46080b4b084843080b4843080b4843080b4843080b484b38061b4606140) = box27034_3_gram15_run0 :=
  box27034_3_gram15_run0_eq

def box27034_3_gram15 : Tree 12 := .close 20 0xb084b483804384b0b480b46080b4b084843080b4843080b4843080b4843080b484b38061b4606140
private theorem box27034_3_gram15_checked : box27034_3_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram15_run (by decide +kernel)

private def box27034_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram14_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_3_gram16_run0 : Option (Grid 12) := box27034_3_gram16_run0Rows.map Grid.ofRows
private theorem box27034_3_gram16_run0_eq : (box27034_3_gram14_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_3_gram16_run0 := by decide +kernel

private theorem box27034_3_gram16_run : box27034_3_gram14_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_3_gram16_run0 :=
  box27034_3_gram16_run0_eq

private def box27034_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram16_run0 0 0 0 11 (-56520534105221) false).map Grid.toRows)
private def box27034_3_gram16_left : Option (Grid 12) := box27034_3_gram16_leftRows.map Grid.ofRows
private theorem box27034_3_gram16_left_eq : splitChild? row27034Orientation.signs box27034_3_gram16_run0 0 0 0 11 (-56520534105221) false = box27034_3_gram16_left := by decide +kernel

private def box27034_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram16_run0 0 0 0 11 (-56520534105221) true).map Grid.toRows)
private def box27034_3_gram16_right : Option (Grid 12) := box27034_3_gram16_rightRows.map Grid.ofRows
private theorem box27034_3_gram16_right_eq : splitChild? row27034Orientation.signs box27034_3_gram16_run0 0 0 0 11 (-56520534105221) true = box27034_3_gram16_right := by decide +kernel

private def box27034_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram16_left.bind (run row27034Orientation.signs 14 0xb083804384b080b484b3b4838043b34084b3b483b340b483b340b410))).map Grid.toRows)
private def box27034_3_gram17_run0 : Option (Grid 12) := box27034_3_gram17_run0Rows.map Grid.ofRows
private theorem box27034_3_gram17_run0_eq : (box27034_3_gram16_left.bind (run row27034Orientation.signs 14 0xb083804384b080b484b3b4838043b34084b3b483b340b483b340b410)) = box27034_3_gram17_run0 := by decide +kernel

private theorem box27034_3_gram17_run : box27034_3_gram16_left.bind (run row27034Orientation.signs 14 0xb083804384b080b484b3b4838043b34084b3b483b340b483b340b410) = box27034_3_gram17_run0 :=
  box27034_3_gram17_run0_eq

def box27034_3_gram17 : Tree 12 := .close 14 0xb083804384b080b484b3b4838043b34084b3b483b340b483b340b410
private theorem box27034_3_gram17_checked : box27034_3_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram17_run (by decide +kernel)

private def box27034_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram16_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_3_gram18_run0 : Option (Grid 12) := box27034_3_gram18_run0Rows.map Grid.ofRows
private theorem box27034_3_gram18_run0_eq : (box27034_3_gram16_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_3_gram18_run0 := by decide +kernel

private theorem box27034_3_gram18_run : box27034_3_gram16_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_3_gram18_run0 :=
  box27034_3_gram18_run0_eq

private def box27034_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram18_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram18_left : Option (Grid 12) := box27034_3_gram18_leftRows.map Grid.ofRows
private theorem box27034_3_gram18_left_eq : splitChild? row27034Orientation.signs box27034_3_gram18_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram18_left := by decide +kernel

private def box27034_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram18_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram18_right : Option (Grid 12) := box27034_3_gram18_rightRows.map Grid.ofRows
private theorem box27034_3_gram18_right_eq : splitChild? row27034Orientation.signs box27034_3_gram18_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram18_right := by decide +kernel

private def box27034_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram18_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram19_run0 : Option (Grid 12) := box27034_3_gram19_run0Rows.map Grid.ofRows
private theorem box27034_3_gram19_run0_eq : (box27034_3_gram18_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_3_gram19_run0 := by decide +kernel

private theorem box27034_3_gram19_run : box27034_3_gram18_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_3_gram19_run0 :=
  box27034_3_gram19_run0_eq

def box27034_3_gram19 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_3_gram19_checked : box27034_3_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram19_run (by decide +kernel)

private def box27034_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram18_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram20_run0 : Option (Grid 12) := box27034_3_gram20_run0Rows.map Grid.ofRows
private theorem box27034_3_gram20_run0_eq : (box27034_3_gram18_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_3_gram20_run0 := by decide +kernel

private theorem box27034_3_gram20_run : box27034_3_gram18_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_3_gram20_run0 :=
  box27034_3_gram20_run0_eq

def box27034_3_gram20 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_3_gram20_checked : box27034_3_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram20_run (by decide +kernel)

def box27034_3_gram18 : Tree 12 := .split 1 0xb260 4 6 (-134601616162645) box27034_3_gram19 box27034_3_gram20
private theorem box27034_3_gram18_checked : box27034_3_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram18_run box27034_3_gram18_left_eq box27034_3_gram18_right_eq box27034_3_gram19_checked box27034_3_gram20_checked

def box27034_3_gram16 : Tree 12 := .split 4 0x9043936463406310 0 11 (-56520534105221) box27034_3_gram17 box27034_3_gram18
private theorem box27034_3_gram16_checked : box27034_3_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram16_run box27034_3_gram16_left_eq box27034_3_gram16_right_eq box27034_3_gram17_checked box27034_3_gram18_checked

def box27034_3_gram14 : Tree 12 := .split 2 0xb340b460 0 6 (51005129539627) box27034_3_gram15 box27034_3_gram16
private theorem box27034_3_gram14_checked : box27034_3_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram14_run box27034_3_gram14_left_eq box27034_3_gram14_right_eq box27034_3_gram15_checked box27034_3_gram16_checked

def box27034_3_gram10 : Tree 12 := .split 2 0x61b0b410 4 6 (-158156286363845) box27034_3_gram11 box27034_3_gram14
private theorem box27034_3_gram10_checked : box27034_3_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram10_run box27034_3_gram10_left_eq box27034_3_gram10_right_eq box27034_3_gram11_checked box27034_3_gram14_checked

private def box27034_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram9_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram21_run0 : Option (Grid 12) := box27034_3_gram21_run0Rows.map Grid.ofRows
private theorem box27034_3_gram21_run0_eq : (box27034_3_gram9_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram21_run0 := by decide +kernel

private theorem box27034_3_gram21_run : box27034_3_gram9_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram21_run0 :=
  box27034_3_gram21_run0_eq

private def box27034_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram21_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram21_left : Option (Grid 12) := box27034_3_gram21_leftRows.map Grid.ofRows
private theorem box27034_3_gram21_left_eq : splitChild? row27034Orientation.signs box27034_3_gram21_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram21_left := by decide +kernel

private def box27034_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram21_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram21_right : Option (Grid 12) := box27034_3_gram21_rightRows.map Grid.ofRows
private theorem box27034_3_gram21_right_eq : splitChild? row27034Orientation.signs box27034_3_gram21_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram21_right := by decide +kernel

private def box27034_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram21_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_3_gram22_run0 : Option (Grid 12) := box27034_3_gram22_run0Rows.map Grid.ofRows
private theorem box27034_3_gram22_run0_eq : (box27034_3_gram21_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_3_gram22_run0 := by decide +kernel

private theorem box27034_3_gram22_run : box27034_3_gram21_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_3_gram22_run0 :=
  box27034_3_gram22_run0_eq

private def box27034_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram22_run0 0 0 0 6 (51005129539627) false).map Grid.toRows)
private def box27034_3_gram22_left : Option (Grid 12) := box27034_3_gram22_leftRows.map Grid.ofRows
private theorem box27034_3_gram22_left_eq : splitChild? row27034Orientation.signs box27034_3_gram22_run0 0 0 0 6 (51005129539627) false = box27034_3_gram22_left := by decide +kernel

private def box27034_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram22_run0 0 0 0 6 (51005129539627) true).map Grid.toRows)
private def box27034_3_gram22_right : Option (Grid 12) := box27034_3_gram22_rightRows.map Grid.ofRows
private theorem box27034_3_gram22_right_eq : splitChild? row27034Orientation.signs box27034_3_gram22_run0 0 0 0 6 (51005129539627) true = box27034_3_gram22_right := by decide +kernel

private def box27034_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram22_left.bind (run row27034Orientation.signs 10 0xb09690b4b96464b0b94090b6b496b96464b0b460))).map Grid.toRows)
private def box27034_3_gram23_run0 : Option (Grid 12) := box27034_3_gram23_run0Rows.map Grid.ofRows
private theorem box27034_3_gram23_run0_eq : (box27034_3_gram22_left.bind (run row27034Orientation.signs 10 0xb09690b4b96464b0b94090b6b496b96464b0b460)) = box27034_3_gram23_run0 := by decide +kernel

private theorem box27034_3_gram23_run : box27034_3_gram22_left.bind (run row27034Orientation.signs 10 0xb09690b4b96464b0b94090b6b496b96464b0b460) = box27034_3_gram23_run0 :=
  box27034_3_gram23_run0_eq

def box27034_3_gram23 : Tree 12 := .close 10 0xb09690b4b96464b0b94090b6b496b96464b0b460
private theorem box27034_3_gram23_checked : box27034_3_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram23_run (by decide +kernel)

private def box27034_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram22_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_3_gram24_run0 : Option (Grid 12) := box27034_3_gram24_run0Rows.map Grid.ofRows
private theorem box27034_3_gram24_run0_eq : (box27034_3_gram22_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_3_gram24_run0 := by decide +kernel

private theorem box27034_3_gram24_run : box27034_3_gram22_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_3_gram24_run0 :=
  box27034_3_gram24_run0_eq

private def box27034_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram24_run0 0 0 0 11 (-8923050310409) false).map Grid.toRows)
private def box27034_3_gram24_left : Option (Grid 12) := box27034_3_gram24_leftRows.map Grid.ofRows
private theorem box27034_3_gram24_left_eq : splitChild? row27034Orientation.signs box27034_3_gram24_run0 0 0 0 11 (-8923050310409) false = box27034_3_gram24_left := by decide +kernel

private def box27034_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram24_run0 0 0 0 11 (-8923050310409) true).map Grid.toRows)
private def box27034_3_gram24_right : Option (Grid 12) := box27034_3_gram24_rightRows.map Grid.ofRows
private theorem box27034_3_gram24_right_eq : splitChild? row27034Orientation.signs box27034_3_gram24_run0 0 0 0 11 (-8923050310409) true = box27034_3_gram24_right := by decide +kernel

private def box27034_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram24_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260))).map Grid.toRows)
private def box27034_3_gram25_run0 : Option (Grid 12) := box27034_3_gram25_run0Rows.map Grid.ofRows
private theorem box27034_3_gram25_run0_eq : (box27034_3_gram24_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260)) = box27034_3_gram25_run0 := by decide +kernel

private theorem box27034_3_gram25_run : box27034_3_gram24_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260) = box27034_3_gram25_run0 :=
  box27034_3_gram25_run0_eq

private def box27034_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram25_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram25_left : Option (Grid 12) := box27034_3_gram25_leftRows.map Grid.ofRows
private theorem box27034_3_gram25_left_eq : splitChild? row27034Orientation.signs box27034_3_gram25_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram25_left := by decide +kernel

private def box27034_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram25_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram25_right : Option (Grid 12) := box27034_3_gram25_rightRows.map Grid.ofRows
private theorem box27034_3_gram25_right_eq : splitChild? row27034Orientation.signs box27034_3_gram25_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram25_right := by decide +kernel

private def box27034_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964))).map Grid.toRows)
private def box27034_3_gram26_run0 : Option (Grid 12) := box27034_3_gram26_run0Rows.map Grid.ofRows
private theorem box27034_3_gram26_run0_eq : (box27034_3_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964)) = box27034_3_gram26_run0 := by decide +kernel

private theorem box27034_3_gram26_run : box27034_3_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964) = box27034_3_gram26_run0 :=
  box27034_3_gram26_run0_eq

def box27034_3_gram26 : Tree 12 := .close 6 0x9064906292b0b96090b4b964
private theorem box27034_3_gram26_checked : box27034_3_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram26_run (by decide +kernel)

private def box27034_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram25_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram27_run0 : Option (Grid 12) := box27034_3_gram27_run0Rows.map Grid.ofRows
private theorem box27034_3_gram27_run0_eq : (box27034_3_gram25_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_3_gram27_run0 := by decide +kernel

private theorem box27034_3_gram27_run : box27034_3_gram25_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_3_gram27_run0 :=
  box27034_3_gram27_run0_eq

def box27034_3_gram27 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_3_gram27_checked : box27034_3_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram27_run (by decide +kernel)

def box27034_3_gram25 : Tree 12 := .split 6 0x904393646340631061b0b260 4 6 (-181710956565045) box27034_3_gram26 box27034_3_gram27
private theorem box27034_3_gram25_checked : box27034_3_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram25_run box27034_3_gram25_left_eq box27034_3_gram25_right_eq box27034_3_gram26_checked box27034_3_gram27_checked

private def box27034_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram24_right.bind (run row27034Orientation.signs 7 0x904393646340631061b0b140b460))).map Grid.toRows)
private def box27034_3_gram28_run0 : Option (Grid 12) := box27034_3_gram28_run0Rows.map Grid.ofRows
private theorem box27034_3_gram28_run0_eq : (box27034_3_gram24_right.bind (run row27034Orientation.signs 7 0x904393646340631061b0b140b460)) = box27034_3_gram28_run0 := by decide +kernel

private theorem box27034_3_gram28_run : box27034_3_gram24_right.bind (run row27034Orientation.signs 7 0x904393646340631061b0b140b460) = box27034_3_gram28_run0 :=
  box27034_3_gram28_run0_eq

private def box27034_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram28_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram28_left : Option (Grid 12) := box27034_3_gram28_leftRows.map Grid.ofRows
private theorem box27034_3_gram28_left_eq : splitChild? row27034Orientation.signs box27034_3_gram28_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram28_left := by decide +kernel

private def box27034_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram28_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram28_right : Option (Grid 12) := box27034_3_gram28_rightRows.map Grid.ofRows
private theorem box27034_3_gram28_right_eq : splitChild? row27034Orientation.signs box27034_3_gram28_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram28_right := by decide +kernel

private def box27034_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram28_left.bind (run row27034Orientation.signs 3 0x964090b4b964))).map Grid.toRows)
private def box27034_3_gram29_run0 : Option (Grid 12) := box27034_3_gram29_run0Rows.map Grid.ofRows
private theorem box27034_3_gram29_run0_eq : (box27034_3_gram28_left.bind (run row27034Orientation.signs 3 0x964090b4b964)) = box27034_3_gram29_run0 := by decide +kernel

private theorem box27034_3_gram29_run : box27034_3_gram28_left.bind (run row27034Orientation.signs 3 0x964090b4b964) = box27034_3_gram29_run0 :=
  box27034_3_gram29_run0_eq

def box27034_3_gram29 : Tree 12 := .close 3 0x964090b4b964
private theorem box27034_3_gram29_checked : box27034_3_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram29_run (by decide +kernel)

private def box27034_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram28_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_3_gram30_run0 : Option (Grid 12) := box27034_3_gram30_run0Rows.map Grid.ofRows
private theorem box27034_3_gram30_run0_eq : (box27034_3_gram28_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_3_gram30_run0 := by decide +kernel

private theorem box27034_3_gram30_run : box27034_3_gram28_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_3_gram30_run0 :=
  box27034_3_gram30_run0_eq

def box27034_3_gram30 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_3_gram30_checked : box27034_3_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram30_run (by decide +kernel)

def box27034_3_gram28 : Tree 12 := .split 7 0x904393646340631061b0b140b460 4 6 (-181710956565045) box27034_3_gram29 box27034_3_gram30
private theorem box27034_3_gram28_checked : box27034_3_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram28_run box27034_3_gram28_left_eq box27034_3_gram28_right_eq box27034_3_gram29_checked box27034_3_gram30_checked

def box27034_3_gram24 : Tree 12 := .split 1 0x6140 0 11 (-8923050310409) box27034_3_gram25 box27034_3_gram28
private theorem box27034_3_gram24_checked : box27034_3_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram24_run box27034_3_gram24_left_eq box27034_3_gram24_right_eq box27034_3_gram25_checked box27034_3_gram28_checked

def box27034_3_gram22 : Tree 12 := .split 2 0xb496b460 0 6 (51005129539627) box27034_3_gram23 box27034_3_gram24
private theorem box27034_3_gram22_checked : box27034_3_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram22_run box27034_3_gram22_left_eq box27034_3_gram22_right_eq box27034_3_gram23_checked box27034_3_gram24_checked

private def box27034_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram21_right.bind (run row27034Orientation.signs 8 0xb96464b0b940b496b940b496b940b460))).map Grid.toRows)
private def box27034_3_gram31_run0 : Option (Grid 12) := box27034_3_gram31_run0Rows.map Grid.ofRows
private theorem box27034_3_gram31_run0_eq : (box27034_3_gram21_right.bind (run row27034Orientation.signs 8 0xb96464b0b940b496b940b496b940b460)) = box27034_3_gram31_run0 := by decide +kernel

private theorem box27034_3_gram31_run : box27034_3_gram21_right.bind (run row27034Orientation.signs 8 0xb96464b0b940b496b940b496b940b460) = box27034_3_gram31_run0 :=
  box27034_3_gram31_run0_eq

def box27034_3_gram31 : Tree 12 := .close 8 0xb96464b0b940b496b940b496b940b460
private theorem box27034_3_gram31_checked : box27034_3_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram31_run (by decide +kernel)

def box27034_3_gram21 : Tree 12 := .split 1 0xb410 4 6 (-158156286363845) box27034_3_gram22 box27034_3_gram31
private theorem box27034_3_gram21_checked : box27034_3_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram21_run box27034_3_gram21_left_eq box27034_3_gram21_right_eq box27034_3_gram22_checked box27034_3_gram31_checked

def box27034_3_gram9 : Tree 12 := .split 2 0x90626140 0 11 (-32721792207815) box27034_3_gram10 box27034_3_gram21
private theorem box27034_3_gram9_checked : box27034_3_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram9_run box27034_3_gram9_left_eq box27034_3_gram9_right_eq box27034_3_gram10_checked box27034_3_gram21_checked

private theorem box27034_3_gram32_run : box27034_3_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram8_right

private def box27034_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram8_right 0 0 0 11 (-32721792207815) false).map Grid.toRows)
private def box27034_3_gram32_left : Option (Grid 12) := box27034_3_gram32_leftRows.map Grid.ofRows
private theorem box27034_3_gram32_left_eq : splitChild? row27034Orientation.signs box27034_3_gram8_right 0 0 0 11 (-32721792207815) false = box27034_3_gram32_left := by decide +kernel

private def box27034_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram8_right 0 0 0 11 (-32721792207815) true).map Grid.toRows)
private def box27034_3_gram32_right : Option (Grid 12) := box27034_3_gram32_rightRows.map Grid.ofRows
private theorem box27034_3_gram32_right_eq : splitChild? row27034Orientation.signs box27034_3_gram8_right 0 0 0 11 (-32721792207815) true = box27034_3_gram32_right := by decide +kernel

private def box27034_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram32_left.bind (run row27034Orientation.signs 7 0x6310b460614060b261b021b0b410))).map Grid.toRows)
private def box27034_3_gram33_run0 : Option (Grid 12) := box27034_3_gram33_run0Rows.map Grid.ofRows
private theorem box27034_3_gram33_run0_eq : (box27034_3_gram32_left.bind (run row27034Orientation.signs 7 0x6310b460614060b261b021b0b410)) = box27034_3_gram33_run0 := by decide +kernel

private theorem box27034_3_gram33_run : box27034_3_gram32_left.bind (run row27034Orientation.signs 7 0x6310b460614060b261b021b0b410) = box27034_3_gram33_run0 :=
  box27034_3_gram33_run0_eq

private def box27034_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram33_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram33_left : Option (Grid 12) := box27034_3_gram33_leftRows.map Grid.ofRows
private theorem box27034_3_gram33_left_eq : splitChild? row27034Orientation.signs box27034_3_gram33_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram33_left := by decide +kernel

private def box27034_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram33_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram33_right : Option (Grid 12) := box27034_3_gram33_rightRows.map Grid.ofRows
private theorem box27034_3_gram33_right_eq : splitChild? row27034Orientation.signs box27034_3_gram33_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram33_right := by decide +kernel

private def box27034_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram33_left.bind (run row27034Orientation.signs 32 0xb490b460b9866094b0849864906286b192b1b26191b061b02160b14061408430b98690b480b4b084b964986460b286b1b261b4802160b14061408430b41098b480b4b08460b2b261843080b4843080b484b3b340b140b320321090b6b964b46021606140))).map Grid.toRows)
private def box27034_3_gram34_run0 : Option (Grid 12) := box27034_3_gram34_run0Rows.map Grid.ofRows
private theorem box27034_3_gram34_run0_eq : (box27034_3_gram33_left.bind (run row27034Orientation.signs 32 0xb490b460b9866094b0849864906286b192b1b26191b061b02160b14061408430b98690b480b4b084b964986460b286b1b261b4802160b14061408430b41098b480b4b08460b2b261843080b4843080b484b3b340b140b320321090b6b964b46021606140)) = box27034_3_gram34_run0 := by decide +kernel

private def box27034_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram34_run0.bind (run row27034Orientation.signs 18 0xb490b460b9866094b0849864906286b192b1b26191b061b02160b14061408430b98690b4))).map Grid.toRows)
private def box27034_3_gram34_run32 : Option (Grid 12) := box27034_3_gram34_run32Rows.map Grid.ofRows
private theorem box27034_3_gram34_run32_eq : (box27034_3_gram34_run0.bind (run row27034Orientation.signs 18 0xb490b460b9866094b0849864906286b192b1b26191b061b02160b14061408430b98690b4)) = box27034_3_gram34_run32 := by decide +kernel

private theorem box27034_3_gram34_run : box27034_3_gram33_left.bind (run row27034Orientation.signs 50 0xb490b460b9866094b0849864906286b192b1b26191b061b02160b14061408430b98690b480b4b084b964986460b286b1b261b4802160b14061408430b41098b480b4b08460b2b261843080b4843080b484b3b340b140b320321090b6b964b46021606140) = box27034_3_gram34_run32 :=
  run_from_eq row27034Orientation.signs 32 18 0xb490b460b9866094b0849864906286b192b1b26191b061b02160b14061408430b98690b480b4b084b964986460b286b1b261b4802160b14061408430b41098b480b4b08460b2b261843080b4843080b484b3b340b140b320321090b6b964b46021606140 box27034_3_gram34_run0_eq (box27034_3_gram34_run32_eq)

def box27034_3_gram34 : Tree 12 := .close 50 0xb490b460b9866094b0849864906286b192b1b26191b061b02160b14061408430b98690b480b4b084b964986460b286b1b261b4802160b14061408430b41098b480b4b08460b2b261843080b4843080b484b3b340b140b320321090b6b964b46021606140
private theorem box27034_3_gram34_checked : box27034_3_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram34_run (by decide +kernel)

private theorem box27034_3_gram35_run : box27034_3_gram33_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram33_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram33_right

private def box27034_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram33_right 0 0 0 11 (-56520534105221) false).map Grid.toRows)
private def box27034_3_gram35_left : Option (Grid 12) := box27034_3_gram35_leftRows.map Grid.ofRows
private theorem box27034_3_gram35_left_eq : splitChild? row27034Orientation.signs box27034_3_gram33_right 0 0 0 11 (-56520534105221) false = box27034_3_gram35_left := by decide +kernel

private def box27034_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram33_right 0 0 0 11 (-56520534105221) true).map Grid.toRows)
private def box27034_3_gram35_right : Option (Grid 12) := box27034_3_gram35_rightRows.map Grid.ofRows
private theorem box27034_3_gram35_right_eq : splitChild? row27034Orientation.signs box27034_3_gram33_right 0 0 0 11 (-56520534105221) true = box27034_3_gram35_right := by decide +kernel

private def box27034_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram35_left.bind (run row27034Orientation.signs 9 0x804384b0b46080b484b360b2b460b340b410))).map Grid.toRows)
private def box27034_3_gram36_run0 : Option (Grid 12) := box27034_3_gram36_run0Rows.map Grid.ofRows
private theorem box27034_3_gram36_run0_eq : (box27034_3_gram35_left.bind (run row27034Orientation.signs 9 0x804384b0b46080b484b360b2b460b340b410)) = box27034_3_gram36_run0 := by decide +kernel

private theorem box27034_3_gram36_run : box27034_3_gram35_left.bind (run row27034Orientation.signs 9 0x804384b0b46080b484b360b2b460b340b410) = box27034_3_gram36_run0 :=
  box27034_3_gram36_run0_eq

def box27034_3_gram36 : Tree 12 := .close 9 0x804384b0b46080b484b360b2b460b340b410
private theorem box27034_3_gram36_checked : box27034_3_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram36_run (by decide +kernel)

private def box27034_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram35_right.bind (run row27034Orientation.signs 11 0xb260904360b2b460b260936460b2b260634060b2b260))).map Grid.toRows)
private def box27034_3_gram37_run0 : Option (Grid 12) := box27034_3_gram37_run0Rows.map Grid.ofRows
private theorem box27034_3_gram37_run0_eq : (box27034_3_gram35_right.bind (run row27034Orientation.signs 11 0xb260904360b2b460b260936460b2b260634060b2b260)) = box27034_3_gram37_run0 := by decide +kernel

private theorem box27034_3_gram37_run : box27034_3_gram35_right.bind (run row27034Orientation.signs 11 0xb260904360b2b460b260936460b2b260634060b2b260) = box27034_3_gram37_run0 :=
  box27034_3_gram37_run0_eq

private def box27034_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram37_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram37_left : Option (Grid 12) := box27034_3_gram37_leftRows.map Grid.ofRows
private theorem box27034_3_gram37_left_eq : splitChild? row27034Orientation.signs box27034_3_gram37_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram37_left := by decide +kernel

private def box27034_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram37_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram37_right : Option (Grid 12) := box27034_3_gram37_rightRows.map Grid.ofRows
private theorem box27034_3_gram37_right_eq : splitChild? row27034Orientation.signs box27034_3_gram37_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram37_right := by decide +kernel

private def box27034_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram37_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram38_run0 : Option (Grid 12) := box27034_3_gram38_run0Rows.map Grid.ofRows
private theorem box27034_3_gram38_run0_eq : (box27034_3_gram37_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_3_gram38_run0 := by decide +kernel

private theorem box27034_3_gram38_run : box27034_3_gram37_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_3_gram38_run0 :=
  box27034_3_gram38_run0_eq

def box27034_3_gram38 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_3_gram38_checked : box27034_3_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram38_run (by decide +kernel)

private def box27034_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram37_right.bind (run row27034Orientation.signs 6 0xb0949064906292b690b6b964))).map Grid.toRows)
private def box27034_3_gram39_run0 : Option (Grid 12) := box27034_3_gram39_run0Rows.map Grid.ofRows
private theorem box27034_3_gram39_run0_eq : (box27034_3_gram37_right.bind (run row27034Orientation.signs 6 0xb0949064906292b690b6b964)) = box27034_3_gram39_run0 := by decide +kernel

private theorem box27034_3_gram39_run : box27034_3_gram37_right.bind (run row27034Orientation.signs 6 0xb0949064906292b690b6b964) = box27034_3_gram39_run0 :=
  box27034_3_gram39_run0_eq

def box27034_3_gram39 : Tree 12 := .close 6 0xb0949064906292b690b6b964
private theorem box27034_3_gram39_checked : box27034_3_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram39_run (by decide +kernel)

def box27034_3_gram37 : Tree 12 := .split 11 0xb260904360b2b460b260936460b2b260634060b2b260 4 6 (-134601616162645) box27034_3_gram38 box27034_3_gram39
private theorem box27034_3_gram37_checked : box27034_3_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram37_run box27034_3_gram37_left_eq box27034_3_gram37_right_eq box27034_3_gram38_checked box27034_3_gram39_checked

def box27034_3_gram35 : Tree 12 := .split 0 0x0 0 11 (-56520534105221) box27034_3_gram36 box27034_3_gram37
private theorem box27034_3_gram35_checked : box27034_3_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram35_run box27034_3_gram35_left_eq box27034_3_gram35_right_eq box27034_3_gram36_checked box27034_3_gram37_checked

def box27034_3_gram33 : Tree 12 := .split 7 0x6310b460614060b261b021b0b410 4 6 (-158156286363845) box27034_3_gram34 box27034_3_gram35
private theorem box27034_3_gram33_checked : box27034_3_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram33_run box27034_3_gram33_left_eq box27034_3_gram33_right_eq box27034_3_gram34_checked box27034_3_gram35_checked

private def box27034_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram32_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram40_run0 : Option (Grid 12) := box27034_3_gram40_run0Rows.map Grid.ofRows
private theorem box27034_3_gram40_run0_eq : (box27034_3_gram32_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram40_run0 := by decide +kernel

private theorem box27034_3_gram40_run : box27034_3_gram32_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram40_run0 :=
  box27034_3_gram40_run0_eq

private def box27034_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram40_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram40_left : Option (Grid 12) := box27034_3_gram40_leftRows.map Grid.ofRows
private theorem box27034_3_gram40_left_eq : splitChild? row27034Orientation.signs box27034_3_gram40_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram40_left := by decide +kernel

private def box27034_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram40_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram40_right : Option (Grid 12) := box27034_3_gram40_rightRows.map Grid.ofRows
private theorem box27034_3_gram40_right_eq : splitChild? row27034Orientation.signs box27034_3_gram40_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram40_right := by decide +kernel

private def box27034_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram40_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_3_gram41_run0 : Option (Grid 12) := box27034_3_gram41_run0Rows.map Grid.ofRows
private theorem box27034_3_gram41_run0_eq : (box27034_3_gram40_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_3_gram41_run0 := by decide +kernel

private theorem box27034_3_gram41_run : box27034_3_gram40_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_3_gram41_run0 :=
  box27034_3_gram41_run0_eq

private def box27034_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram41_run0 0 0 0 6 (118647205940265) false).map Grid.toRows)
private def box27034_3_gram41_left : Option (Grid 12) := box27034_3_gram41_leftRows.map Grid.ofRows
private theorem box27034_3_gram41_left_eq : splitChild? row27034Orientation.signs box27034_3_gram41_run0 0 0 0 6 (118647205940265) false = box27034_3_gram41_left := by decide +kernel

private def box27034_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram41_run0 0 0 0 6 (118647205940265) true).map Grid.toRows)
private def box27034_3_gram41_right : Option (Grid 12) := box27034_3_gram41_rightRows.map Grid.ofRows
private theorem box27034_3_gram41_right_eq : splitChild? row27034Orientation.signs box27034_3_gram41_run0 0 0 0 6 (118647205940265) true = box27034_3_gram41_right := by decide +kernel

private def box27034_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram41_left.bind (run row27034Orientation.signs 3 0x936490626340))).map Grid.toRows)
private def box27034_3_gram42_run0 : Option (Grid 12) := box27034_3_gram42_run0Rows.map Grid.ofRows
private theorem box27034_3_gram42_run0_eq : (box27034_3_gram41_left.bind (run row27034Orientation.signs 3 0x936490626340)) = box27034_3_gram42_run0 := by decide +kernel

private theorem box27034_3_gram42_run : box27034_3_gram41_left.bind (run row27034Orientation.signs 3 0x936490626340) = box27034_3_gram42_run0 :=
  box27034_3_gram42_run0_eq

private def box27034_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram42_run0 0 0 0 11 (-8923050310409) false).map Grid.toRows)
private def box27034_3_gram42_left : Option (Grid 12) := box27034_3_gram42_leftRows.map Grid.ofRows
private theorem box27034_3_gram42_left_eq : splitChild? row27034Orientation.signs box27034_3_gram42_run0 0 0 0 11 (-8923050310409) false = box27034_3_gram42_left := by decide +kernel

private def box27034_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram42_run0 0 0 0 11 (-8923050310409) true).map Grid.toRows)
private def box27034_3_gram42_right : Option (Grid 12) := box27034_3_gram42_rightRows.map Grid.ofRows
private theorem box27034_3_gram42_right_eq : splitChild? row27034Orientation.signs box27034_3_gram42_run0 0 0 0 11 (-8923050310409) true = box27034_3_gram42_right := by decide +kernel

private def box27034_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram42_left.bind (run row27034Orientation.signs 3 0x9043b260b410))).map Grid.toRows)
private def box27034_3_gram43_run0 : Option (Grid 12) := box27034_3_gram43_run0Rows.map Grid.ofRows
private theorem box27034_3_gram43_run0_eq : (box27034_3_gram42_left.bind (run row27034Orientation.signs 3 0x9043b260b410)) = box27034_3_gram43_run0 := by decide +kernel

private theorem box27034_3_gram43_run : box27034_3_gram42_left.bind (run row27034Orientation.signs 3 0x9043b260b410) = box27034_3_gram43_run0 :=
  box27034_3_gram43_run0_eq

private def box27034_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram43_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram43_left : Option (Grid 12) := box27034_3_gram43_leftRows.map Grid.ofRows
private theorem box27034_3_gram43_left_eq : splitChild? row27034Orientation.signs box27034_3_gram43_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram43_left := by decide +kernel

private def box27034_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram43_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram43_right : Option (Grid 12) := box27034_3_gram43_rightRows.map Grid.ofRows
private theorem box27034_3_gram43_right_eq : splitChild? row27034Orientation.signs box27034_3_gram43_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram43_right := by decide +kernel

private def box27034_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram43_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram44_run0 : Option (Grid 12) := box27034_3_gram44_run0Rows.map Grid.ofRows
private theorem box27034_3_gram44_run0_eq : (box27034_3_gram43_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460)) = box27034_3_gram44_run0 := by decide +kernel

private theorem box27034_3_gram44_run : box27034_3_gram43_left.bind (run row27034Orientation.signs 8 0x92b0b290b960b92092b690b4b964b460) = box27034_3_gram44_run0 :=
  box27034_3_gram44_run0_eq

def box27034_3_gram44 : Tree 12 := .close 8 0x92b0b290b960b92092b690b4b964b460
private theorem box27034_3_gram44_checked : box27034_3_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram44_run (by decide +kernel)

private def box27034_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram43_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_3_gram45_run0 : Option (Grid 12) := box27034_3_gram45_run0Rows.map Grid.ofRows
private theorem box27034_3_gram45_run0_eq : (box27034_3_gram43_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_3_gram45_run0 := by decide +kernel

private theorem box27034_3_gram45_run : box27034_3_gram43_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_3_gram45_run0 :=
  box27034_3_gram45_run0_eq

def box27034_3_gram45 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_3_gram45_checked : box27034_3_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram45_run (by decide +kernel)

def box27034_3_gram43 : Tree 12 := .split 3 0x9043b260b410 4 6 (-181710956565045) box27034_3_gram44 box27034_3_gram45
private theorem box27034_3_gram43_checked : box27034_3_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram43_run box27034_3_gram43_left_eq box27034_3_gram43_right_eq box27034_3_gram44_checked box27034_3_gram45_checked

private def box27034_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram42_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_3_gram46_run0 : Option (Grid 12) := box27034_3_gram46_run0Rows.map Grid.ofRows
private theorem box27034_3_gram46_run0_eq : (box27034_3_gram42_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_3_gram46_run0 := by decide +kernel

private theorem box27034_3_gram46_run : box27034_3_gram42_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_3_gram46_run0 :=
  box27034_3_gram46_run0_eq

private def box27034_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram46_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram46_left : Option (Grid 12) := box27034_3_gram46_leftRows.map Grid.ofRows
private theorem box27034_3_gram46_left_eq : splitChild? row27034Orientation.signs box27034_3_gram46_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram46_left := by decide +kernel

private def box27034_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram46_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram46_right : Option (Grid 12) := box27034_3_gram46_rightRows.map Grid.ofRows
private theorem box27034_3_gram46_right_eq : splitChild? row27034Orientation.signs box27034_3_gram46_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram46_right := by decide +kernel

private def box27034_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram46_left.bind (run row27034Orientation.signs 7 0xb094906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_3_gram47_run0 : Option (Grid 12) := box27034_3_gram47_run0Rows.map Grid.ofRows
private theorem box27034_3_gram47_run0_eq : (box27034_3_gram46_left.bind (run row27034Orientation.signs 7 0xb094906292b690b6b496b964b460)) = box27034_3_gram47_run0 := by decide +kernel

private theorem box27034_3_gram47_run : box27034_3_gram46_left.bind (run row27034Orientation.signs 7 0xb094906292b690b6b496b964b460) = box27034_3_gram47_run0 :=
  box27034_3_gram47_run0_eq

def box27034_3_gram47 : Tree 12 := .close 7 0xb094906292b690b6b496b964b460
private theorem box27034_3_gram47_checked : box27034_3_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram47_run (by decide +kernel)

private def box27034_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram46_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_3_gram48_run0 : Option (Grid 12) := box27034_3_gram48_run0Rows.map Grid.ofRows
private theorem box27034_3_gram48_run0_eq : (box27034_3_gram46_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340)) = box27034_3_gram48_run0 := by decide +kernel

private theorem box27034_3_gram48_run : box27034_3_gram46_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340) = box27034_3_gram48_run0 :=
  box27034_3_gram48_run0_eq

def box27034_3_gram48 : Tree 12 := .close 8 0xb960b92092b690b4b9649063b4606340
private theorem box27034_3_gram48_checked : box27034_3_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram48_run (by decide +kernel)

def box27034_3_gram46 : Tree 12 := .split 2 0xb260b410 4 6 (-181710956565045) box27034_3_gram47 box27034_3_gram48
private theorem box27034_3_gram46_checked : box27034_3_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram46_run box27034_3_gram46_left_eq box27034_3_gram46_right_eq box27034_3_gram47_checked box27034_3_gram48_checked

def box27034_3_gram42 : Tree 12 := .split 3 0x936490626340 0 11 (-8923050310409) box27034_3_gram43 box27034_3_gram46
private theorem box27034_3_gram42_checked : box27034_3_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram42_run box27034_3_gram42_left_eq box27034_3_gram42_right_eq box27034_3_gram43_checked box27034_3_gram46_checked

private def box27034_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram41_right.bind (run row27034Orientation.signs 2 0x90b660b2))).map Grid.toRows)
private def box27034_3_gram49_run0 : Option (Grid 12) := box27034_3_gram49_run0Rows.map Grid.ofRows
private theorem box27034_3_gram49_run0_eq : (box27034_3_gram41_right.bind (run row27034Orientation.signs 2 0x90b660b2)) = box27034_3_gram49_run0 := by decide +kernel

private theorem box27034_3_gram49_run : box27034_3_gram41_right.bind (run row27034Orientation.signs 2 0x90b660b2) = box27034_3_gram49_run0 :=
  box27034_3_gram49_run0_eq

private def box27034_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram49_run0 0 0 0 11 (-8923050310409) false).map Grid.toRows)
private def box27034_3_gram49_left : Option (Grid 12) := box27034_3_gram49_leftRows.map Grid.ofRows
private theorem box27034_3_gram49_left_eq : splitChild? row27034Orientation.signs box27034_3_gram49_run0 0 0 0 11 (-8923050310409) false = box27034_3_gram49_left := by decide +kernel

private def box27034_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram49_run0 0 0 0 11 (-8923050310409) true).map Grid.toRows)
private def box27034_3_gram49_right : Option (Grid 12) := box27034_3_gram49_rightRows.map Grid.ofRows
private theorem box27034_3_gram49_right_eq : splitChild? row27034Orientation.signs box27034_3_gram49_run0 0 0 0 11 (-8923050310409) true = box27034_3_gram49_right := by decide +kernel

private def box27034_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram49_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410))).map Grid.toRows)
private def box27034_3_gram50_run0 : Option (Grid 12) := box27034_3_gram50_run0Rows.map Grid.ofRows
private theorem box27034_3_gram50_run0_eq : (box27034_3_gram49_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410)) = box27034_3_gram50_run0 := by decide +kernel

private theorem box27034_3_gram50_run : box27034_3_gram49_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410) = box27034_3_gram50_run0 :=
  box27034_3_gram50_run0_eq

def box27034_3_gram50 : Tree 12 := .close 8 0x906292b690b4b96460b2b460b260b410
private theorem box27034_3_gram50_checked : box27034_3_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram50_run (by decide +kernel)

private def box27034_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram49_right.bind (run row27034Orientation.signs 4 0x9062b460b26090b6))).map Grid.toRows)
private def box27034_3_gram51_run0 : Option (Grid 12) := box27034_3_gram51_run0Rows.map Grid.ofRows
private theorem box27034_3_gram51_run0_eq : (box27034_3_gram49_right.bind (run row27034Orientation.signs 4 0x9062b460b26090b6)) = box27034_3_gram51_run0 := by decide +kernel

private theorem box27034_3_gram51_run : box27034_3_gram49_right.bind (run row27034Orientation.signs 4 0x9062b460b26090b6) = box27034_3_gram51_run0 :=
  box27034_3_gram51_run0_eq

private def box27034_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram51_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram51_left : Option (Grid 12) := box27034_3_gram51_leftRows.map Grid.ofRows
private theorem box27034_3_gram51_left_eq : splitChild? row27034Orientation.signs box27034_3_gram51_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram51_left := by decide +kernel

private def box27034_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram51_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram51_right : Option (Grid 12) := box27034_3_gram51_rightRows.map Grid.ofRows
private theorem box27034_3_gram51_right_eq : splitChild? row27034Orientation.signs box27034_3_gram51_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram51_right := by decide +kernel

private def box27034_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram51_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460))).map Grid.toRows)
private def box27034_3_gram52_run0 : Option (Grid 12) := box27034_3_gram52_run0Rows.map Grid.ofRows
private theorem box27034_3_gram52_run0_eq : (box27034_3_gram51_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460)) = box27034_3_gram52_run0 := by decide +kernel

private theorem box27034_3_gram52_run : box27034_3_gram51_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460) = box27034_3_gram52_run0 :=
  box27034_3_gram52_run0_eq

def box27034_3_gram52 : Tree 12 := .close 5 0x906292b690b4b964b460
private theorem box27034_3_gram52_checked : box27034_3_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram52_run (by decide +kernel)

private def box27034_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram51_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_3_gram53_run0 : Option (Grid 12) := box27034_3_gram53_run0Rows.map Grid.ofRows
private theorem box27034_3_gram53_run0_eq : (box27034_3_gram51_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_3_gram53_run0 := by decide +kernel

private theorem box27034_3_gram53_run : box27034_3_gram51_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_3_gram53_run0 :=
  box27034_3_gram53_run0_eq

def box27034_3_gram53 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_3_gram53_checked : box27034_3_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram53_run (by decide +kernel)

def box27034_3_gram51 : Tree 12 := .split 4 0x9062b460b26090b6 4 6 (-181710956565045) box27034_3_gram52 box27034_3_gram53
private theorem box27034_3_gram51_checked : box27034_3_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram49_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram51_run box27034_3_gram51_left_eq box27034_3_gram51_right_eq box27034_3_gram52_checked box27034_3_gram53_checked

def box27034_3_gram49 : Tree 12 := .split 2 0x90b660b2 0 11 (-8923050310409) box27034_3_gram50 box27034_3_gram51
private theorem box27034_3_gram49_checked : box27034_3_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram49_run box27034_3_gram49_left_eq box27034_3_gram49_right_eq box27034_3_gram50_checked box27034_3_gram51_checked

def box27034_3_gram41 : Tree 12 := .split 2 0xb4966394 0 6 (118647205940265) box27034_3_gram42 box27034_3_gram49
private theorem box27034_3_gram41_checked : box27034_3_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram41_run box27034_3_gram41_left_eq box27034_3_gram41_right_eq box27034_3_gram42_checked box27034_3_gram49_checked

private theorem box27034_3_gram54_run : box27034_3_gram40_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram40_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram40_right

private def box27034_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram40_right 0 0 0 6 (118647205940265) false).map Grid.toRows)
private def box27034_3_gram54_left : Option (Grid 12) := box27034_3_gram54_leftRows.map Grid.ofRows
private theorem box27034_3_gram54_left_eq : splitChild? row27034Orientation.signs box27034_3_gram40_right 0 0 0 6 (118647205940265) false = box27034_3_gram54_left := by decide +kernel

private def box27034_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram40_right 0 0 0 6 (118647205940265) true).map Grid.toRows)
private def box27034_3_gram54_right : Option (Grid 12) := box27034_3_gram54_rightRows.map Grid.ofRows
private theorem box27034_3_gram54_right_eq : splitChild? row27034Orientation.signs box27034_3_gram40_right 0 0 0 6 (118647205940265) true = box27034_3_gram54_right := by decide +kernel

private def box27034_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram54_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140))).map Grid.toRows)
private def box27034_3_gram55_run0 : Option (Grid 12) := box27034_3_gram55_run0Rows.map Grid.ofRows
private theorem box27034_3_gram55_run0_eq : (box27034_3_gram54_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140)) = box27034_3_gram55_run0 := by decide +kernel

private theorem box27034_3_gram55_run : box27034_3_gram54_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140) = box27034_3_gram55_run0 :=
  box27034_3_gram55_run0_eq

private def box27034_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram55_run0 0 0 0 11 (-8923050310409) false).map Grid.toRows)
private def box27034_3_gram55_left : Option (Grid 12) := box27034_3_gram55_leftRows.map Grid.ofRows
private theorem box27034_3_gram55_left_eq : splitChild? row27034Orientation.signs box27034_3_gram55_run0 0 0 0 11 (-8923050310409) false = box27034_3_gram55_left := by decide +kernel

private def box27034_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram55_run0 0 0 0 11 (-8923050310409) true).map Grid.toRows)
private def box27034_3_gram55_right : Option (Grid 12) := box27034_3_gram55_rightRows.map Grid.ofRows
private theorem box27034_3_gram55_right_eq : splitChild? row27034Orientation.signs box27034_3_gram55_run0 0 0 0 11 (-8923050310409) true = box27034_3_gram55_right := by decide +kernel

private def box27034_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram55_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_3_gram56_run0 : Option (Grid 12) := box27034_3_gram56_run0Rows.map Grid.ofRows
private theorem box27034_3_gram56_run0_eq : (box27034_3_gram55_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_3_gram56_run0 := by decide +kernel

private theorem box27034_3_gram56_run : box27034_3_gram55_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_3_gram56_run0 :=
  box27034_3_gram56_run0_eq

private def box27034_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram56_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram56_left : Option (Grid 12) := box27034_3_gram56_leftRows.map Grid.ofRows
private theorem box27034_3_gram56_left_eq : splitChild? row27034Orientation.signs box27034_3_gram56_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram56_left := by decide +kernel

private def box27034_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram56_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram56_right : Option (Grid 12) := box27034_3_gram56_rightRows.map Grid.ofRows
private theorem box27034_3_gram56_right_eq : splitChild? row27034Orientation.signs box27034_3_gram56_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram56_right := by decide +kernel

private def box27034_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram56_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460))).map Grid.toRows)
private def box27034_3_gram57_run0 : Option (Grid 12) := box27034_3_gram57_run0Rows.map Grid.ofRows
private theorem box27034_3_gram57_run0_eq : (box27034_3_gram56_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460)) = box27034_3_gram57_run0 := by decide +kernel

private theorem box27034_3_gram57_run : box27034_3_gram56_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460) = box27034_3_gram57_run0 :=
  box27034_3_gram57_run0_eq

def box27034_3_gram57 : Tree 12 := .close 8 0x906292b0b960924090b4b96442b0b460
private theorem box27034_3_gram57_checked : box27034_3_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram56_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram57_run (by decide +kernel)

private def box27034_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram56_right.bind (run row27034Orientation.signs 17 0x1093914393b29062b94292b032b0b960b34092b6429690b4b964936442b0b4606340))).map Grid.toRows)
private def box27034_3_gram58_run0 : Option (Grid 12) := box27034_3_gram58_run0Rows.map Grid.ofRows
private theorem box27034_3_gram58_run0_eq : (box27034_3_gram56_right.bind (run row27034Orientation.signs 17 0x1093914393b29062b94292b032b0b960b34092b6429690b4b964936442b0b4606340)) = box27034_3_gram58_run0 := by decide +kernel

private theorem box27034_3_gram58_run : box27034_3_gram56_right.bind (run row27034Orientation.signs 17 0x1093914393b29062b94292b032b0b960b34092b6429690b4b964936442b0b4606340) = box27034_3_gram58_run0 :=
  box27034_3_gram58_run0_eq

def box27034_3_gram58 : Tree 12 := .close 17 0x1093914393b29062b94292b032b0b960b34092b6429690b4b964936442b0b4606340
private theorem box27034_3_gram58_checked : box27034_3_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram58_run (by decide +kernel)

def box27034_3_gram56 : Tree 12 := .split 1 0xb260 4 6 (-134601616162645) box27034_3_gram57 box27034_3_gram58
private theorem box27034_3_gram56_checked : box27034_3_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram56_run box27034_3_gram56_left_eq box27034_3_gram56_right_eq box27034_3_gram57_checked box27034_3_gram58_checked

private def box27034_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram55_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_3_gram59_run0 : Option (Grid 12) := box27034_3_gram59_run0Rows.map Grid.ofRows
private theorem box27034_3_gram59_run0_eq : (box27034_3_gram55_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260)) = box27034_3_gram59_run0 := by decide +kernel

private theorem box27034_3_gram59_run : box27034_3_gram55_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260) = box27034_3_gram59_run0 :=
  box27034_3_gram59_run0_eq

def box27034_3_gram59 : Tree 12 := .close 8 0x429692b3b96332b0b34042b0b460b260
private theorem box27034_3_gram59_checked : box27034_3_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram59_run (by decide +kernel)

def box27034_3_gram55 : Tree 12 := .split 6 0x904393646340631061b06140 0 11 (-8923050310409) box27034_3_gram56 box27034_3_gram59
private theorem box27034_3_gram55_checked : box27034_3_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram55_run box27034_3_gram55_left_eq box27034_3_gram55_right_eq box27034_3_gram56_checked box27034_3_gram59_checked

private def box27034_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram54_right.bind (run row27034Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box27034_3_gram60_run0 : Option (Grid 12) := box27034_3_gram60_run0Rows.map Grid.ofRows
private theorem box27034_3_gram60_run0_eq : (box27034_3_gram54_right.bind (run row27034Orientation.signs 1 0x60b2)) = box27034_3_gram60_run0 := by decide +kernel

private theorem box27034_3_gram60_run : box27034_3_gram54_right.bind (run row27034Orientation.signs 1 0x60b2) = box27034_3_gram60_run0 :=
  box27034_3_gram60_run0_eq

private def box27034_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram60_run0 0 0 0 11 (-8923050310409) false).map Grid.toRows)
private def box27034_3_gram60_left : Option (Grid 12) := box27034_3_gram60_leftRows.map Grid.ofRows
private theorem box27034_3_gram60_left_eq : splitChild? row27034Orientation.signs box27034_3_gram60_run0 0 0 0 11 (-8923050310409) false = box27034_3_gram60_left := by decide +kernel

private def box27034_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram60_run0 0 0 0 11 (-8923050310409) true).map Grid.toRows)
private def box27034_3_gram60_right : Option (Grid 12) := box27034_3_gram60_rightRows.map Grid.ofRows
private theorem box27034_3_gram60_right_eq : splitChild? row27034Orientation.signs box27034_3_gram60_run0 0 0 0 11 (-8923050310409) true = box27034_3_gram60_right := by decide +kernel

private def box27034_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram60_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410))).map Grid.toRows)
private def box27034_3_gram61_run0 : Option (Grid 12) := box27034_3_gram61_run0Rows.map Grid.ofRows
private theorem box27034_3_gram61_run0_eq : (box27034_3_gram60_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410)) = box27034_3_gram61_run0 := by decide +kernel

private theorem box27034_3_gram61_run : box27034_3_gram60_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410) = box27034_3_gram61_run0 :=
  box27034_3_gram61_run0_eq

def box27034_3_gram61 : Tree 12 := .close 11 0x62406420429692b6b96442b0b460b26060b2b260b410
private theorem box27034_3_gram61_checked : box27034_3_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram61_run (by decide +kernel)

private def box27034_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram60_right.bind (run row27034Orientation.signs 2 0x60b2b260))).map Grid.toRows)
private def box27034_3_gram62_run0 : Option (Grid 12) := box27034_3_gram62_run0Rows.map Grid.ofRows
private theorem box27034_3_gram62_run0_eq : (box27034_3_gram60_right.bind (run row27034Orientation.signs 2 0x60b2b260)) = box27034_3_gram62_run0 := by decide +kernel

private theorem box27034_3_gram62_run : box27034_3_gram60_right.bind (run row27034Orientation.signs 2 0x60b2b260) = box27034_3_gram62_run0 :=
  box27034_3_gram62_run0_eq

private def box27034_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram62_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram62_left : Option (Grid 12) := box27034_3_gram62_leftRows.map Grid.ofRows
private theorem box27034_3_gram62_left_eq : splitChild? row27034Orientation.signs box27034_3_gram62_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram62_left := by decide +kernel

private def box27034_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram62_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram62_right : Option (Grid 12) := box27034_3_gram62_rightRows.map Grid.ofRows
private theorem box27034_3_gram62_right_eq : splitChild? row27034Orientation.signs box27034_3_gram62_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram62_right := by decide +kernel

private def box27034_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram62_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_3_gram63_run0 : Option (Grid 12) := box27034_3_gram63_run0Rows.map Grid.ofRows
private theorem box27034_3_gram63_run0_eq : (box27034_3_gram62_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_3_gram63_run0 := by decide +kernel

private theorem box27034_3_gram63_run : box27034_3_gram62_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_3_gram63_run0 :=
  box27034_3_gram63_run0_eq

def box27034_3_gram63 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_3_gram63_checked : box27034_3_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram62_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram63_run (by decide +kernel)

private def box27034_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram62_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_3_gram64_run0 : Option (Grid 12) := box27034_3_gram64_run0Rows.map Grid.ofRows
private theorem box27034_3_gram64_run0_eq : (box27034_3_gram62_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_3_gram64_run0 := by decide +kernel

private theorem box27034_3_gram64_run : box27034_3_gram62_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_3_gram64_run0 :=
  box27034_3_gram64_run0_eq

def box27034_3_gram64 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_3_gram64_checked : box27034_3_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram64_run (by decide +kernel)

def box27034_3_gram62 : Tree 12 := .split 2 0x60b2b260 4 6 (-134601616162645) box27034_3_gram63 box27034_3_gram64
private theorem box27034_3_gram62_checked : box27034_3_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram60_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram62_run box27034_3_gram62_left_eq box27034_3_gram62_right_eq box27034_3_gram63_checked box27034_3_gram64_checked

def box27034_3_gram60 : Tree 12 := .split 1 0x60b2 0 11 (-8923050310409) box27034_3_gram61 box27034_3_gram62
private theorem box27034_3_gram60_checked : box27034_3_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram60_run box27034_3_gram60_left_eq box27034_3_gram60_right_eq box27034_3_gram61_checked box27034_3_gram62_checked

def box27034_3_gram54 : Tree 12 := .split 0 0x0 0 6 (118647205940265) box27034_3_gram55 box27034_3_gram60
private theorem box27034_3_gram54_checked : box27034_3_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram54_run box27034_3_gram54_left_eq box27034_3_gram54_right_eq box27034_3_gram55_checked box27034_3_gram60_checked

def box27034_3_gram40 : Tree 12 := .split 1 0xb410 4 6 (-158156286363845) box27034_3_gram41 box27034_3_gram54
private theorem box27034_3_gram40_checked : box27034_3_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram40_run box27034_3_gram40_left_eq box27034_3_gram40_right_eq box27034_3_gram41_checked box27034_3_gram54_checked

def box27034_3_gram32 : Tree 12 := .split 0 0x0 0 11 (-32721792207815) box27034_3_gram33 box27034_3_gram40
private theorem box27034_3_gram32_checked : box27034_3_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram32_run box27034_3_gram32_left_eq box27034_3_gram32_right_eq box27034_3_gram33_checked box27034_3_gram40_checked

def box27034_3_gram8 : Tree 12 := .split 1 0xb496 0 6 (85181993922612) box27034_3_gram9 box27034_3_gram32
theorem box27034_3_gram8_checked : box27034_3_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram8_run box27034_3_gram8_left_eq box27034_3_gram8_right_eq box27034_3_gram9_checked box27034_3_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
