module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram7_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_5_gram8_run0 : Option (Grid 12) := box27034_5_gram8_run0Rows.map Grid.ofRows
private theorem box27034_5_gram8_run0_eq : (box27034_5_gram7_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_5_gram8_run0 := by decide +kernel

private theorem box27034_5_gram8_run : box27034_5_gram7_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_5_gram8_run0 :=
  box27034_5_gram8_run0_eq

private def box27034_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram8_run0 0 0 0 6 (86737045200005) false).map Grid.toRows)
private def box27034_5_gram8_left : Option (Grid 12) := box27034_5_gram8_leftRows.map Grid.ofRows
private theorem box27034_5_gram8_left_eq : splitChild? row27034Orientation.signs box27034_5_gram8_run0 0 0 0 6 (86737045200005) false = box27034_5_gram8_left := by decide +kernel

private def box27034_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram8_run0 0 0 0 6 (86737045200005) true).map Grid.toRows)
private def box27034_5_gram8_right : Option (Grid 12) := box27034_5_gram8_rightRows.map Grid.ofRows
private theorem box27034_5_gram8_right_eq : splitChild? row27034Orientation.signs box27034_5_gram8_run0 0 0 0 6 (86737045200005) true = box27034_5_gram8_right := by decide +kernel

private def box27034_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram8_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_5_gram9_run0 : Option (Grid 12) := box27034_5_gram9_run0Rows.map Grid.ofRows
private theorem box27034_5_gram9_run0_eq : (box27034_5_gram8_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_5_gram9_run0 := by decide +kernel

private theorem box27034_5_gram9_run : box27034_5_gram8_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_5_gram9_run0 :=
  box27034_5_gram9_run0_eq

private def box27034_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram9_run0 0 0 0 11 (-31001154100545) false).map Grid.toRows)
private def box27034_5_gram9_left : Option (Grid 12) := box27034_5_gram9_leftRows.map Grid.ofRows
private theorem box27034_5_gram9_left_eq : splitChild? row27034Orientation.signs box27034_5_gram9_run0 0 0 0 11 (-31001154100545) false = box27034_5_gram9_left := by decide +kernel

private def box27034_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram9_run0 0 0 0 11 (-31001154100545) true).map Grid.toRows)
private def box27034_5_gram9_right : Option (Grid 12) := box27034_5_gram9_rightRows.map Grid.ofRows
private theorem box27034_5_gram9_right_eq : splitChild? row27034Orientation.signs box27034_5_gram9_run0 0 0 0 11 (-31001154100545) true = box27034_5_gram9_right := by decide +kernel

private def box27034_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram9_left.bind (run row27034Orientation.signs 7 0xb32032102130321061b021b0b410))).map Grid.toRows)
private def box27034_5_gram10_run0 : Option (Grid 12) := box27034_5_gram10_run0Rows.map Grid.ofRows
private theorem box27034_5_gram10_run0_eq : (box27034_5_gram9_left.bind (run row27034Orientation.signs 7 0xb32032102130321061b021b0b410)) = box27034_5_gram10_run0 := by decide +kernel

private theorem box27034_5_gram10_run : box27034_5_gram9_left.bind (run row27034Orientation.signs 7 0xb32032102130321061b021b0b410) = box27034_5_gram10_run0 :=
  box27034_5_gram10_run0_eq

private def box27034_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram10_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram10_left : Option (Grid 12) := box27034_5_gram10_leftRows.map Grid.ofRows
private theorem box27034_5_gram10_left_eq : splitChild? row27034Orientation.signs box27034_5_gram10_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram10_left := by decide +kernel

private def box27034_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram10_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram10_right : Option (Grid 12) := box27034_5_gram10_rightRows.map Grid.ofRows
private theorem box27034_5_gram10_right_eq : splitChild? row27034Orientation.signs box27034_5_gram10_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram10_right := by decide +kernel

private def box27034_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram10_left.bind (run row27034Orientation.signs 28 0x80b4b0848430b41080b4b084b4808430b41080b4b084b480b410b084843080b4b480843080b4843080b4843080b484b3b340b49642966140))).map Grid.toRows)
private def box27034_5_gram11_run0 : Option (Grid 12) := box27034_5_gram11_run0Rows.map Grid.ofRows
private theorem box27034_5_gram11_run0_eq : (box27034_5_gram10_left.bind (run row27034Orientation.signs 28 0x80b4b0848430b41080b4b084b4808430b41080b4b084b480b410b084843080b4b480843080b4843080b4843080b484b3b340b49642966140)) = box27034_5_gram11_run0 := by decide +kernel

private theorem box27034_5_gram11_run : box27034_5_gram10_left.bind (run row27034Orientation.signs 28 0x80b4b0848430b41080b4b084b4808430b41080b4b084b480b410b084843080b4b480843080b4843080b4843080b484b3b340b49642966140) = box27034_5_gram11_run0 :=
  box27034_5_gram11_run0_eq

private def box27034_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram11_run0 0 0 0 6 (52860299718845) false).map Grid.toRows)
private def box27034_5_gram11_left : Option (Grid 12) := box27034_5_gram11_leftRows.map Grid.ofRows
private theorem box27034_5_gram11_left_eq : splitChild? row27034Orientation.signs box27034_5_gram11_run0 0 0 0 6 (52860299718845) false = box27034_5_gram11_left := by decide +kernel

private def box27034_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram11_run0 0 0 0 6 (52860299718845) true).map Grid.toRows)
private def box27034_5_gram11_right : Option (Grid 12) := box27034_5_gram11_rightRows.map Grid.ofRows
private theorem box27034_5_gram11_right_eq : splitChild? row27034Orientation.signs box27034_5_gram11_run0 0 0 0 6 (52860299718845) true = box27034_5_gram11_right := by decide +kernel

private def box27034_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram11_left.bind (run row27034Orientation.signs 30 0xb960b94090b4b084b9649083b480b460843098b480b4b084b964b480b460843080b4b084b480b460843080b4b08493649062b480b460634084306310))).map Grid.toRows)
private def box27034_5_gram12_run0 : Option (Grid 12) := box27034_5_gram12_run0Rows.map Grid.ofRows
private theorem box27034_5_gram12_run0_eq : (box27034_5_gram11_left.bind (run row27034Orientation.signs 30 0xb960b94090b4b084b9649083b480b460843098b480b4b084b964b480b460843080b4b084b480b460843080b4b08493649062b480b460634084306310)) = box27034_5_gram12_run0 := by decide +kernel

private theorem box27034_5_gram12_run : box27034_5_gram11_left.bind (run row27034Orientation.signs 30 0xb960b94090b4b084b9649083b480b460843098b480b4b084b964b480b460843080b4b084b480b460843080b4b08493649062b480b460634084306310) = box27034_5_gram12_run0 :=
  box27034_5_gram12_run0_eq

def box27034_5_gram12 : Tree 12 := .close 30 0xb960b94090b4b084b9649083b480b460843098b480b4b084b964b480b460843080b4b084b480b460843080b4b08493649062b480b460634084306310
private theorem box27034_5_gram12_checked : box27034_5_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram12_run (by decide +kernel)

private def box27034_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram11_right.bind (run row27034Orientation.signs 10 0x42b0b260b410b084423121606140843090b6b964))).map Grid.toRows)
private def box27034_5_gram13_run0 : Option (Grid 12) := box27034_5_gram13_run0Rows.map Grid.ofRows
private theorem box27034_5_gram13_run0_eq : (box27034_5_gram11_right.bind (run row27034Orientation.signs 10 0x42b0b260b410b084423121606140843090b6b964)) = box27034_5_gram13_run0 := by decide +kernel

private theorem box27034_5_gram13_run : box27034_5_gram11_right.bind (run row27034Orientation.signs 10 0x42b0b260b410b084423121606140843090b6b964) = box27034_5_gram13_run0 :=
  box27034_5_gram13_run0_eq

private def box27034_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram13_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram13_left : Option (Grid 12) := box27034_5_gram13_leftRows.map Grid.ofRows
private theorem box27034_5_gram13_left_eq : splitChild? row27034Orientation.signs box27034_5_gram13_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram13_left := by decide +kernel

private def box27034_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram13_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram13_right : Option (Grid 12) := box27034_5_gram13_rightRows.map Grid.ofRows
private theorem box27034_5_gram13_right_eq : splitChild? row27034Orientation.signs box27034_5_gram13_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram13_right := by decide +kernel

private def box27034_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram13_left.bind (run row27034Orientation.signs 9 0x906292b191b0b960b14090b4b084b964b460))).map Grid.toRows)
private def box27034_5_gram14_run0 : Option (Grid 12) := box27034_5_gram14_run0Rows.map Grid.ofRows
private theorem box27034_5_gram14_run0_eq : (box27034_5_gram13_left.bind (run row27034Orientation.signs 9 0x906292b191b0b960b14090b4b084b964b460)) = box27034_5_gram14_run0 := by decide +kernel

private theorem box27034_5_gram14_run : box27034_5_gram13_left.bind (run row27034Orientation.signs 9 0x906292b191b0b960b14090b4b084b964b460) = box27034_5_gram14_run0 :=
  box27034_5_gram14_run0_eq

def box27034_5_gram14 : Tree 12 := .close 9 0x906292b191b0b960b14090b4b084b964b460
private theorem box27034_5_gram14_checked : box27034_5_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram14_run (by decide +kernel)

private def box27034_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram13_right.bind (run row27034Orientation.signs 5 0x9062924090b4b9644260))).map Grid.toRows)
private def box27034_5_gram15_run0 : Option (Grid 12) := box27034_5_gram15_run0Rows.map Grid.ofRows
private theorem box27034_5_gram15_run0_eq : (box27034_5_gram13_right.bind (run row27034Orientation.signs 5 0x9062924090b4b9644260)) = box27034_5_gram15_run0 := by decide +kernel

private theorem box27034_5_gram15_run : box27034_5_gram13_right.bind (run row27034Orientation.signs 5 0x9062924090b4b9644260) = box27034_5_gram15_run0 :=
  box27034_5_gram15_run0_eq

def box27034_5_gram15 : Tree 12 := .close 5 0x9062924090b4b9644260
private theorem box27034_5_gram15_checked : box27034_5_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram15_run (by decide +kernel)

def box27034_5_gram13 : Tree 12 := .split 10 0x42b0b260b410b084423121606140843090b6b964 4 6 (-182626880537307) box27034_5_gram14 box27034_5_gram15
private theorem box27034_5_gram13_checked : box27034_5_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram13_run box27034_5_gram13_left_eq box27034_5_gram13_right_eq box27034_5_gram14_checked box27034_5_gram15_checked

def box27034_5_gram11 : Tree 12 := .split 28 0x80b4b0848430b41080b4b084b4808430b41080b4b084b480b410b084843080b4b480843080b4843080b4843080b484b3b340b49642966140 0 6 (52860299718845) box27034_5_gram12 box27034_5_gram13
private theorem box27034_5_gram11_checked : box27034_5_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram11_run box27034_5_gram11_left_eq box27034_5_gram11_right_eq box27034_5_gram12_checked box27034_5_gram13_checked

private theorem box27034_5_gram16_run : box27034_5_gram10_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram10_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram10_right

private def box27034_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram10_right 0 0 0 6 (52860299718845) false).map Grid.toRows)
private def box27034_5_gram16_left : Option (Grid 12) := box27034_5_gram16_leftRows.map Grid.ofRows
private theorem box27034_5_gram16_left_eq : splitChild? row27034Orientation.signs box27034_5_gram10_right 0 0 0 6 (52860299718845) false = box27034_5_gram16_left := by decide +kernel

private def box27034_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram10_right 0 0 0 6 (52860299718845) true).map Grid.toRows)
private def box27034_5_gram16_right : Option (Grid 12) := box27034_5_gram16_rightRows.map Grid.ofRows
private theorem box27034_5_gram16_right_eq : splitChild? row27034Orientation.signs box27034_5_gram10_right 0 0 0 6 (52860299718845) true = box27034_5_gram16_right := by decide +kernel

private def box27034_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram16_left.bind (run row27034Orientation.signs 7 0x80b484b3b34090628061b4606140))).map Grid.toRows)
private def box27034_5_gram17_run0 : Option (Grid 12) := box27034_5_gram17_run0Rows.map Grid.ofRows
private theorem box27034_5_gram17_run0_eq : (box27034_5_gram16_left.bind (run row27034Orientation.signs 7 0x80b484b3b34090628061b4606140)) = box27034_5_gram17_run0 := by decide +kernel

private theorem box27034_5_gram17_run : box27034_5_gram16_left.bind (run row27034Orientation.signs 7 0x80b484b3b34090628061b4606140) = box27034_5_gram17_run0 :=
  box27034_5_gram17_run0_eq

private def box27034_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram17_run0 0 0 0 11 (-54701719368611) false).map Grid.toRows)
private def box27034_5_gram17_left : Option (Grid 12) := box27034_5_gram17_leftRows.map Grid.ofRows
private theorem box27034_5_gram17_left_eq : splitChild? row27034Orientation.signs box27034_5_gram17_run0 0 0 0 11 (-54701719368611) false = box27034_5_gram17_left := by decide +kernel

private def box27034_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram17_run0 0 0 0 11 (-54701719368611) true).map Grid.toRows)
private def box27034_5_gram17_right : Option (Grid 12) := box27034_5_gram17_rightRows.map Grid.ofRows
private theorem box27034_5_gram17_right_eq : splitChild? row27034Orientation.signs box27034_5_gram17_run0 0 0 0 11 (-54701719368611) true = box27034_5_gram17_right := by decide +kernel

private def box27034_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram17_left.bind (run row27034Orientation.signs 3 0xb083804384b0))).map Grid.toRows)
private def box27034_5_gram18_run0 : Option (Grid 12) := box27034_5_gram18_run0Rows.map Grid.ofRows
private theorem box27034_5_gram18_run0_eq : (box27034_5_gram17_left.bind (run row27034Orientation.signs 3 0xb083804384b0)) = box27034_5_gram18_run0 := by decide +kernel

private theorem box27034_5_gram18_run : box27034_5_gram17_left.bind (run row27034Orientation.signs 3 0xb083804384b0) = box27034_5_gram18_run0 :=
  box27034_5_gram18_run0_eq

def box27034_5_gram18 : Tree 12 := .close 3 0xb083804384b0
private theorem box27034_5_gram18_checked : box27034_5_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram18_run (by decide +kernel)

private def box27034_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram17_right.bind (run row27034Orientation.signs 11 0x84b1b48184b0b1408430b49680b484b3b460b940b340))).map Grid.toRows)
private def box27034_5_gram19_run0 : Option (Grid 12) := box27034_5_gram19_run0Rows.map Grid.ofRows
private theorem box27034_5_gram19_run0_eq : (box27034_5_gram17_right.bind (run row27034Orientation.signs 11 0x84b1b48184b0b1408430b49680b484b3b460b940b340)) = box27034_5_gram19_run0 := by decide +kernel

private theorem box27034_5_gram19_run : box27034_5_gram17_right.bind (run row27034Orientation.signs 11 0x84b1b48184b0b1408430b49680b484b3b460b940b340) = box27034_5_gram19_run0 :=
  box27034_5_gram19_run0_eq

def box27034_5_gram19 : Tree 12 := .close 11 0x84b1b48184b0b1408430b49680b484b3b460b940b340
private theorem box27034_5_gram19_checked : box27034_5_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram19_run (by decide +kernel)

def box27034_5_gram17 : Tree 12 := .split 7 0x80b484b3b34090628061b4606140 0 11 (-54701719368611) box27034_5_gram18 box27034_5_gram19
private theorem box27034_5_gram17_checked : box27034_5_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram17_run box27034_5_gram17_left_eq box27034_5_gram17_right_eq box27034_5_gram18_checked box27034_5_gram19_checked

private def box27034_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram16_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_5_gram20_run0 : Option (Grid 12) := box27034_5_gram20_run0Rows.map Grid.ofRows
private theorem box27034_5_gram20_run0_eq : (box27034_5_gram16_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_5_gram20_run0 := by decide +kernel

private theorem box27034_5_gram20_run : box27034_5_gram16_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_5_gram20_run0 :=
  box27034_5_gram20_run0_eq

private def box27034_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram20_run0 0 0 0 11 (-54701719368611) false).map Grid.toRows)
private def box27034_5_gram20_left : Option (Grid 12) := box27034_5_gram20_leftRows.map Grid.ofRows
private theorem box27034_5_gram20_left_eq : splitChild? row27034Orientation.signs box27034_5_gram20_run0 0 0 0 11 (-54701719368611) false = box27034_5_gram20_left := by decide +kernel

private def box27034_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram20_run0 0 0 0 11 (-54701719368611) true).map Grid.toRows)
private def box27034_5_gram20_right : Option (Grid 12) := box27034_5_gram20_rightRows.map Grid.ofRows
private theorem box27034_5_gram20_right_eq : splitChild? row27034Orientation.signs box27034_5_gram20_run0 0 0 0 11 (-54701719368611) true = box27034_5_gram20_right := by decide +kernel

private def box27034_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram20_left.bind (run row27034Orientation.signs 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b340b460b260b410))).map Grid.toRows)
private def box27034_5_gram21_run0 : Option (Grid 12) := box27034_5_gram21_run0Rows.map Grid.ofRows
private theorem box27034_5_gram21_run0_eq : (box27034_5_gram20_left.bind (run row27034Orientation.signs 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b340b460b260b410)) = box27034_5_gram21_run0 := by decide +kernel

private theorem box27034_5_gram21_run : box27034_5_gram20_left.bind (run row27034Orientation.signs 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b340b460b260b410) = box27034_5_gram21_run0 :=
  box27034_5_gram21_run0_eq

def box27034_5_gram21 : Tree 12 := .close 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b340b460b260b410
private theorem box27034_5_gram21_checked : box27034_5_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram21_run (by decide +kernel)

private def box27034_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram20_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_5_gram22_run0 : Option (Grid 12) := box27034_5_gram22_run0Rows.map Grid.ofRows
private theorem box27034_5_gram22_run0_eq : (box27034_5_gram20_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_5_gram22_run0 := by decide +kernel

private theorem box27034_5_gram22_run : box27034_5_gram20_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_5_gram22_run0 :=
  box27034_5_gram22_run0_eq

private def box27034_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram22_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram22_left : Option (Grid 12) := box27034_5_gram22_leftRows.map Grid.ofRows
private theorem box27034_5_gram22_left_eq : splitChild? row27034Orientation.signs box27034_5_gram22_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram22_left := by decide +kernel

private def box27034_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram22_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram22_right : Option (Grid 12) := box27034_5_gram22_rightRows.map Grid.ofRows
private theorem box27034_5_gram22_right_eq : splitChild? row27034Orientation.signs box27034_5_gram22_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram22_right := by decide +kernel

private def box27034_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram22_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_5_gram23_run0 : Option (Grid 12) := box27034_5_gram23_run0Rows.map Grid.ofRows
private theorem box27034_5_gram23_run0_eq : (box27034_5_gram22_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_5_gram23_run0 := by decide +kernel

private theorem box27034_5_gram23_run : box27034_5_gram22_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_5_gram23_run0 :=
  box27034_5_gram23_run0_eq

def box27034_5_gram23 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_5_gram23_checked : box27034_5_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram23_run (by decide +kernel)

private def box27034_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram22_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_5_gram24_run0 : Option (Grid 12) := box27034_5_gram24_run0Rows.map Grid.ofRows
private theorem box27034_5_gram24_run0_eq : (box27034_5_gram22_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_5_gram24_run0 := by decide +kernel

private theorem box27034_5_gram24_run : box27034_5_gram22_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_5_gram24_run0 :=
  box27034_5_gram24_run0_eq

def box27034_5_gram24 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_5_gram24_checked : box27034_5_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram24_run (by decide +kernel)

def box27034_5_gram22 : Tree 12 := .split 1 0xb260 4 6 (-135871644451701) box27034_5_gram23 box27034_5_gram24
private theorem box27034_5_gram22_checked : box27034_5_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram22_run box27034_5_gram22_left_eq box27034_5_gram22_right_eq box27034_5_gram23_checked box27034_5_gram24_checked

def box27034_5_gram20 : Tree 12 := .split 4 0x9043936463406310 0 11 (-54701719368611) box27034_5_gram21 box27034_5_gram22
private theorem box27034_5_gram20_checked : box27034_5_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram20_run box27034_5_gram20_left_eq box27034_5_gram20_right_eq box27034_5_gram21_checked box27034_5_gram22_checked

def box27034_5_gram16 : Tree 12 := .split 0 0x0 0 6 (52860299718845) box27034_5_gram17 box27034_5_gram20
private theorem box27034_5_gram16_checked : box27034_5_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram16_run box27034_5_gram16_left_eq box27034_5_gram16_right_eq box27034_5_gram17_checked box27034_5_gram20_checked

def box27034_5_gram10 : Tree 12 := .split 7 0xb32032102130321061b021b0b410 4 6 (-159249262494504) box27034_5_gram11 box27034_5_gram16
private theorem box27034_5_gram10_checked : box27034_5_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram10_run box27034_5_gram10_left_eq box27034_5_gram10_right_eq box27034_5_gram11_checked box27034_5_gram16_checked

private def box27034_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram9_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_5_gram25_run0 : Option (Grid 12) := box27034_5_gram25_run0Rows.map Grid.ofRows
private theorem box27034_5_gram25_run0_eq : (box27034_5_gram9_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_5_gram25_run0 := by decide +kernel

private theorem box27034_5_gram25_run : box27034_5_gram9_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_5_gram25_run0 :=
  box27034_5_gram25_run0_eq

private def box27034_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram25_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram25_left : Option (Grid 12) := box27034_5_gram25_leftRows.map Grid.ofRows
private theorem box27034_5_gram25_left_eq : splitChild? row27034Orientation.signs box27034_5_gram25_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram25_left := by decide +kernel

private def box27034_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram25_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram25_right : Option (Grid 12) := box27034_5_gram25_rightRows.map Grid.ofRows
private theorem box27034_5_gram25_right_eq : splitChild? row27034Orientation.signs box27034_5_gram25_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram25_right := by decide +kernel

private def box27034_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram25_left.bind (run row27034Orientation.signs 3 0xb496b4606140))).map Grid.toRows)
private def box27034_5_gram26_run0 : Option (Grid 12) := box27034_5_gram26_run0Rows.map Grid.ofRows
private theorem box27034_5_gram26_run0_eq : (box27034_5_gram25_left.bind (run row27034Orientation.signs 3 0xb496b4606140)) = box27034_5_gram26_run0 := by decide +kernel

private theorem box27034_5_gram26_run : box27034_5_gram25_left.bind (run row27034Orientation.signs 3 0xb496b4606140) = box27034_5_gram26_run0 :=
  box27034_5_gram26_run0_eq

private def box27034_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram26_run0 0 0 0 6 (52860299718845) false).map Grid.toRows)
private def box27034_5_gram26_left : Option (Grid 12) := box27034_5_gram26_leftRows.map Grid.ofRows
private theorem box27034_5_gram26_left_eq : splitChild? row27034Orientation.signs box27034_5_gram26_run0 0 0 0 6 (52860299718845) false = box27034_5_gram26_left := by decide +kernel

private def box27034_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram26_run0 0 0 0 6 (52860299718845) true).map Grid.toRows)
private def box27034_5_gram26_right : Option (Grid 12) := box27034_5_gram26_rightRows.map Grid.ofRows
private theorem box27034_5_gram26_right_eq : splitChild? row27034Orientation.signs box27034_5_gram26_run0 0 0 0 6 (52860299718845) true = box27034_5_gram26_right := by decide +kernel

private def box27034_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram26_left.bind (run row27034Orientation.signs 11 0xb09690b4b9649043b94090b6b496936464b0b4606310))).map Grid.toRows)
private def box27034_5_gram27_run0 : Option (Grid 12) := box27034_5_gram27_run0Rows.map Grid.ofRows
private theorem box27034_5_gram27_run0_eq : (box27034_5_gram26_left.bind (run row27034Orientation.signs 11 0xb09690b4b9649043b94090b6b496936464b0b4606310)) = box27034_5_gram27_run0 := by decide +kernel

private theorem box27034_5_gram27_run : box27034_5_gram26_left.bind (run row27034Orientation.signs 11 0xb09690b4b9649043b94090b6b496936464b0b4606310) = box27034_5_gram27_run0 :=
  box27034_5_gram27_run0_eq

def box27034_5_gram27 : Tree 12 := .close 11 0xb09690b4b9649043b94090b6b496936464b0b4606310
private theorem box27034_5_gram27_checked : box27034_5_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram27_run (by decide +kernel)

private theorem box27034_5_gram28_run : box27034_5_gram26_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram26_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram26_right

private def box27034_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram26_right 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram28_left : Option (Grid 12) := box27034_5_gram28_leftRows.map Grid.ofRows
private theorem box27034_5_gram28_left_eq : splitChild? row27034Orientation.signs box27034_5_gram26_right 0 0 0 11 (-7300588832480) false = box27034_5_gram28_left := by decide +kernel

private def box27034_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram26_right 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram28_right : Option (Grid 12) := box27034_5_gram28_rightRows.map Grid.ofRows
private theorem box27034_5_gram28_right_eq : splitChild? row27034Orientation.signs box27034_5_gram26_right 0 0 0 11 (-7300588832480) true = box27034_5_gram28_right := by decide +kernel

private def box27034_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram28_left.bind (run row27034Orientation.signs 7 0x9043936463406310614061b0b260))).map Grid.toRows)
private def box27034_5_gram29_run0 : Option (Grid 12) := box27034_5_gram29_run0Rows.map Grid.ofRows
private theorem box27034_5_gram29_run0_eq : (box27034_5_gram28_left.bind (run row27034Orientation.signs 7 0x9043936463406310614061b0b260)) = box27034_5_gram29_run0 := by decide +kernel

private theorem box27034_5_gram29_run : box27034_5_gram28_left.bind (run row27034Orientation.signs 7 0x9043936463406310614061b0b260) = box27034_5_gram29_run0 :=
  box27034_5_gram29_run0_eq

private def box27034_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram29_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram29_left : Option (Grid 12) := box27034_5_gram29_leftRows.map Grid.ofRows
private theorem box27034_5_gram29_left_eq : splitChild? row27034Orientation.signs box27034_5_gram29_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram29_left := by decide +kernel

private def box27034_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram29_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram29_right : Option (Grid 12) := box27034_5_gram29_rightRows.map Grid.ofRows
private theorem box27034_5_gram29_right_eq : splitChild? row27034Orientation.signs box27034_5_gram29_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram29_right := by decide +kernel

private def box27034_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram29_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964))).map Grid.toRows)
private def box27034_5_gram30_run0 : Option (Grid 12) := box27034_5_gram30_run0Rows.map Grid.ofRows
private theorem box27034_5_gram30_run0_eq : (box27034_5_gram29_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964)) = box27034_5_gram30_run0 := by decide +kernel

private theorem box27034_5_gram30_run : box27034_5_gram29_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964) = box27034_5_gram30_run0 :=
  box27034_5_gram30_run0_eq

def box27034_5_gram30 : Tree 12 := .close 6 0x9064906292b0b96090b4b964
private theorem box27034_5_gram30_checked : box27034_5_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram30_run (by decide +kernel)

private def box27034_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram29_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_5_gram31_run0 : Option (Grid 12) := box27034_5_gram31_run0Rows.map Grid.ofRows
private theorem box27034_5_gram31_run0_eq : (box27034_5_gram29_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_5_gram31_run0 := by decide +kernel

private theorem box27034_5_gram31_run : box27034_5_gram29_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_5_gram31_run0 :=
  box27034_5_gram31_run0_eq

def box27034_5_gram31 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_5_gram31_checked : box27034_5_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram31_run (by decide +kernel)

def box27034_5_gram29 : Tree 12 := .split 7 0x9043936463406310614061b0b260 4 6 (-182626880537307) box27034_5_gram30 box27034_5_gram31
private theorem box27034_5_gram29_checked : box27034_5_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram29_run box27034_5_gram29_left_eq box27034_5_gram29_right_eq box27034_5_gram30_checked box27034_5_gram31_checked

private def box27034_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram28_right.bind (run row27034Orientation.signs 7 0x904393646310614061b0b460b260))).map Grid.toRows)
private def box27034_5_gram32_run0 : Option (Grid 12) := box27034_5_gram32_run0Rows.map Grid.ofRows
private theorem box27034_5_gram32_run0_eq : (box27034_5_gram28_right.bind (run row27034Orientation.signs 7 0x904393646310614061b0b460b260)) = box27034_5_gram32_run0 := by decide +kernel

private theorem box27034_5_gram32_run : box27034_5_gram28_right.bind (run row27034Orientation.signs 7 0x904393646310614061b0b460b260) = box27034_5_gram32_run0 :=
  box27034_5_gram32_run0_eq

private def box27034_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram32_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram32_left : Option (Grid 12) := box27034_5_gram32_leftRows.map Grid.ofRows
private theorem box27034_5_gram32_left_eq : splitChild? row27034Orientation.signs box27034_5_gram32_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram32_left := by decide +kernel

private def box27034_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram32_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram32_right : Option (Grid 12) := box27034_5_gram32_rightRows.map Grid.ofRows
private theorem box27034_5_gram32_right_eq : splitChild? row27034Orientation.signs box27034_5_gram32_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram32_right := by decide +kernel

private def box27034_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram32_left.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964))).map Grid.toRows)
private def box27034_5_gram33_run0 : Option (Grid 12) := box27034_5_gram33_run0Rows.map Grid.ofRows
private theorem box27034_5_gram33_run0_eq : (box27034_5_gram32_left.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964)) = box27034_5_gram33_run0 := by decide +kernel

private theorem box27034_5_gram33_run : box27034_5_gram32_left.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964) = box27034_5_gram33_run0 :=
  box27034_5_gram33_run0_eq

def box27034_5_gram33 : Tree 12 := .close 5 0x906292b0b96090b4b964
private theorem box27034_5_gram33_checked : box27034_5_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram33_run (by decide +kernel)

private def box27034_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram32_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_5_gram34_run0 : Option (Grid 12) := box27034_5_gram34_run0Rows.map Grid.ofRows
private theorem box27034_5_gram34_run0_eq : (box27034_5_gram32_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_5_gram34_run0 := by decide +kernel

private theorem box27034_5_gram34_run : box27034_5_gram32_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_5_gram34_run0 :=
  box27034_5_gram34_run0_eq

def box27034_5_gram34 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_5_gram34_checked : box27034_5_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram34_run (by decide +kernel)

def box27034_5_gram32 : Tree 12 := .split 7 0x904393646310614061b0b460b260 4 6 (-182626880537307) box27034_5_gram33 box27034_5_gram34
private theorem box27034_5_gram32_checked : box27034_5_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram32_run box27034_5_gram32_left_eq box27034_5_gram32_right_eq box27034_5_gram33_checked box27034_5_gram34_checked

def box27034_5_gram28 : Tree 12 := .split 0 0x0 0 11 (-7300588832480) box27034_5_gram29 box27034_5_gram32
private theorem box27034_5_gram28_checked : box27034_5_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram28_run box27034_5_gram28_left_eq box27034_5_gram28_right_eq box27034_5_gram29_checked box27034_5_gram32_checked

def box27034_5_gram26 : Tree 12 := .split 3 0xb496b4606140 0 6 (52860299718845) box27034_5_gram27 box27034_5_gram28
private theorem box27034_5_gram26_checked : box27034_5_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram26_run box27034_5_gram26_left_eq box27034_5_gram26_right_eq box27034_5_gram27_checked box27034_5_gram28_checked

private def box27034_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram25_right.bind (run row27034Orientation.signs 4 0x61b0b140b964b460))).map Grid.toRows)
private def box27034_5_gram35_run0 : Option (Grid 12) := box27034_5_gram35_run0Rows.map Grid.ofRows
private theorem box27034_5_gram35_run0_eq : (box27034_5_gram25_right.bind (run row27034Orientation.signs 4 0x61b0b140b964b460)) = box27034_5_gram35_run0 := by decide +kernel

private theorem box27034_5_gram35_run : box27034_5_gram25_right.bind (run row27034Orientation.signs 4 0x61b0b140b964b460) = box27034_5_gram35_run0 :=
  box27034_5_gram35_run0_eq

private def box27034_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram35_run0 0 0 0 6 (52860299718845) false).map Grid.toRows)
private def box27034_5_gram35_left : Option (Grid 12) := box27034_5_gram35_leftRows.map Grid.ofRows
private theorem box27034_5_gram35_left_eq : splitChild? row27034Orientation.signs box27034_5_gram35_run0 0 0 0 6 (52860299718845) false = box27034_5_gram35_left := by decide +kernel

private def box27034_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram35_run0 0 0 0 6 (52860299718845) true).map Grid.toRows)
private def box27034_5_gram35_right : Option (Grid 12) := box27034_5_gram35_rightRows.map Grid.ofRows
private theorem box27034_5_gram35_right_eq : splitChild? row27034Orientation.signs box27034_5_gram35_run0 0 0 0 6 (52860299718845) true = box27034_5_gram35_right := by decide +kernel

private def box27034_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram35_left.bind (run row27034Orientation.signs 12 0xb09690b4b96464b0b460b94064b990b6b496b96464b0b460))).map Grid.toRows)
private def box27034_5_gram36_run0 : Option (Grid 12) := box27034_5_gram36_run0Rows.map Grid.ofRows
private theorem box27034_5_gram36_run0_eq : (box27034_5_gram35_left.bind (run row27034Orientation.signs 12 0xb09690b4b96464b0b460b94064b990b6b496b96464b0b460)) = box27034_5_gram36_run0 := by decide +kernel

private theorem box27034_5_gram36_run : box27034_5_gram35_left.bind (run row27034Orientation.signs 12 0xb09690b4b96464b0b460b94064b990b6b496b96464b0b460) = box27034_5_gram36_run0 :=
  box27034_5_gram36_run0_eq

def box27034_5_gram36 : Tree 12 := .close 12 0xb09690b4b96464b0b460b94064b990b6b496b96464b0b460
private theorem box27034_5_gram36_checked : box27034_5_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram36_run (by decide +kernel)

private def box27034_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram35_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_5_gram37_run0 : Option (Grid 12) := box27034_5_gram37_run0Rows.map Grid.ofRows
private theorem box27034_5_gram37_run0_eq : (box27034_5_gram35_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_5_gram37_run0 := by decide +kernel

private theorem box27034_5_gram37_run : box27034_5_gram35_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_5_gram37_run0 :=
  box27034_5_gram37_run0_eq

private def box27034_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram37_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram37_left : Option (Grid 12) := box27034_5_gram37_leftRows.map Grid.ofRows
private theorem box27034_5_gram37_left_eq : splitChild? row27034Orientation.signs box27034_5_gram37_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram37_left := by decide +kernel

private def box27034_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram37_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram37_right : Option (Grid 12) := box27034_5_gram37_rightRows.map Grid.ofRows
private theorem box27034_5_gram37_right_eq : splitChild? row27034Orientation.signs box27034_5_gram37_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram37_right := by decide +kernel

private def box27034_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram37_left.bind (run row27034Orientation.signs 7 0xb496b940906292b332b0b260b340))).map Grid.toRows)
private def box27034_5_gram38_run0 : Option (Grid 12) := box27034_5_gram38_run0Rows.map Grid.ofRows
private theorem box27034_5_gram38_run0_eq : (box27034_5_gram37_left.bind (run row27034Orientation.signs 7 0xb496b940906292b332b0b260b340)) = box27034_5_gram38_run0 := by decide +kernel

private theorem box27034_5_gram38_run : box27034_5_gram37_left.bind (run row27034Orientation.signs 7 0xb496b940906292b332b0b260b340) = box27034_5_gram38_run0 :=
  box27034_5_gram38_run0_eq

def box27034_5_gram38 : Tree 12 := .close 7 0xb496b940906292b332b0b260b340
private theorem box27034_5_gram38_checked : box27034_5_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram38_run (by decide +kernel)

private def box27034_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram37_right.bind (run row27034Orientation.signs 11 0xb6406420b496429692b3b96342b032b0b260b940b340))).map Grid.toRows)
private def box27034_5_gram39_run0 : Option (Grid 12) := box27034_5_gram39_run0Rows.map Grid.ofRows
private theorem box27034_5_gram39_run0_eq : (box27034_5_gram37_right.bind (run row27034Orientation.signs 11 0xb6406420b496429692b3b96342b032b0b260b940b340)) = box27034_5_gram39_run0 := by decide +kernel

private theorem box27034_5_gram39_run : box27034_5_gram37_right.bind (run row27034Orientation.signs 11 0xb6406420b496429692b3b96342b032b0b260b940b340) = box27034_5_gram39_run0 :=
  box27034_5_gram39_run0_eq

def box27034_5_gram39 : Tree 12 := .close 11 0xb6406420b496429692b3b96342b032b0b260b940b340
private theorem box27034_5_gram39_checked : box27034_5_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram39_run (by decide +kernel)

def box27034_5_gram37 : Tree 12 := .split 4 0x9043936463406310 0 11 (-7300588832480) box27034_5_gram38 box27034_5_gram39
private theorem box27034_5_gram37_checked : box27034_5_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram37_run box27034_5_gram37_left_eq box27034_5_gram37_right_eq box27034_5_gram38_checked box27034_5_gram39_checked

def box27034_5_gram35 : Tree 12 := .split 4 0x61b0b140b964b460 0 6 (52860299718845) box27034_5_gram36 box27034_5_gram37
private theorem box27034_5_gram35_checked : box27034_5_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram35_run box27034_5_gram35_left_eq box27034_5_gram35_right_eq box27034_5_gram36_checked box27034_5_gram37_checked

def box27034_5_gram25 : Tree 12 := .split 2 0x61b0b410 4 6 (-159249262494504) box27034_5_gram26 box27034_5_gram35
private theorem box27034_5_gram25_checked : box27034_5_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram25_run box27034_5_gram25_left_eq box27034_5_gram25_right_eq box27034_5_gram26_checked box27034_5_gram35_checked

def box27034_5_gram9 : Tree 12 := .split 2 0x90626140 0 11 (-31001154100545) box27034_5_gram10 box27034_5_gram25
private theorem box27034_5_gram9_checked : box27034_5_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram9_run box27034_5_gram9_left_eq box27034_5_gram9_right_eq box27034_5_gram10_checked box27034_5_gram25_checked

private theorem box27034_5_gram40_run : box27034_5_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram8_right

private def box27034_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram8_right 0 0 0 11 (-31001154100545) false).map Grid.toRows)
private def box27034_5_gram40_left : Option (Grid 12) := box27034_5_gram40_leftRows.map Grid.ofRows
private theorem box27034_5_gram40_left_eq : splitChild? row27034Orientation.signs box27034_5_gram8_right 0 0 0 11 (-31001154100545) false = box27034_5_gram40_left := by decide +kernel

private def box27034_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram8_right 0 0 0 11 (-31001154100545) true).map Grid.toRows)
private def box27034_5_gram40_right : Option (Grid 12) := box27034_5_gram40_rightRows.map Grid.ofRows
private theorem box27034_5_gram40_right_eq : splitChild? row27034Orientation.signs box27034_5_gram8_right 0 0 0 11 (-31001154100545) true = box27034_5_gram40_right := by decide +kernel

private def box27034_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram40_left.bind (run row27034Orientation.signs 7 0x631060b2b260614060b261b0b410))).map Grid.toRows)
private def box27034_5_gram41_run0 : Option (Grid 12) := box27034_5_gram41_run0Rows.map Grid.ofRows
private theorem box27034_5_gram41_run0_eq : (box27034_5_gram40_left.bind (run row27034Orientation.signs 7 0x631060b2b260614060b261b0b410)) = box27034_5_gram41_run0 := by decide +kernel

private theorem box27034_5_gram41_run : box27034_5_gram40_left.bind (run row27034Orientation.signs 7 0x631060b2b260614060b261b0b410) = box27034_5_gram41_run0 :=
  box27034_5_gram41_run0_eq

private def box27034_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram41_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram41_left : Option (Grid 12) := box27034_5_gram41_leftRows.map Grid.ofRows
private theorem box27034_5_gram41_left_eq : splitChild? row27034Orientation.signs box27034_5_gram41_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram41_left := by decide +kernel

private def box27034_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram41_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram41_right : Option (Grid 12) := box27034_5_gram41_rightRows.map Grid.ofRows
private theorem box27034_5_gram41_right_eq : splitChild? row27034Orientation.signs box27034_5_gram41_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram41_right := by decide +kernel

private def box27034_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram41_left.bind (run row27034Orientation.signs 12 0xb496b940906292b690b4b2612160b140614090b6b964b460))).map Grid.toRows)
private def box27034_5_gram42_run0 : Option (Grid 12) := box27034_5_gram42_run0Rows.map Grid.ofRows
private theorem box27034_5_gram42_run0_eq : (box27034_5_gram41_left.bind (run row27034Orientation.signs 12 0xb496b940906292b690b4b2612160b140614090b6b964b460)) = box27034_5_gram42_run0 := by decide +kernel

private theorem box27034_5_gram42_run : box27034_5_gram41_left.bind (run row27034Orientation.signs 12 0xb496b940906292b690b4b2612160b140614090b6b964b460) = box27034_5_gram42_run0 :=
  box27034_5_gram42_run0_eq

def box27034_5_gram42 : Tree 12 := .close 12 0xb496b940906292b690b4b2612160b140614090b6b964b460
private theorem box27034_5_gram42_checked : box27034_5_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram42_run (by decide +kernel)

private def box27034_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram41_right.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_5_gram43_run0 : Option (Grid 12) := box27034_5_gram43_run0Rows.map Grid.ofRows
private theorem box27034_5_gram43_run0_eq : (box27034_5_gram41_right.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_5_gram43_run0 := by decide +kernel

private theorem box27034_5_gram43_run : box27034_5_gram41_right.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_5_gram43_run0 :=
  box27034_5_gram43_run0_eq

private def box27034_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram43_run0 0 0 0 11 (-54701719368611) false).map Grid.toRows)
private def box27034_5_gram43_left : Option (Grid 12) := box27034_5_gram43_leftRows.map Grid.ofRows
private theorem box27034_5_gram43_left_eq : splitChild? row27034Orientation.signs box27034_5_gram43_run0 0 0 0 11 (-54701719368611) false = box27034_5_gram43_left := by decide +kernel

private def box27034_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram43_run0 0 0 0 11 (-54701719368611) true).map Grid.toRows)
private def box27034_5_gram43_right : Option (Grid 12) := box27034_5_gram43_rightRows.map Grid.ofRows
private theorem box27034_5_gram43_right_eq : splitChild? row27034Orientation.signs box27034_5_gram43_run0 0 0 0 11 (-54701719368611) true = box27034_5_gram43_right := by decide +kernel

private def box27034_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram43_left.bind (run row27034Orientation.signs 10 0x6094906460b2906292b690b4b964b460b260b410))).map Grid.toRows)
private def box27034_5_gram44_run0 : Option (Grid 12) := box27034_5_gram44_run0Rows.map Grid.ofRows
private theorem box27034_5_gram44_run0_eq : (box27034_5_gram43_left.bind (run row27034Orientation.signs 10 0x6094906460b2906292b690b4b964b460b260b410)) = box27034_5_gram44_run0 := by decide +kernel

private theorem box27034_5_gram44_run : box27034_5_gram43_left.bind (run row27034Orientation.signs 10 0x6094906460b2906292b690b4b964b460b260b410) = box27034_5_gram44_run0 :=
  box27034_5_gram44_run0_eq

def box27034_5_gram44 : Tree 12 := .close 10 0x6094906460b2906292b690b4b964b460b260b410
private theorem box27034_5_gram44_checked : box27034_5_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram44_run (by decide +kernel)

private def box27034_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram43_right.bind (run row27034Orientation.signs 8 0xb460b26060b2b26060b221b0b260b410))).map Grid.toRows)
private def box27034_5_gram45_run0 : Option (Grid 12) := box27034_5_gram45_run0Rows.map Grid.ofRows
private theorem box27034_5_gram45_run0_eq : (box27034_5_gram43_right.bind (run row27034Orientation.signs 8 0xb460b26060b2b26060b221b0b260b410)) = box27034_5_gram45_run0 := by decide +kernel

private theorem box27034_5_gram45_run : box27034_5_gram43_right.bind (run row27034Orientation.signs 8 0xb460b26060b2b26060b221b0b260b410) = box27034_5_gram45_run0 :=
  box27034_5_gram45_run0_eq

private def box27034_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram45_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram45_left : Option (Grid 12) := box27034_5_gram45_leftRows.map Grid.ofRows
private theorem box27034_5_gram45_left_eq : splitChild? row27034Orientation.signs box27034_5_gram45_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram45_left := by decide +kernel

private def box27034_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram45_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram45_right : Option (Grid 12) := box27034_5_gram45_rightRows.map Grid.ofRows
private theorem box27034_5_gram45_right_eq : splitChild? row27034Orientation.signs box27034_5_gram45_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram45_right := by decide +kernel

private def box27034_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram45_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140))).map Grid.toRows)
private def box27034_5_gram46_run0 : Option (Grid 12) := box27034_5_gram46_run0Rows.map Grid.ofRows
private theorem box27034_5_gram46_run0_eq : (box27034_5_gram45_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140)) = box27034_5_gram46_run0 := by decide +kernel

private theorem box27034_5_gram46_run : box27034_5_gram45_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140) = box27034_5_gram46_run0 :=
  box27034_5_gram46_run0_eq

def box27034_5_gram46 : Tree 12 := .close 11 0x9062923191b0321090b4b9649364b460216063406140
private theorem box27034_5_gram46_checked : box27034_5_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram46_run (by decide +kernel)

private def box27034_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram45_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964))).map Grid.toRows)
private def box27034_5_gram47_run0 : Option (Grid 12) := box27034_5_gram47_run0Rows.map Grid.ofRows
private theorem box27034_5_gram47_run0_eq : (box27034_5_gram45_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964)) = box27034_5_gram47_run0 := by decide +kernel

private theorem box27034_5_gram47_run : box27034_5_gram45_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964) = box27034_5_gram47_run0 :=
  box27034_5_gram47_run0_eq

def box27034_5_gram47 : Tree 12 := .close 5 0xb0949064906292b6b964
private theorem box27034_5_gram47_checked : box27034_5_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram47_run (by decide +kernel)

def box27034_5_gram45 : Tree 12 := .split 8 0xb460b26060b2b26060b221b0b260b410 4 6 (-135871644451701) box27034_5_gram46 box27034_5_gram47
private theorem box27034_5_gram45_checked : box27034_5_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram45_run box27034_5_gram45_left_eq box27034_5_gram45_right_eq box27034_5_gram46_checked box27034_5_gram47_checked

def box27034_5_gram43 : Tree 12 := .split 3 0x904393646340 0 11 (-54701719368611) box27034_5_gram44 box27034_5_gram45
private theorem box27034_5_gram43_checked : box27034_5_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram43_run box27034_5_gram43_left_eq box27034_5_gram43_right_eq box27034_5_gram44_checked box27034_5_gram45_checked

def box27034_5_gram41 : Tree 12 := .split 7 0x631060b2b260614060b261b0b410 4 6 (-159249262494504) box27034_5_gram42 box27034_5_gram43
private theorem box27034_5_gram41_checked : box27034_5_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram41_run box27034_5_gram41_left_eq box27034_5_gram41_right_eq box27034_5_gram42_checked box27034_5_gram43_checked

private def box27034_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram40_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram48_run0 : Option (Grid 12) := box27034_5_gram48_run0Rows.map Grid.ofRows
private theorem box27034_5_gram48_run0_eq : (box27034_5_gram40_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram48_run0 := by decide +kernel

private theorem box27034_5_gram48_run : box27034_5_gram40_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram48_run0 :=
  box27034_5_gram48_run0_eq

private def box27034_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram48_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram48_left : Option (Grid 12) := box27034_5_gram48_leftRows.map Grid.ofRows
private theorem box27034_5_gram48_left_eq : splitChild? row27034Orientation.signs box27034_5_gram48_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram48_left := by decide +kernel

private def box27034_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram48_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram48_right : Option (Grid 12) := box27034_5_gram48_rightRows.map Grid.ofRows
private theorem box27034_5_gram48_right_eq : splitChild? row27034Orientation.signs box27034_5_gram48_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram48_right := by decide +kernel

private def box27034_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram48_left.bind (run row27034Orientation.signs 3 0x42b6b4966394))).map Grid.toRows)
private def box27034_5_gram49_run0 : Option (Grid 12) := box27034_5_gram49_run0Rows.map Grid.ofRows
private theorem box27034_5_gram49_run0_eq : (box27034_5_gram48_left.bind (run row27034Orientation.signs 3 0x42b6b4966394)) = box27034_5_gram49_run0 := by decide +kernel

private theorem box27034_5_gram49_run : box27034_5_gram48_left.bind (run row27034Orientation.signs 3 0x42b6b4966394) = box27034_5_gram49_run0 :=
  box27034_5_gram49_run0_eq

private def box27034_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram49_run0 0 0 0 6 (119927407978056) false).map Grid.toRows)
private def box27034_5_gram49_left : Option (Grid 12) := box27034_5_gram49_leftRows.map Grid.ofRows
private theorem box27034_5_gram49_left_eq : splitChild? row27034Orientation.signs box27034_5_gram49_run0 0 0 0 6 (119927407978056) false = box27034_5_gram49_left := by decide +kernel

private def box27034_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram49_run0 0 0 0 6 (119927407978056) true).map Grid.toRows)
private def box27034_5_gram49_right : Option (Grid 12) := box27034_5_gram49_rightRows.map Grid.ofRows
private theorem box27034_5_gram49_right_eq : splitChild? row27034Orientation.signs box27034_5_gram49_run0 0 0 0 6 (119927407978056) true = box27034_5_gram49_right := by decide +kernel

private def box27034_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram49_left.bind (run row27034Orientation.signs 3 0x936490626340))).map Grid.toRows)
private def box27034_5_gram50_run0 : Option (Grid 12) := box27034_5_gram50_run0Rows.map Grid.ofRows
private theorem box27034_5_gram50_run0_eq : (box27034_5_gram49_left.bind (run row27034Orientation.signs 3 0x936490626340)) = box27034_5_gram50_run0 := by decide +kernel

private theorem box27034_5_gram50_run : box27034_5_gram49_left.bind (run row27034Orientation.signs 3 0x936490626340) = box27034_5_gram50_run0 :=
  box27034_5_gram50_run0_eq

private def box27034_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram50_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram50_left : Option (Grid 12) := box27034_5_gram50_leftRows.map Grid.ofRows
private theorem box27034_5_gram50_left_eq : splitChild? row27034Orientation.signs box27034_5_gram50_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram50_left := by decide +kernel

private def box27034_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram50_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram50_right : Option (Grid 12) := box27034_5_gram50_rightRows.map Grid.ofRows
private theorem box27034_5_gram50_right_eq : splitChild? row27034Orientation.signs box27034_5_gram50_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram50_right := by decide +kernel

private def box27034_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram50_left.bind (run row27034Orientation.signs 3 0x9043b260b410))).map Grid.toRows)
private def box27034_5_gram51_run0 : Option (Grid 12) := box27034_5_gram51_run0Rows.map Grid.ofRows
private theorem box27034_5_gram51_run0_eq : (box27034_5_gram50_left.bind (run row27034Orientation.signs 3 0x9043b260b410)) = box27034_5_gram51_run0 := by decide +kernel

private theorem box27034_5_gram51_run : box27034_5_gram50_left.bind (run row27034Orientation.signs 3 0x9043b260b410) = box27034_5_gram51_run0 :=
  box27034_5_gram51_run0_eq

private def box27034_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram51_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram51_left : Option (Grid 12) := box27034_5_gram51_leftRows.map Grid.ofRows
private theorem box27034_5_gram51_left_eq : splitChild? row27034Orientation.signs box27034_5_gram51_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram51_left := by decide +kernel

private def box27034_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram51_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram51_right : Option (Grid 12) := box27034_5_gram51_rightRows.map Grid.ofRows
private theorem box27034_5_gram51_right_eq : splitChild? row27034Orientation.signs box27034_5_gram51_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram51_right := by decide +kernel

private def box27034_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram51_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_5_gram52_run0 : Option (Grid 12) := box27034_5_gram52_run0Rows.map Grid.ofRows
private theorem box27034_5_gram52_run0_eq : (box27034_5_gram51_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_5_gram52_run0 := by decide +kernel

private theorem box27034_5_gram52_run : box27034_5_gram51_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_5_gram52_run0 :=
  box27034_5_gram52_run0_eq

def box27034_5_gram52 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_5_gram52_checked : box27034_5_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram52_run (by decide +kernel)

private def box27034_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram51_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_5_gram53_run0 : Option (Grid 12) := box27034_5_gram53_run0Rows.map Grid.ofRows
private theorem box27034_5_gram53_run0_eq : (box27034_5_gram51_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_5_gram53_run0 := by decide +kernel

private theorem box27034_5_gram53_run : box27034_5_gram51_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_5_gram53_run0 :=
  box27034_5_gram53_run0_eq

def box27034_5_gram53 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_5_gram53_checked : box27034_5_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram53_run (by decide +kernel)

def box27034_5_gram51 : Tree 12 := .split 3 0x9043b260b410 4 6 (-182626880537307) box27034_5_gram52 box27034_5_gram53
private theorem box27034_5_gram51_checked : box27034_5_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram51_run box27034_5_gram51_left_eq box27034_5_gram51_right_eq box27034_5_gram52_checked box27034_5_gram53_checked

private def box27034_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram50_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_5_gram54_run0 : Option (Grid 12) := box27034_5_gram54_run0Rows.map Grid.ofRows
private theorem box27034_5_gram54_run0_eq : (box27034_5_gram50_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_5_gram54_run0 := by decide +kernel

private theorem box27034_5_gram54_run : box27034_5_gram50_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_5_gram54_run0 :=
  box27034_5_gram54_run0_eq

private def box27034_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram54_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram54_left : Option (Grid 12) := box27034_5_gram54_leftRows.map Grid.ofRows
private theorem box27034_5_gram54_left_eq : splitChild? row27034Orientation.signs box27034_5_gram54_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram54_left := by decide +kernel

private def box27034_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram54_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram54_right : Option (Grid 12) := box27034_5_gram54_rightRows.map Grid.ofRows
private theorem box27034_5_gram54_right_eq : splitChild? row27034Orientation.signs box27034_5_gram54_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram54_right := by decide +kernel

private def box27034_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram54_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_5_gram55_run0 : Option (Grid 12) := box27034_5_gram55_run0Rows.map Grid.ofRows
private theorem box27034_5_gram55_run0_eq : (box27034_5_gram54_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460)) = box27034_5_gram55_run0 := by decide +kernel

private theorem box27034_5_gram55_run : box27034_5_gram54_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460) = box27034_5_gram55_run0 :=
  box27034_5_gram55_run0_eq

def box27034_5_gram55 : Tree 12 := .close 8 0xb094b964906292b690b6b496b964b460
private theorem box27034_5_gram55_checked : box27034_5_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram55_run (by decide +kernel)

private def box27034_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram54_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_5_gram56_run0 : Option (Grid 12) := box27034_5_gram56_run0Rows.map Grid.ofRows
private theorem box27034_5_gram56_run0_eq : (box27034_5_gram54_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340)) = box27034_5_gram56_run0 := by decide +kernel

private theorem box27034_5_gram56_run : box27034_5_gram54_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340) = box27034_5_gram56_run0 :=
  box27034_5_gram56_run0_eq

def box27034_5_gram56 : Tree 12 := .close 8 0xb960b92092b690b4b9649063b4606340
private theorem box27034_5_gram56_checked : box27034_5_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram56_run (by decide +kernel)

def box27034_5_gram54 : Tree 12 := .split 1 0xb260 4 6 (-182626880537307) box27034_5_gram55 box27034_5_gram56
private theorem box27034_5_gram54_checked : box27034_5_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram54_run box27034_5_gram54_left_eq box27034_5_gram54_right_eq box27034_5_gram55_checked box27034_5_gram56_checked

def box27034_5_gram50 : Tree 12 := .split 3 0x936490626340 0 11 (-7300588832480) box27034_5_gram51 box27034_5_gram54
private theorem box27034_5_gram50_checked : box27034_5_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram50_run box27034_5_gram50_left_eq box27034_5_gram50_right_eq box27034_5_gram51_checked box27034_5_gram54_checked

private def box27034_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram49_right.bind (run row27034Orientation.signs 3 0x60b29062b460))).map Grid.toRows)
private def box27034_5_gram57_run0 : Option (Grid 12) := box27034_5_gram57_run0Rows.map Grid.ofRows
private theorem box27034_5_gram57_run0_eq : (box27034_5_gram49_right.bind (run row27034Orientation.signs 3 0x60b29062b460)) = box27034_5_gram57_run0 := by decide +kernel

private theorem box27034_5_gram57_run : box27034_5_gram49_right.bind (run row27034Orientation.signs 3 0x60b29062b460) = box27034_5_gram57_run0 :=
  box27034_5_gram57_run0_eq

private def box27034_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram57_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram57_left : Option (Grid 12) := box27034_5_gram57_leftRows.map Grid.ofRows
private theorem box27034_5_gram57_left_eq : splitChild? row27034Orientation.signs box27034_5_gram57_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram57_left := by decide +kernel

private def box27034_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram57_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram57_right : Option (Grid 12) := box27034_5_gram57_rightRows.map Grid.ofRows
private theorem box27034_5_gram57_right_eq : splitChild? row27034Orientation.signs box27034_5_gram57_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram57_right := by decide +kernel

private def box27034_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram57_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410))).map Grid.toRows)
private def box27034_5_gram58_run0 : Option (Grid 12) := box27034_5_gram58_run0Rows.map Grid.ofRows
private theorem box27034_5_gram58_run0_eq : (box27034_5_gram57_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410)) = box27034_5_gram58_run0 := by decide +kernel

private theorem box27034_5_gram58_run : box27034_5_gram57_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410) = box27034_5_gram58_run0 :=
  box27034_5_gram58_run0_eq

def box27034_5_gram58 : Tree 12 := .close 8 0x906292b690b4b96460b2b460b260b410
private theorem box27034_5_gram58_checked : box27034_5_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram58_run (by decide +kernel)

private def box27034_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram57_right.bind (run row27034Orientation.signs 13 0xb094906292b09062924090b4b96442b0b460b26090b6b964b410))).map Grid.toRows)
private def box27034_5_gram59_run0 : Option (Grid 12) := box27034_5_gram59_run0Rows.map Grid.ofRows
private theorem box27034_5_gram59_run0_eq : (box27034_5_gram57_right.bind (run row27034Orientation.signs 13 0xb094906292b09062924090b4b96442b0b460b26090b6b964b410)) = box27034_5_gram59_run0 := by decide +kernel

private theorem box27034_5_gram59_run : box27034_5_gram57_right.bind (run row27034Orientation.signs 13 0xb094906292b09062924090b4b96442b0b460b26090b6b964b410) = box27034_5_gram59_run0 :=
  box27034_5_gram59_run0_eq

def box27034_5_gram59 : Tree 12 := .close 13 0xb094906292b09062924090b4b96442b0b460b26090b6b964b410
private theorem box27034_5_gram59_checked : box27034_5_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram59_run (by decide +kernel)

def box27034_5_gram57 : Tree 12 := .split 3 0x60b29062b460 0 11 (-7300588832480) box27034_5_gram58 box27034_5_gram59
private theorem box27034_5_gram57_checked : box27034_5_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram57_run box27034_5_gram57_left_eq box27034_5_gram57_right_eq box27034_5_gram58_checked box27034_5_gram59_checked

def box27034_5_gram49 : Tree 12 := .split 3 0x42b6b4966394 0 6 (119927407978056) box27034_5_gram50 box27034_5_gram57
private theorem box27034_5_gram49_checked : box27034_5_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram49_run box27034_5_gram49_left_eq box27034_5_gram49_right_eq box27034_5_gram50_checked box27034_5_gram57_checked

private theorem box27034_5_gram60_run : box27034_5_gram48_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram48_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram48_right

private def box27034_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram48_right 0 0 0 6 (119927407978056) false).map Grid.toRows)
private def box27034_5_gram60_left : Option (Grid 12) := box27034_5_gram60_leftRows.map Grid.ofRows
private theorem box27034_5_gram60_left_eq : splitChild? row27034Orientation.signs box27034_5_gram48_right 0 0 0 6 (119927407978056) false = box27034_5_gram60_left := by decide +kernel

private def box27034_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram48_right 0 0 0 6 (119927407978056) true).map Grid.toRows)
private def box27034_5_gram60_right : Option (Grid 12) := box27034_5_gram60_rightRows.map Grid.ofRows
private theorem box27034_5_gram60_right_eq : splitChild? row27034Orientation.signs box27034_5_gram48_right 0 0 0 6 (119927407978056) true = box27034_5_gram60_right := by decide +kernel

private def box27034_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram60_left.bind (run row27034Orientation.signs 7 0x9043936463406310906261b06140))).map Grid.toRows)
private def box27034_5_gram61_run0 : Option (Grid 12) := box27034_5_gram61_run0Rows.map Grid.ofRows
private theorem box27034_5_gram61_run0_eq : (box27034_5_gram60_left.bind (run row27034Orientation.signs 7 0x9043936463406310906261b06140)) = box27034_5_gram61_run0 := by decide +kernel

private theorem box27034_5_gram61_run : box27034_5_gram60_left.bind (run row27034Orientation.signs 7 0x9043936463406310906261b06140) = box27034_5_gram61_run0 :=
  box27034_5_gram61_run0_eq

private def box27034_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram61_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram61_left : Option (Grid 12) := box27034_5_gram61_leftRows.map Grid.ofRows
private theorem box27034_5_gram61_left_eq : splitChild? row27034Orientation.signs box27034_5_gram61_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram61_left := by decide +kernel

private def box27034_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram61_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram61_right : Option (Grid 12) := box27034_5_gram61_rightRows.map Grid.ofRows
private theorem box27034_5_gram61_right_eq : splitChild? row27034Orientation.signs box27034_5_gram61_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram61_right := by decide +kernel

private def box27034_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram61_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_5_gram62_run0 : Option (Grid 12) := box27034_5_gram62_run0Rows.map Grid.ofRows
private theorem box27034_5_gram62_run0_eq : (box27034_5_gram61_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_5_gram62_run0 := by decide +kernel

private theorem box27034_5_gram62_run : box27034_5_gram61_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_5_gram62_run0 :=
  box27034_5_gram62_run0_eq

private def box27034_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram62_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram62_left : Option (Grid 12) := box27034_5_gram62_leftRows.map Grid.ofRows
private theorem box27034_5_gram62_left_eq : splitChild? row27034Orientation.signs box27034_5_gram62_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram62_left := by decide +kernel

private def box27034_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram62_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram62_right : Option (Grid 12) := box27034_5_gram62_rightRows.map Grid.ofRows
private theorem box27034_5_gram62_right_eq : splitChild? row27034Orientation.signs box27034_5_gram62_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram62_right := by decide +kernel

private def box27034_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram62_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_5_gram63_run0 : Option (Grid 12) := box27034_5_gram63_run0Rows.map Grid.ofRows
private theorem box27034_5_gram63_run0_eq : (box27034_5_gram62_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460)) = box27034_5_gram63_run0 := by decide +kernel

private theorem box27034_5_gram63_run : box27034_5_gram62_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460) = box27034_5_gram63_run0 :=
  box27034_5_gram63_run0_eq

def box27034_5_gram63 : Tree 12 := .close 6 0x906292b0b96090b4b964b460
private theorem box27034_5_gram63_checked : box27034_5_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram63_run (by decide +kernel)

private def box27034_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram62_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_5_gram64_run0 : Option (Grid 12) := box27034_5_gram64_run0Rows.map Grid.ofRows
private theorem box27034_5_gram64_run0_eq : (box27034_5_gram62_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_5_gram64_run0 := by decide +kernel

private theorem box27034_5_gram64_run : box27034_5_gram62_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_5_gram64_run0 :=
  box27034_5_gram64_run0_eq

def box27034_5_gram64 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_5_gram64_checked : box27034_5_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram64_run (by decide +kernel)

def box27034_5_gram62 : Tree 12 := .split 1 0xb260 4 6 (-135871644451701) box27034_5_gram63 box27034_5_gram64
private theorem box27034_5_gram62_checked : box27034_5_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram62_run box27034_5_gram62_left_eq box27034_5_gram62_right_eq box27034_5_gram63_checked box27034_5_gram64_checked

private def box27034_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram61_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_5_gram65_run0 : Option (Grid 12) := box27034_5_gram65_run0Rows.map Grid.ofRows
private theorem box27034_5_gram65_run0_eq : (box27034_5_gram61_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260)) = box27034_5_gram65_run0 := by decide +kernel

private theorem box27034_5_gram65_run : box27034_5_gram61_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260) = box27034_5_gram65_run0 :=
  box27034_5_gram65_run0_eq

def box27034_5_gram65 : Tree 12 := .close 9 0x6420429692b3b96332b0b34042b0b460b260
private theorem box27034_5_gram65_checked : box27034_5_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram65_run (by decide +kernel)

def box27034_5_gram61 : Tree 12 := .split 7 0x9043936463406310906261b06140 0 11 (-7300588832480) box27034_5_gram62 box27034_5_gram65
private theorem box27034_5_gram61_checked : box27034_5_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram61_run box27034_5_gram61_left_eq box27034_5_gram61_right_eq box27034_5_gram62_checked box27034_5_gram65_checked

private def box27034_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram60_right.bind (run row27034Orientation.signs 2 0x426060b2))).map Grid.toRows)
private def box27034_5_gram66_run0 : Option (Grid 12) := box27034_5_gram66_run0Rows.map Grid.ofRows
private theorem box27034_5_gram66_run0_eq : (box27034_5_gram60_right.bind (run row27034Orientation.signs 2 0x426060b2)) = box27034_5_gram66_run0 := by decide +kernel

private theorem box27034_5_gram66_run : box27034_5_gram60_right.bind (run row27034Orientation.signs 2 0x426060b2) = box27034_5_gram66_run0 :=
  box27034_5_gram66_run0_eq

private def box27034_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram66_run0 0 0 0 11 (-7300588832480) false).map Grid.toRows)
private def box27034_5_gram66_left : Option (Grid 12) := box27034_5_gram66_leftRows.map Grid.ofRows
private theorem box27034_5_gram66_left_eq : splitChild? row27034Orientation.signs box27034_5_gram66_run0 0 0 0 11 (-7300588832480) false = box27034_5_gram66_left := by decide +kernel

private def box27034_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram66_run0 0 0 0 11 (-7300588832480) true).map Grid.toRows)
private def box27034_5_gram66_right : Option (Grid 12) := box27034_5_gram66_rightRows.map Grid.ofRows
private theorem box27034_5_gram66_right_eq : splitChild? row27034Orientation.signs box27034_5_gram66_run0 0 0 0 11 (-7300588832480) true = box27034_5_gram66_right := by decide +kernel

private def box27034_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram66_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410))).map Grid.toRows)
private def box27034_5_gram67_run0 : Option (Grid 12) := box27034_5_gram67_run0Rows.map Grid.ofRows
private theorem box27034_5_gram67_run0_eq : (box27034_5_gram66_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410)) = box27034_5_gram67_run0 := by decide +kernel

private theorem box27034_5_gram67_run : box27034_5_gram66_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410) = box27034_5_gram67_run0 :=
  box27034_5_gram67_run0_eq

def box27034_5_gram67 : Tree 12 := .close 11 0x62406420429692b6b96442b0b460b26060b2b260b410
private theorem box27034_5_gram67_checked : box27034_5_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram67_run (by decide +kernel)

private def box27034_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram66_right.bind (run row27034Orientation.signs 3 0xb26060b2b260))).map Grid.toRows)
private def box27034_5_gram68_run0 : Option (Grid 12) := box27034_5_gram68_run0Rows.map Grid.ofRows
private theorem box27034_5_gram68_run0_eq : (box27034_5_gram66_right.bind (run row27034Orientation.signs 3 0xb26060b2b260)) = box27034_5_gram68_run0 := by decide +kernel

private theorem box27034_5_gram68_run : box27034_5_gram66_right.bind (run row27034Orientation.signs 3 0xb26060b2b260) = box27034_5_gram68_run0 :=
  box27034_5_gram68_run0_eq

private def box27034_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram68_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram68_left : Option (Grid 12) := box27034_5_gram68_leftRows.map Grid.ofRows
private theorem box27034_5_gram68_left_eq : splitChild? row27034Orientation.signs box27034_5_gram68_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram68_left := by decide +kernel

private def box27034_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram68_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram68_right : Option (Grid 12) := box27034_5_gram68_rightRows.map Grid.ofRows
private theorem box27034_5_gram68_right_eq : splitChild? row27034Orientation.signs box27034_5_gram68_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram68_right := by decide +kernel

private def box27034_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram68_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_5_gram69_run0 : Option (Grid 12) := box27034_5_gram69_run0Rows.map Grid.ofRows
private theorem box27034_5_gram69_run0_eq : (box27034_5_gram68_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_5_gram69_run0 := by decide +kernel

private theorem box27034_5_gram69_run : box27034_5_gram68_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_5_gram69_run0 :=
  box27034_5_gram69_run0_eq

def box27034_5_gram69 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_5_gram69_checked : box27034_5_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram69_run (by decide +kernel)

private def box27034_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram68_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_5_gram70_run0 : Option (Grid 12) := box27034_5_gram70_run0Rows.map Grid.ofRows
private theorem box27034_5_gram70_run0_eq : (box27034_5_gram68_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_5_gram70_run0 := by decide +kernel

private theorem box27034_5_gram70_run : box27034_5_gram68_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_5_gram70_run0 :=
  box27034_5_gram70_run0_eq

def box27034_5_gram70 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_5_gram70_checked : box27034_5_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram70_run (by decide +kernel)

def box27034_5_gram68 : Tree 12 := .split 3 0xb26060b2b260 4 6 (-135871644451701) box27034_5_gram69 box27034_5_gram70
private theorem box27034_5_gram68_checked : box27034_5_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram68_run box27034_5_gram68_left_eq box27034_5_gram68_right_eq box27034_5_gram69_checked box27034_5_gram70_checked

def box27034_5_gram66 : Tree 12 := .split 2 0x426060b2 0 11 (-7300588832480) box27034_5_gram67 box27034_5_gram68
private theorem box27034_5_gram66_checked : box27034_5_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram66_run box27034_5_gram66_left_eq box27034_5_gram66_right_eq box27034_5_gram67_checked box27034_5_gram68_checked

def box27034_5_gram60 : Tree 12 := .split 0 0x0 0 6 (119927407978056) box27034_5_gram61 box27034_5_gram66
private theorem box27034_5_gram60_checked : box27034_5_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram60_run box27034_5_gram60_left_eq box27034_5_gram60_right_eq box27034_5_gram61_checked box27034_5_gram66_checked

def box27034_5_gram48 : Tree 12 := .split 1 0xb410 4 6 (-159249262494504) box27034_5_gram49 box27034_5_gram60
private theorem box27034_5_gram48_checked : box27034_5_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram48_run box27034_5_gram48_left_eq box27034_5_gram48_right_eq box27034_5_gram49_checked box27034_5_gram60_checked

def box27034_5_gram40 : Tree 12 := .split 0 0x0 0 11 (-31001154100545) box27034_5_gram41 box27034_5_gram48
private theorem box27034_5_gram40_checked : box27034_5_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram40_run box27034_5_gram40_left_eq box27034_5_gram40_right_eq box27034_5_gram41_checked box27034_5_gram48_checked

def box27034_5_gram8 : Tree 12 := .split 1 0xb496 0 6 (86737045200005) box27034_5_gram9 box27034_5_gram40
theorem box27034_5_gram8_checked : box27034_5_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram8_run box27034_5_gram8_left_eq box27034_5_gram8_right_eq box27034_5_gram9_checked box27034_5_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
