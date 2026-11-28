module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

/-! # Gram checks for row 27034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram5_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_13_gram6_run0 : Option (Grid 12) := box27034_13_gram6_run0Rows.map Grid.ofRows
private theorem box27034_13_gram6_run0_eq : (box27034_13_gram5_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_13_gram6_run0 := by decide +kernel

private theorem box27034_13_gram6_run : box27034_13_gram5_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_13_gram6_run0 :=
  box27034_13_gram6_run0_eq

private def box27034_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram6_run0 0 0 0 6 (92989074811848) false).map Grid.toRows)
private def box27034_13_gram6_left : Option (Grid 12) := box27034_13_gram6_leftRows.map Grid.ofRows
private theorem box27034_13_gram6_left_eq : splitChild? row27034Orientation.signs box27034_13_gram6_run0 0 0 0 6 (92989074811848) false = box27034_13_gram6_left := by decide +kernel

private def box27034_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram6_run0 0 0 0 6 (92989074811848) true).map Grid.toRows)
private def box27034_13_gram6_right : Option (Grid 12) := box27034_13_gram6_rightRows.map Grid.ofRows
private theorem box27034_13_gram6_right_eq : splitChild? row27034Orientation.signs box27034_13_gram6_run0 0 0 0 6 (92989074811848) true = box27034_13_gram6_right := by decide +kernel

private def box27034_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram6_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_13_gram7_run0 : Option (Grid 12) := box27034_13_gram7_run0Rows.map Grid.ofRows
private theorem box27034_13_gram7_run0_eq : (box27034_13_gram6_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_13_gram7_run0 := by decide +kernel

private theorem box27034_13_gram7_run : box27034_13_gram6_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_13_gram7_run0 :=
  box27034_13_gram7_run0_eq

private def box27034_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram7_run0 0 0 0 11 (-23888773838125) false).map Grid.toRows)
private def box27034_13_gram7_left : Option (Grid 12) := box27034_13_gram7_leftRows.map Grid.ofRows
private theorem box27034_13_gram7_left_eq : splitChild? row27034Orientation.signs box27034_13_gram7_run0 0 0 0 11 (-23888773838125) false = box27034_13_gram7_left := by decide +kernel

private def box27034_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram7_run0 0 0 0 11 (-23888773838125) true).map Grid.toRows)
private def box27034_13_gram7_right : Option (Grid 12) := box27034_13_gram7_rightRows.map Grid.ofRows
private theorem box27034_13_gram7_right_eq : splitChild? row27034Orientation.signs box27034_13_gram7_run0 0 0 0 11 (-23888773838125) true = box27034_13_gram7_right := by decide +kernel

private def box27034_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram7_left.bind (run row27034Orientation.signs 3 0x61b021b0b410))).map Grid.toRows)
private def box27034_13_gram8_run0 : Option (Grid 12) := box27034_13_gram8_run0Rows.map Grid.ofRows
private theorem box27034_13_gram8_run0_eq : (box27034_13_gram7_left.bind (run row27034Orientation.signs 3 0x61b021b0b410)) = box27034_13_gram8_run0 := by decide +kernel

private theorem box27034_13_gram8_run : box27034_13_gram7_left.bind (run row27034Orientation.signs 3 0x61b021b0b410) = box27034_13_gram8_run0 :=
  box27034_13_gram8_run0_eq

private def box27034_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram8_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram8_left : Option (Grid 12) := box27034_13_gram8_leftRows.map Grid.ofRows
private theorem box27034_13_gram8_left_eq : splitChild? row27034Orientation.signs box27034_13_gram8_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram8_left := by decide +kernel

private def box27034_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram8_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram8_right : Option (Grid 12) := box27034_13_gram8_rightRows.map Grid.ofRows
private theorem box27034_13_gram8_right_eq : splitChild? row27034Orientation.signs box27034_13_gram8_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram8_right := by decide +kernel

private def box27034_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496))).map Grid.toRows)
private def box27034_13_gram9_run0 : Option (Grid 12) := box27034_13_gram9_run0Rows.map Grid.ofRows
private theorem box27034_13_gram9_run0_eq : (box27034_13_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496)) = box27034_13_gram9_run0 := by decide +kernel

private theorem box27034_13_gram9_run : box27034_13_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496) = box27034_13_gram9_run0 :=
  box27034_13_gram9_run0_eq

private def box27034_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram9_run0 0 0 0 6 (60335683457088) false).map Grid.toRows)
private def box27034_13_gram9_left : Option (Grid 12) := box27034_13_gram9_leftRows.map Grid.ofRows
private theorem box27034_13_gram9_left_eq : splitChild? row27034Orientation.signs box27034_13_gram9_run0 0 0 0 6 (60335683457088) false = box27034_13_gram9_left := by decide +kernel

private def box27034_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram9_run0 0 0 0 6 (60335683457088) true).map Grid.toRows)
private def box27034_13_gram9_right : Option (Grid 12) := box27034_13_gram9_rightRows.map Grid.ofRows
private theorem box27034_13_gram9_right_eq : splitChild? row27034Orientation.signs box27034_13_gram9_run0 0 0 0 6 (60335683457088) true = box27034_13_gram9_right := by decide +kernel

private def box27034_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram9_left.bind (run row27034Orientation.signs 14 0x843080b4843080b4843080b4843080b49043843080b4936490626310))).map Grid.toRows)
private def box27034_13_gram10_run0 : Option (Grid 12) := box27034_13_gram10_run0Rows.map Grid.ofRows
private theorem box27034_13_gram10_run0_eq : (box27034_13_gram9_left.bind (run row27034Orientation.signs 14 0x843080b4843080b4843080b4843080b49043843080b4936490626310)) = box27034_13_gram10_run0 := by decide +kernel

private theorem box27034_13_gram10_run : box27034_13_gram9_left.bind (run row27034Orientation.signs 14 0x843080b4843080b4843080b4843080b49043843080b4936490626310) = box27034_13_gram10_run0 :=
  box27034_13_gram10_run0_eq

private def box27034_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram10_run0 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram10_left : Option (Grid 12) := box27034_13_gram10_leftRows.map Grid.ofRows
private theorem box27034_13_gram10_left_eq : splitChild? row27034Orientation.signs box27034_13_gram10_run0 0 0 0 11 (-47173649805495) false = box27034_13_gram10_left := by decide +kernel

private def box27034_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram10_run0 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram10_right : Option (Grid 12) := box27034_13_gram10_rightRows.map Grid.ofRows
private theorem box27034_13_gram10_right_eq : splitChild? row27034Orientation.signs box27034_13_gram10_run0 0 0 0 11 (-47173649805495) true = box27034_13_gram10_right := by decide +kernel

private def box27034_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram10_left.bind (run row27034Orientation.signs 9 0xb960b94090b4b084b964804384b0b480b410))).map Grid.toRows)
private def box27034_13_gram11_run0 : Option (Grid 12) := box27034_13_gram11_run0Rows.map Grid.ofRows
private theorem box27034_13_gram11_run0_eq : (box27034_13_gram10_left.bind (run row27034Orientation.signs 9 0xb960b94090b4b084b964804384b0b480b410)) = box27034_13_gram11_run0 := by decide +kernel

private theorem box27034_13_gram11_run : box27034_13_gram10_left.bind (run row27034Orientation.signs 9 0xb960b94090b4b084b964804384b0b480b410) = box27034_13_gram11_run0 :=
  box27034_13_gram11_run0_eq

def box27034_13_gram11 : Tree 12 := .close 9 0xb960b94090b4b084b964804384b0b480b410
private theorem box27034_13_gram11_checked : box27034_13_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram11_run (by decide +kernel)

private def box27034_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram10_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram12_run0 : Option (Grid 12) := box27034_13_gram12_run0Rows.map Grid.ofRows
private theorem box27034_13_gram12_run0_eq : (box27034_13_gram10_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram12_run0 := by decide +kernel

private theorem box27034_13_gram12_run : box27034_13_gram10_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram12_run0 :=
  box27034_13_gram12_run0_eq

private def box27034_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram12_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram12_left : Option (Grid 12) := box27034_13_gram12_leftRows.map Grid.ofRows
private theorem box27034_13_gram12_left_eq : splitChild? row27034Orientation.signs box27034_13_gram12_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram12_left := by decide +kernel

private def box27034_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram12_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram12_right : Option (Grid 12) := box27034_13_gram12_rightRows.map Grid.ofRows
private theorem box27034_13_gram12_right_eq : splitChild? row27034Orientation.signs box27034_13_gram12_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram12_right := by decide +kernel

private def box27034_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964))).map Grid.toRows)
private def box27034_13_gram13_run0 : Option (Grid 12) := box27034_13_gram13_run0Rows.map Grid.ofRows
private theorem box27034_13_gram13_run0_eq : (box27034_13_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964)) = box27034_13_gram13_run0 := by decide +kernel

private theorem box27034_13_gram13_run : box27034_13_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964) = box27034_13_gram13_run0 :=
  box27034_13_gram13_run0_eq

def box27034_13_gram13 : Tree 12 := .close 5 0xb960b940b49690b4b964
private theorem box27034_13_gram13_checked : box27034_13_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram13_run (by decide +kernel)

private def box27034_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram12_right.bind (run row27034Orientation.signs 4 0x649090b4b964b460))).map Grid.toRows)
private def box27034_13_gram14_run0 : Option (Grid 12) := box27034_13_gram14_run0Rows.map Grid.ofRows
private theorem box27034_13_gram14_run0_eq : (box27034_13_gram12_right.bind (run row27034Orientation.signs 4 0x649090b4b964b460)) = box27034_13_gram14_run0 := by decide +kernel

private theorem box27034_13_gram14_run : box27034_13_gram12_right.bind (run row27034Orientation.signs 4 0x649090b4b964b460) = box27034_13_gram14_run0 :=
  box27034_13_gram14_run0_eq

def box27034_13_gram14 : Tree 12 := .close 4 0x649090b4b964b460
private theorem box27034_13_gram14_checked : box27034_13_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram14_run (by decide +kernel)

def box27034_13_gram12 : Tree 12 := .split 1 0xb410 4 6 (-186300274118918) box27034_13_gram13 box27034_13_gram14
private theorem box27034_13_gram12_checked : box27034_13_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram12_run box27034_13_gram12_left_eq box27034_13_gram12_right_eq box27034_13_gram13_checked box27034_13_gram14_checked

def box27034_13_gram10 : Tree 12 := .split 14 0x843080b4843080b4843080b4843080b49043843080b4936490626310 0 11 (-47173649805495) box27034_13_gram11 box27034_13_gram12
private theorem box27034_13_gram10_checked : box27034_13_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram10_run box27034_13_gram10_left_eq box27034_13_gram10_right_eq box27034_13_gram11_checked box27034_13_gram12_checked

private def box27034_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram9_right.bind (run row27034Orientation.signs 14 0x843080b4843080b4843080b484306310321080b49364216063406140))).map Grid.toRows)
private def box27034_13_gram15_run0 : Option (Grid 12) := box27034_13_gram15_run0Rows.map Grid.ofRows
private theorem box27034_13_gram15_run0_eq : (box27034_13_gram9_right.bind (run row27034Orientation.signs 14 0x843080b4843080b4843080b484306310321080b49364216063406140)) = box27034_13_gram15_run0 := by decide +kernel

private theorem box27034_13_gram15_run : box27034_13_gram9_right.bind (run row27034Orientation.signs 14 0x843080b4843080b4843080b484306310321080b49364216063406140) = box27034_13_gram15_run0 :=
  box27034_13_gram15_run0_eq

private def box27034_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram15_run0 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram15_left : Option (Grid 12) := box27034_13_gram15_leftRows.map Grid.ofRows
private theorem box27034_13_gram15_left_eq : splitChild? row27034Orientation.signs box27034_13_gram15_run0 0 0 0 11 (-47173649805495) false = box27034_13_gram15_left := by decide +kernel

private def box27034_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram15_run0 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram15_right : Option (Grid 12) := box27034_13_gram15_rightRows.map Grid.ofRows
private theorem box27034_13_gram15_right_eq : splitChild? row27034Orientation.signs box27034_13_gram15_run0 0 0 0 11 (-47173649805495) true = box27034_13_gram15_right := by decide +kernel

private def box27034_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram15_left.bind (run row27034Orientation.signs 14 0xb420429692b4b084b964423184b064b032b021b0b480b260b340b410))).map Grid.toRows)
private def box27034_13_gram16_run0 : Option (Grid 12) := box27034_13_gram16_run0Rows.map Grid.ofRows
private theorem box27034_13_gram16_run0_eq : (box27034_13_gram15_left.bind (run row27034Orientation.signs 14 0xb420429692b4b084b964423184b064b032b021b0b480b260b340b410)) = box27034_13_gram16_run0 := by decide +kernel

private theorem box27034_13_gram16_run : box27034_13_gram15_left.bind (run row27034Orientation.signs 14 0xb420429692b4b084b964423184b064b032b021b0b480b260b340b410) = box27034_13_gram16_run0 :=
  box27034_13_gram16_run0_eq

def box27034_13_gram16 : Tree 12 := .close 14 0xb420429692b4b084b964423184b064b032b021b0b480b260b340b410
private theorem box27034_13_gram16_checked : box27034_13_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram16_run (by decide +kernel)

private def box27034_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram15_right.bind (run row27034Orientation.signs 7 0x3210216061b021b0b260b140b410))).map Grid.toRows)
private def box27034_13_gram17_run0 : Option (Grid 12) := box27034_13_gram17_run0Rows.map Grid.ofRows
private theorem box27034_13_gram17_run0_eq : (box27034_13_gram15_right.bind (run row27034Orientation.signs 7 0x3210216061b021b0b260b140b410)) = box27034_13_gram17_run0 := by decide +kernel

private theorem box27034_13_gram17_run : box27034_13_gram15_right.bind (run row27034Orientation.signs 7 0x3210216061b021b0b260b140b410) = box27034_13_gram17_run0 :=
  box27034_13_gram17_run0_eq

private def box27034_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram17_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram17_left : Option (Grid 12) := box27034_13_gram17_leftRows.map Grid.ofRows
private theorem box27034_13_gram17_left_eq : splitChild? row27034Orientation.signs box27034_13_gram17_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram17_left := by decide +kernel

private def box27034_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram17_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram17_right : Option (Grid 12) := box27034_13_gram17_rightRows.map Grid.ofRows
private theorem box27034_13_gram17_right_eq : splitChild? row27034Orientation.signs box27034_13_gram17_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram17_right := by decide +kernel

private def box27034_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram17_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140))).map Grid.toRows)
private def box27034_13_gram18_run0 : Option (Grid 12) := box27034_13_gram18_run0Rows.map Grid.ofRows
private theorem box27034_13_gram18_run0_eq : (box27034_13_gram17_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140)) = box27034_13_gram18_run0 := by decide +kernel

private theorem box27034_13_gram18_run : box27034_13_gram17_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140) = box27034_13_gram18_run0 :=
  box27034_13_gram18_run0_eq

def box27034_13_gram18 : Tree 12 := .close 8 0xb420429692b4b9644231b46021606140
private theorem box27034_13_gram18_checked : box27034_13_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram18_run (by decide +kernel)

private def box27034_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram17_right.bind (run row27034Orientation.signs 8 0x906292b690b4b9649083986386b16340))).map Grid.toRows)
private def box27034_13_gram19_run0 : Option (Grid 12) := box27034_13_gram19_run0Rows.map Grid.ofRows
private theorem box27034_13_gram19_run0_eq : (box27034_13_gram17_right.bind (run row27034Orientation.signs 8 0x906292b690b4b9649083986386b16340)) = box27034_13_gram19_run0 := by decide +kernel

private theorem box27034_13_gram19_run : box27034_13_gram17_right.bind (run row27034Orientation.signs 8 0x906292b690b4b9649083986386b16340) = box27034_13_gram19_run0 :=
  box27034_13_gram19_run0_eq

def box27034_13_gram19 : Tree 12 := .close 8 0x906292b690b4b9649083986386b16340
private theorem box27034_13_gram19_checked : box27034_13_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram19_run (by decide +kernel)

def box27034_13_gram17 : Tree 12 := .split 7 0x3210216061b021b0b260b140b410 4 6 (-186300274118918) box27034_13_gram18 box27034_13_gram19
private theorem box27034_13_gram17_checked : box27034_13_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram17_run box27034_13_gram17_left_eq box27034_13_gram17_right_eq box27034_13_gram18_checked box27034_13_gram19_checked

def box27034_13_gram15 : Tree 12 := .split 14 0x843080b4843080b4843080b484306310321080b49364216063406140 0 11 (-47173649805495) box27034_13_gram16 box27034_13_gram17
private theorem box27034_13_gram15_checked : box27034_13_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram15_run box27034_13_gram15_left_eq box27034_13_gram15_right_eq box27034_13_gram16_checked box27034_13_gram17_checked

def box27034_13_gram9 : Tree 12 := .split 3 0x84b3b340b496 0 6 (60335683457088) box27034_13_gram10 box27034_13_gram15
private theorem box27034_13_gram9_checked : box27034_13_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram9_run box27034_13_gram9_left_eq box27034_13_gram9_right_eq box27034_13_gram10_checked box27034_13_gram15_checked

private theorem box27034_13_gram20_run : box27034_13_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram8_right

private def box27034_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram8_right 0 0 0 6 (60335683457088) false).map Grid.toRows)
private def box27034_13_gram20_left : Option (Grid 12) := box27034_13_gram20_leftRows.map Grid.ofRows
private theorem box27034_13_gram20_left_eq : splitChild? row27034Orientation.signs box27034_13_gram8_right 0 0 0 6 (60335683457088) false = box27034_13_gram20_left := by decide +kernel

private def box27034_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram8_right 0 0 0 6 (60335683457088) true).map Grid.toRows)
private def box27034_13_gram20_right : Option (Grid 12) := box27034_13_gram20_rightRows.map Grid.ofRows
private theorem box27034_13_gram20_right_eq : splitChild? row27034Orientation.signs box27034_13_gram8_right 0 0 0 6 (60335683457088) true = box27034_13_gram20_right := by decide +kernel

private def box27034_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram20_left.bind (run row27034Orientation.signs 13 0x2130321090434231213032109364906242602160634061406310))).map Grid.toRows)
private def box27034_13_gram21_run0 : Option (Grid 12) := box27034_13_gram21_run0Rows.map Grid.ofRows
private theorem box27034_13_gram21_run0_eq : (box27034_13_gram20_left.bind (run row27034Orientation.signs 13 0x2130321090434231213032109364906242602160634061406310)) = box27034_13_gram21_run0 := by decide +kernel

private theorem box27034_13_gram21_run : box27034_13_gram20_left.bind (run row27034Orientation.signs 13 0x2130321090434231213032109364906242602160634061406310) = box27034_13_gram21_run0 :=
  box27034_13_gram21_run0_eq

private def box27034_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram21_run0 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram21_left : Option (Grid 12) := box27034_13_gram21_leftRows.map Grid.ofRows
private theorem box27034_13_gram21_left_eq : splitChild? row27034Orientation.signs box27034_13_gram21_run0 0 0 0 11 (-47173649805495) false = box27034_13_gram21_left := by decide +kernel

private def box27034_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram21_run0 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram21_right : Option (Grid 12) := box27034_13_gram21_rightRows.map Grid.ofRows
private theorem box27034_13_gram21_right_eq : splitChild? row27034Orientation.signs box27034_13_gram21_run0 0 0 0 11 (-47173649805495) true = box27034_13_gram21_right := by decide +kernel

private def box27034_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram21_left.bind (run row27034Orientation.signs 1 0xb210))).map Grid.toRows)
private def box27034_13_gram22_run0 : Option (Grid 12) := box27034_13_gram22_run0Rows.map Grid.ofRows
private theorem box27034_13_gram22_run0_eq : (box27034_13_gram21_left.bind (run row27034Orientation.signs 1 0xb210)) = box27034_13_gram22_run0 := by decide +kernel

private theorem box27034_13_gram22_run : box27034_13_gram21_left.bind (run row27034Orientation.signs 1 0xb210) = box27034_13_gram22_run0 :=
  box27034_13_gram22_run0_eq

private def box27034_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram22_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram22_left : Option (Grid 12) := box27034_13_gram22_leftRows.map Grid.ofRows
private theorem box27034_13_gram22_left_eq : splitChild? row27034Orientation.signs box27034_13_gram22_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram22_left := by decide +kernel

private def box27034_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram22_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram22_right : Option (Grid 12) := box27034_13_gram22_rightRows.map Grid.ofRows
private theorem box27034_13_gram22_right_eq : splitChild? row27034Orientation.signs box27034_13_gram22_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram22_right := by decide +kernel

private def box27034_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram22_left.bind (run row27034Orientation.signs 14 0x21404296219692b491b492b191b0b960b140b49690b4b964b4606140))).map Grid.toRows)
private def box27034_13_gram23_run0 : Option (Grid 12) := box27034_13_gram23_run0Rows.map Grid.ofRows
private theorem box27034_13_gram23_run0_eq : (box27034_13_gram22_left.bind (run row27034Orientation.signs 14 0x21404296219692b491b492b191b0b960b140b49690b4b964b4606140)) = box27034_13_gram23_run0 := by decide +kernel

private theorem box27034_13_gram23_run : box27034_13_gram22_left.bind (run row27034Orientation.signs 14 0x21404296219692b491b492b191b0b960b140b49690b4b964b4606140) = box27034_13_gram23_run0 :=
  box27034_13_gram23_run0_eq

def box27034_13_gram23 : Tree 12 := .close 14 0x21404296219692b491b492b191b0b960b140b49690b4b964b4606140
private theorem box27034_13_gram23_checked : box27034_13_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram23_run (by decide +kernel)

private def box27034_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram22_right.bind (run row27034Orientation.signs 8 0xb083804384b0b34080b48463b4606340))).map Grid.toRows)
private def box27034_13_gram24_run0 : Option (Grid 12) := box27034_13_gram24_run0Rows.map Grid.ofRows
private theorem box27034_13_gram24_run0_eq : (box27034_13_gram22_right.bind (run row27034Orientation.signs 8 0xb083804384b0b34080b48463b4606340)) = box27034_13_gram24_run0 := by decide +kernel

private theorem box27034_13_gram24_run : box27034_13_gram22_right.bind (run row27034Orientation.signs 8 0xb083804384b0b34080b48463b4606340) = box27034_13_gram24_run0 :=
  box27034_13_gram24_run0_eq

def box27034_13_gram24 : Tree 12 := .close 8 0xb083804384b0b34080b48463b4606340
private theorem box27034_13_gram24_checked : box27034_13_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram24_run (by decide +kernel)

def box27034_13_gram22 : Tree 12 := .split 1 0xb210 4 6 (-140980850685607) box27034_13_gram23 box27034_13_gram24
private theorem box27034_13_gram22_checked : box27034_13_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram22_run box27034_13_gram22_left_eq box27034_13_gram22_right_eq box27034_13_gram23_checked box27034_13_gram24_checked

private theorem box27034_13_gram25_run : box27034_13_gram21_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram21_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram21_right

private def box27034_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram21_right 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram25_left : Option (Grid 12) := box27034_13_gram25_leftRows.map Grid.ofRows
private theorem box27034_13_gram25_left_eq : splitChild? row27034Orientation.signs box27034_13_gram21_right 0 0 4 6 (-140980850685607) false = box27034_13_gram25_left := by decide +kernel

private def box27034_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram21_right 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram25_right : Option (Grid 12) := box27034_13_gram25_rightRows.map Grid.ofRows
private theorem box27034_13_gram25_right_eq : splitChild? row27034Orientation.signs box27034_13_gram21_right 0 0 4 6 (-140980850685607) true = box27034_13_gram25_right := by decide +kernel

private def box27034_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram25_left.bind (run row27034Orientation.signs 9 0x40b6b496609490649043b940b4969364b460))).map Grid.toRows)
private def box27034_13_gram26_run0 : Option (Grid 12) := box27034_13_gram26_run0Rows.map Grid.ofRows
private theorem box27034_13_gram26_run0_eq : (box27034_13_gram25_left.bind (run row27034Orientation.signs 9 0x40b6b496609490649043b940b4969364b460)) = box27034_13_gram26_run0 := by decide +kernel

private theorem box27034_13_gram26_run : box27034_13_gram25_left.bind (run row27034Orientation.signs 9 0x40b6b496609490649043b940b4969364b460) = box27034_13_gram26_run0 :=
  box27034_13_gram26_run0_eq

def box27034_13_gram26 : Tree 12 := .close 9 0x40b6b496609490649043b940b4969364b460
private theorem box27034_13_gram26_checked : box27034_13_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram26_run (by decide +kernel)

private def box27034_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram25_right.bind (run row27034Orientation.signs 13 0x429692b4b26142319260b1402130321090b4b964b46021606140))).map Grid.toRows)
private def box27034_13_gram27_run0 : Option (Grid 12) := box27034_13_gram27_run0Rows.map Grid.ofRows
private theorem box27034_13_gram27_run0_eq : (box27034_13_gram25_right.bind (run row27034Orientation.signs 13 0x429692b4b26142319260b1402130321090b4b964b46021606140)) = box27034_13_gram27_run0 := by decide +kernel

private theorem box27034_13_gram27_run : box27034_13_gram25_right.bind (run row27034Orientation.signs 13 0x429692b4b26142319260b1402130321090b4b964b46021606140) = box27034_13_gram27_run0 :=
  box27034_13_gram27_run0_eq

def box27034_13_gram27 : Tree 12 := .close 13 0x429692b4b26142319260b1402130321090b4b964b46021606140
private theorem box27034_13_gram27_checked : box27034_13_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram27_run (by decide +kernel)

def box27034_13_gram25 : Tree 12 := .split 0 0x0 4 6 (-140980850685607) box27034_13_gram26 box27034_13_gram27
private theorem box27034_13_gram25_checked : box27034_13_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram25_run box27034_13_gram25_left_eq box27034_13_gram25_right_eq box27034_13_gram26_checked box27034_13_gram27_checked

def box27034_13_gram21 : Tree 12 := .split 13 0x2130321090434231213032109364906242602160634061406310 0 11 (-47173649805495) box27034_13_gram22 box27034_13_gram25
private theorem box27034_13_gram21_checked : box27034_13_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram21_run box27034_13_gram21_left_eq box27034_13_gram21_right_eq box27034_13_gram22_checked box27034_13_gram25_checked

private def box27034_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_13_gram28_run0 : Option (Grid 12) := box27034_13_gram28_run0Rows.map Grid.ofRows
private theorem box27034_13_gram28_run0_eq : (box27034_13_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_13_gram28_run0 := by decide +kernel

private theorem box27034_13_gram28_run : box27034_13_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_13_gram28_run0 :=
  box27034_13_gram28_run0_eq

private def box27034_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram28_run0 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram28_left : Option (Grid 12) := box27034_13_gram28_leftRows.map Grid.ofRows
private theorem box27034_13_gram28_left_eq : splitChild? row27034Orientation.signs box27034_13_gram28_run0 0 0 0 11 (-47173649805495) false = box27034_13_gram28_left := by decide +kernel

private def box27034_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram28_run0 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram28_right : Option (Grid 12) := box27034_13_gram28_rightRows.map Grid.ofRows
private theorem box27034_13_gram28_right_eq : splitChild? row27034Orientation.signs box27034_13_gram28_run0 0 0 0 11 (-47173649805495) true = box27034_13_gram28_right := by decide +kernel

private def box27034_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram28_left.bind (run row27034Orientation.signs 11 0x4296423142602130321092b6b96421b0b460b260b410))).map Grid.toRows)
private def box27034_13_gram29_run0 : Option (Grid 12) := box27034_13_gram29_run0Rows.map Grid.ofRows
private theorem box27034_13_gram29_run0_eq : (box27034_13_gram28_left.bind (run row27034Orientation.signs 11 0x4296423142602130321092b6b96421b0b460b260b410)) = box27034_13_gram29_run0 := by decide +kernel

private theorem box27034_13_gram29_run : box27034_13_gram28_left.bind (run row27034Orientation.signs 11 0x4296423142602130321092b6b96421b0b460b260b410) = box27034_13_gram29_run0 :=
  box27034_13_gram29_run0_eq

private def box27034_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram29_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram29_left : Option (Grid 12) := box27034_13_gram29_leftRows.map Grid.ofRows
private theorem box27034_13_gram29_left_eq : splitChild? row27034Orientation.signs box27034_13_gram29_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram29_left := by decide +kernel

private def box27034_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram29_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram29_right : Option (Grid 12) := box27034_13_gram29_rightRows.map Grid.ofRows
private theorem box27034_13_gram29_right_eq : splitChild? row27034Orientation.signs box27034_13_gram29_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram29_right := by decide +kernel

private def box27034_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram29_left.bind (run row27034Orientation.signs 5 0x429692b4b964b4604260))).map Grid.toRows)
private def box27034_13_gram30_run0 : Option (Grid 12) := box27034_13_gram30_run0Rows.map Grid.ofRows
private theorem box27034_13_gram30_run0_eq : (box27034_13_gram29_left.bind (run row27034Orientation.signs 5 0x429692b4b964b4604260)) = box27034_13_gram30_run0 := by decide +kernel

private theorem box27034_13_gram30_run : box27034_13_gram29_left.bind (run row27034Orientation.signs 5 0x429692b4b964b4604260) = box27034_13_gram30_run0 :=
  box27034_13_gram30_run0_eq

def box27034_13_gram30 : Tree 12 := .close 5 0x429692b4b964b4604260
private theorem box27034_13_gram30_checked : box27034_13_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram30_run (by decide +kernel)

private def box27034_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram29_right.bind (run row27034Orientation.signs 5 0x9064906292b690b4b964))).map Grid.toRows)
private def box27034_13_gram31_run0 : Option (Grid 12) := box27034_13_gram31_run0Rows.map Grid.ofRows
private theorem box27034_13_gram31_run0_eq : (box27034_13_gram29_right.bind (run row27034Orientation.signs 5 0x9064906292b690b4b964)) = box27034_13_gram31_run0 := by decide +kernel

private theorem box27034_13_gram31_run : box27034_13_gram29_right.bind (run row27034Orientation.signs 5 0x9064906292b690b4b964) = box27034_13_gram31_run0 :=
  box27034_13_gram31_run0_eq

def box27034_13_gram31 : Tree 12 := .close 5 0x9064906292b690b4b964
private theorem box27034_13_gram31_checked : box27034_13_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram31_run (by decide +kernel)

def box27034_13_gram29 : Tree 12 := .split 11 0x4296423142602130321092b6b96421b0b460b260b410 4 6 (-140980850685607) box27034_13_gram30 box27034_13_gram31
private theorem box27034_13_gram29_checked : box27034_13_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram29_run box27034_13_gram29_left_eq box27034_13_gram29_right_eq box27034_13_gram30_checked box27034_13_gram31_checked

private def box27034_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram28_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram32_run0 : Option (Grid 12) := box27034_13_gram32_run0Rows.map Grid.ofRows
private theorem box27034_13_gram32_run0_eq : (box27034_13_gram28_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram32_run0 := by decide +kernel

private theorem box27034_13_gram32_run : box27034_13_gram28_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram32_run0 :=
  box27034_13_gram32_run0_eq

private def box27034_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram32_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram32_left : Option (Grid 12) := box27034_13_gram32_leftRows.map Grid.ofRows
private theorem box27034_13_gram32_left_eq : splitChild? row27034Orientation.signs box27034_13_gram32_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram32_left := by decide +kernel

private def box27034_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram32_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram32_right : Option (Grid 12) := box27034_13_gram32_rightRows.map Grid.ofRows
private theorem box27034_13_gram32_right_eq : splitChild? row27034Orientation.signs box27034_13_gram32_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram32_right := by decide +kernel

private def box27034_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram32_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460))).map Grid.toRows)
private def box27034_13_gram33_run0 : Option (Grid 12) := box27034_13_gram33_run0Rows.map Grid.ofRows
private theorem box27034_13_gram33_run0_eq : (box27034_13_gram32_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460)) = box27034_13_gram33_run0 := by decide +kernel

private theorem box27034_13_gram33_run : box27034_13_gram32_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460) = box27034_13_gram33_run0 :=
  box27034_13_gram33_run0_eq

def box27034_13_gram33 : Tree 12 := .close 8 0x9064906292b0b96092b690b4b964b460
private theorem box27034_13_gram33_checked : box27034_13_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram33_run (by decide +kernel)

private def box27034_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram32_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_13_gram34_run0 : Option (Grid 12) := box27034_13_gram34_run0Rows.map Grid.ofRows
private theorem box27034_13_gram34_run0_eq : (box27034_13_gram32_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_13_gram34_run0 := by decide +kernel

private theorem box27034_13_gram34_run : box27034_13_gram32_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_13_gram34_run0 :=
  box27034_13_gram34_run0_eq

def box27034_13_gram34 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_13_gram34_checked : box27034_13_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram34_run (by decide +kernel)

def box27034_13_gram32 : Tree 12 := .split 1 0xb260 4 6 (-140980850685607) box27034_13_gram33 box27034_13_gram34
private theorem box27034_13_gram32_checked : box27034_13_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram32_run box27034_13_gram32_left_eq box27034_13_gram32_right_eq box27034_13_gram33_checked box27034_13_gram34_checked

def box27034_13_gram28 : Tree 12 := .split 4 0x9043936463406310 0 11 (-47173649805495) box27034_13_gram29 box27034_13_gram32
private theorem box27034_13_gram28_checked : box27034_13_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram28_run box27034_13_gram28_left_eq box27034_13_gram28_right_eq box27034_13_gram29_checked box27034_13_gram32_checked

def box27034_13_gram20 : Tree 12 := .split 0 0x0 0 6 (60335683457088) box27034_13_gram21 box27034_13_gram28
private theorem box27034_13_gram20_checked : box27034_13_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram20_run box27034_13_gram20_left_eq box27034_13_gram20_right_eq box27034_13_gram21_checked box27034_13_gram28_checked

def box27034_13_gram8 : Tree 12 := .split 3 0x61b021b0b410 4 6 (-163640562402262) box27034_13_gram9 box27034_13_gram20
private theorem box27034_13_gram8_checked : box27034_13_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram8_run box27034_13_gram8_left_eq box27034_13_gram8_right_eq box27034_13_gram9_checked box27034_13_gram20_checked

private def box27034_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_13_gram35_run0 : Option (Grid 12) := box27034_13_gram35_run0Rows.map Grid.ofRows
private theorem box27034_13_gram35_run0_eq : (box27034_13_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_13_gram35_run0 := by decide +kernel

private theorem box27034_13_gram35_run : box27034_13_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_13_gram35_run0 :=
  box27034_13_gram35_run0_eq

private def box27034_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram35_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram35_left : Option (Grid 12) := box27034_13_gram35_leftRows.map Grid.ofRows
private theorem box27034_13_gram35_left_eq : splitChild? row27034Orientation.signs box27034_13_gram35_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram35_left := by decide +kernel

private def box27034_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram35_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram35_right : Option (Grid 12) := box27034_13_gram35_rightRows.map Grid.ofRows
private theorem box27034_13_gram35_right_eq : splitChild? row27034Orientation.signs box27034_13_gram35_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram35_right := by decide +kernel

private def box27034_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram35_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_13_gram36_run0 : Option (Grid 12) := box27034_13_gram36_run0Rows.map Grid.ofRows
private theorem box27034_13_gram36_run0_eq : (box27034_13_gram35_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_13_gram36_run0 := by decide +kernel

private theorem box27034_13_gram36_run : box27034_13_gram35_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_13_gram36_run0 :=
  box27034_13_gram36_run0_eq

private def box27034_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram36_run0 0 0 0 6 (60335683457088) false).map Grid.toRows)
private def box27034_13_gram36_left : Option (Grid 12) := box27034_13_gram36_leftRows.map Grid.ofRows
private theorem box27034_13_gram36_left_eq : splitChild? row27034Orientation.signs box27034_13_gram36_run0 0 0 0 6 (60335683457088) false = box27034_13_gram36_left := by decide +kernel

private def box27034_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram36_run0 0 0 0 6 (60335683457088) true).map Grid.toRows)
private def box27034_13_gram36_right : Option (Grid 12) := box27034_13_gram36_rightRows.map Grid.ofRows
private theorem box27034_13_gram36_right_eq : splitChild? row27034Orientation.signs box27034_13_gram36_run0 0 0 0 6 (60335683457088) true = box27034_13_gram36_right := by decide +kernel

private def box27034_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140))).map Grid.toRows)
private def box27034_13_gram37_run0 : Option (Grid 12) := box27034_13_gram37_run0Rows.map Grid.ofRows
private theorem box27034_13_gram37_run0_eq : (box27034_13_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140)) = box27034_13_gram37_run0 := by decide +kernel

private theorem box27034_13_gram37_run : box27034_13_gram36_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140) = box27034_13_gram37_run0 :=
  box27034_13_gram37_run0_eq

private def box27034_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram37_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram37_left : Option (Grid 12) := box27034_13_gram37_leftRows.map Grid.ofRows
private theorem box27034_13_gram37_left_eq : splitChild? row27034Orientation.signs box27034_13_gram37_run0 0 0 0 11 (-603897870755) false = box27034_13_gram37_left := by decide +kernel

private def box27034_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram37_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram37_right : Option (Grid 12) := box27034_13_gram37_rightRows.map Grid.ofRows
private theorem box27034_13_gram37_right_eq : splitChild? row27034Orientation.signs box27034_13_gram37_run0 0 0 0 11 (-603897870755) true = box27034_13_gram37_right := by decide +kernel

private theorem box27034_13_gram38_run : box27034_13_gram37_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram37_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram37_left

private def box27034_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram37_left 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram38_left : Option (Grid 12) := box27034_13_gram38_leftRows.map Grid.ofRows
private theorem box27034_13_gram38_left_eq : splitChild? row27034Orientation.signs box27034_13_gram37_left 0 0 4 6 (-186300274118918) false = box27034_13_gram38_left := by decide +kernel

private def box27034_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram37_left 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram38_right : Option (Grid 12) := box27034_13_gram38_rightRows.map Grid.ofRows
private theorem box27034_13_gram38_right_eq : splitChild? row27034Orientation.signs box27034_13_gram37_left 0 0 4 6 (-186300274118918) true = box27034_13_gram38_right := by decide +kernel

private def box27034_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram38_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964))).map Grid.toRows)
private def box27034_13_gram39_run0 : Option (Grid 12) := box27034_13_gram39_run0Rows.map Grid.ofRows
private theorem box27034_13_gram39_run0_eq : (box27034_13_gram38_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964)) = box27034_13_gram39_run0 := by decide +kernel

private theorem box27034_13_gram39_run : box27034_13_gram38_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964) = box27034_13_gram39_run0 :=
  box27034_13_gram39_run0_eq

def box27034_13_gram39 : Tree 12 := .close 4 0xb960b94090b4b964
private theorem box27034_13_gram39_checked : box27034_13_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram39_run (by decide +kernel)

private def box27034_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram38_right.bind (run row27034Orientation.signs 5 0x964064b990b4b964b460))).map Grid.toRows)
private def box27034_13_gram40_run0 : Option (Grid 12) := box27034_13_gram40_run0Rows.map Grid.ofRows
private theorem box27034_13_gram40_run0_eq : (box27034_13_gram38_right.bind (run row27034Orientation.signs 5 0x964064b990b4b964b460)) = box27034_13_gram40_run0 := by decide +kernel

private theorem box27034_13_gram40_run : box27034_13_gram38_right.bind (run row27034Orientation.signs 5 0x964064b990b4b964b460) = box27034_13_gram40_run0 :=
  box27034_13_gram40_run0_eq

def box27034_13_gram40 : Tree 12 := .close 5 0x964064b990b4b964b460
private theorem box27034_13_gram40_checked : box27034_13_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram40_run (by decide +kernel)

def box27034_13_gram38 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram39 box27034_13_gram40
private theorem box27034_13_gram38_checked : box27034_13_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram38_run box27034_13_gram38_left_eq box27034_13_gram38_right_eq box27034_13_gram39_checked box27034_13_gram40_checked

private def box27034_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram37_right.bind (run row27034Orientation.signs 6 0x964090b690b4b96464b0b460))).map Grid.toRows)
private def box27034_13_gram41_run0 : Option (Grid 12) := box27034_13_gram41_run0Rows.map Grid.ofRows
private theorem box27034_13_gram41_run0_eq : (box27034_13_gram37_right.bind (run row27034Orientation.signs 6 0x964090b690b4b96464b0b460)) = box27034_13_gram41_run0 := by decide +kernel

private theorem box27034_13_gram41_run : box27034_13_gram37_right.bind (run row27034Orientation.signs 6 0x964090b690b4b96464b0b460) = box27034_13_gram41_run0 :=
  box27034_13_gram41_run0_eq

def box27034_13_gram41 : Tree 12 := .close 6 0x964090b690b4b96464b0b460
private theorem box27034_13_gram41_checked : box27034_13_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram41_run (by decide +kernel)

def box27034_13_gram37 : Tree 12 := .split 6 0x90439364631090b6b4606140 0 11 (-603897870755) box27034_13_gram38 box27034_13_gram41
private theorem box27034_13_gram37_checked : box27034_13_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram37_run box27034_13_gram37_left_eq box27034_13_gram37_right_eq box27034_13_gram38_checked box27034_13_gram41_checked

private def box27034_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram36_right.bind (run row27034Orientation.signs 2 0x614090b6))).map Grid.toRows)
private def box27034_13_gram42_run0 : Option (Grid 12) := box27034_13_gram42_run0Rows.map Grid.ofRows
private theorem box27034_13_gram42_run0_eq : (box27034_13_gram36_right.bind (run row27034Orientation.signs 2 0x614090b6)) = box27034_13_gram42_run0 := by decide +kernel

private theorem box27034_13_gram42_run : box27034_13_gram36_right.bind (run row27034Orientation.signs 2 0x614090b6) = box27034_13_gram42_run0 :=
  box27034_13_gram42_run0_eq

private def box27034_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram42_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram42_left : Option (Grid 12) := box27034_13_gram42_leftRows.map Grid.ofRows
private theorem box27034_13_gram42_left_eq : splitChild? row27034Orientation.signs box27034_13_gram42_run0 0 0 0 11 (-603897870755) false = box27034_13_gram42_left := by decide +kernel

private def box27034_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram42_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram42_right : Option (Grid 12) := box27034_13_gram42_rightRows.map Grid.ofRows
private theorem box27034_13_gram42_right_eq : splitChild? row27034Orientation.signs box27034_13_gram42_run0 0 0 0 11 (-603897870755) true = box27034_13_gram42_right := by decide +kernel

private def box27034_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram42_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410))).map Grid.toRows)
private def box27034_13_gram43_run0 : Option (Grid 12) := box27034_13_gram43_run0Rows.map Grid.ofRows
private theorem box27034_13_gram43_run0_eq : (box27034_13_gram42_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410)) = box27034_13_gram43_run0 := by decide +kernel

private theorem box27034_13_gram43_run : box27034_13_gram42_left.bind (run row27034Orientation.signs 6 0x90439364631061b0b260b410) = box27034_13_gram43_run0 :=
  box27034_13_gram43_run0_eq

private def box27034_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram43_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram43_left : Option (Grid 12) := box27034_13_gram43_leftRows.map Grid.ofRows
private theorem box27034_13_gram43_left_eq : splitChild? row27034Orientation.signs box27034_13_gram43_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram43_left := by decide +kernel

private def box27034_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram43_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram43_right : Option (Grid 12) := box27034_13_gram43_rightRows.map Grid.ofRows
private theorem box27034_13_gram43_right_eq : splitChild? row27034Orientation.signs box27034_13_gram43_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram43_right := by decide +kernel

private def box27034_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram43_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_13_gram44_run0 : Option (Grid 12) := box27034_13_gram44_run0Rows.map Grid.ofRows
private theorem box27034_13_gram44_run0_eq : (box27034_13_gram43_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460)) = box27034_13_gram44_run0 := by decide +kernel

private theorem box27034_13_gram44_run : box27034_13_gram43_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460) = box27034_13_gram44_run0 :=
  box27034_13_gram44_run0_eq

def box27034_13_gram44 : Tree 12 := .close 6 0x906292b0b96090b4b964b460
private theorem box27034_13_gram44_checked : box27034_13_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram44_run (by decide +kernel)

private def box27034_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram43_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_13_gram45_run0 : Option (Grid 12) := box27034_13_gram45_run0Rows.map Grid.ofRows
private theorem box27034_13_gram45_run0_eq : (box27034_13_gram43_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_13_gram45_run0 := by decide +kernel

private theorem box27034_13_gram45_run : box27034_13_gram43_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_13_gram45_run0 :=
  box27034_13_gram45_run0_eq

def box27034_13_gram45 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_13_gram45_checked : box27034_13_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram45_run (by decide +kernel)

def box27034_13_gram43 : Tree 12 := .split 6 0x90439364631061b0b260b410 4 6 (-186300274118918) box27034_13_gram44 box27034_13_gram45
private theorem box27034_13_gram43_checked : box27034_13_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram43_run box27034_13_gram43_left_eq box27034_13_gram43_right_eq box27034_13_gram44_checked box27034_13_gram45_checked

private def box27034_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram42_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_13_gram46_run0 : Option (Grid 12) := box27034_13_gram46_run0Rows.map Grid.ofRows
private theorem box27034_13_gram46_run0_eq : (box27034_13_gram42_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_13_gram46_run0 := by decide +kernel

private theorem box27034_13_gram46_run : box27034_13_gram42_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_13_gram46_run0 :=
  box27034_13_gram46_run0_eq

private def box27034_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram46_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram46_left : Option (Grid 12) := box27034_13_gram46_leftRows.map Grid.ofRows
private theorem box27034_13_gram46_left_eq : splitChild? row27034Orientation.signs box27034_13_gram46_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram46_left := by decide +kernel

private def box27034_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram46_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram46_right : Option (Grid 12) := box27034_13_gram46_rightRows.map Grid.ofRows
private theorem box27034_13_gram46_right_eq : splitChild? row27034Orientation.signs box27034_13_gram46_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram46_right := by decide +kernel

private def box27034_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram46_left.bind (run row27034Orientation.signs 8 0x906292b090b4b9649043b49693646340))).map Grid.toRows)
private def box27034_13_gram47_run0 : Option (Grid 12) := box27034_13_gram47_run0Rows.map Grid.ofRows
private theorem box27034_13_gram47_run0_eq : (box27034_13_gram46_left.bind (run row27034Orientation.signs 8 0x906292b090b4b9649043b49693646340)) = box27034_13_gram47_run0 := by decide +kernel

private theorem box27034_13_gram47_run : box27034_13_gram46_left.bind (run row27034Orientation.signs 8 0x906292b090b4b9649043b49693646340) = box27034_13_gram47_run0 :=
  box27034_13_gram47_run0_eq

def box27034_13_gram47 : Tree 12 := .close 8 0x906292b090b4b9649043b49693646340
private theorem box27034_13_gram47_checked : box27034_13_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram47_run (by decide +kernel)

private def box27034_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram46_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_13_gram48_run0 : Option (Grid 12) := box27034_13_gram48_run0Rows.map Grid.ofRows
private theorem box27034_13_gram48_run0_eq : (box27034_13_gram46_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_13_gram48_run0 := by decide +kernel

private theorem box27034_13_gram48_run : box27034_13_gram46_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_13_gram48_run0 :=
  box27034_13_gram48_run0_eq

def box27034_13_gram48 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_13_gram48_checked : box27034_13_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram48_run (by decide +kernel)

def box27034_13_gram46 : Tree 12 := .split 2 0xb460b260 4 6 (-186300274118918) box27034_13_gram47 box27034_13_gram48
private theorem box27034_13_gram46_checked : box27034_13_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram46_run box27034_13_gram46_left_eq box27034_13_gram46_right_eq box27034_13_gram47_checked box27034_13_gram48_checked

def box27034_13_gram42 : Tree 12 := .split 2 0x614090b6 0 11 (-603897870755) box27034_13_gram43 box27034_13_gram46
private theorem box27034_13_gram42_checked : box27034_13_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram42_run box27034_13_gram42_left_eq box27034_13_gram42_right_eq box27034_13_gram43_checked box27034_13_gram46_checked

def box27034_13_gram36 : Tree 12 := .split 1 0xb496 0 6 (60335683457088) box27034_13_gram37 box27034_13_gram42
private theorem box27034_13_gram36_checked : box27034_13_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram36_run box27034_13_gram36_left_eq box27034_13_gram36_right_eq box27034_13_gram37_checked box27034_13_gram42_checked

private theorem box27034_13_gram49_run : box27034_13_gram35_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram35_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram35_right

private def box27034_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram35_right 0 0 0 6 (60335683457088) false).map Grid.toRows)
private def box27034_13_gram49_left : Option (Grid 12) := box27034_13_gram49_leftRows.map Grid.ofRows
private theorem box27034_13_gram49_left_eq : splitChild? row27034Orientation.signs box27034_13_gram35_right 0 0 0 6 (60335683457088) false = box27034_13_gram49_left := by decide +kernel

private def box27034_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram35_right 0 0 0 6 (60335683457088) true).map Grid.toRows)
private def box27034_13_gram49_right : Option (Grid 12) := box27034_13_gram49_rightRows.map Grid.ofRows
private theorem box27034_13_gram49_right_eq : splitChild? row27034Orientation.signs box27034_13_gram35_right 0 0 0 6 (60335683457088) true = box27034_13_gram49_right := by decide +kernel

private def box27034_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram49_left.bind (run row27034Orientation.signs 27 0x214042104296926090b4b96490432130321064b993644231b4602160634061402130321064b9b46021606140631064b9b964b4604260))).map Grid.toRows)
private def box27034_13_gram50_run0 : Option (Grid 12) := box27034_13_gram50_run0Rows.map Grid.ofRows
private theorem box27034_13_gram50_run0_eq : (box27034_13_gram49_left.bind (run row27034Orientation.signs 27 0x214042104296926090b4b96490432130321064b993644231b4602160634061402130321064b9b46021606140631064b9b964b4604260)) = box27034_13_gram50_run0 := by decide +kernel

private theorem box27034_13_gram50_run : box27034_13_gram49_left.bind (run row27034Orientation.signs 27 0x214042104296926090b4b96490432130321064b993644231b4602160634061402130321064b9b46021606140631064b9b964b4604260) = box27034_13_gram50_run0 :=
  box27034_13_gram50_run0_eq

def box27034_13_gram50 : Tree 12 := .close 27 0x214042104296926090b4b96490432130321064b993644231b4602160634061402130321064b9b46021606140631064b9b964b4604260
private theorem box27034_13_gram50_checked : box27034_13_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram50_run (by decide +kernel)

private def box27034_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram49_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0))).map Grid.toRows)
private def box27034_13_gram51_run0 : Option (Grid 12) := box27034_13_gram51_run0Rows.map Grid.ofRows
private theorem box27034_13_gram51_run0_eq : (box27034_13_gram49_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0)) = box27034_13_gram51_run0 := by decide +kernel

private theorem box27034_13_gram51_run : box27034_13_gram49_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0) = box27034_13_gram51_run0 :=
  box27034_13_gram51_run0_eq

private def box27034_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram51_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram51_left : Option (Grid 12) := box27034_13_gram51_leftRows.map Grid.ofRows
private theorem box27034_13_gram51_left_eq : splitChild? row27034Orientation.signs box27034_13_gram51_run0 0 0 0 11 (-603897870755) false = box27034_13_gram51_left := by decide +kernel

private def box27034_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram51_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram51_right : Option (Grid 12) := box27034_13_gram51_rightRows.map Grid.ofRows
private theorem box27034_13_gram51_right_eq : splitChild? row27034Orientation.signs box27034_13_gram51_run0 0 0 0 11 (-603897870755) true = box27034_13_gram51_right := by decide +kernel

private def box27034_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram51_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram52_run0 : Option (Grid 12) := box27034_13_gram52_run0Rows.map Grid.ofRows
private theorem box27034_13_gram52_run0_eq : (box27034_13_gram51_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram52_run0 := by decide +kernel

private theorem box27034_13_gram52_run : box27034_13_gram51_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram52_run0 :=
  box27034_13_gram52_run0_eq

private def box27034_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram52_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram52_left : Option (Grid 12) := box27034_13_gram52_leftRows.map Grid.ofRows
private theorem box27034_13_gram52_left_eq : splitChild? row27034Orientation.signs box27034_13_gram52_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram52_left := by decide +kernel

private def box27034_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram52_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram52_right : Option (Grid 12) := box27034_13_gram52_rightRows.map Grid.ofRows
private theorem box27034_13_gram52_right_eq : splitChild? row27034Orientation.signs box27034_13_gram52_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram52_right := by decide +kernel

private def box27034_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram52_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_13_gram53_run0 : Option (Grid 12) := box27034_13_gram53_run0Rows.map Grid.ofRows
private theorem box27034_13_gram53_run0_eq : (box27034_13_gram52_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_13_gram53_run0 := by decide +kernel

private theorem box27034_13_gram53_run : box27034_13_gram52_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_13_gram53_run0 :=
  box27034_13_gram53_run0_eq

def box27034_13_gram53 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_13_gram53_checked : box27034_13_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram53_run (by decide +kernel)

private def box27034_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram52_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_13_gram54_run0 : Option (Grid 12) := box27034_13_gram54_run0Rows.map Grid.ofRows
private theorem box27034_13_gram54_run0_eq : (box27034_13_gram52_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_13_gram54_run0 := by decide +kernel

private theorem box27034_13_gram54_run : box27034_13_gram52_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_13_gram54_run0 :=
  box27034_13_gram54_run0_eq

def box27034_13_gram54 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_13_gram54_checked : box27034_13_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram54_run (by decide +kernel)

def box27034_13_gram52 : Tree 12 := .split 1 0xb260 4 6 (-140980850685607) box27034_13_gram53 box27034_13_gram54
private theorem box27034_13_gram52_checked : box27034_13_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram52_run box27034_13_gram52_left_eq box27034_13_gram52_right_eq box27034_13_gram53_checked box27034_13_gram54_checked

private def box27034_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram51_right.bind (run row27034Orientation.signs 9 0xb496b940906292b3b96332b0b340b460b260))).map Grid.toRows)
private def box27034_13_gram55_run0 : Option (Grid 12) := box27034_13_gram55_run0Rows.map Grid.ofRows
private theorem box27034_13_gram55_run0_eq : (box27034_13_gram51_right.bind (run row27034Orientation.signs 9 0xb496b940906292b3b96332b0b340b460b260)) = box27034_13_gram55_run0 := by decide +kernel

private theorem box27034_13_gram55_run : box27034_13_gram51_right.bind (run row27034Orientation.signs 9 0xb496b940906292b3b96332b0b340b460b260) = box27034_13_gram55_run0 :=
  box27034_13_gram55_run0_eq

def box27034_13_gram55 : Tree 12 := .close 9 0xb496b940906292b3b96332b0b340b460b260
private theorem box27034_13_gram55_checked : box27034_13_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram55_run (by decide +kernel)

def box27034_13_gram51 : Tree 12 := .split 5 0x904393646340631061b0 0 11 (-603897870755) box27034_13_gram52 box27034_13_gram55
private theorem box27034_13_gram51_checked : box27034_13_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram51_run box27034_13_gram51_left_eq box27034_13_gram51_right_eq box27034_13_gram52_checked box27034_13_gram55_checked

def box27034_13_gram49 : Tree 12 := .split 0 0x0 0 6 (60335683457088) box27034_13_gram50 box27034_13_gram51
private theorem box27034_13_gram49_checked : box27034_13_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram49_run box27034_13_gram49_left_eq box27034_13_gram49_right_eq box27034_13_gram50_checked box27034_13_gram51_checked

def box27034_13_gram35 : Tree 12 := .split 2 0x61b0b410 4 6 (-163640562402262) box27034_13_gram36 box27034_13_gram49
private theorem box27034_13_gram35_checked : box27034_13_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram35_run box27034_13_gram35_left_eq box27034_13_gram35_right_eq box27034_13_gram36_checked box27034_13_gram49_checked

def box27034_13_gram7 : Tree 12 := .split 2 0x90626140 0 11 (-23888773838125) box27034_13_gram8 box27034_13_gram35
private theorem box27034_13_gram7_checked : box27034_13_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram7_run box27034_13_gram7_left_eq box27034_13_gram7_right_eq box27034_13_gram8_checked box27034_13_gram35_checked

private theorem box27034_13_gram56_run : box27034_13_gram6_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram6_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram6_right

private def box27034_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram6_right 0 0 0 11 (-23888773838125) false).map Grid.toRows)
private def box27034_13_gram56_left : Option (Grid 12) := box27034_13_gram56_leftRows.map Grid.ofRows
private theorem box27034_13_gram56_left_eq : splitChild? row27034Orientation.signs box27034_13_gram6_right 0 0 0 11 (-23888773838125) false = box27034_13_gram56_left := by decide +kernel

private def box27034_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram6_right 0 0 0 11 (-23888773838125) true).map Grid.toRows)
private def box27034_13_gram56_right : Option (Grid 12) := box27034_13_gram56_rightRows.map Grid.ofRows
private theorem box27034_13_gram56_right_eq : splitChild? row27034Orientation.signs box27034_13_gram6_right 0 0 0 11 (-23888773838125) true = box27034_13_gram56_right := by decide +kernel

private def box27034_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram56_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b460b410))).map Grid.toRows)
private def box27034_13_gram57_run0 : Option (Grid 12) := box27034_13_gram57_run0Rows.map Grid.ofRows
private theorem box27034_13_gram57_run0_eq : (box27034_13_gram56_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b460b410)) = box27034_13_gram57_run0 := by decide +kernel

private theorem box27034_13_gram57_run : box27034_13_gram56_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b460b410) = box27034_13_gram57_run0 :=
  box27034_13_gram57_run0_eq

private def box27034_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram57_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram57_left : Option (Grid 12) := box27034_13_gram57_leftRows.map Grid.ofRows
private theorem box27034_13_gram57_left_eq : splitChild? row27034Orientation.signs box27034_13_gram57_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram57_left := by decide +kernel

private def box27034_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram57_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram57_right : Option (Grid 12) := box27034_13_gram57_rightRows.map Grid.ofRows
private theorem box27034_13_gram57_right_eq : splitChild? row27034Orientation.signs box27034_13_gram57_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram57_right := by decide +kernel

private def box27034_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram57_left.bind (run row27034Orientation.signs 10 0x906292b1b26191b02160b140614090b4b964b460))).map Grid.toRows)
private def box27034_13_gram58_run0 : Option (Grid 12) := box27034_13_gram58_run0Rows.map Grid.ofRows
private theorem box27034_13_gram58_run0_eq : (box27034_13_gram57_left.bind (run row27034Orientation.signs 10 0x906292b1b26191b02160b140614090b4b964b460)) = box27034_13_gram58_run0 := by decide +kernel

private theorem box27034_13_gram58_run : box27034_13_gram57_left.bind (run row27034Orientation.signs 10 0x906292b1b26191b02160b140614090b4b964b460) = box27034_13_gram58_run0 :=
  box27034_13_gram58_run0_eq

def box27034_13_gram58 : Tree 12 := .close 10 0x906292b1b26191b02160b140614090b4b964b460
private theorem box27034_13_gram58_checked : box27034_13_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram58_run (by decide +kernel)

private theorem box27034_13_gram59_run : box27034_13_gram57_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram57_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram57_right

private def box27034_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram57_right 0 0 0 11 (-47173649805495) false).map Grid.toRows)
private def box27034_13_gram59_left : Option (Grid 12) := box27034_13_gram59_leftRows.map Grid.ofRows
private theorem box27034_13_gram59_left_eq : splitChild? row27034Orientation.signs box27034_13_gram57_right 0 0 0 11 (-47173649805495) false = box27034_13_gram59_left := by decide +kernel

private def box27034_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram57_right 0 0 0 11 (-47173649805495) true).map Grid.toRows)
private def box27034_13_gram59_right : Option (Grid 12) := box27034_13_gram59_rightRows.map Grid.ofRows
private theorem box27034_13_gram59_right_eq : splitChild? row27034Orientation.signs box27034_13_gram57_right 0 0 0 11 (-47173649805495) true = box27034_13_gram59_right := by decide +kernel

private def box27034_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram59_left.bind (run row27034Orientation.signs 14 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410b210))).map Grid.toRows)
private def box27034_13_gram60_run0 : Option (Grid 12) := box27034_13_gram60_run0Rows.map Grid.ofRows
private theorem box27034_13_gram60_run0_eq : (box27034_13_gram59_left.bind (run row27034Orientation.signs 14 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410b210)) = box27034_13_gram60_run0 := by decide +kernel

private theorem box27034_13_gram60_run : box27034_13_gram59_left.bind (run row27034Orientation.signs 14 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410b210) = box27034_13_gram60_run0 :=
  box27034_13_gram60_run0_eq

def box27034_13_gram60 : Tree 12 := .close 14 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410b210
private theorem box27034_13_gram60_checked : box27034_13_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram60_run (by decide +kernel)

private def box27034_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram59_right.bind (run row27034Orientation.signs 13 0x42b0b260426090b4b964b46060b2b26090b6b96460b2b260b410))).map Grid.toRows)
private def box27034_13_gram61_run0 : Option (Grid 12) := box27034_13_gram61_run0Rows.map Grid.ofRows
private theorem box27034_13_gram61_run0_eq : (box27034_13_gram59_right.bind (run row27034Orientation.signs 13 0x42b0b260426090b4b964b46060b2b26090b6b96460b2b260b410)) = box27034_13_gram61_run0 := by decide +kernel

private theorem box27034_13_gram61_run : box27034_13_gram59_right.bind (run row27034Orientation.signs 13 0x42b0b260426090b4b964b46060b2b26090b6b96460b2b260b410) = box27034_13_gram61_run0 :=
  box27034_13_gram61_run0_eq

private def box27034_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram61_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram61_left : Option (Grid 12) := box27034_13_gram61_leftRows.map Grid.ofRows
private theorem box27034_13_gram61_left_eq : splitChild? row27034Orientation.signs box27034_13_gram61_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram61_left := by decide +kernel

private def box27034_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram61_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram61_right : Option (Grid 12) := box27034_13_gram61_rightRows.map Grid.ofRows
private theorem box27034_13_gram61_right_eq : splitChild? row27034Orientation.signs box27034_13_gram61_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram61_right := by decide +kernel

private def box27034_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram61_left.bind (run row27034Orientation.signs 3 0x906292409064))).map Grid.toRows)
private def box27034_13_gram62_run0 : Option (Grid 12) := box27034_13_gram62_run0Rows.map Grid.ofRows
private theorem box27034_13_gram62_run0_eq : (box27034_13_gram61_left.bind (run row27034Orientation.signs 3 0x906292409064)) = box27034_13_gram62_run0 := by decide +kernel

private theorem box27034_13_gram62_run : box27034_13_gram61_left.bind (run row27034Orientation.signs 3 0x906292409064) = box27034_13_gram62_run0 :=
  box27034_13_gram62_run0_eq

def box27034_13_gram62 : Tree 12 := .close 3 0x906292409064
private theorem box27034_13_gram62_checked : box27034_13_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram62_run (by decide +kernel)

private def box27034_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram61_right.bind (run row27034Orientation.signs 3 0x906292409064))).map Grid.toRows)
private def box27034_13_gram63_run0 : Option (Grid 12) := box27034_13_gram63_run0Rows.map Grid.ofRows
private theorem box27034_13_gram63_run0_eq : (box27034_13_gram61_right.bind (run row27034Orientation.signs 3 0x906292409064)) = box27034_13_gram63_run0 := by decide +kernel

private theorem box27034_13_gram63_run : box27034_13_gram61_right.bind (run row27034Orientation.signs 3 0x906292409064) = box27034_13_gram63_run0 :=
  box27034_13_gram63_run0_eq

def box27034_13_gram63 : Tree 12 := .close 3 0x906292409064
private theorem box27034_13_gram63_checked : box27034_13_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram63_run (by decide +kernel)

def box27034_13_gram61 : Tree 12 := .split 13 0x42b0b260426090b4b964b46060b2b26090b6b96460b2b260b410 4 6 (-140980850685607) box27034_13_gram62 box27034_13_gram63
private theorem box27034_13_gram61_checked : box27034_13_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram61_run box27034_13_gram61_left_eq box27034_13_gram61_right_eq box27034_13_gram62_checked box27034_13_gram63_checked

def box27034_13_gram59 : Tree 12 := .split 0 0x0 0 11 (-47173649805495) box27034_13_gram60 box27034_13_gram61
private theorem box27034_13_gram59_checked : box27034_13_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram59_run box27034_13_gram59_left_eq box27034_13_gram59_right_eq box27034_13_gram60_checked box27034_13_gram61_checked

def box27034_13_gram57 : Tree 12 := .split 5 0x90b660b261b0b460b410 4 6 (-163640562402262) box27034_13_gram58 box27034_13_gram59
private theorem box27034_13_gram57_checked : box27034_13_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram57_run box27034_13_gram57_left_eq box27034_13_gram57_right_eq box27034_13_gram58_checked box27034_13_gram59_checked

private def box27034_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram56_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_13_gram64_run0 : Option (Grid 12) := box27034_13_gram64_run0Rows.map Grid.ofRows
private theorem box27034_13_gram64_run0_eq : (box27034_13_gram56_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_13_gram64_run0 := by decide +kernel

private theorem box27034_13_gram64_run : box27034_13_gram56_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_13_gram64_run0 :=
  box27034_13_gram64_run0_eq

private def box27034_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram64_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram64_left : Option (Grid 12) := box27034_13_gram64_leftRows.map Grid.ofRows
private theorem box27034_13_gram64_left_eq : splitChild? row27034Orientation.signs box27034_13_gram64_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram64_left := by decide +kernel

private def box27034_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram64_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram64_right : Option (Grid 12) := box27034_13_gram64_rightRows.map Grid.ofRows
private theorem box27034_13_gram64_right_eq : splitChild? row27034Orientation.signs box27034_13_gram64_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram64_right := by decide +kernel

private def box27034_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram64_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340))).map Grid.toRows)
private def box27034_13_gram65_run0 : Option (Grid 12) := box27034_13_gram65_run0Rows.map Grid.ofRows
private theorem box27034_13_gram65_run0_eq : (box27034_13_gram64_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340)) = box27034_13_gram65_run0 := by decide +kernel

private theorem box27034_13_gram65_run : box27034_13_gram64_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340) = box27034_13_gram65_run0 :=
  box27034_13_gram65_run0_eq

private def box27034_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram65_run0 0 0 0 6 (125086555053170) false).map Grid.toRows)
private def box27034_13_gram65_left : Option (Grid 12) := box27034_13_gram65_leftRows.map Grid.ofRows
private theorem box27034_13_gram65_left_eq : splitChild? row27034Orientation.signs box27034_13_gram65_run0 0 0 0 6 (125086555053170) false = box27034_13_gram65_left := by decide +kernel

private def box27034_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram65_run0 0 0 0 6 (125086555053170) true).map Grid.toRows)
private def box27034_13_gram65_right : Option (Grid 12) := box27034_13_gram65_rightRows.map Grid.ofRows
private theorem box27034_13_gram65_right_eq : splitChild? row27034Orientation.signs box27034_13_gram65_run0 0 0 0 6 (125086555053170) true = box27034_13_gram65_right := by decide +kernel

private def box27034_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram65_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_13_gram66_run0 : Option (Grid 12) := box27034_13_gram66_run0Rows.map Grid.ofRows
private theorem box27034_13_gram66_run0_eq : (box27034_13_gram65_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_13_gram66_run0 := by decide +kernel

private theorem box27034_13_gram66_run : box27034_13_gram65_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_13_gram66_run0 :=
  box27034_13_gram66_run0_eq

private def box27034_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram66_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram66_left : Option (Grid 12) := box27034_13_gram66_leftRows.map Grid.ofRows
private theorem box27034_13_gram66_left_eq : splitChild? row27034Orientation.signs box27034_13_gram66_run0 0 0 0 11 (-603897870755) false = box27034_13_gram66_left := by decide +kernel

private def box27034_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram66_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram66_right : Option (Grid 12) := box27034_13_gram66_rightRows.map Grid.ofRows
private theorem box27034_13_gram66_right_eq : splitChild? row27034Orientation.signs box27034_13_gram66_run0 0 0 0 11 (-603897870755) true = box27034_13_gram66_right := by decide +kernel

private def box27034_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram66_left.bind (run row27034Orientation.signs 11 0xb0949062b960924090b490b6b96442b0b460b260b410))).map Grid.toRows)
private def box27034_13_gram67_run0 : Option (Grid 12) := box27034_13_gram67_run0Rows.map Grid.ofRows
private theorem box27034_13_gram67_run0_eq : (box27034_13_gram66_left.bind (run row27034Orientation.signs 11 0xb0949062b960924090b490b6b96442b0b460b260b410)) = box27034_13_gram67_run0 := by decide +kernel

private theorem box27034_13_gram67_run : box27034_13_gram66_left.bind (run row27034Orientation.signs 11 0xb0949062b960924090b490b6b96442b0b460b260b410) = box27034_13_gram67_run0 :=
  box27034_13_gram67_run0_eq

def box27034_13_gram67 : Tree 12 := .close 11 0xb0949062b960924090b490b6b96442b0b460b260b410
private theorem box27034_13_gram67_checked : box27034_13_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram67_run (by decide +kernel)

private def box27034_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram66_right.bind (run row27034Orientation.signs 4 0x90b642b0b260b410))).map Grid.toRows)
private def box27034_13_gram68_run0 : Option (Grid 12) := box27034_13_gram68_run0Rows.map Grid.ofRows
private theorem box27034_13_gram68_run0_eq : (box27034_13_gram66_right.bind (run row27034Orientation.signs 4 0x90b642b0b260b410)) = box27034_13_gram68_run0 := by decide +kernel

private theorem box27034_13_gram68_run : box27034_13_gram66_right.bind (run row27034Orientation.signs 4 0x90b642b0b260b410) = box27034_13_gram68_run0 :=
  box27034_13_gram68_run0_eq

private def box27034_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram68_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram68_left : Option (Grid 12) := box27034_13_gram68_leftRows.map Grid.ofRows
private theorem box27034_13_gram68_left_eq : splitChild? row27034Orientation.signs box27034_13_gram68_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram68_left := by decide +kernel

private def box27034_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram68_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram68_right : Option (Grid 12) := box27034_13_gram68_rightRows.map Grid.ofRows
private theorem box27034_13_gram68_right_eq : splitChild? row27034Orientation.signs box27034_13_gram68_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram68_right := by decide +kernel

private def box27034_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram68_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_13_gram69_run0 : Option (Grid 12) := box27034_13_gram69_run0Rows.map Grid.ofRows
private theorem box27034_13_gram69_run0_eq : (box27034_13_gram68_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_13_gram69_run0 := by decide +kernel

private theorem box27034_13_gram69_run : box27034_13_gram68_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_13_gram69_run0 :=
  box27034_13_gram69_run0_eq

def box27034_13_gram69 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_13_gram69_checked : box27034_13_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram69_run (by decide +kernel)

private def box27034_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram68_right.bind (run row27034Orientation.signs 8 0xb420b4104296b094906292b690b6b964))).map Grid.toRows)
private def box27034_13_gram70_run0 : Option (Grid 12) := box27034_13_gram70_run0Rows.map Grid.ofRows
private theorem box27034_13_gram70_run0_eq : (box27034_13_gram68_right.bind (run row27034Orientation.signs 8 0xb420b4104296b094906292b690b6b964)) = box27034_13_gram70_run0 := by decide +kernel

private theorem box27034_13_gram70_run : box27034_13_gram68_right.bind (run row27034Orientation.signs 8 0xb420b4104296b094906292b690b6b964) = box27034_13_gram70_run0 :=
  box27034_13_gram70_run0_eq

def box27034_13_gram70 : Tree 12 := .close 8 0xb420b4104296b094906292b690b6b964
private theorem box27034_13_gram70_checked : box27034_13_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram70_run (by decide +kernel)

def box27034_13_gram68 : Tree 12 := .split 4 0x90b642b0b260b410 4 6 (-186300274118918) box27034_13_gram69 box27034_13_gram70
private theorem box27034_13_gram68_checked : box27034_13_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram68_run box27034_13_gram68_left_eq box27034_13_gram68_right_eq box27034_13_gram69_checked box27034_13_gram70_checked

def box27034_13_gram66 : Tree 12 := .split 1 0x9062 0 11 (-603897870755) box27034_13_gram67 box27034_13_gram68
private theorem box27034_13_gram66_checked : box27034_13_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram66_run box27034_13_gram66_left_eq box27034_13_gram66_right_eq box27034_13_gram67_checked box27034_13_gram68_checked

private def box27034_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram65_right.bind (run row27034Orientation.signs 26 0xb094906292b092409062b26142b021609240b140614090b4b964b26142b0b460216060b2b2612160b1406140906360b261b0b460))).map Grid.toRows)
private def box27034_13_gram71_run0 : Option (Grid 12) := box27034_13_gram71_run0Rows.map Grid.ofRows
private theorem box27034_13_gram71_run0_eq : (box27034_13_gram65_right.bind (run row27034Orientation.signs 26 0xb094906292b092409062b26142b021609240b140614090b4b964b26142b0b460216060b2b2612160b1406140906360b261b0b460)) = box27034_13_gram71_run0 := by decide +kernel

private theorem box27034_13_gram71_run : box27034_13_gram65_right.bind (run row27034Orientation.signs 26 0xb094906292b092409062b26142b021609240b140614090b4b964b26142b0b460216060b2b2612160b1406140906360b261b0b460) = box27034_13_gram71_run0 :=
  box27034_13_gram71_run0_eq

def box27034_13_gram71 : Tree 12 := .close 26 0xb094906292b092409062b26142b021609240b140614090b4b964b26142b0b460216060b2b2612160b1406140906360b261b0b460
private theorem box27034_13_gram71_checked : box27034_13_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram71_run (by decide +kernel)

def box27034_13_gram65 : Tree 12 := .split 5 0x936442b6b49663946340 0 6 (125086555053170) box27034_13_gram66 box27034_13_gram71
private theorem box27034_13_gram65_checked : box27034_13_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram65_run box27034_13_gram65_left_eq box27034_13_gram65_right_eq box27034_13_gram66_checked box27034_13_gram71_checked

private theorem box27034_13_gram72_run : box27034_13_gram64_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram64_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram64_right

private def box27034_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram64_right 0 0 0 6 (125086555053170) false).map Grid.toRows)
private def box27034_13_gram72_left : Option (Grid 12) := box27034_13_gram72_leftRows.map Grid.ofRows
private theorem box27034_13_gram72_left_eq : splitChild? row27034Orientation.signs box27034_13_gram64_right 0 0 0 6 (125086555053170) false = box27034_13_gram72_left := by decide +kernel

private def box27034_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram64_right 0 0 0 6 (125086555053170) true).map Grid.toRows)
private def box27034_13_gram72_right : Option (Grid 12) := box27034_13_gram72_rightRows.map Grid.ofRows
private theorem box27034_13_gram72_right_eq : splitChild? row27034Orientation.signs box27034_13_gram64_right 0 0 0 6 (125086555053170) true = box27034_13_gram72_right := by decide +kernel

private def box27034_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram72_left.bind (run row27034Orientation.signs 3 0x936463106140))).map Grid.toRows)
private def box27034_13_gram73_run0 : Option (Grid 12) := box27034_13_gram73_run0Rows.map Grid.ofRows
private theorem box27034_13_gram73_run0_eq : (box27034_13_gram72_left.bind (run row27034Orientation.signs 3 0x936463106140)) = box27034_13_gram73_run0 := by decide +kernel

private theorem box27034_13_gram73_run : box27034_13_gram72_left.bind (run row27034Orientation.signs 3 0x936463106140) = box27034_13_gram73_run0 :=
  box27034_13_gram73_run0_eq

private def box27034_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram73_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram73_left : Option (Grid 12) := box27034_13_gram73_leftRows.map Grid.ofRows
private theorem box27034_13_gram73_left_eq : splitChild? row27034Orientation.signs box27034_13_gram73_run0 0 0 0 11 (-603897870755) false = box27034_13_gram73_left := by decide +kernel

private def box27034_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram73_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram73_right : Option (Grid 12) := box27034_13_gram73_rightRows.map Grid.ofRows
private theorem box27034_13_gram73_right_eq : splitChild? row27034Orientation.signs box27034_13_gram73_run0 0 0 0 11 (-603897870755) true = box27034_13_gram73_right := by decide +kernel

private def box27034_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram73_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram74_run0 : Option (Grid 12) := box27034_13_gram74_run0Rows.map Grid.ofRows
private theorem box27034_13_gram74_run0_eq : (box27034_13_gram73_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram74_run0 := by decide +kernel

private theorem box27034_13_gram74_run : box27034_13_gram73_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram74_run0 :=
  box27034_13_gram74_run0_eq

private def box27034_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram74_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram74_left : Option (Grid 12) := box27034_13_gram74_leftRows.map Grid.ofRows
private theorem box27034_13_gram74_left_eq : splitChild? row27034Orientation.signs box27034_13_gram74_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram74_left := by decide +kernel

private def box27034_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram74_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram74_right : Option (Grid 12) := box27034_13_gram74_rightRows.map Grid.ofRows
private theorem box27034_13_gram74_right_eq : splitChild? row27034Orientation.signs box27034_13_gram74_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram74_right := by decide +kernel

private def box27034_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram74_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_13_gram75_run0 : Option (Grid 12) := box27034_13_gram75_run0Rows.map Grid.ofRows
private theorem box27034_13_gram75_run0_eq : (box27034_13_gram74_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_13_gram75_run0 := by decide +kernel

private theorem box27034_13_gram75_run : box27034_13_gram74_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_13_gram75_run0 :=
  box27034_13_gram75_run0_eq

def box27034_13_gram75 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_13_gram75_checked : box27034_13_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram74_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram75_run (by decide +kernel)

private def box27034_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram74_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_13_gram76_run0 : Option (Grid 12) := box27034_13_gram76_run0Rows.map Grid.ofRows
private theorem box27034_13_gram76_run0_eq : (box27034_13_gram74_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_13_gram76_run0 := by decide +kernel

private theorem box27034_13_gram76_run : box27034_13_gram74_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_13_gram76_run0 :=
  box27034_13_gram76_run0_eq

def box27034_13_gram76 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_13_gram76_checked : box27034_13_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram76_run (by decide +kernel)

def box27034_13_gram74 : Tree 12 := .split 1 0xb260 4 6 (-140980850685607) box27034_13_gram75 box27034_13_gram76
private theorem box27034_13_gram74_checked : box27034_13_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram74_run box27034_13_gram74_left_eq box27034_13_gram74_right_eq box27034_13_gram75_checked box27034_13_gram76_checked

private def box27034_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram73_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram77_run0 : Option (Grid 12) := box27034_13_gram77_run0Rows.map Grid.ofRows
private theorem box27034_13_gram77_run0_eq : (box27034_13_gram73_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram77_run0 := by decide +kernel

private theorem box27034_13_gram77_run : box27034_13_gram73_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram77_run0 :=
  box27034_13_gram77_run0_eq

private def box27034_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram77_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram77_left : Option (Grid 12) := box27034_13_gram77_leftRows.map Grid.ofRows
private theorem box27034_13_gram77_left_eq : splitChild? row27034Orientation.signs box27034_13_gram77_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram77_left := by decide +kernel

private def box27034_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram77_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram77_right : Option (Grid 12) := box27034_13_gram77_rightRows.map Grid.ofRows
private theorem box27034_13_gram77_right_eq : splitChild? row27034Orientation.signs box27034_13_gram77_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram77_right := by decide +kernel

private def box27034_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram77_left.bind (run row27034Orientation.signs 9 0x90649062924090b4b964906342b0b4606340))).map Grid.toRows)
private def box27034_13_gram78_run0 : Option (Grid 12) := box27034_13_gram78_run0Rows.map Grid.ofRows
private theorem box27034_13_gram78_run0_eq : (box27034_13_gram77_left.bind (run row27034Orientation.signs 9 0x90649062924090b4b964906342b0b4606340)) = box27034_13_gram78_run0 := by decide +kernel

private theorem box27034_13_gram78_run : box27034_13_gram77_left.bind (run row27034Orientation.signs 9 0x90649062924090b4b964906342b0b4606340) = box27034_13_gram78_run0 :=
  box27034_13_gram78_run0_eq

def box27034_13_gram78 : Tree 12 := .close 9 0x90649062924090b4b964906342b0b4606340
private theorem box27034_13_gram78_checked : box27034_13_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram78_run (by decide +kernel)

private def box27034_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram77_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_13_gram79_run0 : Option (Grid 12) := box27034_13_gram79_run0Rows.map Grid.ofRows
private theorem box27034_13_gram79_run0_eq : (box27034_13_gram77_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340)) = box27034_13_gram79_run0 := by decide +kernel

private theorem box27034_13_gram79_run : box27034_13_gram77_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340) = box27034_13_gram79_run0 :=
  box27034_13_gram79_run0_eq

def box27034_13_gram79 : Tree 12 := .close 9 0x9064906292b0b96090b4b9649063b4606340
private theorem box27034_13_gram79_checked : box27034_13_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram79_run (by decide +kernel)

def box27034_13_gram77 : Tree 12 := .split 1 0xb260 4 6 (-140980850685607) box27034_13_gram78 box27034_13_gram79
private theorem box27034_13_gram77_checked : box27034_13_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram77_run box27034_13_gram77_left_eq box27034_13_gram77_right_eq box27034_13_gram78_checked box27034_13_gram79_checked

def box27034_13_gram73 : Tree 12 := .split 3 0x936463106140 0 11 (-603897870755) box27034_13_gram74 box27034_13_gram77
private theorem box27034_13_gram73_checked : box27034_13_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram73_run box27034_13_gram73_left_eq box27034_13_gram73_right_eq box27034_13_gram74_checked box27034_13_gram77_checked

private def box27034_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram72_right.bind (run row27034Orientation.signs 5 0x90b6b964b460426060b2))).map Grid.toRows)
private def box27034_13_gram80_run0 : Option (Grid 12) := box27034_13_gram80_run0Rows.map Grid.ofRows
private theorem box27034_13_gram80_run0_eq : (box27034_13_gram72_right.bind (run row27034Orientation.signs 5 0x90b6b964b460426060b2)) = box27034_13_gram80_run0 := by decide +kernel

private theorem box27034_13_gram80_run : box27034_13_gram72_right.bind (run row27034Orientation.signs 5 0x90b6b964b460426060b2) = box27034_13_gram80_run0 :=
  box27034_13_gram80_run0_eq

private def box27034_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram80_run0 0 0 0 11 (-603897870755) false).map Grid.toRows)
private def box27034_13_gram80_left : Option (Grid 12) := box27034_13_gram80_leftRows.map Grid.ofRows
private theorem box27034_13_gram80_left_eq : splitChild? row27034Orientation.signs box27034_13_gram80_run0 0 0 0 11 (-603897870755) false = box27034_13_gram80_left := by decide +kernel

private def box27034_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram80_run0 0 0 0 11 (-603897870755) true).map Grid.toRows)
private def box27034_13_gram80_right : Option (Grid 12) := box27034_13_gram80_rightRows.map Grid.ofRows
private theorem box27034_13_gram80_right_eq : splitChild? row27034Orientation.signs box27034_13_gram80_run0 0 0 0 11 (-603897870755) true = box27034_13_gram80_right := by decide +kernel

private def box27034_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram80_left.bind (run row27034Orientation.signs 13 0x906292b0b960b260906460b2906292b690b4b964b460b260b410))).map Grid.toRows)
private def box27034_13_gram81_run0 : Option (Grid 12) := box27034_13_gram81_run0Rows.map Grid.ofRows
private theorem box27034_13_gram81_run0_eq : (box27034_13_gram80_left.bind (run row27034Orientation.signs 13 0x906292b0b960b260906460b2906292b690b4b964b460b260b410)) = box27034_13_gram81_run0 := by decide +kernel

private theorem box27034_13_gram81_run : box27034_13_gram80_left.bind (run row27034Orientation.signs 13 0x906292b0b960b260906460b2906292b690b4b964b460b260b410) = box27034_13_gram81_run0 :=
  box27034_13_gram81_run0_eq

def box27034_13_gram81 : Tree 12 := .close 13 0x906292b0b960b260906460b2906292b690b4b964b460b260b410
private theorem box27034_13_gram81_checked : box27034_13_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram81_run (by decide +kernel)

private def box27034_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram80_right.bind (run row27034Orientation.signs 3 0x906260b2b260))).map Grid.toRows)
private def box27034_13_gram82_run0 : Option (Grid 12) := box27034_13_gram82_run0Rows.map Grid.ofRows
private theorem box27034_13_gram82_run0_eq : (box27034_13_gram80_right.bind (run row27034Orientation.signs 3 0x906260b2b260)) = box27034_13_gram82_run0 := by decide +kernel

private theorem box27034_13_gram82_run : box27034_13_gram80_right.bind (run row27034Orientation.signs 3 0x906260b2b260) = box27034_13_gram82_run0 :=
  box27034_13_gram82_run0_eq

private def box27034_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram82_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram82_left : Option (Grid 12) := box27034_13_gram82_leftRows.map Grid.ofRows
private theorem box27034_13_gram82_left_eq : splitChild? row27034Orientation.signs box27034_13_gram82_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram82_left := by decide +kernel

private def box27034_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram82_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram82_right : Option (Grid 12) := box27034_13_gram82_rightRows.map Grid.ofRows
private theorem box27034_13_gram82_right_eq : splitChild? row27034Orientation.signs box27034_13_gram82_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram82_right := by decide +kernel

private def box27034_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram82_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_13_gram83_run0 : Option (Grid 12) := box27034_13_gram83_run0Rows.map Grid.ofRows
private theorem box27034_13_gram83_run0_eq : (box27034_13_gram82_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460)) = box27034_13_gram83_run0 := by decide +kernel

private theorem box27034_13_gram83_run : box27034_13_gram82_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460) = box27034_13_gram83_run0 :=
  box27034_13_gram83_run0_eq

def box27034_13_gram83 : Tree 12 := .close 7 0x9064906292b092b690b4b964b460
private theorem box27034_13_gram83_checked : box27034_13_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram83_run (by decide +kernel)

private def box27034_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram82_right.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460))).map Grid.toRows)
private def box27034_13_gram84_run0 : Option (Grid 12) := box27034_13_gram84_run0Rows.map Grid.ofRows
private theorem box27034_13_gram84_run0_eq : (box27034_13_gram82_right.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460)) = box27034_13_gram84_run0 := by decide +kernel

private theorem box27034_13_gram84_run : box27034_13_gram82_right.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460) = box27034_13_gram84_run0 :=
  box27034_13_gram84_run0_eq

def box27034_13_gram84 : Tree 12 := .close 6 0x6420429692b6b96442b0b460
private theorem box27034_13_gram84_checked : box27034_13_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram84_run (by decide +kernel)

def box27034_13_gram82 : Tree 12 := .split 3 0x906260b2b260 4 6 (-140980850685607) box27034_13_gram83 box27034_13_gram84
private theorem box27034_13_gram82_checked : box27034_13_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram80_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram82_run box27034_13_gram82_left_eq box27034_13_gram82_right_eq box27034_13_gram83_checked box27034_13_gram84_checked

def box27034_13_gram80 : Tree 12 := .split 5 0x90b6b964b460426060b2 0 11 (-603897870755) box27034_13_gram81 box27034_13_gram82
private theorem box27034_13_gram80_checked : box27034_13_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram80_run box27034_13_gram80_left_eq box27034_13_gram80_right_eq box27034_13_gram81_checked box27034_13_gram82_checked

def box27034_13_gram72 : Tree 12 := .split 0 0x0 0 6 (125086555053170) box27034_13_gram73 box27034_13_gram80
private theorem box27034_13_gram72_checked : box27034_13_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram72_run box27034_13_gram72_left_eq box27034_13_gram72_right_eq box27034_13_gram73_checked box27034_13_gram80_checked

def box27034_13_gram64 : Tree 12 := .split 2 0x61b0b410 4 6 (-163640562402262) box27034_13_gram65 box27034_13_gram72
private theorem box27034_13_gram64_checked : box27034_13_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram64_run box27034_13_gram64_left_eq box27034_13_gram64_right_eq box27034_13_gram65_checked box27034_13_gram72_checked

def box27034_13_gram56 : Tree 12 := .split 0 0x0 0 11 (-23888773838125) box27034_13_gram57 box27034_13_gram64
private theorem box27034_13_gram56_checked : box27034_13_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram56_run box27034_13_gram56_left_eq box27034_13_gram56_right_eq box27034_13_gram57_checked box27034_13_gram64_checked

def box27034_13_gram6 : Tree 12 := .split 1 0xb496 0 6 (92989074811848) box27034_13_gram7 box27034_13_gram56
theorem box27034_13_gram6_checked : box27034_13_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram6_run box27034_13_gram6_left_eq box27034_13_gram6_right_eq box27034_13_gram7_checked box27034_13_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
