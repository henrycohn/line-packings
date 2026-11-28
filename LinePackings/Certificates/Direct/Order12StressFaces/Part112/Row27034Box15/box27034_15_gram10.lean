module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram9_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_15_gram10_run0 : Option (Grid 12) := box27034_15_gram10_run0Rows.map Grid.ofRows
private theorem box27034_15_gram10_run0_eq : (box27034_15_gram9_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_15_gram10_run0 := by decide +kernel

private theorem box27034_15_gram10_run : box27034_15_gram9_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_15_gram10_run0 :=
  box27034_15_gram10_run0_eq

private def box27034_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram10_run0 0 0 0 6 (94568960523173) false).map Grid.toRows)
private def box27034_15_gram10_left : Option (Grid 12) := box27034_15_gram10_leftRows.map Grid.ofRows
private theorem box27034_15_gram10_left_eq : splitChild? row27034Orientation.signs box27034_15_gram10_run0 0 0 0 6 (94568960523173) false = box27034_15_gram10_left := by decide +kernel

private def box27034_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram10_run0 0 0 0 6 (94568960523173) true).map Grid.toRows)
private def box27034_15_gram10_right : Option (Grid 12) := box27034_15_gram10_rightRows.map Grid.ofRows
private theorem box27034_15_gram10_right_eq : splitChild? row27034Orientation.signs box27034_15_gram10_run0 0 0 0 6 (94568960523173) true = box27034_15_gram10_right := by decide +kernel

private def box27034_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram10_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_15_gram11_run0 : Option (Grid 12) := box27034_15_gram11_run0Rows.map Grid.ofRows
private theorem box27034_15_gram11_run0_eq : (box27034_15_gram10_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_15_gram11_run0 := by decide +kernel

private theorem box27034_15_gram11_run : box27034_15_gram10_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_15_gram11_run0 :=
  box27034_15_gram11_run0_eq

private def box27034_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram11_run0 0 0 0 11 (-22052852600705) false).map Grid.toRows)
private def box27034_15_gram11_left : Option (Grid 12) := box27034_15_gram11_leftRows.map Grid.ofRows
private theorem box27034_15_gram11_left_eq : splitChild? row27034Orientation.signs box27034_15_gram11_run0 0 0 0 11 (-22052852600705) false = box27034_15_gram11_left := by decide +kernel

private def box27034_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram11_run0 0 0 0 11 (-22052852600705) true).map Grid.toRows)
private def box27034_15_gram11_right : Option (Grid 12) := box27034_15_gram11_rightRows.map Grid.ofRows
private theorem box27034_15_gram11_right_eq : splitChild? row27034Orientation.signs box27034_15_gram11_run0 0 0 0 11 (-22052852600705) true = box27034_15_gram11_right := by decide +kernel

private def box27034_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram11_left.bind (run row27034Orientation.signs 4 0x61b021b0b410b310))).map Grid.toRows)
private def box27034_15_gram12_run0 : Option (Grid 12) := box27034_15_gram12_run0Rows.map Grid.ofRows
private theorem box27034_15_gram12_run0_eq : (box27034_15_gram11_left.bind (run row27034Orientation.signs 4 0x61b021b0b410b310)) = box27034_15_gram12_run0 := by decide +kernel

private theorem box27034_15_gram12_run : box27034_15_gram11_left.bind (run row27034Orientation.signs 4 0x61b021b0b410b310) = box27034_15_gram12_run0 :=
  box27034_15_gram12_run0_eq

private def box27034_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram12_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram12_left : Option (Grid 12) := box27034_15_gram12_leftRows.map Grid.ofRows
private theorem box27034_15_gram12_left_eq : splitChild? row27034Orientation.signs box27034_15_gram12_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram12_left := by decide +kernel

private def box27034_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram12_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram12_right : Option (Grid 12) := box27034_15_gram12_rightRows.map Grid.ofRows
private theorem box27034_15_gram12_right_eq : splitChild? row27034Orientation.signs box27034_15_gram12_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram12_right := by decide +kernel

private def box27034_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram12_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140))).map Grid.toRows)
private def box27034_15_gram13_run0 : Option (Grid 12) := box27034_15_gram13_run0Rows.map Grid.ofRows
private theorem box27034_15_gram13_run0_eq : (box27034_15_gram12_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140)) = box27034_15_gram13_run0 := by decide +kernel

private theorem box27034_15_gram13_run : box27034_15_gram12_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140) = box27034_15_gram13_run0 :=
  box27034_15_gram13_run0_eq

private def box27034_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram13_run0 0 0 0 6 (62222666238387) false).map Grid.toRows)
private def box27034_15_gram13_left : Option (Grid 12) := box27034_15_gram13_leftRows.map Grid.ofRows
private theorem box27034_15_gram13_left_eq : splitChild? row27034Orientation.signs box27034_15_gram13_run0 0 0 0 6 (62222666238387) false = box27034_15_gram13_left := by decide +kernel

private def box27034_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram13_run0 0 0 0 6 (62222666238387) true).map Grid.toRows)
private def box27034_15_gram13_right : Option (Grid 12) := box27034_15_gram13_rightRows.map Grid.ofRows
private theorem box27034_15_gram13_right_eq : splitChild? row27034Orientation.signs box27034_15_gram13_run0 0 0 0 6 (62222666238387) true = box27034_15_gram13_right := by decide +kernel

private def box27034_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram13_left.bind (run row27034Orientation.signs 13 0x843080b4843080b4843080b49043843080b49364906261406310))).map Grid.toRows)
private def box27034_15_gram14_run0 : Option (Grid 12) := box27034_15_gram14_run0Rows.map Grid.ofRows
private theorem box27034_15_gram14_run0_eq : (box27034_15_gram13_left.bind (run row27034Orientation.signs 13 0x843080b4843080b4843080b49043843080b49364906261406310)) = box27034_15_gram14_run0 := by decide +kernel

private theorem box27034_15_gram14_run : box27034_15_gram13_left.bind (run row27034Orientation.signs 13 0x843080b4843080b4843080b49043843080b49364906261406310) = box27034_15_gram14_run0 :=
  box27034_15_gram14_run0_eq

private def box27034_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram14_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram14_left : Option (Grid 12) := box27034_15_gram14_leftRows.map Grid.ofRows
private theorem box27034_15_gram14_left_eq : splitChild? row27034Orientation.signs box27034_15_gram14_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram14_left := by decide +kernel

private def box27034_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram14_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram14_right : Option (Grid 12) := box27034_15_gram14_rightRows.map Grid.ofRows
private theorem box27034_15_gram14_right_eq : splitChild? row27034Orientation.signs box27034_15_gram14_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram14_right := by decide +kernel

private def box27034_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram14_left.bind (run row27034Orientation.signs 18 0x914091b690b691b490b4b08484b0b480b960b940b140843090b480b4b96461b0b480b410))).map Grid.toRows)
private def box27034_15_gram15_run0 : Option (Grid 12) := box27034_15_gram15_run0Rows.map Grid.ofRows
private theorem box27034_15_gram15_run0_eq : (box27034_15_gram14_left.bind (run row27034Orientation.signs 18 0x914091b690b691b490b4b08484b0b480b960b940b140843090b480b4b96461b0b480b410)) = box27034_15_gram15_run0 := by decide +kernel

private theorem box27034_15_gram15_run : box27034_15_gram14_left.bind (run row27034Orientation.signs 18 0x914091b690b691b490b4b08484b0b480b960b940b140843090b480b4b96461b0b480b410) = box27034_15_gram15_run0 :=
  box27034_15_gram15_run0_eq

def box27034_15_gram15 : Tree 12 := .close 18 0x914091b690b691b490b4b08484b0b480b960b940b140843090b480b4b96461b0b480b410
private theorem box27034_15_gram15_checked : box27034_15_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram15_run (by decide +kernel)

private def box27034_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram14_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram16_run0 : Option (Grid 12) := box27034_15_gram16_run0Rows.map Grid.ofRows
private theorem box27034_15_gram16_run0_eq : (box27034_15_gram14_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram16_run0 := by decide +kernel

private theorem box27034_15_gram16_run : box27034_15_gram14_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram16_run0 :=
  box27034_15_gram16_run0_eq

private def box27034_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram16_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram16_left : Option (Grid 12) := box27034_15_gram16_leftRows.map Grid.ofRows
private theorem box27034_15_gram16_left_eq : splitChild? row27034Orientation.signs box27034_15_gram16_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram16_left := by decide +kernel

private def box27034_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram16_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram16_right : Option (Grid 12) := box27034_15_gram16_rightRows.map Grid.ofRows
private theorem box27034_15_gram16_right_eq : splitChild? row27034Orientation.signs box27034_15_gram16_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram16_right := by decide +kernel

private def box27034_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram16_left.bind (run row27034Orientation.signs 5 0xb094b960b49690b4b964))).map Grid.toRows)
private def box27034_15_gram17_run0 : Option (Grid 12) := box27034_15_gram17_run0Rows.map Grid.ofRows
private theorem box27034_15_gram17_run0_eq : (box27034_15_gram16_left.bind (run row27034Orientation.signs 5 0xb094b960b49690b4b964)) = box27034_15_gram17_run0 := by decide +kernel

private theorem box27034_15_gram17_run : box27034_15_gram16_left.bind (run row27034Orientation.signs 5 0xb094b960b49690b4b964) = box27034_15_gram17_run0 :=
  box27034_15_gram17_run0_eq

def box27034_15_gram17 : Tree 12 := .close 5 0xb094b960b49690b4b964
private theorem box27034_15_gram17_checked : box27034_15_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram17_run (by decide +kernel)

private def box27034_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram16_right.bind (run row27034Orientation.signs 3 0x609490b4b964))).map Grid.toRows)
private def box27034_15_gram18_run0 : Option (Grid 12) := box27034_15_gram18_run0Rows.map Grid.ofRows
private theorem box27034_15_gram18_run0_eq : (box27034_15_gram16_right.bind (run row27034Orientation.signs 3 0x609490b4b964)) = box27034_15_gram18_run0 := by decide +kernel

private theorem box27034_15_gram18_run : box27034_15_gram16_right.bind (run row27034Orientation.signs 3 0x609490b4b964) = box27034_15_gram18_run0 :=
  box27034_15_gram18_run0_eq

def box27034_15_gram18 : Tree 12 := .close 3 0x609490b4b964
private theorem box27034_15_gram18_checked : box27034_15_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram18_run (by decide +kernel)

def box27034_15_gram16 : Tree 12 := .split 1 0xb410 4 6 (-187221046937460) box27034_15_gram17 box27034_15_gram18
private theorem box27034_15_gram16_checked : box27034_15_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram16_run box27034_15_gram16_left_eq box27034_15_gram16_right_eq box27034_15_gram17_checked box27034_15_gram18_checked

def box27034_15_gram14 : Tree 12 := .split 13 0x843080b4843080b4843080b49043843080b49364906261406310 0 11 (-45228023625719) box27034_15_gram15 box27034_15_gram16
private theorem box27034_15_gram14_checked : box27034_15_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram14_run box27034_15_gram14_left_eq box27034_15_gram14_right_eq box27034_15_gram15_checked box27034_15_gram16_checked

private def box27034_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram13_right.bind (run row27034Orientation.signs 11 0x843080b4843080b4843080b48430321080b4216061b0))).map Grid.toRows)
private def box27034_15_gram19_run0 : Option (Grid 12) := box27034_15_gram19_run0Rows.map Grid.ofRows
private theorem box27034_15_gram19_run0_eq : (box27034_15_gram13_right.bind (run row27034Orientation.signs 11 0x843080b4843080b4843080b48430321080b4216061b0)) = box27034_15_gram19_run0 := by decide +kernel

private theorem box27034_15_gram19_run : box27034_15_gram13_right.bind (run row27034Orientation.signs 11 0x843080b4843080b4843080b48430321080b4216061b0) = box27034_15_gram19_run0 :=
  box27034_15_gram19_run0_eq

private def box27034_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram19_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram19_left : Option (Grid 12) := box27034_15_gram19_leftRows.map Grid.ofRows
private theorem box27034_15_gram19_left_eq : splitChild? row27034Orientation.signs box27034_15_gram19_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram19_left := by decide +kernel

private def box27034_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram19_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram19_right : Option (Grid 12) := box27034_15_gram19_rightRows.map Grid.ofRows
private theorem box27034_15_gram19_right_eq : splitChild? row27034Orientation.signs box27034_15_gram19_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram19_right := by decide +kernel

private def box27034_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram19_left.bind (run row27034Orientation.signs 13 0xb42042b992b4b084b9648043423184b064b021b0b460b260b410))).map Grid.toRows)
private def box27034_15_gram20_run0 : Option (Grid 12) := box27034_15_gram20_run0Rows.map Grid.ofRows
private theorem box27034_15_gram20_run0_eq : (box27034_15_gram19_left.bind (run row27034Orientation.signs 13 0xb42042b992b4b084b9648043423184b064b021b0b460b260b410)) = box27034_15_gram20_run0 := by decide +kernel

private theorem box27034_15_gram20_run : box27034_15_gram19_left.bind (run row27034Orientation.signs 13 0xb42042b992b4b084b9648043423184b064b021b0b460b260b410) = box27034_15_gram20_run0 :=
  box27034_15_gram20_run0_eq

def box27034_15_gram20 : Tree 12 := .close 13 0xb42042b992b4b084b9648043423184b064b021b0b460b260b410
private theorem box27034_15_gram20_checked : box27034_15_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram20_run (by decide +kernel)

private def box27034_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram19_right.bind (run row27034Orientation.signs 5 0x32109364631021b0b260))).map Grid.toRows)
private def box27034_15_gram21_run0 : Option (Grid 12) := box27034_15_gram21_run0Rows.map Grid.ofRows
private theorem box27034_15_gram21_run0_eq : (box27034_15_gram19_right.bind (run row27034Orientation.signs 5 0x32109364631021b0b260)) = box27034_15_gram21_run0 := by decide +kernel

private theorem box27034_15_gram21_run : box27034_15_gram19_right.bind (run row27034Orientation.signs 5 0x32109364631021b0b260) = box27034_15_gram21_run0 :=
  box27034_15_gram21_run0_eq

private def box27034_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram21_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram21_left : Option (Grid 12) := box27034_15_gram21_leftRows.map Grid.ofRows
private theorem box27034_15_gram21_left_eq : splitChild? row27034Orientation.signs box27034_15_gram21_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram21_left := by decide +kernel

private def box27034_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram21_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram21_right : Option (Grid 12) := box27034_15_gram21_rightRows.map Grid.ofRows
private theorem box27034_15_gram21_right_eq : splitChild? row27034Orientation.signs box27034_15_gram21_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram21_right := by decide +kernel

private def box27034_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram21_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140))).map Grid.toRows)
private def box27034_15_gram22_run0 : Option (Grid 12) := box27034_15_gram22_run0Rows.map Grid.ofRows
private theorem box27034_15_gram22_run0_eq : (box27034_15_gram21_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140)) = box27034_15_gram22_run0 := by decide +kernel

private theorem box27034_15_gram22_run : box27034_15_gram21_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140) = box27034_15_gram22_run0 :=
  box27034_15_gram22_run0_eq

def box27034_15_gram22 : Tree 12 := .close 8 0xb420429692b4b9644231b46021606140
private theorem box27034_15_gram22_checked : box27034_15_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram22_run (by decide +kernel)

private def box27034_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram21_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b9649063))).map Grid.toRows)
private def box27034_15_gram23_run0 : Option (Grid 12) := box27034_15_gram23_run0Rows.map Grid.ofRows
private theorem box27034_15_gram23_run0_eq : (box27034_15_gram21_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b9649063)) = box27034_15_gram23_run0 := by decide +kernel

private theorem box27034_15_gram23_run : box27034_15_gram21_right.bind (run row27034Orientation.signs 6 0x906292b092b690b4b9649063) = box27034_15_gram23_run0 :=
  box27034_15_gram23_run0_eq

def box27034_15_gram23 : Tree 12 := .close 6 0x906292b092b690b4b9649063
private theorem box27034_15_gram23_checked : box27034_15_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram23_run (by decide +kernel)

def box27034_15_gram21 : Tree 12 := .split 5 0x32109364631021b0b260 4 6 (-187221046937460) box27034_15_gram22 box27034_15_gram23
private theorem box27034_15_gram21_checked : box27034_15_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram21_run box27034_15_gram21_left_eq box27034_15_gram21_right_eq box27034_15_gram22_checked box27034_15_gram23_checked

def box27034_15_gram19 : Tree 12 := .split 11 0x843080b4843080b4843080b48430321080b4216061b0 0 11 (-45228023625719) box27034_15_gram20 box27034_15_gram21
private theorem box27034_15_gram19_checked : box27034_15_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram19_run box27034_15_gram19_left_eq box27034_15_gram19_right_eq box27034_15_gram20_checked box27034_15_gram21_checked

def box27034_15_gram13 : Tree 12 := .split 4 0x84b3b340b4966140 0 6 (62222666238387) box27034_15_gram14 box27034_15_gram19
private theorem box27034_15_gram13_checked : box27034_15_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram13_run box27034_15_gram13_left_eq box27034_15_gram13_right_eq box27034_15_gram14_checked box27034_15_gram19_checked

private def box27034_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram12_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_15_gram24_run0 : Option (Grid 12) := box27034_15_gram24_run0Rows.map Grid.ofRows
private theorem box27034_15_gram24_run0_eq : (box27034_15_gram12_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_15_gram24_run0 := by decide +kernel

private theorem box27034_15_gram24_run : box27034_15_gram12_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_15_gram24_run0 :=
  box27034_15_gram24_run0_eq

private def box27034_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram24_run0 0 0 0 6 (62222666238387) false).map Grid.toRows)
private def box27034_15_gram24_left : Option (Grid 12) := box27034_15_gram24_leftRows.map Grid.ofRows
private theorem box27034_15_gram24_left_eq : splitChild? row27034Orientation.signs box27034_15_gram24_run0 0 0 0 6 (62222666238387) false = box27034_15_gram24_left := by decide +kernel

private def box27034_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram24_run0 0 0 0 6 (62222666238387) true).map Grid.toRows)
private def box27034_15_gram24_right : Option (Grid 12) := box27034_15_gram24_rightRows.map Grid.ofRows
private theorem box27034_15_gram24_right_eq : splitChild? row27034Orientation.signs box27034_15_gram24_run0 0 0 0 6 (62222666238387) true = box27034_15_gram24_right := by decide +kernel

private def box27034_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram24_left.bind (run row27034Orientation.signs 12 0x213032109043213032109364906242602160634061406310))).map Grid.toRows)
private def box27034_15_gram25_run0 : Option (Grid 12) := box27034_15_gram25_run0Rows.map Grid.ofRows
private theorem box27034_15_gram25_run0_eq : (box27034_15_gram24_left.bind (run row27034Orientation.signs 12 0x213032109043213032109364906242602160634061406310)) = box27034_15_gram25_run0 := by decide +kernel

private theorem box27034_15_gram25_run : box27034_15_gram24_left.bind (run row27034Orientation.signs 12 0x213032109043213032109364906242602160634061406310) = box27034_15_gram25_run0 :=
  box27034_15_gram25_run0_eq

private def box27034_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram25_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram25_left : Option (Grid 12) := box27034_15_gram25_leftRows.map Grid.ofRows
private theorem box27034_15_gram25_left_eq : splitChild? row27034Orientation.signs box27034_15_gram25_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram25_left := by decide +kernel

private def box27034_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram25_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram25_right : Option (Grid 12) := box27034_15_gram25_rightRows.map Grid.ofRows
private theorem box27034_15_gram25_right_eq : splitChild? row27034Orientation.signs box27034_15_gram25_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram25_right := by decide +kernel

private def box27034_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram25_left.bind (run row27034Orientation.signs 5 0xb21021303210423121b0))).map Grid.toRows)
private def box27034_15_gram26_run0 : Option (Grid 12) := box27034_15_gram26_run0Rows.map Grid.ofRows
private theorem box27034_15_gram26_run0_eq : (box27034_15_gram25_left.bind (run row27034Orientation.signs 5 0xb21021303210423121b0)) = box27034_15_gram26_run0 := by decide +kernel

private theorem box27034_15_gram26_run : box27034_15_gram25_left.bind (run row27034Orientation.signs 5 0xb21021303210423121b0) = box27034_15_gram26_run0 :=
  box27034_15_gram26_run0_eq

private def box27034_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram26_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram26_left : Option (Grid 12) := box27034_15_gram26_leftRows.map Grid.ofRows
private theorem box27034_15_gram26_left_eq : splitChild? row27034Orientation.signs box27034_15_gram26_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram26_left := by decide +kernel

private def box27034_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram26_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram26_right : Option (Grid 12) := box27034_15_gram26_rightRows.map Grid.ofRows
private theorem box27034_15_gram26_right_eq : splitChild? row27034Orientation.signs box27034_15_gram26_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram26_right := by decide +kernel

private def box27034_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram26_left.bind (run row27034Orientation.signs 10 0x21404210429692b4b96092b6b49690b4b964b460))).map Grid.toRows)
private def box27034_15_gram27_run0 : Option (Grid 12) := box27034_15_gram27_run0Rows.map Grid.ofRows
private theorem box27034_15_gram27_run0_eq : (box27034_15_gram26_left.bind (run row27034Orientation.signs 10 0x21404210429692b4b96092b6b49690b4b964b460)) = box27034_15_gram27_run0 := by decide +kernel

private theorem box27034_15_gram27_run : box27034_15_gram26_left.bind (run row27034Orientation.signs 10 0x21404210429692b4b96092b6b49690b4b964b460) = box27034_15_gram27_run0 :=
  box27034_15_gram27_run0_eq

def box27034_15_gram27 : Tree 12 := .close 10 0x21404210429692b4b96092b6b49690b4b964b460
private theorem box27034_15_gram27_checked : box27034_15_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram27_run (by decide +kernel)

private def box27034_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram26_right.bind (run row27034Orientation.signs 13 0x4210429692b4b9602130321092b690b4b964b460426021606140))).map Grid.toRows)
private def box27034_15_gram28_run0 : Option (Grid 12) := box27034_15_gram28_run0Rows.map Grid.ofRows
private theorem box27034_15_gram28_run0_eq : (box27034_15_gram26_right.bind (run row27034Orientation.signs 13 0x4210429692b4b9602130321092b690b4b964b460426021606140)) = box27034_15_gram28_run0 := by decide +kernel

private theorem box27034_15_gram28_run : box27034_15_gram26_right.bind (run row27034Orientation.signs 13 0x4210429692b4b9602130321092b690b4b964b460426021606140) = box27034_15_gram28_run0 :=
  box27034_15_gram28_run0_eq

def box27034_15_gram28 : Tree 12 := .close 13 0x4210429692b4b9602130321092b690b4b964b460426021606140
private theorem box27034_15_gram28_checked : box27034_15_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram28_run (by decide +kernel)

def box27034_15_gram26 : Tree 12 := .split 5 0xb21021303210423121b0 4 6 (-142265425513501) box27034_15_gram27 box27034_15_gram28
private theorem box27034_15_gram26_checked : box27034_15_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram26_run box27034_15_gram26_left_eq box27034_15_gram26_right_eq box27034_15_gram27_checked box27034_15_gram28_checked

private theorem box27034_15_gram29_run : box27034_15_gram25_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram25_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram25_right

private def box27034_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram25_right 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram29_left : Option (Grid 12) := box27034_15_gram29_leftRows.map Grid.ofRows
private theorem box27034_15_gram29_left_eq : splitChild? row27034Orientation.signs box27034_15_gram25_right 0 0 4 6 (-142265425513501) false = box27034_15_gram29_left := by decide +kernel

private def box27034_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram25_right 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram29_right : Option (Grid 12) := box27034_15_gram29_rightRows.map Grid.ofRows
private theorem box27034_15_gram29_right_eq : splitChild? row27034Orientation.signs box27034_15_gram25_right 0 0 4 6 (-142265425513501) true = box27034_15_gram29_right := by decide +kernel

private def box27034_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram29_left.bind (run row27034Orientation.signs 19 0x42104296219691b49231b960b460614091b46094b964906491439043b140b4969364b4606340))).map Grid.toRows)
private def box27034_15_gram30_run0 : Option (Grid 12) := box27034_15_gram30_run0Rows.map Grid.ofRows
private theorem box27034_15_gram30_run0_eq : (box27034_15_gram29_left.bind (run row27034Orientation.signs 19 0x42104296219691b49231b960b460614091b46094b964906491439043b140b4969364b4606340)) = box27034_15_gram30_run0 := by decide +kernel

private theorem box27034_15_gram30_run : box27034_15_gram29_left.bind (run row27034Orientation.signs 19 0x42104296219691b49231b960b460614091b46094b964906491439043b140b4969364b4606340) = box27034_15_gram30_run0 :=
  box27034_15_gram30_run0_eq

def box27034_15_gram30 : Tree 12 := .close 19 0x42104296219691b49231b960b460614091b46094b964906491439043b140b4969364b4606340
private theorem box27034_15_gram30_checked : box27034_15_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram30_run (by decide +kernel)

private def box27034_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram29_right.bind (run row27034Orientation.signs 17 0x42104296219692b491b4b2614231b96092609160b1402130321090b4b964b4606140))).map Grid.toRows)
private def box27034_15_gram31_run0 : Option (Grid 12) := box27034_15_gram31_run0Rows.map Grid.ofRows
private theorem box27034_15_gram31_run0_eq : (box27034_15_gram29_right.bind (run row27034Orientation.signs 17 0x42104296219692b491b4b2614231b96092609160b1402130321090b4b964b4606140)) = box27034_15_gram31_run0 := by decide +kernel

private theorem box27034_15_gram31_run : box27034_15_gram29_right.bind (run row27034Orientation.signs 17 0x42104296219692b491b4b2614231b96092609160b1402130321090b4b964b4606140) = box27034_15_gram31_run0 :=
  box27034_15_gram31_run0_eq

def box27034_15_gram31 : Tree 12 := .close 17 0x42104296219692b491b4b2614231b96092609160b1402130321090b4b964b4606140
private theorem box27034_15_gram31_checked : box27034_15_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram31_run (by decide +kernel)

def box27034_15_gram29 : Tree 12 := .split 0 0x0 4 6 (-142265425513501) box27034_15_gram30 box27034_15_gram31
private theorem box27034_15_gram29_checked : box27034_15_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram29_run box27034_15_gram29_left_eq box27034_15_gram29_right_eq box27034_15_gram30_checked box27034_15_gram31_checked

def box27034_15_gram25 : Tree 12 := .split 12 0x213032109043213032109364906242602160634061406310 0 11 (-45228023625719) box27034_15_gram26 box27034_15_gram29
private theorem box27034_15_gram25_checked : box27034_15_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram25_run box27034_15_gram25_left_eq box27034_15_gram25_right_eq box27034_15_gram26_checked box27034_15_gram29_checked

private def box27034_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram24_right.bind (run row27034Orientation.signs 3 0x904393646310))).map Grid.toRows)
private def box27034_15_gram32_run0 : Option (Grid 12) := box27034_15_gram32_run0Rows.map Grid.ofRows
private theorem box27034_15_gram32_run0_eq : (box27034_15_gram24_right.bind (run row27034Orientation.signs 3 0x904393646310)) = box27034_15_gram32_run0 := by decide +kernel

private theorem box27034_15_gram32_run : box27034_15_gram24_right.bind (run row27034Orientation.signs 3 0x904393646310) = box27034_15_gram32_run0 :=
  box27034_15_gram32_run0_eq

private def box27034_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram32_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram32_left : Option (Grid 12) := box27034_15_gram32_leftRows.map Grid.ofRows
private theorem box27034_15_gram32_left_eq : splitChild? row27034Orientation.signs box27034_15_gram32_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram32_left := by decide +kernel

private def box27034_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram32_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram32_right : Option (Grid 12) := box27034_15_gram32_rightRows.map Grid.ofRows
private theorem box27034_15_gram32_right_eq : splitChild? row27034Orientation.signs box27034_15_gram32_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram32_right := by decide +kernel

private def box27034_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram32_left.bind (run row27034Orientation.signs 12 0x6094906490b4b964b496b940906292b6b964b460b260b410))).map Grid.toRows)
private def box27034_15_gram33_run0 : Option (Grid 12) := box27034_15_gram33_run0Rows.map Grid.ofRows
private theorem box27034_15_gram33_run0_eq : (box27034_15_gram32_left.bind (run row27034Orientation.signs 12 0x6094906490b4b964b496b940906292b6b964b460b260b410)) = box27034_15_gram33_run0 := by decide +kernel

private theorem box27034_15_gram33_run : box27034_15_gram32_left.bind (run row27034Orientation.signs 12 0x6094906490b4b964b496b940906292b6b964b460b260b410) = box27034_15_gram33_run0 :=
  box27034_15_gram33_run0_eq

def box27034_15_gram33 : Tree 12 := .close 12 0x6094906490b4b964b496b940906292b6b964b460b260b410
private theorem box27034_15_gram33_checked : box27034_15_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram33_run (by decide +kernel)

private def box27034_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram32_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram34_run0 : Option (Grid 12) := box27034_15_gram34_run0Rows.map Grid.ofRows
private theorem box27034_15_gram34_run0_eq : (box27034_15_gram32_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram34_run0 := by decide +kernel

private theorem box27034_15_gram34_run : box27034_15_gram32_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram34_run0 :=
  box27034_15_gram34_run0_eq

private def box27034_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram34_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram34_left : Option (Grid 12) := box27034_15_gram34_leftRows.map Grid.ofRows
private theorem box27034_15_gram34_left_eq : splitChild? row27034Orientation.signs box27034_15_gram34_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram34_left := by decide +kernel

private def box27034_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram34_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram34_right : Option (Grid 12) := box27034_15_gram34_rightRows.map Grid.ofRows
private theorem box27034_15_gram34_right_eq : splitChild? row27034Orientation.signs box27034_15_gram34_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram34_right := by decide +kernel

private def box27034_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram34_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460))).map Grid.toRows)
private def box27034_15_gram35_run0 : Option (Grid 12) := box27034_15_gram35_run0Rows.map Grid.ofRows
private theorem box27034_15_gram35_run0_eq : (box27034_15_gram34_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460)) = box27034_15_gram35_run0 := by decide +kernel

private theorem box27034_15_gram35_run : box27034_15_gram34_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460) = box27034_15_gram35_run0 :=
  box27034_15_gram35_run0_eq

def box27034_15_gram35 : Tree 12 := .close 8 0x9064906292b0b96092b690b4b964b460
private theorem box27034_15_gram35_checked : box27034_15_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram35_run (by decide +kernel)

private def box27034_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram34_right.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460))).map Grid.toRows)
private def box27034_15_gram36_run0 : Option (Grid 12) := box27034_15_gram36_run0Rows.map Grid.ofRows
private theorem box27034_15_gram36_run0_eq : (box27034_15_gram34_right.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460)) = box27034_15_gram36_run0 := by decide +kernel

private theorem box27034_15_gram36_run : box27034_15_gram34_right.bind (run row27034Orientation.signs 8 0x9064906292b0b96092b690b4b964b460) = box27034_15_gram36_run0 :=
  box27034_15_gram36_run0_eq

def box27034_15_gram36 : Tree 12 := .close 8 0x9064906292b0b96092b690b4b964b460
private theorem box27034_15_gram36_checked : box27034_15_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram36_run (by decide +kernel)

def box27034_15_gram34 : Tree 12 := .split 1 0xb260 4 6 (-142265425513501) box27034_15_gram35 box27034_15_gram36
private theorem box27034_15_gram34_checked : box27034_15_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram34_run box27034_15_gram34_left_eq box27034_15_gram34_right_eq box27034_15_gram35_checked box27034_15_gram36_checked

def box27034_15_gram32 : Tree 12 := .split 3 0x904393646310 0 11 (-45228023625719) box27034_15_gram33 box27034_15_gram34
private theorem box27034_15_gram32_checked : box27034_15_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram32_run box27034_15_gram32_left_eq box27034_15_gram32_right_eq box27034_15_gram33_checked box27034_15_gram34_checked

def box27034_15_gram24 : Tree 12 := .split 1 0x6140 0 6 (62222666238387) box27034_15_gram25 box27034_15_gram32
private theorem box27034_15_gram24_checked : box27034_15_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram24_run box27034_15_gram24_left_eq box27034_15_gram24_right_eq box27034_15_gram25_checked box27034_15_gram32_checked

def box27034_15_gram12 : Tree 12 := .split 4 0x61b021b0b410b310 4 6 (-164743236225480) box27034_15_gram13 box27034_15_gram24
private theorem box27034_15_gram12_checked : box27034_15_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram12_run box27034_15_gram12_left_eq box27034_15_gram12_right_eq box27034_15_gram13_checked box27034_15_gram24_checked

private def box27034_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram11_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_15_gram37_run0 : Option (Grid 12) := box27034_15_gram37_run0Rows.map Grid.ofRows
private theorem box27034_15_gram37_run0_eq : (box27034_15_gram11_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_15_gram37_run0 := by decide +kernel

private theorem box27034_15_gram37_run : box27034_15_gram11_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_15_gram37_run0 :=
  box27034_15_gram37_run0_eq

private def box27034_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram37_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram37_left : Option (Grid 12) := box27034_15_gram37_leftRows.map Grid.ofRows
private theorem box27034_15_gram37_left_eq : splitChild? row27034Orientation.signs box27034_15_gram37_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram37_left := by decide +kernel

private def box27034_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram37_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram37_right : Option (Grid 12) := box27034_15_gram37_rightRows.map Grid.ofRows
private theorem box27034_15_gram37_right_eq : splitChild? row27034Orientation.signs box27034_15_gram37_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram37_right := by decide +kernel

private def box27034_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram37_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_15_gram38_run0 : Option (Grid 12) := box27034_15_gram38_run0Rows.map Grid.ofRows
private theorem box27034_15_gram38_run0_eq : (box27034_15_gram37_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_15_gram38_run0 := by decide +kernel

private theorem box27034_15_gram38_run : box27034_15_gram37_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_15_gram38_run0 :=
  box27034_15_gram38_run0_eq

private def box27034_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram38_run0 0 0 0 6 (62222666238387) false).map Grid.toRows)
private def box27034_15_gram38_left : Option (Grid 12) := box27034_15_gram38_leftRows.map Grid.ofRows
private theorem box27034_15_gram38_left_eq : splitChild? row27034Orientation.signs box27034_15_gram38_run0 0 0 0 6 (62222666238387) false = box27034_15_gram38_left := by decide +kernel

private def box27034_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram38_run0 0 0 0 6 (62222666238387) true).map Grid.toRows)
private def box27034_15_gram38_right : Option (Grid 12) := box27034_15_gram38_rightRows.map Grid.ofRows
private theorem box27034_15_gram38_right_eq : splitChild? row27034Orientation.signs box27034_15_gram38_run0 0 0 0 6 (62222666238387) true = box27034_15_gram38_right := by decide +kernel

private def box27034_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram38_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140))).map Grid.toRows)
private def box27034_15_gram39_run0 : Option (Grid 12) := box27034_15_gram39_run0Rows.map Grid.ofRows
private theorem box27034_15_gram39_run0_eq : (box27034_15_gram38_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140)) = box27034_15_gram39_run0 := by decide +kernel

private theorem box27034_15_gram39_run : box27034_15_gram38_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140) = box27034_15_gram39_run0 :=
  box27034_15_gram39_run0_eq

private def box27034_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram39_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram39_left : Option (Grid 12) := box27034_15_gram39_leftRows.map Grid.ofRows
private theorem box27034_15_gram39_left_eq : splitChild? row27034Orientation.signs box27034_15_gram39_run0 0 0 0 11 (1122318424309) false = box27034_15_gram39_left := by decide +kernel

private def box27034_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram39_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram39_right : Option (Grid 12) := box27034_15_gram39_rightRows.map Grid.ofRows
private theorem box27034_15_gram39_right_eq : splitChild? row27034Orientation.signs box27034_15_gram39_run0 0 0 0 11 (1122318424309) true = box27034_15_gram39_right := by decide +kernel

private theorem box27034_15_gram40_run : box27034_15_gram39_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram39_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram39_left

private def box27034_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram39_left 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram40_left : Option (Grid 12) := box27034_15_gram40_leftRows.map Grid.ofRows
private theorem box27034_15_gram40_left_eq : splitChild? row27034Orientation.signs box27034_15_gram39_left 0 0 4 6 (-187221046937460) false = box27034_15_gram40_left := by decide +kernel

private def box27034_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram39_left 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram40_right : Option (Grid 12) := box27034_15_gram40_rightRows.map Grid.ofRows
private theorem box27034_15_gram40_right_eq : splitChild? row27034Orientation.signs box27034_15_gram39_left 0 0 4 6 (-187221046937460) true = box27034_15_gram40_right := by decide +kernel

private def box27034_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram40_left.bind (run row27034Orientation.signs 5 0x964090b4b96090b4b964))).map Grid.toRows)
private def box27034_15_gram41_run0 : Option (Grid 12) := box27034_15_gram41_run0Rows.map Grid.ofRows
private theorem box27034_15_gram41_run0_eq : (box27034_15_gram40_left.bind (run row27034Orientation.signs 5 0x964090b4b96090b4b964)) = box27034_15_gram41_run0 := by decide +kernel

private theorem box27034_15_gram41_run : box27034_15_gram40_left.bind (run row27034Orientation.signs 5 0x964090b4b96090b4b964) = box27034_15_gram41_run0 :=
  box27034_15_gram41_run0_eq

def box27034_15_gram41 : Tree 12 := .close 5 0x964090b4b96090b4b964
private theorem box27034_15_gram41_checked : box27034_15_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram41_run (by decide +kernel)

private def box27034_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram40_right.bind (run row27034Orientation.signs 5 0xb960b94090b4b964b460))).map Grid.toRows)
private def box27034_15_gram42_run0 : Option (Grid 12) := box27034_15_gram42_run0Rows.map Grid.ofRows
private theorem box27034_15_gram42_run0_eq : (box27034_15_gram40_right.bind (run row27034Orientation.signs 5 0xb960b94090b4b964b460)) = box27034_15_gram42_run0 := by decide +kernel

private theorem box27034_15_gram42_run : box27034_15_gram40_right.bind (run row27034Orientation.signs 5 0xb960b94090b4b964b460) = box27034_15_gram42_run0 :=
  box27034_15_gram42_run0_eq

def box27034_15_gram42 : Tree 12 := .close 5 0xb960b94090b4b964b460
private theorem box27034_15_gram42_checked : box27034_15_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram42_run (by decide +kernel)

def box27034_15_gram40 : Tree 12 := .split 0 0x0 4 6 (-187221046937460) box27034_15_gram41 box27034_15_gram42
private theorem box27034_15_gram40_checked : box27034_15_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram40_run box27034_15_gram40_left_eq box27034_15_gram40_right_eq box27034_15_gram41_checked box27034_15_gram42_checked

private def box27034_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram39_right.bind (run row27034Orientation.signs 8 0xb09690b4b964b94090b6b49664b0b460))).map Grid.toRows)
private def box27034_15_gram43_run0 : Option (Grid 12) := box27034_15_gram43_run0Rows.map Grid.ofRows
private theorem box27034_15_gram43_run0_eq : (box27034_15_gram39_right.bind (run row27034Orientation.signs 8 0xb09690b4b964b94090b6b49664b0b460)) = box27034_15_gram43_run0 := by decide +kernel

private theorem box27034_15_gram43_run : box27034_15_gram39_right.bind (run row27034Orientation.signs 8 0xb09690b4b964b94090b6b49664b0b460) = box27034_15_gram43_run0 :=
  box27034_15_gram43_run0_eq

def box27034_15_gram43 : Tree 12 := .close 8 0xb09690b4b964b94090b6b49664b0b460
private theorem box27034_15_gram43_checked : box27034_15_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram43_run (by decide +kernel)

def box27034_15_gram39 : Tree 12 := .split 6 0x90439364631090b6b4606140 0 11 (1122318424309) box27034_15_gram40 box27034_15_gram43
private theorem box27034_15_gram39_checked : box27034_15_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram39_run box27034_15_gram39_left_eq box27034_15_gram39_right_eq box27034_15_gram40_checked box27034_15_gram43_checked

private def box27034_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram38_right.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_15_gram44_run0 : Option (Grid 12) := box27034_15_gram44_run0Rows.map Grid.ofRows
private theorem box27034_15_gram44_run0_eq : (box27034_15_gram38_right.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_15_gram44_run0 := by decide +kernel

private theorem box27034_15_gram44_run : box27034_15_gram38_right.bind (run row27034Orientation.signs 1 0x90b6) = box27034_15_gram44_run0 :=
  box27034_15_gram44_run0_eq

private def box27034_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram44_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram44_left : Option (Grid 12) := box27034_15_gram44_leftRows.map Grid.ofRows
private theorem box27034_15_gram44_left_eq : splitChild? row27034Orientation.signs box27034_15_gram44_run0 0 0 0 11 (1122318424309) false = box27034_15_gram44_left := by decide +kernel

private def box27034_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram44_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram44_right : Option (Grid 12) := box27034_15_gram44_rightRows.map Grid.ofRows
private theorem box27034_15_gram44_right_eq : splitChild? row27034Orientation.signs box27034_15_gram44_run0 0 0 0 11 (1122318424309) true = box27034_15_gram44_right := by decide +kernel

private def box27034_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram44_left.bind (run row27034Orientation.signs 7 0x90439364631061b0b260b140b410))).map Grid.toRows)
private def box27034_15_gram45_run0 : Option (Grid 12) := box27034_15_gram45_run0Rows.map Grid.ofRows
private theorem box27034_15_gram45_run0_eq : (box27034_15_gram44_left.bind (run row27034Orientation.signs 7 0x90439364631061b0b260b140b410)) = box27034_15_gram45_run0 := by decide +kernel

private theorem box27034_15_gram45_run : box27034_15_gram44_left.bind (run row27034Orientation.signs 7 0x90439364631061b0b260b140b410) = box27034_15_gram45_run0 :=
  box27034_15_gram45_run0_eq

private def box27034_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram45_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram45_left : Option (Grid 12) := box27034_15_gram45_leftRows.map Grid.ofRows
private theorem box27034_15_gram45_left_eq : splitChild? row27034Orientation.signs box27034_15_gram45_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram45_left := by decide +kernel

private def box27034_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram45_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram45_right : Option (Grid 12) := box27034_15_gram45_rightRows.map Grid.ofRows
private theorem box27034_15_gram45_right_eq : splitChild? row27034Orientation.signs box27034_15_gram45_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram45_right := by decide +kernel

private def box27034_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram45_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_15_gram46_run0 : Option (Grid 12) := box27034_15_gram46_run0Rows.map Grid.ofRows
private theorem box27034_15_gram46_run0_eq : (box27034_15_gram45_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460)) = box27034_15_gram46_run0 := by decide +kernel

private theorem box27034_15_gram46_run : box27034_15_gram45_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460) = box27034_15_gram46_run0 :=
  box27034_15_gram46_run0_eq

def box27034_15_gram46 : Tree 12 := .close 6 0x906292b0b96090b4b964b460
private theorem box27034_15_gram46_checked : box27034_15_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram46_run (by decide +kernel)

private def box27034_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_15_gram47_run0 : Option (Grid 12) := box27034_15_gram47_run0Rows.map Grid.ofRows
private theorem box27034_15_gram47_run0_eq : (box27034_15_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_15_gram47_run0 := by decide +kernel

private theorem box27034_15_gram47_run : box27034_15_gram45_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_15_gram47_run0 :=
  box27034_15_gram47_run0_eq

def box27034_15_gram47 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_15_gram47_checked : box27034_15_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram47_run (by decide +kernel)

def box27034_15_gram45 : Tree 12 := .split 7 0x90439364631061b0b260b140b410 4 6 (-187221046937460) box27034_15_gram46 box27034_15_gram47
private theorem box27034_15_gram45_checked : box27034_15_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram45_run box27034_15_gram45_left_eq box27034_15_gram45_right_eq box27034_15_gram46_checked box27034_15_gram47_checked

private def box27034_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram44_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_15_gram48_run0 : Option (Grid 12) := box27034_15_gram48_run0Rows.map Grid.ofRows
private theorem box27034_15_gram48_run0_eq : (box27034_15_gram44_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_15_gram48_run0 := by decide +kernel

private theorem box27034_15_gram48_run : box27034_15_gram44_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_15_gram48_run0 :=
  box27034_15_gram48_run0_eq

private def box27034_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram48_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram48_left : Option (Grid 12) := box27034_15_gram48_leftRows.map Grid.ofRows
private theorem box27034_15_gram48_left_eq : splitChild? row27034Orientation.signs box27034_15_gram48_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram48_left := by decide +kernel

private def box27034_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram48_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram48_right : Option (Grid 12) := box27034_15_gram48_rightRows.map Grid.ofRows
private theorem box27034_15_gram48_right_eq : splitChild? row27034Orientation.signs box27034_15_gram48_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram48_right := by decide +kernel

private def box27034_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram48_left.bind (run row27034Orientation.signs 8 0x906292b090b4b9649043b49693646340))).map Grid.toRows)
private def box27034_15_gram49_run0 : Option (Grid 12) := box27034_15_gram49_run0Rows.map Grid.ofRows
private theorem box27034_15_gram49_run0_eq : (box27034_15_gram48_left.bind (run row27034Orientation.signs 8 0x906292b090b4b9649043b49693646340)) = box27034_15_gram49_run0 := by decide +kernel

private theorem box27034_15_gram49_run : box27034_15_gram48_left.bind (run row27034Orientation.signs 8 0x906292b090b4b9649043b49693646340) = box27034_15_gram49_run0 :=
  box27034_15_gram49_run0_eq

def box27034_15_gram49 : Tree 12 := .close 8 0x906292b090b4b9649043b49693646340
private theorem box27034_15_gram49_checked : box27034_15_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram49_run (by decide +kernel)

private def box27034_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram48_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_15_gram50_run0 : Option (Grid 12) := box27034_15_gram50_run0Rows.map Grid.ofRows
private theorem box27034_15_gram50_run0_eq : (box27034_15_gram48_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_15_gram50_run0 := by decide +kernel

private theorem box27034_15_gram50_run : box27034_15_gram48_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_15_gram50_run0 :=
  box27034_15_gram50_run0_eq

def box27034_15_gram50 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_15_gram50_checked : box27034_15_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram50_run (by decide +kernel)

def box27034_15_gram48 : Tree 12 := .split 2 0xb260b410 4 6 (-187221046937460) box27034_15_gram49 box27034_15_gram50
private theorem box27034_15_gram48_checked : box27034_15_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram48_run box27034_15_gram48_left_eq box27034_15_gram48_right_eq box27034_15_gram49_checked box27034_15_gram50_checked

def box27034_15_gram44 : Tree 12 := .split 1 0x90b6 0 11 (1122318424309) box27034_15_gram45 box27034_15_gram48
private theorem box27034_15_gram44_checked : box27034_15_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram44_run box27034_15_gram44_left_eq box27034_15_gram44_right_eq box27034_15_gram45_checked box27034_15_gram48_checked

def box27034_15_gram38 : Tree 12 := .split 1 0xb496 0 6 (62222666238387) box27034_15_gram39 box27034_15_gram44
private theorem box27034_15_gram38_checked : box27034_15_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram38_run box27034_15_gram38_left_eq box27034_15_gram38_right_eq box27034_15_gram39_checked box27034_15_gram44_checked

private def box27034_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram37_right.bind (run row27034Orientation.signs 3 0x61b0b140b460))).map Grid.toRows)
private def box27034_15_gram51_run0 : Option (Grid 12) := box27034_15_gram51_run0Rows.map Grid.ofRows
private theorem box27034_15_gram51_run0_eq : (box27034_15_gram37_right.bind (run row27034Orientation.signs 3 0x61b0b140b460)) = box27034_15_gram51_run0 := by decide +kernel

private theorem box27034_15_gram51_run : box27034_15_gram37_right.bind (run row27034Orientation.signs 3 0x61b0b140b460) = box27034_15_gram51_run0 :=
  box27034_15_gram51_run0_eq

private def box27034_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram51_run0 0 0 0 6 (62222666238387) false).map Grid.toRows)
private def box27034_15_gram51_left : Option (Grid 12) := box27034_15_gram51_leftRows.map Grid.ofRows
private theorem box27034_15_gram51_left_eq : splitChild? row27034Orientation.signs box27034_15_gram51_run0 0 0 0 6 (62222666238387) false = box27034_15_gram51_left := by decide +kernel

private def box27034_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram51_run0 0 0 0 6 (62222666238387) true).map Grid.toRows)
private def box27034_15_gram51_right : Option (Grid 12) := box27034_15_gram51_rightRows.map Grid.ofRows
private theorem box27034_15_gram51_right_eq : splitChild? row27034Orientation.signs box27034_15_gram51_run0 0 0 0 6 (62222666238387) true = box27034_15_gram51_right := by decide +kernel

private def box27034_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram51_left.bind (run row27034Orientation.signs 32 0x4210429621439231324021304210321064b9429691b4b960b46092609160216061402130321090b4b964904364b9b9649364b460216063406140213064b9b964b46064b9b9644231b460321064b9b964b46064b9b964b46064b9b964b4602130321064b990b6b964b4604260216061406310))).map Grid.toRows)
private def box27034_15_gram52_run0 : Option (Grid 12) := box27034_15_gram52_run0Rows.map Grid.ofRows
private theorem box27034_15_gram52_run0_eq : (box27034_15_gram51_left.bind (run row27034Orientation.signs 32 0x4210429621439231324021304210321064b9429691b4b960b46092609160216061402130321090b4b964904364b9b9649364b460216063406140213064b9b964b46064b9b9644231b460321064b9b964b46064b9b964b46064b9b964b4602130321064b990b6b964b4604260216061406310)) = box27034_15_gram52_run0 := by decide +kernel

private def box27034_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram52_run0.bind (run row27034Orientation.signs 25 0x4210429621439231324021304210321064b9429691b4b960b46092609160216061402130321090b4b964904364b9b9649364))).map Grid.toRows)
private def box27034_15_gram52_run32 : Option (Grid 12) := box27034_15_gram52_run32Rows.map Grid.ofRows
private theorem box27034_15_gram52_run32_eq : (box27034_15_gram52_run0.bind (run row27034Orientation.signs 25 0x4210429621439231324021304210321064b9429691b4b960b46092609160216061402130321090b4b964904364b9b9649364)) = box27034_15_gram52_run32 := by decide +kernel

private theorem box27034_15_gram52_run : box27034_15_gram51_left.bind (run row27034Orientation.signs 57 0x4210429621439231324021304210321064b9429691b4b960b46092609160216061402130321090b4b964904364b9b9649364b460216063406140213064b9b964b46064b9b9644231b460321064b9b964b46064b9b964b46064b9b964b4602130321064b990b6b964b4604260216061406310) = box27034_15_gram52_run32 :=
  run_from_eq row27034Orientation.signs 32 25 0x4210429621439231324021304210321064b9429691b4b960b46092609160216061402130321090b4b964904364b9b9649364b460216063406140213064b9b964b46064b9b9644231b460321064b9b964b46064b9b964b46064b9b964b4602130321064b990b6b964b4604260216061406310 box27034_15_gram52_run0_eq (box27034_15_gram52_run32_eq)

def box27034_15_gram52 : Tree 12 := .close 57 0x4210429621439231324021304210321064b9429691b4b960b46092609160216061402130321090b4b964904364b9b9649364b460216063406140213064b9b964b46064b9b9644231b460321064b9b964b46064b9b964b46064b9b964b4602130321064b990b6b964b4604260216061406310
private theorem box27034_15_gram52_checked : box27034_15_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram52_run (by decide +kernel)

private def box27034_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram51_right.bind (run row27034Orientation.signs 6 0x904393646340631061b06140))).map Grid.toRows)
private def box27034_15_gram53_run0 : Option (Grid 12) := box27034_15_gram53_run0Rows.map Grid.ofRows
private theorem box27034_15_gram53_run0_eq : (box27034_15_gram51_right.bind (run row27034Orientation.signs 6 0x904393646340631061b06140)) = box27034_15_gram53_run0 := by decide +kernel

private theorem box27034_15_gram53_run : box27034_15_gram51_right.bind (run row27034Orientation.signs 6 0x904393646340631061b06140) = box27034_15_gram53_run0 :=
  box27034_15_gram53_run0_eq

private def box27034_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram53_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram53_left : Option (Grid 12) := box27034_15_gram53_leftRows.map Grid.ofRows
private theorem box27034_15_gram53_left_eq : splitChild? row27034Orientation.signs box27034_15_gram53_run0 0 0 0 11 (1122318424309) false = box27034_15_gram53_left := by decide +kernel

private def box27034_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram53_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram53_right : Option (Grid 12) := box27034_15_gram53_rightRows.map Grid.ofRows
private theorem box27034_15_gram53_right_eq : splitChild? row27034Orientation.signs box27034_15_gram53_run0 0 0 0 11 (1122318424309) true = box27034_15_gram53_right := by decide +kernel

private def box27034_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram53_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram54_run0 : Option (Grid 12) := box27034_15_gram54_run0Rows.map Grid.ofRows
private theorem box27034_15_gram54_run0_eq : (box27034_15_gram53_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram54_run0 := by decide +kernel

private theorem box27034_15_gram54_run : box27034_15_gram53_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram54_run0 :=
  box27034_15_gram54_run0_eq

private def box27034_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram54_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram54_left : Option (Grid 12) := box27034_15_gram54_leftRows.map Grid.ofRows
private theorem box27034_15_gram54_left_eq : splitChild? row27034Orientation.signs box27034_15_gram54_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram54_left := by decide +kernel

private def box27034_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram54_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram54_right : Option (Grid 12) := box27034_15_gram54_rightRows.map Grid.ofRows
private theorem box27034_15_gram54_right_eq : splitChild? row27034Orientation.signs box27034_15_gram54_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram54_right := by decide +kernel

private def box27034_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram54_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_15_gram55_run0 : Option (Grid 12) := box27034_15_gram55_run0Rows.map Grid.ofRows
private theorem box27034_15_gram55_run0_eq : (box27034_15_gram54_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_15_gram55_run0 := by decide +kernel

private theorem box27034_15_gram55_run : box27034_15_gram54_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_15_gram55_run0 :=
  box27034_15_gram55_run0_eq

def box27034_15_gram55 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_15_gram55_checked : box27034_15_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram55_run (by decide +kernel)

private def box27034_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram54_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_15_gram56_run0 : Option (Grid 12) := box27034_15_gram56_run0Rows.map Grid.ofRows
private theorem box27034_15_gram56_run0_eq : (box27034_15_gram54_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_15_gram56_run0 := by decide +kernel

private theorem box27034_15_gram56_run : box27034_15_gram54_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_15_gram56_run0 :=
  box27034_15_gram56_run0_eq

def box27034_15_gram56 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_15_gram56_checked : box27034_15_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram56_run (by decide +kernel)

def box27034_15_gram54 : Tree 12 := .split 1 0xb260 4 6 (-142265425513501) box27034_15_gram55 box27034_15_gram56
private theorem box27034_15_gram54_checked : box27034_15_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram54_run box27034_15_gram54_left_eq box27034_15_gram54_right_eq box27034_15_gram55_checked box27034_15_gram56_checked

private def box27034_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram53_right.bind (run row27034Orientation.signs 9 0x906292b3b96332b0b340321021b0b460b260))).map Grid.toRows)
private def box27034_15_gram57_run0 : Option (Grid 12) := box27034_15_gram57_run0Rows.map Grid.ofRows
private theorem box27034_15_gram57_run0_eq : (box27034_15_gram53_right.bind (run row27034Orientation.signs 9 0x906292b3b96332b0b340321021b0b460b260)) = box27034_15_gram57_run0 := by decide +kernel

private theorem box27034_15_gram57_run : box27034_15_gram53_right.bind (run row27034Orientation.signs 9 0x906292b3b96332b0b340321021b0b460b260) = box27034_15_gram57_run0 :=
  box27034_15_gram57_run0_eq

private def box27034_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram57_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram57_left : Option (Grid 12) := box27034_15_gram57_leftRows.map Grid.ofRows
private theorem box27034_15_gram57_left_eq : splitChild? row27034Orientation.signs box27034_15_gram57_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram57_left := by decide +kernel

private def box27034_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram57_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram57_right : Option (Grid 12) := box27034_15_gram57_rightRows.map Grid.ofRows
private theorem box27034_15_gram57_right_eq : splitChild? row27034Orientation.signs box27034_15_gram57_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram57_right := by decide +kernel

private def box27034_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram57_left.bind (run row27034Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27034_15_gram58_run0 : Option (Grid 12) := box27034_15_gram58_run0Rows.map Grid.ofRows
private theorem box27034_15_gram58_run0_eq : (box27034_15_gram57_left.bind (run row27034Orientation.signs 5 0x60949064904393646340)) = box27034_15_gram58_run0 := by decide +kernel

private theorem box27034_15_gram58_run : box27034_15_gram57_left.bind (run row27034Orientation.signs 5 0x60949064904393646340) = box27034_15_gram58_run0 :=
  box27034_15_gram58_run0_eq

def box27034_15_gram58 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27034_15_gram58_checked : box27034_15_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram58_run (by decide +kernel)

private def box27034_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram57_right.bind (run row27034Orientation.signs 13 0x964292b0b290b92092b6429690b4b96492b3b96342b0b4606340))).map Grid.toRows)
private def box27034_15_gram59_run0 : Option (Grid 12) := box27034_15_gram59_run0Rows.map Grid.ofRows
private theorem box27034_15_gram59_run0_eq : (box27034_15_gram57_right.bind (run row27034Orientation.signs 13 0x964292b0b290b92092b6429690b4b96492b3b96342b0b4606340)) = box27034_15_gram59_run0 := by decide +kernel

private theorem box27034_15_gram59_run : box27034_15_gram57_right.bind (run row27034Orientation.signs 13 0x964292b0b290b92092b6429690b4b96492b3b96342b0b4606340) = box27034_15_gram59_run0 :=
  box27034_15_gram59_run0_eq

def box27034_15_gram59 : Tree 12 := .close 13 0x964292b0b290b92092b6429690b4b96492b3b96342b0b4606340
private theorem box27034_15_gram59_checked : box27034_15_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram59_run (by decide +kernel)

def box27034_15_gram57 : Tree 12 := .split 9 0x906292b3b96332b0b340321021b0b460b260 4 6 (-142265425513501) box27034_15_gram58 box27034_15_gram59
private theorem box27034_15_gram57_checked : box27034_15_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram57_run box27034_15_gram57_left_eq box27034_15_gram57_right_eq box27034_15_gram58_checked box27034_15_gram59_checked

def box27034_15_gram53 : Tree 12 := .split 6 0x904393646340631061b06140 0 11 (1122318424309) box27034_15_gram54 box27034_15_gram57
private theorem box27034_15_gram53_checked : box27034_15_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram53_run box27034_15_gram53_left_eq box27034_15_gram53_right_eq box27034_15_gram54_checked box27034_15_gram57_checked

def box27034_15_gram51 : Tree 12 := .split 3 0x61b0b140b460 0 6 (62222666238387) box27034_15_gram52 box27034_15_gram53
private theorem box27034_15_gram51_checked : box27034_15_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram51_run box27034_15_gram51_left_eq box27034_15_gram51_right_eq box27034_15_gram52_checked box27034_15_gram53_checked

def box27034_15_gram37 : Tree 12 := .split 2 0x61b0b410 4 6 (-164743236225480) box27034_15_gram38 box27034_15_gram51
private theorem box27034_15_gram37_checked : box27034_15_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram37_run box27034_15_gram37_left_eq box27034_15_gram37_right_eq box27034_15_gram38_checked box27034_15_gram51_checked

def box27034_15_gram11 : Tree 12 := .split 1 0x9062 0 11 (-22052852600705) box27034_15_gram12 box27034_15_gram37
private theorem box27034_15_gram11_checked : box27034_15_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram11_run box27034_15_gram11_left_eq box27034_15_gram11_right_eq box27034_15_gram12_checked box27034_15_gram37_checked

private theorem box27034_15_gram60_run : box27034_15_gram10_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram10_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram10_right

private def box27034_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram10_right 0 0 0 11 (-22052852600705) false).map Grid.toRows)
private def box27034_15_gram60_left : Option (Grid 12) := box27034_15_gram60_leftRows.map Grid.ofRows
private theorem box27034_15_gram60_left_eq : splitChild? row27034Orientation.signs box27034_15_gram10_right 0 0 0 11 (-22052852600705) false = box27034_15_gram60_left := by decide +kernel

private def box27034_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram10_right 0 0 0 11 (-22052852600705) true).map Grid.toRows)
private def box27034_15_gram60_right : Option (Grid 12) := box27034_15_gram60_rightRows.map Grid.ofRows
private theorem box27034_15_gram60_right_eq : splitChild? row27034Orientation.signs box27034_15_gram10_right 0 0 0 11 (-22052852600705) true = box27034_15_gram60_right := by decide +kernel

private def box27034_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram60_left.bind (run row27034Orientation.signs 4 0x90b6b460b410b210))).map Grid.toRows)
private def box27034_15_gram61_run0 : Option (Grid 12) := box27034_15_gram61_run0Rows.map Grid.ofRows
private theorem box27034_15_gram61_run0_eq : (box27034_15_gram60_left.bind (run row27034Orientation.signs 4 0x90b6b460b410b210)) = box27034_15_gram61_run0 := by decide +kernel

private theorem box27034_15_gram61_run : box27034_15_gram60_left.bind (run row27034Orientation.signs 4 0x90b6b460b410b210) = box27034_15_gram61_run0 :=
  box27034_15_gram61_run0_eq

private def box27034_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram61_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram61_left : Option (Grid 12) := box27034_15_gram61_leftRows.map Grid.ofRows
private theorem box27034_15_gram61_left_eq : splitChild? row27034Orientation.signs box27034_15_gram61_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram61_left := by decide +kernel

private def box27034_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram61_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram61_right : Option (Grid 12) := box27034_15_gram61_rightRows.map Grid.ofRows
private theorem box27034_15_gram61_right_eq : splitChild? row27034Orientation.signs box27034_15_gram61_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram61_right := by decide +kernel

private def box27034_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram61_left.bind (run row27034Orientation.signs 12 0x906292b1b26191b061b02160b140614090b460b4b964b460))).map Grid.toRows)
private def box27034_15_gram62_run0 : Option (Grid 12) := box27034_15_gram62_run0Rows.map Grid.ofRows
private theorem box27034_15_gram62_run0_eq : (box27034_15_gram61_left.bind (run row27034Orientation.signs 12 0x906292b1b26191b061b02160b140614090b460b4b964b460)) = box27034_15_gram62_run0 := by decide +kernel

private theorem box27034_15_gram62_run : box27034_15_gram61_left.bind (run row27034Orientation.signs 12 0x906292b1b26191b061b02160b140614090b460b4b964b460) = box27034_15_gram62_run0 :=
  box27034_15_gram62_run0_eq

def box27034_15_gram62 : Tree 12 := .close 12 0x906292b1b26191b061b02160b140614090b460b4b964b460
private theorem box27034_15_gram62_checked : box27034_15_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram62_run (by decide +kernel)

private def box27034_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram61_right.bind (run row27034Orientation.signs 2 0x90b6b964))).map Grid.toRows)
private def box27034_15_gram63_run0 : Option (Grid 12) := box27034_15_gram63_run0Rows.map Grid.ofRows
private theorem box27034_15_gram63_run0_eq : (box27034_15_gram61_right.bind (run row27034Orientation.signs 2 0x90b6b964)) = box27034_15_gram63_run0 := by decide +kernel

private theorem box27034_15_gram63_run : box27034_15_gram61_right.bind (run row27034Orientation.signs 2 0x90b6b964) = box27034_15_gram63_run0 :=
  box27034_15_gram63_run0_eq

private def box27034_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram63_run0 0 0 0 11 (-45228023625719) false).map Grid.toRows)
private def box27034_15_gram63_left : Option (Grid 12) := box27034_15_gram63_leftRows.map Grid.ofRows
private theorem box27034_15_gram63_left_eq : splitChild? row27034Orientation.signs box27034_15_gram63_run0 0 0 0 11 (-45228023625719) false = box27034_15_gram63_left := by decide +kernel

private def box27034_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram63_run0 0 0 0 11 (-45228023625719) true).map Grid.toRows)
private def box27034_15_gram63_right : Option (Grid 12) := box27034_15_gram63_rightRows.map Grid.ofRows
private theorem box27034_15_gram63_right_eq : splitChild? row27034Orientation.signs box27034_15_gram63_run0 0 0 0 11 (-45228023625719) true = box27034_15_gram63_right := by decide +kernel

private def box27034_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram63_left.bind (run row27034Orientation.signs 13 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410))).map Grid.toRows)
private def box27034_15_gram64_run0 : Option (Grid 12) := box27034_15_gram64_run0Rows.map Grid.ofRows
private theorem box27034_15_gram64_run0_eq : (box27034_15_gram63_left.bind (run row27034Orientation.signs 13 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410)) = box27034_15_gram64_run0 := by decide +kernel

private theorem box27034_15_gram64_run : box27034_15_gram63_left.bind (run row27034Orientation.signs 13 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410) = box27034_15_gram64_run0 :=
  box27034_15_gram64_run0_eq

def box27034_15_gram64 : Tree 12 := .close 13 0x906292b1b26191b02160b140614090b4b96460b261b0b460b410
private theorem box27034_15_gram64_checked : box27034_15_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram64_run (by decide +kernel)

private def box27034_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram63_right.bind (run row27034Orientation.signs 24 0x4296906292b6b26060b2b26060b2b26090b4b96460b2b460b26060b24231b260426021606140321060b261b021b0b410))).map Grid.toRows)
private def box27034_15_gram65_run0 : Option (Grid 12) := box27034_15_gram65_run0Rows.map Grid.ofRows
private theorem box27034_15_gram65_run0_eq : (box27034_15_gram63_right.bind (run row27034Orientation.signs 24 0x4296906292b6b26060b2b26060b2b26090b4b96460b2b460b26060b24231b260426021606140321060b261b021b0b410)) = box27034_15_gram65_run0 := by decide +kernel

private theorem box27034_15_gram65_run : box27034_15_gram63_right.bind (run row27034Orientation.signs 24 0x4296906292b6b26060b2b26060b2b26090b4b96460b2b460b26060b24231b260426021606140321060b261b021b0b410) = box27034_15_gram65_run0 :=
  box27034_15_gram65_run0_eq

private def box27034_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram65_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram65_left : Option (Grid 12) := box27034_15_gram65_leftRows.map Grid.ofRows
private theorem box27034_15_gram65_left_eq : splitChild? row27034Orientation.signs box27034_15_gram65_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram65_left := by decide +kernel

private def box27034_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram65_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram65_right : Option (Grid 12) := box27034_15_gram65_rightRows.map Grid.ofRows
private theorem box27034_15_gram65_right_eq : splitChild? row27034Orientation.signs box27034_15_gram65_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram65_right := by decide +kernel

private def box27034_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram65_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_15_gram66_run0 : Option (Grid 12) := box27034_15_gram66_run0Rows.map Grid.ofRows
private theorem box27034_15_gram66_run0_eq : (box27034_15_gram65_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_15_gram66_run0 := by decide +kernel

private theorem box27034_15_gram66_run : box27034_15_gram65_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_15_gram66_run0 :=
  box27034_15_gram66_run0_eq

def box27034_15_gram66 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_15_gram66_checked : box27034_15_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram66_run (by decide +kernel)

private def box27034_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram65_right.bind (run row27034Orientation.signs 5 0x42909260426060949064))).map Grid.toRows)
private def box27034_15_gram67_run0 : Option (Grid 12) := box27034_15_gram67_run0Rows.map Grid.ofRows
private theorem box27034_15_gram67_run0_eq : (box27034_15_gram65_right.bind (run row27034Orientation.signs 5 0x42909260426060949064)) = box27034_15_gram67_run0 := by decide +kernel

private theorem box27034_15_gram67_run : box27034_15_gram65_right.bind (run row27034Orientation.signs 5 0x42909260426060949064) = box27034_15_gram67_run0 :=
  box27034_15_gram67_run0_eq

def box27034_15_gram67 : Tree 12 := .close 5 0x42909260426060949064
private theorem box27034_15_gram67_checked : box27034_15_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram67_run (by decide +kernel)

def box27034_15_gram65 : Tree 12 := .split 24 0x4296906292b6b26060b2b26060b2b26090b4b96460b2b460b26060b24231b260426021606140321060b261b021b0b410 4 6 (-142265425513501) box27034_15_gram66 box27034_15_gram67
private theorem box27034_15_gram65_checked : box27034_15_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram65_run box27034_15_gram65_left_eq box27034_15_gram65_right_eq box27034_15_gram66_checked box27034_15_gram67_checked

def box27034_15_gram63 : Tree 12 := .split 2 0x90b6b964 0 11 (-45228023625719) box27034_15_gram64 box27034_15_gram65
private theorem box27034_15_gram63_checked : box27034_15_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram63_run box27034_15_gram63_left_eq box27034_15_gram63_right_eq box27034_15_gram64_checked box27034_15_gram65_checked

def box27034_15_gram61 : Tree 12 := .split 4 0x90b6b460b410b210 4 6 (-164743236225480) box27034_15_gram62 box27034_15_gram63
private theorem box27034_15_gram61_checked : box27034_15_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram61_run box27034_15_gram61_left_eq box27034_15_gram61_right_eq box27034_15_gram62_checked box27034_15_gram63_checked

private def box27034_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram60_right.bind (run row27034Orientation.signs 3 0x60b261b0b410))).map Grid.toRows)
private def box27034_15_gram68_run0 : Option (Grid 12) := box27034_15_gram68_run0Rows.map Grid.ofRows
private theorem box27034_15_gram68_run0_eq : (box27034_15_gram60_right.bind (run row27034Orientation.signs 3 0x60b261b0b410)) = box27034_15_gram68_run0 := by decide +kernel

private theorem box27034_15_gram68_run : box27034_15_gram60_right.bind (run row27034Orientation.signs 3 0x60b261b0b410) = box27034_15_gram68_run0 :=
  box27034_15_gram68_run0_eq

private def box27034_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram68_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram68_left : Option (Grid 12) := box27034_15_gram68_leftRows.map Grid.ofRows
private theorem box27034_15_gram68_left_eq : splitChild? row27034Orientation.signs box27034_15_gram68_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram68_left := by decide +kernel

private def box27034_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram68_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram68_right : Option (Grid 12) := box27034_15_gram68_rightRows.map Grid.ofRows
private theorem box27034_15_gram68_right_eq : splitChild? row27034Orientation.signs box27034_15_gram68_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram68_right := by decide +kernel

private def box27034_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram68_left.bind (run row27034Orientation.signs 3 0x9364b4966394))).map Grid.toRows)
private def box27034_15_gram69_run0 : Option (Grid 12) := box27034_15_gram69_run0Rows.map Grid.ofRows
private theorem box27034_15_gram69_run0_eq : (box27034_15_gram68_left.bind (run row27034Orientation.signs 3 0x9364b4966394)) = box27034_15_gram69_run0 := by decide +kernel

private theorem box27034_15_gram69_run : box27034_15_gram68_left.bind (run row27034Orientation.signs 3 0x9364b4966394) = box27034_15_gram69_run0 :=
  box27034_15_gram69_run0_eq

private def box27034_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram69_run0 0 0 0 6 (126390294551252) false).map Grid.toRows)
private def box27034_15_gram69_left : Option (Grid 12) := box27034_15_gram69_leftRows.map Grid.ofRows
private theorem box27034_15_gram69_left_eq : splitChild? row27034Orientation.signs box27034_15_gram69_run0 0 0 0 6 (126390294551252) false = box27034_15_gram69_left := by decide +kernel

private def box27034_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram69_run0 0 0 0 6 (126390294551252) true).map Grid.toRows)
private def box27034_15_gram69_right : Option (Grid 12) := box27034_15_gram69_rightRows.map Grid.ofRows
private theorem box27034_15_gram69_right_eq : splitChild? row27034Orientation.signs box27034_15_gram69_run0 0 0 0 6 (126390294551252) true = box27034_15_gram69_right := by decide +kernel

private def box27034_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram69_left.bind (run row27034Orientation.signs 3 0x936490626340))).map Grid.toRows)
private def box27034_15_gram70_run0 : Option (Grid 12) := box27034_15_gram70_run0Rows.map Grid.ofRows
private theorem box27034_15_gram70_run0_eq : (box27034_15_gram69_left.bind (run row27034Orientation.signs 3 0x936490626340)) = box27034_15_gram70_run0 := by decide +kernel

private theorem box27034_15_gram70_run : box27034_15_gram69_left.bind (run row27034Orientation.signs 3 0x936490626340) = box27034_15_gram70_run0 :=
  box27034_15_gram70_run0_eq

private def box27034_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram70_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram70_left : Option (Grid 12) := box27034_15_gram70_leftRows.map Grid.ofRows
private theorem box27034_15_gram70_left_eq : splitChild? row27034Orientation.signs box27034_15_gram70_run0 0 0 0 11 (1122318424309) false = box27034_15_gram70_left := by decide +kernel

private def box27034_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram70_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram70_right : Option (Grid 12) := box27034_15_gram70_rightRows.map Grid.ofRows
private theorem box27034_15_gram70_right_eq : splitChild? row27034Orientation.signs box27034_15_gram70_run0 0 0 0 11 (1122318424309) true = box27034_15_gram70_right := by decide +kernel

private def box27034_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram70_left.bind (run row27034Orientation.signs 12 0xb094906292b0b96090b4906292b690b6b964b460b260b410))).map Grid.toRows)
private def box27034_15_gram71_run0 : Option (Grid 12) := box27034_15_gram71_run0Rows.map Grid.ofRows
private theorem box27034_15_gram71_run0_eq : (box27034_15_gram70_left.bind (run row27034Orientation.signs 12 0xb094906292b0b96090b4906292b690b6b964b460b260b410)) = box27034_15_gram71_run0 := by decide +kernel

private theorem box27034_15_gram71_run : box27034_15_gram70_left.bind (run row27034Orientation.signs 12 0xb094906292b0b96090b4906292b690b6b964b460b260b410) = box27034_15_gram71_run0 :=
  box27034_15_gram71_run0_eq

def box27034_15_gram71 : Tree 12 := .close 12 0xb094906292b0b96090b4906292b690b6b964b460b260b410
private theorem box27034_15_gram71_checked : box27034_15_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram71_run (by decide +kernel)

private def box27034_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram70_right.bind (run row27034Orientation.signs 3 0x90b6b260b410))).map Grid.toRows)
private def box27034_15_gram72_run0 : Option (Grid 12) := box27034_15_gram72_run0Rows.map Grid.ofRows
private theorem box27034_15_gram72_run0_eq : (box27034_15_gram70_right.bind (run row27034Orientation.signs 3 0x90b6b260b410)) = box27034_15_gram72_run0 := by decide +kernel

private theorem box27034_15_gram72_run : box27034_15_gram70_right.bind (run row27034Orientation.signs 3 0x90b6b260b410) = box27034_15_gram72_run0 :=
  box27034_15_gram72_run0_eq

private def box27034_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram72_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram72_left : Option (Grid 12) := box27034_15_gram72_leftRows.map Grid.ofRows
private theorem box27034_15_gram72_left_eq : splitChild? row27034Orientation.signs box27034_15_gram72_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram72_left := by decide +kernel

private def box27034_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram72_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram72_right : Option (Grid 12) := box27034_15_gram72_rightRows.map Grid.ofRows
private theorem box27034_15_gram72_right_eq : splitChild? row27034Orientation.signs box27034_15_gram72_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram72_right := by decide +kernel

private def box27034_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram72_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_15_gram73_run0 : Option (Grid 12) := box27034_15_gram73_run0Rows.map Grid.ofRows
private theorem box27034_15_gram73_run0_eq : (box27034_15_gram72_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_15_gram73_run0 := by decide +kernel

private theorem box27034_15_gram73_run : box27034_15_gram72_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_15_gram73_run0 :=
  box27034_15_gram73_run0_eq

def box27034_15_gram73 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_15_gram73_checked : box27034_15_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram73_run (by decide +kernel)

private def box27034_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram72_right.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b96490636340))).map Grid.toRows)
private def box27034_15_gram74_run0 : Option (Grid 12) := box27034_15_gram74_run0Rows.map Grid.ofRows
private theorem box27034_15_gram74_run0_eq : (box27034_15_gram72_right.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b96490636340)) = box27034_15_gram74_run0 := by decide +kernel

private theorem box27034_15_gram74_run : box27034_15_gram72_right.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b96490636340) = box27034_15_gram74_run0 :=
  box27034_15_gram74_run0_eq

def box27034_15_gram74 : Tree 12 := .close 8 0x9064906292b092b690b4b96490636340
private theorem box27034_15_gram74_checked : box27034_15_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram74_run (by decide +kernel)

def box27034_15_gram72 : Tree 12 := .split 3 0x90b6b260b410 4 6 (-187221046937460) box27034_15_gram73 box27034_15_gram74
private theorem box27034_15_gram72_checked : box27034_15_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram72_run box27034_15_gram72_left_eq box27034_15_gram72_right_eq box27034_15_gram73_checked box27034_15_gram74_checked

def box27034_15_gram70 : Tree 12 := .split 3 0x936490626340 0 11 (1122318424309) box27034_15_gram71 box27034_15_gram72
private theorem box27034_15_gram70_checked : box27034_15_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram70_run box27034_15_gram70_left_eq box27034_15_gram70_right_eq box27034_15_gram71_checked box27034_15_gram72_checked

private def box27034_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram69_right.bind (run row27034Orientation.signs 19 0xb094906292b092b6906292b1b26191b02160b14090b4b964906360b261b0b460b26063406140))).map Grid.toRows)
private def box27034_15_gram75_run0 : Option (Grid 12) := box27034_15_gram75_run0Rows.map Grid.ofRows
private theorem box27034_15_gram75_run0_eq : (box27034_15_gram69_right.bind (run row27034Orientation.signs 19 0xb094906292b092b6906292b1b26191b02160b14090b4b964906360b261b0b460b26063406140)) = box27034_15_gram75_run0 := by decide +kernel

private theorem box27034_15_gram75_run : box27034_15_gram69_right.bind (run row27034Orientation.signs 19 0xb094906292b092b6906292b1b26191b02160b14090b4b964906360b261b0b460b26063406140) = box27034_15_gram75_run0 :=
  box27034_15_gram75_run0_eq

def box27034_15_gram75 : Tree 12 := .close 19 0xb094906292b092b6906292b1b26191b02160b14090b4b964906360b261b0b460b26063406140
private theorem box27034_15_gram75_checked : box27034_15_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram75_run (by decide +kernel)

def box27034_15_gram69 : Tree 12 := .split 3 0x9364b4966394 0 6 (126390294551252) box27034_15_gram70 box27034_15_gram75
private theorem box27034_15_gram69_checked : box27034_15_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram69_run box27034_15_gram69_left_eq box27034_15_gram69_right_eq box27034_15_gram70_checked box27034_15_gram75_checked

private theorem box27034_15_gram76_run : box27034_15_gram68_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram68_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram68_right

private def box27034_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram68_right 0 0 0 6 (126390294551252) false).map Grid.toRows)
private def box27034_15_gram76_left : Option (Grid 12) := box27034_15_gram76_leftRows.map Grid.ofRows
private theorem box27034_15_gram76_left_eq : splitChild? row27034Orientation.signs box27034_15_gram68_right 0 0 0 6 (126390294551252) false = box27034_15_gram76_left := by decide +kernel

private def box27034_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram68_right 0 0 0 6 (126390294551252) true).map Grid.toRows)
private def box27034_15_gram76_right : Option (Grid 12) := box27034_15_gram76_rightRows.map Grid.ofRows
private theorem box27034_15_gram76_right_eq : splitChild? row27034Orientation.signs box27034_15_gram68_right 0 0 0 6 (126390294551252) true = box27034_15_gram76_right := by decide +kernel

private def box27034_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram76_left.bind (run row27034Orientation.signs 4 0x9364631090626140))).map Grid.toRows)
private def box27034_15_gram77_run0 : Option (Grid 12) := box27034_15_gram77_run0Rows.map Grid.ofRows
private theorem box27034_15_gram77_run0_eq : (box27034_15_gram76_left.bind (run row27034Orientation.signs 4 0x9364631090626140)) = box27034_15_gram77_run0 := by decide +kernel

private theorem box27034_15_gram77_run : box27034_15_gram76_left.bind (run row27034Orientation.signs 4 0x9364631090626140) = box27034_15_gram77_run0 :=
  box27034_15_gram77_run0_eq

private def box27034_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram77_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram77_left : Option (Grid 12) := box27034_15_gram77_leftRows.map Grid.ofRows
private theorem box27034_15_gram77_left_eq : splitChild? row27034Orientation.signs box27034_15_gram77_run0 0 0 0 11 (1122318424309) false = box27034_15_gram77_left := by decide +kernel

private def box27034_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram77_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram77_right : Option (Grid 12) := box27034_15_gram77_rightRows.map Grid.ofRows
private theorem box27034_15_gram77_right_eq : splitChild? row27034Orientation.signs box27034_15_gram77_run0 0 0 0 11 (1122318424309) true = box27034_15_gram77_right := by decide +kernel

private def box27034_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram77_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram78_run0 : Option (Grid 12) := box27034_15_gram78_run0Rows.map Grid.ofRows
private theorem box27034_15_gram78_run0_eq : (box27034_15_gram77_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram78_run0 := by decide +kernel

private theorem box27034_15_gram78_run : box27034_15_gram77_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram78_run0 :=
  box27034_15_gram78_run0_eq

private def box27034_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram78_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram78_left : Option (Grid 12) := box27034_15_gram78_leftRows.map Grid.ofRows
private theorem box27034_15_gram78_left_eq : splitChild? row27034Orientation.signs box27034_15_gram78_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram78_left := by decide +kernel

private def box27034_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram78_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram78_right : Option (Grid 12) := box27034_15_gram78_rightRows.map Grid.ofRows
private theorem box27034_15_gram78_right_eq : splitChild? row27034Orientation.signs box27034_15_gram78_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram78_right := by decide +kernel

private def box27034_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram78_left.bind (run row27034Orientation.signs 10 0x9064906292b0b96092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_15_gram79_run0 : Option (Grid 12) := box27034_15_gram79_run0Rows.map Grid.ofRows
private theorem box27034_15_gram79_run0_eq : (box27034_15_gram78_left.bind (run row27034Orientation.signs 10 0x9064906292b0b96092b690b4b9649063b4606340)) = box27034_15_gram79_run0 := by decide +kernel

private theorem box27034_15_gram79_run : box27034_15_gram78_left.bind (run row27034Orientation.signs 10 0x9064906292b0b96092b690b4b9649063b4606340) = box27034_15_gram79_run0 :=
  box27034_15_gram79_run0_eq

def box27034_15_gram79 : Tree 12 := .close 10 0x9064906292b0b96092b690b4b9649063b4606340
private theorem box27034_15_gram79_checked : box27034_15_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram79_run (by decide +kernel)

private def box27034_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram78_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_15_gram80_run0 : Option (Grid 12) := box27034_15_gram80_run0Rows.map Grid.ofRows
private theorem box27034_15_gram80_run0_eq : (box27034_15_gram78_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_15_gram80_run0 := by decide +kernel

private theorem box27034_15_gram80_run : box27034_15_gram78_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_15_gram80_run0 :=
  box27034_15_gram80_run0_eq

def box27034_15_gram80 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_15_gram80_checked : box27034_15_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram80_run (by decide +kernel)

def box27034_15_gram78 : Tree 12 := .split 1 0xb260 4 6 (-142265425513501) box27034_15_gram79 box27034_15_gram80
private theorem box27034_15_gram78_checked : box27034_15_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram78_run box27034_15_gram78_left_eq box27034_15_gram78_right_eq box27034_15_gram79_checked box27034_15_gram80_checked

private def box27034_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram77_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram81_run0 : Option (Grid 12) := box27034_15_gram81_run0Rows.map Grid.ofRows
private theorem box27034_15_gram81_run0_eq : (box27034_15_gram77_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram81_run0 := by decide +kernel

private theorem box27034_15_gram81_run : box27034_15_gram77_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram81_run0 :=
  box27034_15_gram81_run0_eq

private def box27034_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram81_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram81_left : Option (Grid 12) := box27034_15_gram81_leftRows.map Grid.ofRows
private theorem box27034_15_gram81_left_eq : splitChild? row27034Orientation.signs box27034_15_gram81_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram81_left := by decide +kernel

private def box27034_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram81_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram81_right : Option (Grid 12) := box27034_15_gram81_rightRows.map Grid.ofRows
private theorem box27034_15_gram81_right_eq : splitChild? row27034Orientation.signs box27034_15_gram81_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram81_right := by decide +kernel

private def box27034_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram81_left.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_15_gram82_run0 : Option (Grid 12) := box27034_15_gram82_run0Rows.map Grid.ofRows
private theorem box27034_15_gram82_run0_eq : (box27034_15_gram81_left.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340)) = box27034_15_gram82_run0 := by decide +kernel

private theorem box27034_15_gram82_run : box27034_15_gram81_left.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340) = box27034_15_gram82_run0 :=
  box27034_15_gram82_run0_eq

def box27034_15_gram82 : Tree 12 := .close 9 0x9064906292b0b96090b4b9649063b4606340
private theorem box27034_15_gram82_checked : box27034_15_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram82_run (by decide +kernel)

private def box27034_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram81_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_15_gram83_run0 : Option (Grid 12) := box27034_15_gram83_run0Rows.map Grid.ofRows
private theorem box27034_15_gram83_run0_eq : (box27034_15_gram81_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340)) = box27034_15_gram83_run0 := by decide +kernel

private theorem box27034_15_gram83_run : box27034_15_gram81_right.bind (run row27034Orientation.signs 9 0x9064906292b0b96090b4b9649063b4606340) = box27034_15_gram83_run0 :=
  box27034_15_gram83_run0_eq

def box27034_15_gram83 : Tree 12 := .close 9 0x9064906292b0b96090b4b9649063b4606340
private theorem box27034_15_gram83_checked : box27034_15_gram83.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram83_run (by decide +kernel)

def box27034_15_gram81 : Tree 12 := .split 1 0xb260 4 6 (-142265425513501) box27034_15_gram82 box27034_15_gram83
private theorem box27034_15_gram81_checked : box27034_15_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram81_run box27034_15_gram81_left_eq box27034_15_gram81_right_eq box27034_15_gram82_checked box27034_15_gram83_checked

def box27034_15_gram77 : Tree 12 := .split 4 0x9364631090626140 0 11 (1122318424309) box27034_15_gram78 box27034_15_gram81
private theorem box27034_15_gram77_checked : box27034_15_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram77_run box27034_15_gram77_left_eq box27034_15_gram77_right_eq box27034_15_gram78_checked box27034_15_gram81_checked

private def box27034_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram76_right.bind (run row27034Orientation.signs 4 0x90b660b2b2604260))).map Grid.toRows)
private def box27034_15_gram84_run0 : Option (Grid 12) := box27034_15_gram84_run0Rows.map Grid.ofRows
private theorem box27034_15_gram84_run0_eq : (box27034_15_gram76_right.bind (run row27034Orientation.signs 4 0x90b660b2b2604260)) = box27034_15_gram84_run0 := by decide +kernel

private theorem box27034_15_gram84_run : box27034_15_gram76_right.bind (run row27034Orientation.signs 4 0x90b660b2b2604260) = box27034_15_gram84_run0 :=
  box27034_15_gram84_run0_eq

private def box27034_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram84_run0 0 0 0 11 (1122318424309) false).map Grid.toRows)
private def box27034_15_gram84_left : Option (Grid 12) := box27034_15_gram84_leftRows.map Grid.ofRows
private theorem box27034_15_gram84_left_eq : splitChild? row27034Orientation.signs box27034_15_gram84_run0 0 0 0 11 (1122318424309) false = box27034_15_gram84_left := by decide +kernel

private def box27034_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram84_run0 0 0 0 11 (1122318424309) true).map Grid.toRows)
private def box27034_15_gram84_right : Option (Grid 12) := box27034_15_gram84_rightRows.map Grid.ofRows
private theorem box27034_15_gram84_right_eq : splitChild? row27034Orientation.signs box27034_15_gram84_run0 0 0 0 11 (1122318424309) true = box27034_15_gram84_right := by decide +kernel

private def box27034_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram84_left.bind (run row27034Orientation.signs 17 0x64b0b4906490b960b940906460b29062b260924090b4b96460b242b0b460b260b410))).map Grid.toRows)
private def box27034_15_gram85_run0 : Option (Grid 12) := box27034_15_gram85_run0Rows.map Grid.ofRows
private theorem box27034_15_gram85_run0_eq : (box27034_15_gram84_left.bind (run row27034Orientation.signs 17 0x64b0b4906490b960b940906460b29062b260924090b4b96460b242b0b460b260b410)) = box27034_15_gram85_run0 := by decide +kernel

private theorem box27034_15_gram85_run : box27034_15_gram84_left.bind (run row27034Orientation.signs 17 0x64b0b4906490b960b940906460b29062b260924090b4b96460b242b0b460b260b410) = box27034_15_gram85_run0 :=
  box27034_15_gram85_run0_eq

def box27034_15_gram85 : Tree 12 := .close 17 0x64b0b4906490b960b940906460b29062b260924090b4b96460b242b0b460b260b410
private theorem box27034_15_gram85_checked : box27034_15_gram85.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram85_run (by decide +kernel)

private def box27034_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram84_right.bind (run row27034Orientation.signs 5 0x906242b0b460b260b410))).map Grid.toRows)
private def box27034_15_gram86_run0 : Option (Grid 12) := box27034_15_gram86_run0Rows.map Grid.ofRows
private theorem box27034_15_gram86_run0_eq : (box27034_15_gram84_right.bind (run row27034Orientation.signs 5 0x906242b0b460b260b410)) = box27034_15_gram86_run0 := by decide +kernel

private theorem box27034_15_gram86_run : box27034_15_gram84_right.bind (run row27034Orientation.signs 5 0x906242b0b460b260b410) = box27034_15_gram86_run0 :=
  box27034_15_gram86_run0_eq

private def box27034_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram86_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram86_left : Option (Grid 12) := box27034_15_gram86_leftRows.map Grid.ofRows
private theorem box27034_15_gram86_left_eq : splitChild? row27034Orientation.signs box27034_15_gram86_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram86_left := by decide +kernel

private def box27034_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram86_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram86_right : Option (Grid 12) := box27034_15_gram86_rightRows.map Grid.ofRows
private theorem box27034_15_gram86_right_eq : splitChild? row27034Orientation.signs box27034_15_gram86_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram86_right := by decide +kernel

private def box27034_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram86_left.bind (run row27034Orientation.signs 7 0x9064906292b0924090b4b964b460))).map Grid.toRows)
private def box27034_15_gram87_run0 : Option (Grid 12) := box27034_15_gram87_run0Rows.map Grid.ofRows
private theorem box27034_15_gram87_run0_eq : (box27034_15_gram86_left.bind (run row27034Orientation.signs 7 0x9064906292b0924090b4b964b460)) = box27034_15_gram87_run0 := by decide +kernel

private theorem box27034_15_gram87_run : box27034_15_gram86_left.bind (run row27034Orientation.signs 7 0x9064906292b0924090b4b964b460) = box27034_15_gram87_run0 :=
  box27034_15_gram87_run0_eq

def box27034_15_gram87 : Tree 12 := .close 7 0x9064906292b0924090b4b964b460
private theorem box27034_15_gram87_checked : box27034_15_gram87.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram86_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram87_run (by decide +kernel)

private def box27034_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram86_right.bind (run row27034Orientation.signs 4 0x6420429692b6b964))).map Grid.toRows)
private def box27034_15_gram88_run0 : Option (Grid 12) := box27034_15_gram88_run0Rows.map Grid.ofRows
private theorem box27034_15_gram88_run0_eq : (box27034_15_gram86_right.bind (run row27034Orientation.signs 4 0x6420429692b6b964)) = box27034_15_gram88_run0 := by decide +kernel

private theorem box27034_15_gram88_run : box27034_15_gram86_right.bind (run row27034Orientation.signs 4 0x6420429692b6b964) = box27034_15_gram88_run0 :=
  box27034_15_gram88_run0_eq

def box27034_15_gram88 : Tree 12 := .close 4 0x6420429692b6b964
private theorem box27034_15_gram88_checked : box27034_15_gram88.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram88_run (by decide +kernel)

def box27034_15_gram86 : Tree 12 := .split 5 0x906242b0b460b260b410 4 6 (-142265425513501) box27034_15_gram87 box27034_15_gram88
private theorem box27034_15_gram86_checked : box27034_15_gram86.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram86_run box27034_15_gram86_left_eq box27034_15_gram86_right_eq box27034_15_gram87_checked box27034_15_gram88_checked

def box27034_15_gram84 : Tree 12 := .split 4 0x90b660b2b2604260 0 11 (1122318424309) box27034_15_gram85 box27034_15_gram86
private theorem box27034_15_gram84_checked : box27034_15_gram84.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram84_run box27034_15_gram84_left_eq box27034_15_gram84_right_eq box27034_15_gram85_checked box27034_15_gram86_checked

def box27034_15_gram76 : Tree 12 := .split 0 0x0 0 6 (126390294551252) box27034_15_gram77 box27034_15_gram84
private theorem box27034_15_gram76_checked : box27034_15_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram76_run box27034_15_gram76_left_eq box27034_15_gram76_right_eq box27034_15_gram77_checked box27034_15_gram84_checked

def box27034_15_gram68 : Tree 12 := .split 3 0x60b261b0b410 4 6 (-164743236225480) box27034_15_gram69 box27034_15_gram76
private theorem box27034_15_gram68_checked : box27034_15_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram68_run box27034_15_gram68_left_eq box27034_15_gram68_right_eq box27034_15_gram69_checked box27034_15_gram76_checked

def box27034_15_gram60 : Tree 12 := .split 0 0x0 0 11 (-22052852600705) box27034_15_gram61 box27034_15_gram68
private theorem box27034_15_gram60_checked : box27034_15_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram60_run box27034_15_gram60_left_eq box27034_15_gram60_right_eq box27034_15_gram61_checked box27034_15_gram68_checked

def box27034_15_gram10 : Tree 12 := .split 1 0xb496 0 6 (94568960523173) box27034_15_gram11 box27034_15_gram60
theorem box27034_15_gram10_checked : box27034_15_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram10_run box27034_15_gram10_left_eq box27034_15_gram10_right_eq box27034_15_gram11_checked box27034_15_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
