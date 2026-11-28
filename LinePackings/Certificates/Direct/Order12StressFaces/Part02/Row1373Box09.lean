module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box1373_9_start : Option (Grid 12) := box1373_9_startRows.map Grid.ofRows
private theorem box1373_9_start_eq : (some (angleStart row1373Pattern row1373Cuts (207112806300908, 207482242207841))) = box1373_9_start := by decide +kernel

private def box1373_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_start.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184914380436582a0729381408184313180))).map Grid.toRows)
private def box1373_9_gram0_run0 : Option (Grid 12) := box1373_9_gram0_run0Rows.map Grid.ofRows
private theorem box1373_9_gram0_run0_eq : (box1373_9_start.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184914380436582a0729381408184313180)) = box1373_9_gram0_run0 := by decide +kernel

private def box1373_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_run0.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184))).map Grid.toRows)
private def box1373_9_gram0_run8 : Option (Grid 12) := box1373_9_gram0_run8Rows.map Grid.ofRows
private theorem box1373_9_gram0_run8_eq : (box1373_9_gram0_run0.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184)) = box1373_9_gram0_run8 := by decide +kernel

private def box1373_9_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_run8.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a865))).map Grid.toRows)
private def box1373_9_gram0_run16 : Option (Grid 12) := box1373_9_gram0_run16Rows.map Grid.ofRows
private theorem box1373_9_gram0_run16_eq : (box1373_9_gram0_run8.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a865)) = box1373_9_gram0_run16 := by decide +kernel

private def box1373_9_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_run16.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a1946430))).map Grid.toRows)
private def box1373_9_gram0_run24 : Option (Grid 12) := box1373_9_gram0_run24Rows.map Grid.ofRows
private theorem box1373_9_gram0_run24_eq : (box1373_9_gram0_run16.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a1946430)) = box1373_9_gram0_run24 := by decide +kernel

private def box1373_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_run24.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8))).map Grid.toRows)
private def box1373_9_gram0_run32 : Option (Grid 12) := box1373_9_gram0_run32Rows.map Grid.ofRows
private theorem box1373_9_gram0_run32_eq : (box1373_9_gram0_run24.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8)) = box1373_9_gram0_run32 := by decide +kernel

private def box1373_9_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_run32.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a194))).map Grid.toRows)
private def box1373_9_gram0_run40 : Option (Grid 12) := box1373_9_gram0_run40Rows.map Grid.ofRows
private theorem box1373_9_gram0_run40_eq : (box1373_9_gram0_run32.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a194)) = box1373_9_gram0_run40 := by decide +kernel

private def box1373_9_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_run40.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a28140818431))).map Grid.toRows)
private def box1373_9_gram0_run48 : Option (Grid 12) := box1373_9_gram0_run48Rows.map Grid.ofRows
private theorem box1373_9_gram0_run48_eq : (box1373_9_gram0_run40.bind (run row1373Orientation.signs 8 0x64a921a882a5a865a2658265a19460849143a4819381a28140818431)) = box1373_9_gram0_run48 := by decide +kernel

private def box1373_9_gram0_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_run48.bind (run row1373Orientation.signs 6 0x64a921a882a5a865a2658265))).map Grid.toRows)
private def box1373_9_gram0_run56 : Option (Grid 12) := box1373_9_gram0_run56Rows.map Grid.ofRows
private theorem box1373_9_gram0_run56_eq : (box1373_9_gram0_run48.bind (run row1373Orientation.signs 6 0x64a921a882a5a865a2658265)) = box1373_9_gram0_run56 := by decide +kernel

private theorem box1373_9_gram0_run : box1373_9_start.bind (run row1373Orientation.signs 62 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184914380436582a0729381408184313180) = box1373_9_gram0_run56 :=
  run_from_eq row1373Orientation.signs 8 54 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184914380436582a0729381408184313180 box1373_9_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 46 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184 box1373_9_gram0_run8_eq (run_from_eq row1373Orientation.signs 8 38 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a865 box1373_9_gram0_run16_eq (run_from_eq row1373Orientation.signs 8 30 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a1946430 box1373_9_gram0_run24_eq (run_from_eq row1373Orientation.signs 8 22 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8 box1373_9_gram0_run32_eq (run_from_eq row1373Orientation.signs 8 14 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a194 box1373_9_gram0_run40_eq (run_from_eq row1373Orientation.signs 8 6 0x64a921a882a5a865a2658265a19460849143a4819381a28140818431 box1373_9_gram0_run48_eq (box1373_9_gram0_run56_eq)))))))

private def box1373_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram0_run56 0 0 0 5 (108624847504420) false).map Grid.toRows)
private def box1373_9_gram0_left : Option (Grid 12) := box1373_9_gram0_leftRows.map Grid.ofRows
private theorem box1373_9_gram0_left_eq : splitChild? row1373Orientation.signs box1373_9_gram0_run56 0 0 0 5 (108624847504420) false = box1373_9_gram0_left := by decide +kernel

private def box1373_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram0_run56 0 0 0 5 (108624847504420) true).map Grid.toRows)
private def box1373_9_gram0_right : Option (Grid 12) := box1373_9_gram0_rightRows.map Grid.ofRows
private theorem box1373_9_gram0_right_eq : splitChild? row1373Orientation.signs box1373_9_gram0_run56 0 0 0 5 (108624847504420) true = box1373_9_gram0_right := by decide +kernel

private theorem box1373_9_gram1_run : box1373_9_gram0_left.bind (run row1373Orientation.signs 0 0x0) = box1373_9_gram0_left :=
  run_from_zero row1373Orientation.signs 0 box1373_9_gram0_left

private def box1373_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram0_left 0 0 3 5 (-123425887155981) false).map Grid.toRows)
private def box1373_9_gram1_left : Option (Grid 12) := box1373_9_gram1_leftRows.map Grid.ofRows
private theorem box1373_9_gram1_left_eq : splitChild? row1373Orientation.signs box1373_9_gram0_left 0 0 3 5 (-123425887155981) false = box1373_9_gram1_left := by decide +kernel

private def box1373_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram0_left 0 0 3 5 (-123425887155981) true).map Grid.toRows)
private def box1373_9_gram1_right : Option (Grid 12) := box1373_9_gram1_rightRows.map Grid.ofRows
private theorem box1373_9_gram1_right_eq : splitChild? row1373Orientation.signs box1373_9_gram0_left 0 0 3 5 (-123425887155981) true = box1373_9_gram1_right := by decide +kernel

private def box1373_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram1_left.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361645165316120a3656153215360535431))).map Grid.toRows)
private def box1373_9_gram2_run0 : Option (Grid 12) := box1373_9_gram2_run0Rows.map Grid.ofRows
private theorem box1373_9_gram2_run0_eq : (box1373_9_gram1_left.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361645165316120a3656153215360535431)) = box1373_9_gram2_run0 := by decide +kernel

private def box1373_9_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram2_run0.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361))).map Grid.toRows)
private def box1373_9_gram2_run8 : Option (Grid 12) := box1373_9_gram2_run8Rows.map Grid.ofRows
private theorem box1373_9_gram2_run8_eq : (box1373_9_gram2_run0.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361)) = box1373_9_gram2_run8 := by decide +kernel

private def box1373_9_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram2_run8.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7))).map Grid.toRows)
private def box1373_9_gram2_run16 : Option (Grid 12) := box1373_9_gram2_run16Rows.map Grid.ofRows
private theorem box1373_9_gram2_run16_eq : (box1373_9_gram2_run8.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7)) = box1373_9_gram2_run16 := by decide +kernel

private def box1373_9_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram2_run16.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a46387536053))).map Grid.toRows)
private def box1373_9_gram2_run24 : Option (Grid 12) := box1373_9_gram2_run24Rows.map Grid.ofRows
private theorem box1373_9_gram2_run24_eq : (box1373_9_gram2_run16.bind (run row1373Orientation.signs 8 0xa561612061a5a165a17471547183a46387536053)) = box1373_9_gram2_run24 := by decide +kernel

private def box1373_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram2_run24.bind (run row1373Orientation.signs 2 0xa5616120))).map Grid.toRows)
private def box1373_9_gram2_run32 : Option (Grid 12) := box1373_9_gram2_run32Rows.map Grid.ofRows
private theorem box1373_9_gram2_run32_eq : (box1373_9_gram2_run24.bind (run row1373Orientation.signs 2 0xa5616120)) = box1373_9_gram2_run32 := by decide +kernel

private theorem box1373_9_gram2_run : box1373_9_gram1_left.bind (run row1373Orientation.signs 34 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361645165316120a3656153215360535431) = box1373_9_gram2_run32 :=
  run_from_eq row1373Orientation.signs 8 26 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361645165316120a3656153215360535431 box1373_9_gram2_run0_eq (run_from_eq row1373Orientation.signs 8 18 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361 box1373_9_gram2_run8_eq (run_from_eq row1373Orientation.signs 8 10 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7 box1373_9_gram2_run16_eq (run_from_eq row1373Orientation.signs 8 2 0xa561612061a5a165a17471547183a46387536053 box1373_9_gram2_run24_eq (box1373_9_gram2_run32_eq))))

def box1373_9_gram2 : Tree 12 := .close 34 0xa561612061a5a165a17471547183a4638753605354615361645165315431612064a864a7a4865486a86581653165605376435361645165316120a3656153215360535431
private theorem box1373_9_gram2_checked : box1373_9_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box1373_9_gram2_run (by decide +kernel)

private def box1373_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram1_right.bind (run row1373Orientation.signs 8 0x64a7a194a084a45376a8a385a37554838753))).map Grid.toRows)
private def box1373_9_gram3_run0 : Option (Grid 12) := box1373_9_gram3_run0Rows.map Grid.ofRows
private theorem box1373_9_gram3_run0_eq : (box1373_9_gram1_right.bind (run row1373Orientation.signs 8 0x64a7a194a084a45376a8a385a37554838753)) = box1373_9_gram3_run0 := by decide +kernel

private def box1373_9_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram3_run0.bind (run row1373Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box1373_9_gram3_run8 : Option (Grid 12) := box1373_9_gram3_run8Rows.map Grid.ofRows
private theorem box1373_9_gram3_run8_eq : (box1373_9_gram3_run0.bind (run row1373Orientation.signs 1 0x64a7)) = box1373_9_gram3_run8 := by decide +kernel

private theorem box1373_9_gram3_run : box1373_9_gram1_right.bind (run row1373Orientation.signs 9 0x64a7a194a084a45376a8a385a37554838753) = box1373_9_gram3_run8 :=
  run_from_eq row1373Orientation.signs 8 1 0x64a7a194a084a45376a8a385a37554838753 box1373_9_gram3_run0_eq (box1373_9_gram3_run8_eq)

private def box1373_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram3_run8 0 0 0 5 (65971127183167) false).map Grid.toRows)
private def box1373_9_gram3_left : Option (Grid 12) := box1373_9_gram3_leftRows.map Grid.ofRows
private theorem box1373_9_gram3_left_eq : splitChild? row1373Orientation.signs box1373_9_gram3_run8 0 0 0 5 (65971127183167) false = box1373_9_gram3_left := by decide +kernel

private def box1373_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram3_run8 0 0 0 5 (65971127183167) true).map Grid.toRows)
private def box1373_9_gram3_right : Option (Grid 12) := box1373_9_gram3_rightRows.map Grid.ofRows
private theorem box1373_9_gram3_right_eq : splitChild? row1373Orientation.signs box1373_9_gram3_run8 0 0 0 5 (65971127183167) true = box1373_9_gram3_right := by decide +kernel

private def box1373_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram3_left.bind (run row1373Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box1373_9_gram4_run0 : Option (Grid 12) := box1373_9_gram4_run0Rows.map Grid.ofRows
private theorem box1373_9_gram4_run0_eq : (box1373_9_gram3_left.bind (run row1373Orientation.signs 2 0x20512150)) = box1373_9_gram4_run0 := by decide +kernel

private theorem box1373_9_gram4_run : box1373_9_gram3_left.bind (run row1373Orientation.signs 2 0x20512150) = box1373_9_gram4_run0 :=
  box1373_9_gram4_run0_eq

def box1373_9_gram4 : Tree 12 := .close 2 0x20512150
private theorem box1373_9_gram4_checked : box1373_9_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box1373_9_gram4_run (by decide +kernel)

private def box1373_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram3_right.bind (run row1373Orientation.signs 7 0x648080a553846084a05154702150))).map Grid.toRows)
private def box1373_9_gram5_run0 : Option (Grid 12) := box1373_9_gram5_run0Rows.map Grid.ofRows
private theorem box1373_9_gram5_run0_eq : (box1373_9_gram3_right.bind (run row1373Orientation.signs 7 0x648080a553846084a05154702150)) = box1373_9_gram5_run0 := by decide +kernel

private theorem box1373_9_gram5_run : box1373_9_gram3_right.bind (run row1373Orientation.signs 7 0x648080a553846084a05154702150) = box1373_9_gram5_run0 :=
  box1373_9_gram5_run0_eq

private def box1373_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram5_run0 0 0 3 5 (-86472216092202) false).map Grid.toRows)
private def box1373_9_gram5_left : Option (Grid 12) := box1373_9_gram5_leftRows.map Grid.ofRows
private theorem box1373_9_gram5_left_eq : splitChild? row1373Orientation.signs box1373_9_gram5_run0 0 0 3 5 (-86472216092202) false = box1373_9_gram5_left := by decide +kernel

private def box1373_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram5_run0 0 0 3 5 (-86472216092202) true).map Grid.toRows)
private def box1373_9_gram5_right : Option (Grid 12) := box1373_9_gram5_rightRows.map Grid.ofRows
private theorem box1373_9_gram5_right_eq : splitChild? row1373Orientation.signs box1373_9_gram5_run0 0 0 3 5 (-86472216092202) true = box1373_9_gram5_right := by decide +kernel

private def box1373_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram5_left.bind (run row1373Orientation.signs 8 0x80434063612060a5a06376a864a8a487a3658753))).map Grid.toRows)
private def box1373_9_gram6_run0 : Option (Grid 12) := box1373_9_gram6_run0Rows.map Grid.ofRows
private theorem box1373_9_gram6_run0_eq : (box1373_9_gram5_left.bind (run row1373Orientation.signs 8 0x80434063612060a5a06376a864a8a487a3658753)) = box1373_9_gram6_run0 := by decide +kernel

private def box1373_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram6_run0.bind (run row1373Orientation.signs 2 0x80434063))).map Grid.toRows)
private def box1373_9_gram6_run8 : Option (Grid 12) := box1373_9_gram6_run8Rows.map Grid.ofRows
private theorem box1373_9_gram6_run8_eq : (box1373_9_gram6_run0.bind (run row1373Orientation.signs 2 0x80434063)) = box1373_9_gram6_run8 := by decide +kernel

private theorem box1373_9_gram6_run : box1373_9_gram5_left.bind (run row1373Orientation.signs 10 0x80434063612060a5a06376a864a8a487a3658753) = box1373_9_gram6_run8 :=
  run_from_eq row1373Orientation.signs 8 2 0x80434063612060a5a06376a864a8a487a3658753 box1373_9_gram6_run0_eq (box1373_9_gram6_run8_eq)

private def box1373_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram6_run8 0 0 0 5 (87297987343793) false).map Grid.toRows)
private def box1373_9_gram6_left : Option (Grid 12) := box1373_9_gram6_leftRows.map Grid.ofRows
private theorem box1373_9_gram6_left_eq : splitChild? row1373Orientation.signs box1373_9_gram6_run8 0 0 0 5 (87297987343793) false = box1373_9_gram6_left := by decide +kernel

private def box1373_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram6_run8 0 0 0 5 (87297987343793) true).map Grid.toRows)
private def box1373_9_gram6_right : Option (Grid 12) := box1373_9_gram6_rightRows.map Grid.ofRows
private theorem box1373_9_gram6_right_eq : splitChild? row1373Orientation.signs box1373_9_gram6_run8 0 0 0 5 (87297987343793) true = box1373_9_gram6_right := by decide +kernel

private def box1373_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram6_left.bind (run row1373Orientation.signs 6 0xa0518043a15040a7a06560a5))).map Grid.toRows)
private def box1373_9_gram7_run0 : Option (Grid 12) := box1373_9_gram7_run0Rows.map Grid.ofRows
private theorem box1373_9_gram7_run0_eq : (box1373_9_gram6_left.bind (run row1373Orientation.signs 6 0xa0518043a15040a7a06560a5)) = box1373_9_gram7_run0 := by decide +kernel

private theorem box1373_9_gram7_run : box1373_9_gram6_left.bind (run row1373Orientation.signs 6 0xa0518043a15040a7a06560a5) = box1373_9_gram7_run0 :=
  box1373_9_gram7_run0_eq

private def box1373_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram7_run0 0 0 3 5 (-104949051624092) false).map Grid.toRows)
private def box1373_9_gram7_left : Option (Grid 12) := box1373_9_gram7_leftRows.map Grid.ofRows
private theorem box1373_9_gram7_left_eq : splitChild? row1373Orientation.signs box1373_9_gram7_run0 0 0 3 5 (-104949051624092) false = box1373_9_gram7_left := by decide +kernel

private def box1373_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_9_gram7_run0 0 0 3 5 (-104949051624092) true).map Grid.toRows)
private def box1373_9_gram7_right : Option (Grid 12) := box1373_9_gram7_rightRows.map Grid.ofRows
private theorem box1373_9_gram7_right_eq : splitChild? row1373Orientation.signs box1373_9_gram7_run0 0 0 3 5 (-104949051624092) true = box1373_9_gram7_right := by decide +kernel

private def box1373_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram7_left.bind (run row1373Orientation.signs 8 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175a3657184867370638753765361536053))).map Grid.toRows)
private def box1373_9_gram8_run0 : Option (Grid 12) := box1373_9_gram8_run0Rows.map Grid.ofRows
private theorem box1373_9_gram8_run0_eq : (box1373_9_gram7_left.bind (run row1373Orientation.signs 8 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175a3657184867370638753765361536053)) = box1373_9_gram8_run0 := by decide +kernel

private def box1373_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram8_run0.bind (run row1373Orientation.signs 8 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175))).map Grid.toRows)
private def box1373_9_gram8_run8 : Option (Grid 12) := box1373_9_gram8_run8Rows.map Grid.ofRows
private theorem box1373_9_gram8_run8_eq : (box1373_9_gram8_run0.bind (run row1373Orientation.signs 8 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175)) = box1373_9_gram8_run8 := by decide +kernel

private def box1373_9_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram8_run8.bind (run row1373Orientation.signs 8 0xa16565a4a174a56471547183a453a543a3815461645165415470a150))).map Grid.toRows)
private def box1373_9_gram8_run16 : Option (Grid 12) := box1373_9_gram8_run16Rows.map Grid.ofRows
private theorem box1373_9_gram8_run16_eq : (box1373_9_gram8_run8.bind (run row1373Orientation.signs 8 0xa16565a4a174a56471547183a453a543a3815461645165415470a150)) = box1373_9_gram8_run16 := by decide +kernel

private def box1373_9_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram8_run16.bind (run row1373Orientation.signs 6 0xa16565a4a174a56471547183))).map Grid.toRows)
private def box1373_9_gram8_run24 : Option (Grid 12) := box1373_9_gram8_run24Rows.map Grid.ofRows
private theorem box1373_9_gram8_run24_eq : (box1373_9_gram8_run16.bind (run row1373Orientation.signs 6 0xa16565a4a174a56471547183)) = box1373_9_gram8_run24 := by decide +kernel

private theorem box1373_9_gram8_run : box1373_9_gram7_left.bind (run row1373Orientation.signs 30 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175a3657184867370638753765361536053) = box1373_9_gram8_run24 :=
  run_from_eq row1373Orientation.signs 8 22 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175a3657184867370638753765361536053 box1373_9_gram8_run0_eq (run_from_eq row1373Orientation.signs 8 14 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175 box1373_9_gram8_run8_eq (run_from_eq row1373Orientation.signs 8 6 0xa16565a4a174a56471547183a453a543a3815461645165415470a150 box1373_9_gram8_run16_eq (box1373_9_gram8_run24_eq)))

def box1373_9_gram8 : Tree 12 := .close 30 0xa16565a4a174a56471547183a453a543a3815461645165415470a1506120541064a840a7a487a08661a58175a3657184867370638753765361536053
private theorem box1373_9_gram8_checked : box1373_9_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box1373_9_gram8_run (by decide +kernel)

private def box1373_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram7_right.bind (run row1373Orientation.signs 2 0xa4878753))).map Grid.toRows)
private def box1373_9_gram9_run0 : Option (Grid 12) := box1373_9_gram9_run0Rows.map Grid.ofRows
private theorem box1373_9_gram9_run0_eq : (box1373_9_gram7_right.bind (run row1373Orientation.signs 2 0xa4878753)) = box1373_9_gram9_run0 := by decide +kernel

private theorem box1373_9_gram9_run : box1373_9_gram7_right.bind (run row1373Orientation.signs 2 0xa4878753) = box1373_9_gram9_run0 :=
  box1373_9_gram9_run0_eq

def box1373_9_gram9 : Tree 12 := .close 2 0xa4878753
private theorem box1373_9_gram9_checked : box1373_9_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box1373_9_gram9_run (by decide +kernel)

def box1373_9_gram7 : Tree 12 := .split 6 0xa0518043a15040a7a06560a5 3 5 (-104949051624092) box1373_9_gram8 box1373_9_gram9
private theorem box1373_9_gram7_checked : box1373_9_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box1373_9_gram7_run box1373_9_gram7_left_eq box1373_9_gram7_right_eq box1373_9_gram8_checked box1373_9_gram9_checked

private def box1373_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram6_right.bind (run row1373Orientation.signs 8 0x50a6a08680a560436451a05140515470a150))).map Grid.toRows)
private def box1373_9_gram10_run0 : Option (Grid 12) := box1373_9_gram10_run0Rows.map Grid.ofRows
private theorem box1373_9_gram10_run0_eq : (box1373_9_gram6_right.bind (run row1373Orientation.signs 8 0x50a6a08680a560436451a05140515470a150)) = box1373_9_gram10_run0 := by decide +kernel

private def box1373_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram10_run0.bind (run row1373Orientation.signs 1 0x50a6))).map Grid.toRows)
private def box1373_9_gram10_run8 : Option (Grid 12) := box1373_9_gram10_run8Rows.map Grid.ofRows
private theorem box1373_9_gram10_run8_eq : (box1373_9_gram10_run0.bind (run row1373Orientation.signs 1 0x50a6)) = box1373_9_gram10_run8 := by decide +kernel

private theorem box1373_9_gram10_run : box1373_9_gram6_right.bind (run row1373Orientation.signs 9 0x50a6a08680a560436451a05140515470a150) = box1373_9_gram10_run8 :=
  run_from_eq row1373Orientation.signs 8 1 0x50a6a08680a560436451a05140515470a150 box1373_9_gram10_run0_eq (box1373_9_gram10_run8_eq)

def box1373_9_gram10 : Tree 12 := .close 9 0x50a6a08680a560436451a05140515470a150
private theorem box1373_9_gram10_checked : box1373_9_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box1373_9_gram10_run (by decide +kernel)

def box1373_9_gram6 : Tree 12 := .split 10 0x80434063612060a5a06376a864a8a487a3658753 0 5 (87297987343793) box1373_9_gram7 box1373_9_gram10
private theorem box1373_9_gram6_checked : box1373_9_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box1373_9_gram6_run box1373_9_gram6_left_eq box1373_9_gram6_right_eq box1373_9_gram7_checked box1373_9_gram10_checked

private def box1373_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram5_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_9_gram11_run0 : Option (Grid 12) := box1373_9_gram11_run0Rows.map Grid.ofRows
private theorem box1373_9_gram11_run0_eq : (box1373_9_gram5_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_9_gram11_run0 := by decide +kernel

private theorem box1373_9_gram11_run : box1373_9_gram5_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_9_gram11_run0 :=
  box1373_9_gram11_run0_eq

def box1373_9_gram11 : Tree 12 := .close 2 0x80748753
private theorem box1373_9_gram11_checked : box1373_9_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box1373_9_gram11_run (by decide +kernel)

def box1373_9_gram5 : Tree 12 := .split 7 0x648080a553846084a05154702150 3 5 (-86472216092202) box1373_9_gram6 box1373_9_gram11
private theorem box1373_9_gram5_checked : box1373_9_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box1373_9_gram5_run box1373_9_gram5_left_eq box1373_9_gram5_right_eq box1373_9_gram6_checked box1373_9_gram11_checked

def box1373_9_gram3 : Tree 12 := .split 9 0x64a7a194a084a45376a8a385a37554838753 0 5 (65971127183167) box1373_9_gram4 box1373_9_gram5
private theorem box1373_9_gram3_checked : box1373_9_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_9_gram3_run box1373_9_gram3_left_eq box1373_9_gram3_right_eq box1373_9_gram4_checked box1373_9_gram5_checked

def box1373_9_gram1 : Tree 12 := .split 0 0x0 3 5 (-123425887155981) box1373_9_gram2 box1373_9_gram3
private theorem box1373_9_gram1_checked : box1373_9_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_9_gram1_run box1373_9_gram1_left_eq box1373_9_gram1_right_eq box1373_9_gram2_checked box1373_9_gram3_checked

private def box1373_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram0_right.bind (run row1373Orientation.signs 8 0x80a6a08680a56084a074a0626052a481a281a0518051405150415470))).map Grid.toRows)
private def box1373_9_gram12_run0 : Option (Grid 12) := box1373_9_gram12_run0Rows.map Grid.ofRows
private theorem box1373_9_gram12_run0_eq : (box1373_9_gram0_right.bind (run row1373Orientation.signs 8 0x80a6a08680a56084a074a0626052a481a281a0518051405150415470)) = box1373_9_gram12_run0 := by decide +kernel

private def box1373_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_9_gram12_run0.bind (run row1373Orientation.signs 6 0x80a6a08680a56084a074a062))).map Grid.toRows)
private def box1373_9_gram12_run8 : Option (Grid 12) := box1373_9_gram12_run8Rows.map Grid.ofRows
private theorem box1373_9_gram12_run8_eq : (box1373_9_gram12_run0.bind (run row1373Orientation.signs 6 0x80a6a08680a56084a074a062)) = box1373_9_gram12_run8 := by decide +kernel

private theorem box1373_9_gram12_run : box1373_9_gram0_right.bind (run row1373Orientation.signs 14 0x80a6a08680a56084a074a0626052a481a281a0518051405150415470) = box1373_9_gram12_run8 :=
  run_from_eq row1373Orientation.signs 8 6 0x80a6a08680a56084a074a0626052a481a281a0518051405150415470 box1373_9_gram12_run0_eq (box1373_9_gram12_run8_eq)

def box1373_9_gram12 : Tree 12 := .close 14 0x80a6a08680a56084a074a0626052a481a281a0518051405150415470
private theorem box1373_9_gram12_checked : box1373_9_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_9_gram12_run (by decide +kernel)

def box1373_9_gram0 : Tree 12 := .split 62 0x64a921a882a5a865a2658265a19460849143a4819381a281408184318031403164a996a865a821a896a5a1949184318491438043a1829381408121a8958696a582a5a865a2658265a194643065a8a4989586a28696a582a5a195a8658431403195a865a89586a86591843184914380436582a0729381408184313180 0 5 (108624847504420) box1373_9_gram1 box1373_9_gram12
private theorem box1373_9_gram0_checked : box1373_9_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_9_start = true :=
  Tree.checkToFrom_split_eq box1373_9_gram0_run box1373_9_gram0_left_eq box1373_9_gram0_right_eq box1373_9_gram1_checked box1373_9_gram12_checked

def box1373_9 : CoherenceTree 12 := .box box1373_9_gram0

theorem box1373_9_checked : box1373_9.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box1373_9_gram0)
    box1373_9_start_eq box1373_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
