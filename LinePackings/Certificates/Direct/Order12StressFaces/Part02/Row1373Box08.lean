module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box1373_8_start : Option (Grid 12) := box1373_8_startRows.map Grid.ofRows
private theorem box1373_8_start_eq : (some (angleStart row1373Pattern row1373Cuts (206743370393976, 207112806300908))) = box1373_8_start := by decide +kernel

private def box1373_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_start.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184a49391436582a3729381843131804270))).map Grid.toRows)
private def box1373_8_gram0_run0 : Option (Grid 12) := box1373_8_gram0_run0Rows.map Grid.ofRows
private theorem box1373_8_gram0_run0_eq : (box1373_8_start.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184a49391436582a3729381843131804270)) = box1373_8_gram0_run0 := by decide +kernel

private def box1373_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_run0.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184))).map Grid.toRows)
private def box1373_8_gram0_run8 : Option (Grid 12) := box1373_8_gram0_run8Rows.map Grid.ofRows
private theorem box1373_8_gram0_run8_eq : (box1373_8_gram0_run0.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184)) = box1373_8_gram0_run8 := by decide +kernel

private def box1373_8_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_run8.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865))).map Grid.toRows)
private def box1373_8_gram0_run16 : Option (Grid 12) := box1373_8_gram0_run16Rows.map Grid.ofRows
private theorem box1373_8_gram0_run16_eq : (box1373_8_gram0_run8.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865)) = box1373_8_gram0_run16 := by decide +kernel

private def box1373_8_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_run16.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081))).map Grid.toRows)
private def box1373_8_gram0_run24 : Option (Grid 12) := box1373_8_gram0_run24Rows.map Grid.ofRows
private theorem box1373_8_gram0_run24_eq : (box1373_8_gram0_run16.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081)) = box1373_8_gram0_run24 := by decide +kernel

private def box1373_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_run24.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a194))).map Grid.toRows)
private def box1373_8_gram0_run32 : Option (Grid 12) := box1373_8_gram0_run32Rows.map Grid.ofRows
private theorem box1373_8_gram0_run32_eq : (box1373_8_gram0_run24.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a194)) = box1373_8_gram0_run32 := by decide +kernel

private def box1373_8_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_run32.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8))).map Grid.toRows)
private def box1373_8_gram0_run40 : Option (Grid 12) := box1373_8_gram0_run40Rows.map Grid.ofRows
private theorem box1373_8_gram0_run40_eq : (box1373_8_gram0_run32.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8)) = box1373_8_gram0_run40 := by decide +kernel

private def box1373_8_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_run40.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a481))).map Grid.toRows)
private def box1373_8_gram0_run48 : Option (Grid 12) := box1373_8_gram0_run48Rows.map Grid.ofRows
private theorem box1373_8_gram0_run48_eq : (box1373_8_gram0_run40.bind (run row1373Orientation.signs 8 0x64a996a5a865a2658265a194918460839143a182a481)) = box1373_8_gram0_run48 := by decide +kernel

private def box1373_8_gram0_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_run48.bind (run row1373Orientation.signs 3 0x64a996a5a865))).map Grid.toRows)
private def box1373_8_gram0_run56 : Option (Grid 12) := box1373_8_gram0_run56Rows.map Grid.ofRows
private theorem box1373_8_gram0_run56_eq : (box1373_8_gram0_run48.bind (run row1373Orientation.signs 3 0x64a996a5a865)) = box1373_8_gram0_run56 := by decide +kernel

private theorem box1373_8_gram0_run : box1373_8_start.bind (run row1373Orientation.signs 59 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184a49391436582a3729381843131804270) = box1373_8_gram0_run56 :=
  run_from_eq row1373Orientation.signs 8 51 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184a49391436582a3729381843131804270 box1373_8_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 43 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184 box1373_8_gram0_run8_eq (run_from_eq row1373Orientation.signs 8 35 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865 box1373_8_gram0_run16_eq (run_from_eq row1373Orientation.signs 8 27 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081 box1373_8_gram0_run24_eq (run_from_eq row1373Orientation.signs 8 19 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a194 box1373_8_gram0_run32_eq (run_from_eq row1373Orientation.signs 8 11 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8 box1373_8_gram0_run40_eq (run_from_eq row1373Orientation.signs 8 3 0x64a996a5a865a2658265a194918460839143a182a481 box1373_8_gram0_run48_eq (box1373_8_gram0_run56_eq)))))))

private def box1373_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram0_run56 0 0 0 5 (112995394090635) false).map Grid.toRows)
private def box1373_8_gram0_left : Option (Grid 12) := box1373_8_gram0_leftRows.map Grid.ofRows
private theorem box1373_8_gram0_left_eq : splitChild? row1373Orientation.signs box1373_8_gram0_run56 0 0 0 5 (112995394090635) false = box1373_8_gram0_left := by decide +kernel

private def box1373_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram0_run56 0 0 0 5 (112995394090635) true).map Grid.toRows)
private def box1373_8_gram0_right : Option (Grid 12) := box1373_8_gram0_rightRows.map Grid.ofRows
private theorem box1373_8_gram0_right_eq : splitChild? row1373Orientation.signs box1373_8_gram0_run56 0 0 0 5 (112995394090635) true = box1373_8_gram0_right := by decide +kernel

private def box1373_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_left.bind (run row1373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box1373_8_gram1_run0 : Option (Grid 12) := box1373_8_gram1_run0Rows.map Grid.ofRows
private theorem box1373_8_gram1_run0_eq : (box1373_8_gram0_left.bind (run row1373Orientation.signs 1 0x2150)) = box1373_8_gram1_run0 := by decide +kernel

private theorem box1373_8_gram1_run : box1373_8_gram0_left.bind (run row1373Orientation.signs 1 0x2150) = box1373_8_gram1_run0 :=
  box1373_8_gram1_run0_eq

private def box1373_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram1_run0 0 0 3 5 (-121797692844496) false).map Grid.toRows)
private def box1373_8_gram1_left : Option (Grid 12) := box1373_8_gram1_leftRows.map Grid.ofRows
private theorem box1373_8_gram1_left_eq : splitChild? row1373Orientation.signs box1373_8_gram1_run0 0 0 3 5 (-121797692844496) false = box1373_8_gram1_left := by decide +kernel

private def box1373_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram1_run0 0 0 3 5 (-121797692844496) true).map Grid.toRows)
private def box1373_8_gram1_right : Option (Grid 12) := box1373_8_gram1_rightRows.map Grid.ofRows
private theorem box1373_8_gram1_right_eq : splitChild? row1373Orientation.signs box1373_8_gram1_run0 0 0 3 5 (-121797692844496) true = box1373_8_gram1_right := by decide +kernel

private def box1373_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram1_left.bind (run row1373Orientation.signs 8 0x64a77685875376435361a451645154316120a1653165a16360535361653164306120a36561536053))).map Grid.toRows)
private def box1373_8_gram2_run0 : Option (Grid 12) := box1373_8_gram2_run0Rows.map Grid.ofRows
private theorem box1373_8_gram2_run0_eq : (box1373_8_gram1_left.bind (run row1373Orientation.signs 8 0x64a77685875376435361a451645154316120a1653165a16360535361653164306120a36561536053)) = box1373_8_gram2_run0 := by decide +kernel

private def box1373_8_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram2_run0.bind (run row1373Orientation.signs 8 0x64a77685875376435361a451645154316120a1653165a163))).map Grid.toRows)
private def box1373_8_gram2_run8 : Option (Grid 12) := box1373_8_gram2_run8Rows.map Grid.ofRows
private theorem box1373_8_gram2_run8_eq : (box1373_8_gram2_run0.bind (run row1373Orientation.signs 8 0x64a77685875376435361a451645154316120a1653165a163)) = box1373_8_gram2_run8 := by decide +kernel

private def box1373_8_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram2_run8.bind (run row1373Orientation.signs 4 0x64a7768587537643))).map Grid.toRows)
private def box1373_8_gram2_run16 : Option (Grid 12) := box1373_8_gram2_run16Rows.map Grid.ofRows
private theorem box1373_8_gram2_run16_eq : (box1373_8_gram2_run8.bind (run row1373Orientation.signs 4 0x64a7768587537643)) = box1373_8_gram2_run16 := by decide +kernel

private theorem box1373_8_gram2_run : box1373_8_gram1_left.bind (run row1373Orientation.signs 20 0x64a77685875376435361a451645154316120a1653165a16360535361653164306120a36561536053) = box1373_8_gram2_run16 :=
  run_from_eq row1373Orientation.signs 8 12 0x64a77685875376435361a451645154316120a1653165a16360535361653164306120a36561536053 box1373_8_gram2_run0_eq (run_from_eq row1373Orientation.signs 8 4 0x64a77685875376435361a451645154316120a1653165a163 box1373_8_gram2_run8_eq (box1373_8_gram2_run16_eq))

private def box1373_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram2_run16 0 0 0 5 (67613214244363) false).map Grid.toRows)
private def box1373_8_gram2_left : Option (Grid 12) := box1373_8_gram2_leftRows.map Grid.ofRows
private theorem box1373_8_gram2_left_eq : splitChild? row1373Orientation.signs box1373_8_gram2_run16 0 0 0 5 (67613214244363) false = box1373_8_gram2_left := by decide +kernel

private def box1373_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram2_run16 0 0 0 5 (67613214244363) true).map Grid.toRows)
private def box1373_8_gram2_right : Option (Grid 12) := box1373_8_gram2_rightRows.map Grid.ofRows
private theorem box1373_8_gram2_right_eq : splitChild? row1373Orientation.signs box1373_8_gram2_run16 0 0 0 5 (67613214244363) true = box1373_8_gram2_right := by decide +kernel

private def box1373_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram2_left.bind (run row1373Orientation.signs 8 0xa05454a3a063a4535461a3615361612064a85486a865a1653165a1946053a381653150212150))).map Grid.toRows)
private def box1373_8_gram3_run0 : Option (Grid 12) := box1373_8_gram3_run0Rows.map Grid.ofRows
private theorem box1373_8_gram3_run0_eq : (box1373_8_gram2_left.bind (run row1373Orientation.signs 8 0xa05454a3a063a4535461a3615361612064a85486a865a1653165a1946053a381653150212150)) = box1373_8_gram3_run0 := by decide +kernel

private def box1373_8_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram3_run0.bind (run row1373Orientation.signs 8 0xa05454a3a063a4535461a3615361612064a85486a865))).map Grid.toRows)
private def box1373_8_gram3_run8 : Option (Grid 12) := box1373_8_gram3_run8Rows.map Grid.ofRows
private theorem box1373_8_gram3_run8_eq : (box1373_8_gram3_run0.bind (run row1373Orientation.signs 8 0xa05454a3a063a4535461a3615361612064a85486a865)) = box1373_8_gram3_run8 := by decide +kernel

private def box1373_8_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram3_run8.bind (run row1373Orientation.signs 3 0xa05454a3a063))).map Grid.toRows)
private def box1373_8_gram3_run16 : Option (Grid 12) := box1373_8_gram3_run16Rows.map Grid.ofRows
private theorem box1373_8_gram3_run16_eq : (box1373_8_gram3_run8.bind (run row1373Orientation.signs 3 0xa05454a3a063)) = box1373_8_gram3_run16 := by decide +kernel

private theorem box1373_8_gram3_run : box1373_8_gram2_left.bind (run row1373Orientation.signs 19 0xa05454a3a063a4535461a3615361612064a85486a865a1653165a1946053a381653150212150) = box1373_8_gram3_run16 :=
  run_from_eq row1373Orientation.signs 8 11 0xa05454a3a063a4535461a3615361612064a85486a865a1653165a1946053a381653150212150 box1373_8_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 3 0xa05454a3a063a4535461a3615361612064a85486a865 box1373_8_gram3_run8_eq (box1373_8_gram3_run16_eq))

def box1373_8_gram3 : Tree 12 := .close 19 0xa05454a3a063a4535461a3615361612064a85486a865a1653165a1946053a381653150212150
private theorem box1373_8_gram3_checked : box1373_8_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_8_gram3_run (by decide +kernel)

private def box1373_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram2_right.bind (run row1373Orientation.signs 8 0xa5435461a361536131606120541064a843a740a7a865a0636053a3816531))).map Grid.toRows)
private def box1373_8_gram4_run0 : Option (Grid 12) := box1373_8_gram4_run0Rows.map Grid.ofRows
private theorem box1373_8_gram4_run0_eq : (box1373_8_gram2_right.bind (run row1373Orientation.signs 8 0xa5435461a361536131606120541064a843a740a7a865a0636053a3816531)) = box1373_8_gram4_run0 := by decide +kernel

private def box1373_8_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram4_run0.bind (run row1373Orientation.signs 7 0xa5435461a3615361316061205410))).map Grid.toRows)
private def box1373_8_gram4_run8 : Option (Grid 12) := box1373_8_gram4_run8Rows.map Grid.ofRows
private theorem box1373_8_gram4_run8_eq : (box1373_8_gram4_run0.bind (run row1373Orientation.signs 7 0xa5435461a3615361316061205410)) = box1373_8_gram4_run8 := by decide +kernel

private theorem box1373_8_gram4_run : box1373_8_gram2_right.bind (run row1373Orientation.signs 15 0xa5435461a361536131606120541064a843a740a7a865a0636053a3816531) = box1373_8_gram4_run8 :=
  run_from_eq row1373Orientation.signs 8 7 0xa5435461a361536131606120541064a843a740a7a865a0636053a3816531 box1373_8_gram4_run0_eq (box1373_8_gram4_run8_eq)

def box1373_8_gram4 : Tree 12 := .close 15 0xa5435461a361536131606120541064a843a740a7a865a0636053a3816531
private theorem box1373_8_gram4_checked : box1373_8_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box1373_8_gram4_run (by decide +kernel)

def box1373_8_gram2 : Tree 12 := .split 20 0x64a77685875376435361a451645154316120a1653165a16360535361653164306120a36561536053 0 5 (67613214244363) box1373_8_gram3 box1373_8_gram4
private theorem box1373_8_gram2_checked : box1373_8_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_8_gram2_run box1373_8_gram2_left_eq box1373_8_gram2_right_eq box1373_8_gram3_checked box1373_8_gram4_checked

private def box1373_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram1_right.bind (run row1373Orientation.signs 8 0xa182a281643076a882a5a1945384a0848753a453a281a375a194a3855483a481))).map Grid.toRows)
private def box1373_8_gram5_run0 : Option (Grid 12) := box1373_8_gram5_run0Rows.map Grid.ofRows
private theorem box1373_8_gram5_run0_eq : (box1373_8_gram1_right.bind (run row1373Orientation.signs 8 0xa182a281643076a882a5a1945384a0848753a453a281a375a194a3855483a481)) = box1373_8_gram5_run0 := by decide +kernel

private def box1373_8_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram5_run0.bind (run row1373Orientation.signs 8 0xa182a281643076a882a5a1945384a084))).map Grid.toRows)
private def box1373_8_gram5_run8 : Option (Grid 12) := box1373_8_gram5_run8Rows.map Grid.ofRows
private theorem box1373_8_gram5_run8_eq : (box1373_8_gram5_run0.bind (run row1373Orientation.signs 8 0xa182a281643076a882a5a1945384a084)) = box1373_8_gram5_run8 := by decide +kernel

private theorem box1373_8_gram5_run : box1373_8_gram1_right.bind (run row1373Orientation.signs 16 0xa182a281643076a882a5a1945384a0848753a453a281a375a194a3855483a481) = box1373_8_gram5_run8 :=
  run_from_eq row1373Orientation.signs 8 8 0xa182a281643076a882a5a1945384a0848753a453a281a375a194a3855483a481 box1373_8_gram5_run0_eq (box1373_8_gram5_run8_eq)

private def box1373_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram5_run8 0 0 0 5 (67613214244363) false).map Grid.toRows)
private def box1373_8_gram5_left : Option (Grid 12) := box1373_8_gram5_leftRows.map Grid.ofRows
private theorem box1373_8_gram5_left_eq : splitChild? row1373Orientation.signs box1373_8_gram5_run8 0 0 0 5 (67613214244363) false = box1373_8_gram5_left := by decide +kernel

private def box1373_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram5_run8 0 0 0 5 (67613214244363) true).map Grid.toRows)
private def box1373_8_gram5_right : Option (Grid 12) := box1373_8_gram5_rightRows.map Grid.ofRows
private theorem box1373_8_gram5_right_eq : splitChild? row1373Orientation.signs box1373_8_gram5_run8 0 0 0 5 (67613214244363) true = box1373_8_gram5_right := by decide +kernel

private def box1373_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram5_left.bind (run row1373Orientation.signs 6 0x502121505021215050212150))).map Grid.toRows)
private def box1373_8_gram6_run0 : Option (Grid 12) := box1373_8_gram6_run0Rows.map Grid.ofRows
private theorem box1373_8_gram6_run0_eq : (box1373_8_gram5_left.bind (run row1373Orientation.signs 6 0x502121505021215050212150)) = box1373_8_gram6_run0 := by decide +kernel

private theorem box1373_8_gram6_run : box1373_8_gram5_left.bind (run row1373Orientation.signs 6 0x502121505021215050212150) = box1373_8_gram6_run0 :=
  box1373_8_gram6_run0_eq

def box1373_8_gram6 : Tree 12 := .close 6 0x502121505021215050212150
private theorem box1373_8_gram6_checked : box1373_8_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box1373_8_gram6_run (by decide +kernel)

private def box1373_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram5_right.bind (run row1373Orientation.signs 8 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a782a580a5a1945384a453a05154702150))).map Grid.toRows)
private def box1373_8_gram7_run0 : Option (Grid 12) := box1373_8_gram7_run0Rows.map Grid.ofRows
private theorem box1373_8_gram7_run0_eq : (box1373_8_gram5_right.bind (run row1373Orientation.signs 8 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a782a580a5a1945384a453a05154702150)) = box1373_8_gram7_run0 := by decide +kernel

private def box1373_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram7_run0.bind (run row1373Orientation.signs 8 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a7))).map Grid.toRows)
private def box1373_8_gram7_run8 : Option (Grid 12) := box1373_8_gram7_run8Rows.map Grid.ofRows
private theorem box1373_8_gram7_run8_eq : (box1373_8_gram7_run0.bind (run row1373Orientation.signs 8 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a7)) = box1373_8_gram7_run8 := by decide +kernel

private def box1373_8_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram7_run8.bind (run row1373Orientation.signs 8 0x61a8a051a194a453a375538454704063))).map Grid.toRows)
private def box1373_8_gram7_run16 : Option (Grid 12) := box1373_8_gram7_run16Rows.map Grid.ofRows
private theorem box1373_8_gram7_run16_eq : (box1373_8_gram7_run8.bind (run row1373Orientation.signs 8 0x61a8a051a194a453a375538454704063)) = box1373_8_gram7_run16 := by decide +kernel

private theorem box1373_8_gram7_run : box1373_8_gram5_right.bind (run row1373Orientation.signs 24 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a782a580a5a1945384a453a05154702150) = box1373_8_gram7_run16 :=
  run_from_eq row1373Orientation.signs 8 16 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a782a580a5a1945384a453a05154702150 box1373_8_gram7_run0_eq (run_from_eq row1373Orientation.signs 8 8 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a7 box1373_8_gram7_run8_eq (box1373_8_gram7_run16_eq))

private def box1373_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram7_run16 0 0 3 5 (-84199617556150) false).map Grid.toRows)
private def box1373_8_gram7_left : Option (Grid 12) := box1373_8_gram7_leftRows.map Grid.ofRows
private theorem box1373_8_gram7_left_eq : splitChild? row1373Orientation.signs box1373_8_gram7_run16 0 0 3 5 (-84199617556150) false = box1373_8_gram7_left := by decide +kernel

private def box1373_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram7_run16 0 0 3 5 (-84199617556150) true).map Grid.toRows)
private def box1373_8_gram7_right : Option (Grid 12) := box1373_8_gram7_rightRows.map Grid.ofRows
private theorem box1373_8_gram7_right_eq : splitChild? row1373Orientation.signs box1373_8_gram7_run16 0 0 3 5 (-84199617556150) true = box1373_8_gram7_right := by decide +kernel

private def box1373_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram7_left.bind (run row1373Orientation.signs 8 0x4063804364515470406364515470406364515470406364515470406364515470406364515470406364515470612060a7a063406376a864a8a487a3658753))).map Grid.toRows)
private def box1373_8_gram8_run0 : Option (Grid 12) := box1373_8_gram8_run0Rows.map Grid.ofRows
private theorem box1373_8_gram8_run0_eq : (box1373_8_gram7_left.bind (run row1373Orientation.signs 8 0x4063804364515470406364515470406364515470406364515470406364515470406364515470406364515470612060a7a063406376a864a8a487a3658753)) = box1373_8_gram8_run0 := by decide +kernel

private def box1373_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram8_run0.bind (run row1373Orientation.signs 8 0x40638043645154704063645154704063645154704063645154704063645154704063645154704063645154706120))).map Grid.toRows)
private def box1373_8_gram8_run8 : Option (Grid 12) := box1373_8_gram8_run8Rows.map Grid.ofRows
private theorem box1373_8_gram8_run8_eq : (box1373_8_gram8_run0.bind (run row1373Orientation.signs 8 0x40638043645154704063645154704063645154704063645154704063645154704063645154704063645154706120)) = box1373_8_gram8_run8 := by decide +kernel

private def box1373_8_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram8_run8.bind (run row1373Orientation.signs 8 0x406380436451547040636451547040636451547040636451547040636451))).map Grid.toRows)
private def box1373_8_gram8_run16 : Option (Grid 12) := box1373_8_gram8_run16Rows.map Grid.ofRows
private theorem box1373_8_gram8_run16_eq : (box1373_8_gram8_run8.bind (run row1373Orientation.signs 8 0x406380436451547040636451547040636451547040636451547040636451)) = box1373_8_gram8_run16 := by decide +kernel

private def box1373_8_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram8_run16.bind (run row1373Orientation.signs 7 0x4063804364515470406364515470))).map Grid.toRows)
private def box1373_8_gram8_run24 : Option (Grid 12) := box1373_8_gram8_run24Rows.map Grid.ofRows
private theorem box1373_8_gram8_run24_eq : (box1373_8_gram8_run16.bind (run row1373Orientation.signs 7 0x4063804364515470406364515470)) = box1373_8_gram8_run24 := by decide +kernel

private theorem box1373_8_gram8_run : box1373_8_gram7_left.bind (run row1373Orientation.signs 31 0x4063804364515470406364515470406364515470406364515470406364515470406364515470406364515470612060a7a063406376a864a8a487a3658753) = box1373_8_gram8_run24 :=
  run_from_eq row1373Orientation.signs 8 23 0x4063804364515470406364515470406364515470406364515470406364515470406364515470406364515470612060a7a063406376a864a8a487a3658753 box1373_8_gram8_run0_eq (run_from_eq row1373Orientation.signs 8 15 0x40638043645154704063645154704063645154704063645154704063645154704063645154704063645154706120 box1373_8_gram8_run8_eq (run_from_eq row1373Orientation.signs 8 7 0x406380436451547040636451547040636451547040636451547040636451 box1373_8_gram8_run16_eq (box1373_8_gram8_run24_eq)))

private def box1373_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram8_run24 0 0 0 5 (90304304167499) false).map Grid.toRows)
private def box1373_8_gram8_left : Option (Grid 12) := box1373_8_gram8_leftRows.map Grid.ofRows
private theorem box1373_8_gram8_left_eq : splitChild? row1373Orientation.signs box1373_8_gram8_run24 0 0 0 5 (90304304167499) false = box1373_8_gram8_left := by decide +kernel

private def box1373_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram8_run24 0 0 0 5 (90304304167499) true).map Grid.toRows)
private def box1373_8_gram8_right : Option (Grid 12) := box1373_8_gram8_rightRows.map Grid.ofRows
private theorem box1373_8_gram8_right_eq : splitChild? row1373Orientation.signs box1373_8_gram8_run24 0 0 0 5 (90304304167499) true = box1373_8_gram8_right := by decide +kernel

private theorem box1373_8_gram9_run : box1373_8_gram8_left.bind (run row1373Orientation.signs 0 0x0) = box1373_8_gram8_left :=
  run_from_zero row1373Orientation.signs 0 box1373_8_gram8_left

private def box1373_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram8_left 0 0 3 5 (-102998655200323) false).map Grid.toRows)
private def box1373_8_gram9_left : Option (Grid 12) := box1373_8_gram9_leftRows.map Grid.ofRows
private theorem box1373_8_gram9_left_eq : splitChild? row1373Orientation.signs box1373_8_gram8_left 0 0 3 5 (-102998655200323) false = box1373_8_gram9_left := by decide +kernel

private def box1373_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_8_gram8_left 0 0 3 5 (-102998655200323) true).map Grid.toRows)
private def box1373_8_gram9_right : Option (Grid 12) := box1373_8_gram9_rightRows.map Grid.ofRows
private theorem box1373_8_gram9_right_eq : splitChild? row1373Orientation.signs box1373_8_gram8_left 0 0 3 5 (-102998655200323) true = box1373_8_gram9_right := by decide +kernel

private def box1373_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram9_left.bind (run row1373Orientation.signs 8 0x31a6a174a354a3815461a15071506120541064a840a7a487a0868175a065718471838673875361536053))).map Grid.toRows)
private def box1373_8_gram10_run0 : Option (Grid 12) := box1373_8_gram10_run0Rows.map Grid.ofRows
private theorem box1373_8_gram10_run0_eq : (box1373_8_gram9_left.bind (run row1373Orientation.signs 8 0x31a6a174a354a3815461a15071506120541064a840a7a487a0868175a065718471838673875361536053)) = box1373_8_gram10_run0 := by decide +kernel

private def box1373_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram10_run0.bind (run row1373Orientation.signs 8 0x31a6a174a354a3815461a15071506120541064a840a7a487a086))).map Grid.toRows)
private def box1373_8_gram10_run8 : Option (Grid 12) := box1373_8_gram10_run8Rows.map Grid.ofRows
private theorem box1373_8_gram10_run8_eq : (box1373_8_gram10_run0.bind (run row1373Orientation.signs 8 0x31a6a174a354a3815461a15071506120541064a840a7a487a086)) = box1373_8_gram10_run8 := by decide +kernel

private def box1373_8_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram10_run8.bind (run row1373Orientation.signs 5 0x31a6a174a354a3815461))).map Grid.toRows)
private def box1373_8_gram10_run16 : Option (Grid 12) := box1373_8_gram10_run16Rows.map Grid.ofRows
private theorem box1373_8_gram10_run16_eq : (box1373_8_gram10_run8.bind (run row1373Orientation.signs 5 0x31a6a174a354a3815461)) = box1373_8_gram10_run16 := by decide +kernel

private theorem box1373_8_gram10_run : box1373_8_gram9_left.bind (run row1373Orientation.signs 21 0x31a6a174a354a3815461a15071506120541064a840a7a487a0868175a065718471838673875361536053) = box1373_8_gram10_run16 :=
  run_from_eq row1373Orientation.signs 8 13 0x31a6a174a354a3815461a15071506120541064a840a7a487a0868175a065718471838673875361536053 box1373_8_gram10_run0_eq (run_from_eq row1373Orientation.signs 8 5 0x31a6a174a354a3815461a15071506120541064a840a7a487a086 box1373_8_gram10_run8_eq (box1373_8_gram10_run16_eq))

def box1373_8_gram10 : Tree 12 := .close 21 0x31a6a174a354a3815461a15071506120541064a840a7a487a0868175a065718471838673875361536053
private theorem box1373_8_gram10_checked : box1373_8_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box1373_8_gram10_run (by decide +kernel)

private def box1373_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753))).map Grid.toRows)
private def box1373_8_gram11_run0 : Option (Grid 12) := box1373_8_gram11_run0Rows.map Grid.ofRows
private theorem box1373_8_gram11_run0_eq : (box1373_8_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753)) = box1373_8_gram11_run0 := by decide +kernel

private theorem box1373_8_gram11_run : box1373_8_gram9_right.bind (run row1373Orientation.signs 2 0xa4878753) = box1373_8_gram11_run0 :=
  box1373_8_gram11_run0_eq

def box1373_8_gram11 : Tree 12 := .close 2 0xa4878753
private theorem box1373_8_gram11_checked : box1373_8_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box1373_8_gram11_run (by decide +kernel)

def box1373_8_gram9 : Tree 12 := .split 0 0x0 3 5 (-102998655200323) box1373_8_gram10 box1373_8_gram11
private theorem box1373_8_gram9_checked : box1373_8_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box1373_8_gram9_run box1373_8_gram9_left_eq box1373_8_gram9_right_eq box1373_8_gram10_checked box1373_8_gram11_checked

private def box1373_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram8_right.bind (run row1373Orientation.signs 8 0x50a6a08680a5a07440636043645140515470))).map Grid.toRows)
private def box1373_8_gram12_run0 : Option (Grid 12) := box1373_8_gram12_run0Rows.map Grid.ofRows
private theorem box1373_8_gram12_run0_eq : (box1373_8_gram8_right.bind (run row1373Orientation.signs 8 0x50a6a08680a5a07440636043645140515470)) = box1373_8_gram12_run0 := by decide +kernel

private def box1373_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram12_run0.bind (run row1373Orientation.signs 1 0x50a6))).map Grid.toRows)
private def box1373_8_gram12_run8 : Option (Grid 12) := box1373_8_gram12_run8Rows.map Grid.ofRows
private theorem box1373_8_gram12_run8_eq : (box1373_8_gram12_run0.bind (run row1373Orientation.signs 1 0x50a6)) = box1373_8_gram12_run8 := by decide +kernel

private theorem box1373_8_gram12_run : box1373_8_gram8_right.bind (run row1373Orientation.signs 9 0x50a6a08680a5a07440636043645140515470) = box1373_8_gram12_run8 :=
  run_from_eq row1373Orientation.signs 8 1 0x50a6a08680a5a07440636043645140515470 box1373_8_gram12_run0_eq (box1373_8_gram12_run8_eq)

def box1373_8_gram12 : Tree 12 := .close 9 0x50a6a08680a5a07440636043645140515470
private theorem box1373_8_gram12_checked : box1373_8_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box1373_8_gram12_run (by decide +kernel)

def box1373_8_gram8 : Tree 12 := .split 31 0x4063804364515470406364515470406364515470406364515470406364515470406364515470406364515470612060a7a063406376a864a8a487a3658753 0 5 (90304304167499) box1373_8_gram9 box1373_8_gram12
private theorem box1373_8_gram8_checked : box1373_8_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box1373_8_gram8_run box1373_8_gram8_left_eq box1373_8_gram8_right_eq box1373_8_gram9_checked box1373_8_gram12_checked

private def box1373_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram7_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_8_gram13_run0 : Option (Grid 12) := box1373_8_gram13_run0Rows.map Grid.ofRows
private theorem box1373_8_gram13_run0_eq : (box1373_8_gram7_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_8_gram13_run0 := by decide +kernel

private theorem box1373_8_gram13_run : box1373_8_gram7_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_8_gram13_run0 :=
  box1373_8_gram13_run0_eq

def box1373_8_gram13 : Tree 12 := .close 2 0x80748753
private theorem box1373_8_gram13_checked : box1373_8_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box1373_8_gram13_run (by decide +kernel)

def box1373_8_gram7 : Tree 12 := .split 24 0x61a8a051a194a453a375538454704063a182a281648082a560846153a28164a782a580a5a1945384a453a05154702150 3 5 (-84199617556150) box1373_8_gram8 box1373_8_gram13
private theorem box1373_8_gram7_checked : box1373_8_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box1373_8_gram7_run box1373_8_gram7_left_eq box1373_8_gram7_right_eq box1373_8_gram8_checked box1373_8_gram13_checked

def box1373_8_gram5 : Tree 12 := .split 16 0xa182a281643076a882a5a1945384a0848753a453a281a375a194a3855483a481 0 5 (67613214244363) box1373_8_gram6 box1373_8_gram7
private theorem box1373_8_gram5_checked : box1373_8_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_8_gram5_run box1373_8_gram5_left_eq box1373_8_gram5_right_eq box1373_8_gram6_checked box1373_8_gram7_checked

def box1373_8_gram1 : Tree 12 := .split 1 0x2150 3 5 (-121797692844496) box1373_8_gram2 box1373_8_gram5
private theorem box1373_8_gram1_checked : box1373_8_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_8_gram1_run box1373_8_gram1_left_eq box1373_8_gram1_right_eq box1373_8_gram2_checked box1373_8_gram5_checked

private def box1373_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram0_right.bind (run row1373Orientation.signs 8 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052a481a051805140515041547087506430))).map Grid.toRows)
private def box1373_8_gram14_run0 : Option (Grid 12) := box1373_8_gram14_run0Rows.map Grid.ofRows
private theorem box1373_8_gram14_run0_eq : (box1373_8_gram0_right.bind (run row1373Orientation.signs 8 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052a481a051805140515041547087506430)) = box1373_8_gram14_run0 := by decide +kernel

private def box1373_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram14_run0.bind (run row1373Orientation.signs 8 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052))).map Grid.toRows)
private def box1373_8_gram14_run8 : Option (Grid 12) := box1373_8_gram14_run8Rows.map Grid.ofRows
private theorem box1373_8_gram14_run8_eq : (box1373_8_gram14_run0.bind (run row1373Orientation.signs 8 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052)) = box1373_8_gram14_run8 := by decide +kernel

private def box1373_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram14_run8.bind (run row1373Orientation.signs 8 0xa062a28121508240421042a821a860a850a8))).map Grid.toRows)
private def box1373_8_gram14_run16 : Option (Grid 12) := box1373_8_gram14_run16Rows.map Grid.ofRows
private theorem box1373_8_gram14_run16_eq : (box1373_8_gram14_run8.bind (run row1373Orientation.signs 8 0xa062a28121508240421042a821a860a850a8)) = box1373_8_gram14_run16 := by decide +kernel

private def box1373_8_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_8_gram14_run16.bind (run row1373Orientation.signs 1 0xa062))).map Grid.toRows)
private def box1373_8_gram14_run24 : Option (Grid 12) := box1373_8_gram14_run24Rows.map Grid.ofRows
private theorem box1373_8_gram14_run24_eq : (box1373_8_gram14_run16.bind (run row1373Orientation.signs 1 0xa062)) = box1373_8_gram14_run24 := by decide +kernel

private theorem box1373_8_gram14_run : box1373_8_gram0_right.bind (run row1373Orientation.signs 25 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052a481a051805140515041547087506430) = box1373_8_gram14_run24 :=
  run_from_eq row1373Orientation.signs 8 17 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052a481a051805140515041547087506430 box1373_8_gram14_run0_eq (run_from_eq row1373Orientation.signs 8 9 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052 box1373_8_gram14_run8_eq (run_from_eq row1373Orientation.signs 8 1 0xa062a28121508240421042a821a860a850a8 box1373_8_gram14_run16_eq (box1373_8_gram14_run24_eq)))

def box1373_8_gram14 : Tree 12 := .close 25 0xa062a28121508240421042a821a860a850a8a48780a680a5a1946084a074a0626052a481a051805140515041547087506430
private theorem box1373_8_gram14_checked : box1373_8_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_8_gram14_run (by decide +kernel)

def box1373_8_gram0 : Tree 12 := .split 59 0x64a996a5a865a2658265a194918460839143a182a4819381408184318031403196a865a821a8a4989586a28696a5a865a2658265a1949184318491438043a182a07293814081843165a8958696a582a5a1952185a865a265826595a865a89586a286a8653184a49391436582a3729381843131804270 0 5 (112995394090635) box1373_8_gram1 box1373_8_gram14
private theorem box1373_8_gram0_checked : box1373_8_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_8_start = true :=
  Tree.checkToFrom_split_eq box1373_8_gram0_run box1373_8_gram0_left_eq box1373_8_gram0_right_eq box1373_8_gram1_checked box1373_8_gram14_checked

def box1373_8 : CoherenceTree 12 := .box box1373_8_gram0

theorem box1373_8_checked : box1373_8.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box1373_8_gram0)
    box1373_8_start_eq box1373_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
