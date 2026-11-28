module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box1373_10_start : Option (Grid 12) := box1373_10_startRows.map Grid.ofRows
private theorem box1373_10_start_eq : (some (angleStart row1373Pattern row1373Cuts (207482242207841, 207851678114774))) = box1373_10_start := by decide +kernel

private def box1373_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_start.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a8653184648361839143804365829381408184313180))).map Grid.toRows)
private def box1373_10_gram0_run0 : Option (Grid 12) := box1373_10_gram0_run0Rows.map Grid.ofRows
private theorem box1373_10_gram0_run0_eq : (box1373_10_start.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a8653184648361839143804365829381408184313180)) = box1373_10_gram0_run0 := by decide +kernel

private def box1373_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run0.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a86531846483))).map Grid.toRows)
private def box1373_10_gram0_run8 : Option (Grid 12) := box1373_10_gram0_run8Rows.map Grid.ofRows
private theorem box1373_10_gram0_run8_eq : (box1373_10_gram0_run0.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a86531846483)) = box1373_10_gram0_run8 := by decide +kernel

private def box1373_10_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run8.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a0729381))).map Grid.toRows)
private def box1373_10_gram0_run16 : Option (Grid 12) := box1373_10_gram0_run16Rows.map Grid.ofRows
private theorem box1373_10_gram0_run16_eq : (box1373_10_gram0_run8.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a0729381)) = box1373_10_gram0_run16 := by decide +kernel

private def box1373_10_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run16.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a498))).map Grid.toRows)
private def box1373_10_gram0_run24 : Option (Grid 12) := box1373_10_gram0_run24Rows.map Grid.ofRows
private theorem box1373_10_gram0_run24_eq : (box1373_10_gram0_run16.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a498)) = box1373_10_gram0_run24 := by decide +kernel

private def box1373_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run24.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865))).map Grid.toRows)
private def box1373_10_gram0_run32 : Option (Grid 12) := box1373_10_gram0_run32Rows.map Grid.ofRows
private theorem box1373_10_gram0_run32_eq : (box1373_10_gram0_run24.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865)) = box1373_10_gram0_run32 := by decide +kernel

private def box1373_10_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run32.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a2814081843180314031))).map Grid.toRows)
private def box1373_10_gram0_run40 : Option (Grid 12) := box1373_10_gram0_run40Rows.map Grid.ofRows
private theorem box1373_10_gram0_run40_eq : (box1373_10_gram0_run32.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a2814081843180314031)) = box1373_10_gram0_run40 := by decide +kernel

private def box1373_10_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run40.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a1949143))).map Grid.toRows)
private def box1373_10_gram0_run48 : Option (Grid 12) := box1373_10_gram0_run48Rows.map Grid.ofRows
private theorem box1373_10_gram0_run48_eq : (box1373_10_gram0_run40.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a1949143)) = box1373_10_gram0_run48 := by decide +kernel

private def box1373_10_gram0_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run48.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381))).map Grid.toRows)
private def box1373_10_gram0_run56 : Option (Grid 12) := box1373_10_gram0_run56Rows.map Grid.ofRows
private theorem box1373_10_gram0_run56_eq : (box1373_10_gram0_run48.bind (run row1373Orientation.signs 8 0x61a850a8a1949184a084608491438043a182a4819381)) = box1373_10_gram0_run56 := by decide +kernel

private def box1373_10_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_run56.bind (run row1373Orientation.signs 3 0x61a850a8a194))).map Grid.toRows)
private def box1373_10_gram0_run64 : Option (Grid 12) := box1373_10_gram0_run64Rows.map Grid.ofRows
private theorem box1373_10_gram0_run64_eq : (box1373_10_gram0_run56.bind (run row1373Orientation.signs 3 0x61a850a8a194)) = box1373_10_gram0_run64 := by decide +kernel

private theorem box1373_10_gram0_run : box1373_10_start.bind (run row1373Orientation.signs 67 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a8653184648361839143804365829381408184313180) = box1373_10_gram0_run64 :=
  run_from_eq row1373Orientation.signs 8 59 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a8653184648361839143804365829381408184313180 box1373_10_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 51 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a86531846483 box1373_10_gram0_run8_eq (run_from_eq row1373Orientation.signs 8 43 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a0729381 box1373_10_gram0_run16_eq (run_from_eq row1373Orientation.signs 8 35 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a498 box1373_10_gram0_run24_eq (run_from_eq row1373Orientation.signs 8 27 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865 box1373_10_gram0_run32_eq (run_from_eq row1373Orientation.signs 8 19 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a2814081843180314031 box1373_10_gram0_run40_eq (run_from_eq row1373Orientation.signs 8 11 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a1949143 box1373_10_gram0_run48_eq (run_from_eq row1373Orientation.signs 8 3 0x61a850a8a1949184a084608491438043a182a4819381 box1373_10_gram0_run56_eq (box1373_10_gram0_run64_eq))))))))

private def box1373_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram0_run64 0 0 0 5 (101575348071950) false).map Grid.toRows)
private def box1373_10_gram0_left : Option (Grid 12) := box1373_10_gram0_leftRows.map Grid.ofRows
private theorem box1373_10_gram0_left_eq : splitChild? row1373Orientation.signs box1373_10_gram0_run64 0 0 0 5 (101575348071950) false = box1373_10_gram0_left := by decide +kernel

private def box1373_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram0_run64 0 0 0 5 (101575348071950) true).map Grid.toRows)
private def box1373_10_gram0_right : Option (Grid 12) := box1373_10_gram0_rightRows.map Grid.ofRows
private theorem box1373_10_gram0_right_eq : splitChild? row1373Orientation.signs box1373_10_gram0_run64 0 0 0 5 (101575348071950) true = box1373_10_gram0_right := by decide +kernel

private def box1373_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_left.bind (run row1373Orientation.signs 5 0xa28182a5a381a2812150))).map Grid.toRows)
private def box1373_10_gram1_run0 : Option (Grid 12) := box1373_10_gram1_run0Rows.map Grid.ofRows
private theorem box1373_10_gram1_run0_eq : (box1373_10_gram0_left.bind (run row1373Orientation.signs 5 0xa28182a5a381a2812150)) = box1373_10_gram1_run0 := by decide +kernel

private theorem box1373_10_gram1_run : box1373_10_gram0_left.bind (run row1373Orientation.signs 5 0xa28182a5a381a2812150) = box1373_10_gram1_run0 :=
  box1373_10_gram1_run0_eq

private def box1373_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram1_run0 0 0 3 5 (-116858225405101) false).map Grid.toRows)
private def box1373_10_gram1_left : Option (Grid 12) := box1373_10_gram1_leftRows.map Grid.ofRows
private theorem box1373_10_gram1_left_eq : splitChild? row1373Orientation.signs box1373_10_gram1_run0 0 0 3 5 (-116858225405101) false = box1373_10_gram1_left := by decide +kernel

private def box1373_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram1_run0 0 0 3 5 (-116858225405101) true).map Grid.toRows)
private def box1373_10_gram1_right : Option (Grid 12) := box1373_10_gram1_rightRows.map Grid.ofRows
private theorem box1373_10_gram1_right_eq : splitChild? row1373Orientation.signs box1373_10_gram1_run0 0 0 3 5 (-116858225405101) true = box1373_10_gram1_right := by decide +kernel

private def box1373_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram1_left.bind (run row1373Orientation.signs 8 0xa16564a8a486548664516120a163605353616120a365615360535431))).map Grid.toRows)
private def box1373_10_gram2_run0 : Option (Grid 12) := box1373_10_gram2_run0Rows.map Grid.ofRows
private theorem box1373_10_gram2_run0_eq : (box1373_10_gram1_left.bind (run row1373Orientation.signs 8 0xa16564a8a486548664516120a163605353616120a365615360535431)) = box1373_10_gram2_run0 := by decide +kernel

private def box1373_10_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram2_run0.bind (run row1373Orientation.signs 6 0xa16564a8a486548664516120))).map Grid.toRows)
private def box1373_10_gram2_run8 : Option (Grid 12) := box1373_10_gram2_run8Rows.map Grid.ofRows
private theorem box1373_10_gram2_run8_eq : (box1373_10_gram2_run0.bind (run row1373Orientation.signs 6 0xa16564a8a486548664516120)) = box1373_10_gram2_run8 := by decide +kernel

private theorem box1373_10_gram2_run : box1373_10_gram1_left.bind (run row1373Orientation.signs 14 0xa16564a8a486548664516120a163605353616120a365615360535431) = box1373_10_gram2_run8 :=
  run_from_eq row1373Orientation.signs 8 6 0xa16564a8a486548664516120a163605353616120a365615360535431 box1373_10_gram2_run0_eq (box1373_10_gram2_run8_eq)

private def box1373_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram2_run8 0 0 0 5 (62990533468100) false).map Grid.toRows)
private def box1373_10_gram2_left : Option (Grid 12) := box1373_10_gram2_leftRows.map Grid.ofRows
private theorem box1373_10_gram2_left_eq : splitChild? row1373Orientation.signs box1373_10_gram2_run8 0 0 0 5 (62990533468100) false = box1373_10_gram2_left := by decide +kernel

private def box1373_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram2_run8 0 0 0 5 (62990533468100) true).map Grid.toRows)
private def box1373_10_gram2_right : Option (Grid 12) := box1373_10_gram2_rightRows.map Grid.ofRows
private theorem box1373_10_gram2_right_eq : splitChild? row1373Orientation.signs box1373_10_gram2_run8 0 0 0 5 (62990533468100) true = box1373_10_gram2_right := by decide +kernel

private def box1373_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram2_left.bind (run row1373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box1373_10_gram3_run0 : Option (Grid 12) := box1373_10_gram3_run0Rows.map Grid.ofRows
private theorem box1373_10_gram3_run0_eq : (box1373_10_gram2_left.bind (run row1373Orientation.signs 1 0x2150)) = box1373_10_gram3_run0 := by decide +kernel

private theorem box1373_10_gram3_run : box1373_10_gram2_left.bind (run row1373Orientation.signs 1 0x2150) = box1373_10_gram3_run0 :=
  box1373_10_gram3_run0_eq

def box1373_10_gram3 : Tree 12 := .close 1 0x2150
private theorem box1373_10_gram3_checked : box1373_10_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_10_gram3_run (by decide +kernel)

private def box1373_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram2_right.bind (run row1373Orientation.signs 6 0xa5435461a361536161206053))).map Grid.toRows)
private def box1373_10_gram4_run0 : Option (Grid 12) := box1373_10_gram4_run0Rows.map Grid.ofRows
private theorem box1373_10_gram4_run0_eq : (box1373_10_gram2_right.bind (run row1373Orientation.signs 6 0xa5435461a361536161206053)) = box1373_10_gram4_run0 := by decide +kernel

private theorem box1373_10_gram4_run : box1373_10_gram2_right.bind (run row1373Orientation.signs 6 0xa5435461a361536161206053) = box1373_10_gram4_run0 :=
  box1373_10_gram4_run0_eq

def box1373_10_gram4 : Tree 12 := .close 6 0xa5435461a361536161206053
private theorem box1373_10_gram4_checked : box1373_10_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box1373_10_gram4_run (by decide +kernel)

def box1373_10_gram2 : Tree 12 := .split 14 0xa16564a8a486548664516120a163605353616120a365615360535431 0 5 (62990533468100) box1373_10_gram3 box1373_10_gram4
private theorem box1373_10_gram2_checked : box1373_10_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_10_gram2_run box1373_10_gram2_left_eq box1373_10_gram2_right_eq box1373_10_gram3_checked box1373_10_gram4_checked

private def box1373_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram1_right.bind (run row1373Orientation.signs 8 0x8043406364806084a06276a864a8a4876084875364a8a487a3855384548354738753))).map Grid.toRows)
private def box1373_10_gram5_run0 : Option (Grid 12) := box1373_10_gram5_run0Rows.map Grid.ofRows
private theorem box1373_10_gram5_run0_eq : (box1373_10_gram1_right.bind (run row1373Orientation.signs 8 0x8043406364806084a06276a864a8a4876084875364a8a487a3855384548354738753)) = box1373_10_gram5_run0 := by decide +kernel

private def box1373_10_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram5_run0.bind (run row1373Orientation.signs 8 0x8043406364806084a06276a864a8a4876084))).map Grid.toRows)
private def box1373_10_gram5_run8 : Option (Grid 12) := box1373_10_gram5_run8Rows.map Grid.ofRows
private theorem box1373_10_gram5_run8_eq : (box1373_10_gram5_run0.bind (run row1373Orientation.signs 8 0x8043406364806084a06276a864a8a4876084)) = box1373_10_gram5_run8 := by decide +kernel

private def box1373_10_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram5_run8.bind (run row1373Orientation.signs 1 0x8043))).map Grid.toRows)
private def box1373_10_gram5_run16 : Option (Grid 12) := box1373_10_gram5_run16Rows.map Grid.ofRows
private theorem box1373_10_gram5_run16_eq : (box1373_10_gram5_run8.bind (run row1373Orientation.signs 1 0x8043)) = box1373_10_gram5_run16 := by decide +kernel

private theorem box1373_10_gram5_run : box1373_10_gram1_right.bind (run row1373Orientation.signs 17 0x8043406364806084a06276a864a8a4876084875364a8a487a3855384548354738753) = box1373_10_gram5_run16 :=
  run_from_eq row1373Orientation.signs 8 9 0x8043406364806084a06276a864a8a4876084875364a8a487a3855384548354738753 box1373_10_gram5_run0_eq (run_from_eq row1373Orientation.signs 8 1 0x8043406364806084a06276a864a8a4876084 box1373_10_gram5_run8_eq (box1373_10_gram5_run16_eq))

private def box1373_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram5_run16 0 0 0 5 (62990533468100) false).map Grid.toRows)
private def box1373_10_gram5_left : Option (Grid 12) := box1373_10_gram5_leftRows.map Grid.ofRows
private theorem box1373_10_gram5_left_eq : splitChild? row1373Orientation.signs box1373_10_gram5_run16 0 0 0 5 (62990533468100) false = box1373_10_gram5_left := by decide +kernel

private def box1373_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_10_gram5_run16 0 0 0 5 (62990533468100) true).map Grid.toRows)
private def box1373_10_gram5_right : Option (Grid 12) := box1373_10_gram5_rightRows.map Grid.ofRows
private theorem box1373_10_gram5_right_eq : splitChild? row1373Orientation.signs box1373_10_gram5_run16 0 0 0 5 (62990533468100) true = box1373_10_gram5_right := by decide +kernel

private def box1373_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram5_left.bind (run row1373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box1373_10_gram6_run0 : Option (Grid 12) := box1373_10_gram6_run0Rows.map Grid.ofRows
private theorem box1373_10_gram6_run0_eq : (box1373_10_gram5_left.bind (run row1373Orientation.signs 1 0x2150)) = box1373_10_gram6_run0 := by decide +kernel

private theorem box1373_10_gram6_run : box1373_10_gram5_left.bind (run row1373Orientation.signs 1 0x2150) = box1373_10_gram6_run0 :=
  box1373_10_gram6_run0_eq

def box1373_10_gram6 : Tree 12 := .close 1 0x2150
private theorem box1373_10_gram6_checked : box1373_10_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box1373_10_gram6_run (by decide +kernel)

private def box1373_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram5_right.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a354614364515470a150612060a740a7a0656084a051))).map Grid.toRows)
private def box1373_10_gram7_run0 : Option (Grid 12) := box1373_10_gram7_run0Rows.map Grid.ofRows
private theorem box1373_10_gram7_run0_eq : (box1373_10_gram5_right.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a354614364515470a150612060a740a7a0656084a051)) = box1373_10_gram7_run0 := by decide +kernel

private def box1373_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram7_run0.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a35461436451))).map Grid.toRows)
private def box1373_10_gram7_run8 : Option (Grid 12) := box1373_10_gram7_run8Rows.map Grid.ofRows
private theorem box1373_10_gram7_run8_eq : (box1373_10_gram7_run0.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a35461436451)) = box1373_10_gram7_run8 := by decide +kernel

private def box1373_10_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram7_run8.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753))).map Grid.toRows)
private def box1373_10_gram7_run16 : Option (Grid 12) := box1373_10_gram7_run16Rows.map Grid.ofRows
private theorem box1373_10_gram7_run16_eq : (box1373_10_gram7_run8.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753)) = box1373_10_gram7_run16 := by decide +kernel

private def box1373_10_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram7_run16.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a36165416120))).map Grid.toRows)
private def box1373_10_gram7_run24 : Option (Grid 12) := box1373_10_gram7_run24Rows.map Grid.ofRows
private theorem box1373_10_gram7_run24_eq : (box1373_10_gram7_run16.bind (run row1373Orientation.signs 8 0xa35454a3a453a5435461a36165416120)) = box1373_10_gram7_run24 := by decide +kernel

private theorem box1373_10_gram7_run : box1373_10_gram5_right.bind (run row1373Orientation.signs 32 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a354614364515470a150612060a740a7a0656084a051) = box1373_10_gram7_run24 :=
  run_from_eq row1373Orientation.signs 8 24 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a354614364515470a150612060a740a7a0656084a051 box1373_10_gram7_run0_eq (run_from_eq row1373Orientation.signs 8 16 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a35461436451 box1373_10_gram7_run8_eq (run_from_eq row1373Orientation.signs 8 8 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753 box1373_10_gram7_run16_eq (box1373_10_gram7_run24_eq)))

def box1373_10_gram7 : Tree 12 := .close 32 0xa35454a3a453a5435461a3616541612064a860a78475538476a354a3a0638753a361a05161a5a1655384a354614364515470a150612060a740a7a0656084a051
private theorem box1373_10_gram7_checked : box1373_10_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box1373_10_gram7_run (by decide +kernel)

def box1373_10_gram5 : Tree 12 := .split 17 0x8043406364806084a06276a864a8a4876084875364a8a487a3855384548354738753 0 5 (62990533468100) box1373_10_gram6 box1373_10_gram7
private theorem box1373_10_gram5_checked : box1373_10_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_10_gram5_run box1373_10_gram5_left_eq box1373_10_gram5_right_eq box1373_10_gram6_checked box1373_10_gram7_checked

def box1373_10_gram1 : Tree 12 := .split 5 0xa28182a5a381a2812150 3 5 (-116858225405101) box1373_10_gram2 box1373_10_gram5
private theorem box1373_10_gram1_checked : box1373_10_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_10_gram1_run box1373_10_gram1_left_eq box1373_10_gram1_right_eq box1373_10_gram2_checked box1373_10_gram5_checked

private def box1373_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_10_gram0_right.bind (run row1373Orientation.signs 8 0x80a6a08680a5a0626052a05160516120))).map Grid.toRows)
private def box1373_10_gram8_run0 : Option (Grid 12) := box1373_10_gram8_run0Rows.map Grid.ofRows
private theorem box1373_10_gram8_run0_eq : (box1373_10_gram0_right.bind (run row1373Orientation.signs 8 0x80a6a08680a5a0626052a05160516120)) = box1373_10_gram8_run0 := by decide +kernel

private theorem box1373_10_gram8_run : box1373_10_gram0_right.bind (run row1373Orientation.signs 8 0x80a6a08680a5a0626052a05160516120) = box1373_10_gram8_run0 :=
  box1373_10_gram8_run0_eq

def box1373_10_gram8 : Tree 12 := .close 8 0x80a6a08680a5a0626052a05160516120
private theorem box1373_10_gram8_checked : box1373_10_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_10_gram8_run (by decide +kernel)

def box1373_10_gram0 : Tree 12 := .split 67 0x61a850a8a1949184a084608491438043a182a4819381a281408182a5a865a2658265a19491438043a1829381a281408184318031403164a996a865a821a8a49896a582a5a865a2658265a19491843184914365a8a4989586a28682a5a195a8658043a07293814081843195a865a8a286a8653184648361839143804365829381408184313180 0 5 (101575348071950) box1373_10_gram1 box1373_10_gram8
private theorem box1373_10_gram0_checked : box1373_10_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_10_start = true :=
  Tree.checkToFrom_split_eq box1373_10_gram0_run box1373_10_gram0_left_eq box1373_10_gram0_right_eq box1373_10_gram1_checked box1373_10_gram8_checked

def box1373_10 : CoherenceTree 12 := .box box1373_10_gram0

theorem box1373_10_checked : box1373_10.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box1373_10_gram0)
    box1373_10_start_eq box1373_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
