module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6006 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6006_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6006Pattern row6006Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box6006_12_start : Option (Grid 12) := box6006_12_startRows.map Grid.ofRows
private theorem box6006_12_start_eq : (some (angleStart row6006Pattern row6006Cuts (208221114021707, 208590549928640))) = box6006_12_start := by decide +kernel

private def box6006_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_start.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387b3748374817487434371326121303210))).map Grid.toRows)
private def box6006_12_gram0_run0 : Option (Grid 12) := box6006_12_gram0_run0Rows.map Grid.ofRows
private theorem box6006_12_gram0_run0_eq : (box6006_12_start.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387b3748374817487434371326121303210)) = box6006_12_gram0_run0 := by decide +kernel

private def box6006_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram0_run0.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387))).map Grid.toRows)
private def box6006_12_gram0_run8 : Option (Grid 12) := box6006_12_gram0_run8Rows.map Grid.ofRows
private theorem box6006_12_gram0_run8_eq : (box6006_12_gram0_run0.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387)) = box6006_12_gram0_run8 := by decide +kernel

private def box6006_12_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram0_run8.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483))).map Grid.toRows)
private def box6006_12_gram0_run16 : Option (Grid 12) := box6006_12_gram0_run16Rows.map Grid.ofRows
private theorem box6006_12_gram0_run16_eq : (box6006_12_gram0_run8.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483)) = box6006_12_gram0_run16 := by decide +kernel

private def box6006_12_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram0_run16.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b374326121303210326121308143326140312130))).map Grid.toRows)
private def box6006_12_gram0_run24 : Option (Grid 12) := box6006_12_gram0_run24Rows.map Grid.ofRows
private theorem box6006_12_gram0_run24_eq : (box6006_12_gram0_run16.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b374326121303210326121308143326140312130)) = box6006_12_gram0_run24 := by decide +kernel

private def box6006_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram0_run24.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261))).map Grid.toRows)
private def box6006_12_gram0_run32 : Option (Grid 12) := box6006_12_gram0_run32Rows.map Grid.ofRows
private theorem box6006_12_gram0_run32_eq : (box6006_12_gram0_run24.bind (run row6006Orientation.signs 8 0x98433261932121303210326121303210b3743261)) = box6006_12_gram0_run32 := by decide +kernel

private def box6006_12_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram0_run32.bind (run row6006Orientation.signs 2 0x98433261))).map Grid.toRows)
private def box6006_12_gram0_run40 : Option (Grid 12) := box6006_12_gram0_run40Rows.map Grid.ofRows
private theorem box6006_12_gram0_run40_eq : (box6006_12_gram0_run32.bind (run row6006Orientation.signs 2 0x98433261)) = box6006_12_gram0_run40 := by decide +kernel

private theorem box6006_12_gram0_run : box6006_12_start.bind (run row6006Orientation.signs 42 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387b3748374817487434371326121303210) = box6006_12_gram0_run40 :=
  run_from_eq row6006Orientation.signs 8 34 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387b3748374817487434371326121303210 box6006_12_gram0_run0_eq (run_from_eq row6006Orientation.signs 8 26 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387 box6006_12_gram0_run8_eq (run_from_eq row6006Orientation.signs 8 18 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483 box6006_12_gram0_run16_eq (run_from_eq row6006Orientation.signs 8 10 0x98433261932121303210326121303210b374326121303210326121308143326140312130 box6006_12_gram0_run24_eq (run_from_eq row6006Orientation.signs 8 2 0x98433261932121303210326121303210b3743261 box6006_12_gram0_run32_eq (box6006_12_gram0_run40_eq)))))

private def box6006_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram0_run40 0 0 3 9 (-140787143291650) false).map Grid.toRows)
private def box6006_12_gram0_left : Option (Grid 12) := box6006_12_gram0_leftRows.map Grid.ofRows
private theorem box6006_12_gram0_left_eq : splitChild? row6006Orientation.signs box6006_12_gram0_run40 0 0 3 9 (-140787143291650) false = box6006_12_gram0_left := by decide +kernel

private def box6006_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram0_run40 0 0 3 9 (-140787143291650) true).map Grid.toRows)
private def box6006_12_gram0_right : Option (Grid 12) := box6006_12_gram0_rightRows.map Grid.ofRows
private theorem box6006_12_gram0_right_eq : splitChild? row6006Orientation.signs box6006_12_gram0_run40 0 0 3 9 (-140787143291650) true = box6006_12_gram0_right := by decide +kernel

private def box6006_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram0_left.bind (run row6006Orientation.signs 2 0x98437230))).map Grid.toRows)
private def box6006_12_gram1_run0 : Option (Grid 12) := box6006_12_gram1_run0Rows.map Grid.ofRows
private theorem box6006_12_gram1_run0_eq : (box6006_12_gram0_left.bind (run row6006Orientation.signs 2 0x98437230)) = box6006_12_gram1_run0 := by decide +kernel

private theorem box6006_12_gram1_run : box6006_12_gram0_left.bind (run row6006Orientation.signs 2 0x98437230) = box6006_12_gram1_run0 :=
  box6006_12_gram1_run0_eq

private def box6006_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram1_run0 0 0 3 9 (-173208850075503) false).map Grid.toRows)
private def box6006_12_gram1_left : Option (Grid 12) := box6006_12_gram1_leftRows.map Grid.ofRows
private theorem box6006_12_gram1_left_eq : splitChild? row6006Orientation.signs box6006_12_gram1_run0 0 0 3 9 (-173208850075503) false = box6006_12_gram1_left := by decide +kernel

private def box6006_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram1_run0 0 0 3 9 (-173208850075503) true).map Grid.toRows)
private def box6006_12_gram1_right : Option (Grid 12) := box6006_12_gram1_rightRows.map Grid.ofRows
private theorem box6006_12_gram1_right_eq : splitChild? row6006Orientation.signs box6006_12_gram1_run0 0 0 3 9 (-173208850075503) true = box6006_12_gram1_right := by decide +kernel

private def box6006_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram1_left.bind (run row6006Orientation.signs 1 0x9031))).map Grid.toRows)
private def box6006_12_gram2_run0 : Option (Grid 12) := box6006_12_gram2_run0Rows.map Grid.ofRows
private theorem box6006_12_gram2_run0_eq : (box6006_12_gram1_left.bind (run row6006Orientation.signs 1 0x9031)) = box6006_12_gram2_run0 := by decide +kernel

private theorem box6006_12_gram2_run : box6006_12_gram1_left.bind (run row6006Orientation.signs 1 0x9031) = box6006_12_gram2_run0 :=
  box6006_12_gram2_run0_eq

def box6006_12_gram2 : Tree 12 := .close 1 0x9031
private theorem box6006_12_gram2_checked : box6006_12_gram2.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box6006_12_gram2_run (by decide +kernel)

private def box6006_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram1_right.bind (run row6006Orientation.signs 8 0x213032969286a38440838062603282919873814383969286a8947483987382638396))).map Grid.toRows)
private def box6006_12_gram3_run0 : Option (Grid 12) := box6006_12_gram3_run0Rows.map Grid.ofRows
private theorem box6006_12_gram3_run0_eq : (box6006_12_gram1_right.bind (run row6006Orientation.signs 8 0x213032969286a38440838062603282919873814383969286a8947483987382638396)) = box6006_12_gram3_run0 := by decide +kernel

private def box6006_12_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram3_run0.bind (run row6006Orientation.signs 8 0x213032969286a38440838062603282919873))).map Grid.toRows)
private def box6006_12_gram3_run8 : Option (Grid 12) := box6006_12_gram3_run8Rows.map Grid.ofRows
private theorem box6006_12_gram3_run8_eq : (box6006_12_gram3_run0.bind (run row6006Orientation.signs 8 0x213032969286a38440838062603282919873)) = box6006_12_gram3_run8 := by decide +kernel

private def box6006_12_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram3_run8.bind (run row6006Orientation.signs 1 0x2130))).map Grid.toRows)
private def box6006_12_gram3_run16 : Option (Grid 12) := box6006_12_gram3_run16Rows.map Grid.ofRows
private theorem box6006_12_gram3_run16_eq : (box6006_12_gram3_run8.bind (run row6006Orientation.signs 1 0x2130)) = box6006_12_gram3_run16 := by decide +kernel

private theorem box6006_12_gram3_run : box6006_12_gram1_right.bind (run row6006Orientation.signs 17 0x213032969286a38440838062603282919873814383969286a8947483987382638396) = box6006_12_gram3_run16 :=
  run_from_eq row6006Orientation.signs 8 9 0x213032969286a38440838062603282919873814383969286a8947483987382638396 box6006_12_gram3_run0_eq (run_from_eq row6006Orientation.signs 8 1 0x213032969286a38440838062603282919873 box6006_12_gram3_run8_eq (box6006_12_gram3_run16_eq))

private def box6006_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram3_run16 0 0 3 4 (48262354558019) false).map Grid.toRows)
private def box6006_12_gram3_left : Option (Grid 12) := box6006_12_gram3_leftRows.map Grid.ofRows
private theorem box6006_12_gram3_left_eq : splitChild? row6006Orientation.signs box6006_12_gram3_run16 0 0 3 4 (48262354558019) false = box6006_12_gram3_left := by decide +kernel

private def box6006_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram3_run16 0 0 3 4 (48262354558019) true).map Grid.toRows)
private def box6006_12_gram3_right : Option (Grid 12) := box6006_12_gram3_rightRows.map Grid.ofRows
private theorem box6006_12_gram3_right_eq : splitChild? row6006Orientation.signs box6006_12_gram3_run16 0 0 3 4 (48262354558019) true = box6006_12_gram3_right := by decide +kernel

private def box6006_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram3_left.bind (run row6006Orientation.signs 8 0x70834083b243b043806282308130b074b4834283408380628230423053b7b387a394428387438143804340313210))).map Grid.toRows)
private def box6006_12_gram4_run0 : Option (Grid 12) := box6006_12_gram4_run0Rows.map Grid.ofRows
private theorem box6006_12_gram4_run0_eq : (box6006_12_gram3_left.bind (run row6006Orientation.signs 8 0x70834083b243b043806282308130b074b4834283408380628230423053b7b387a394428387438143804340313210)) = box6006_12_gram4_run0 := by decide +kernel

private def box6006_12_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram4_run0.bind (run row6006Orientation.signs 8 0x70834083b243b043806282308130b074b4834283408380628230423053b7))).map Grid.toRows)
private def box6006_12_gram4_run8 : Option (Grid 12) := box6006_12_gram4_run8Rows.map Grid.ofRows
private theorem box6006_12_gram4_run8_eq : (box6006_12_gram4_run0.bind (run row6006Orientation.signs 8 0x70834083b243b043806282308130b074b4834283408380628230423053b7)) = box6006_12_gram4_run8 := by decide +kernel

private def box6006_12_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram4_run8.bind (run row6006Orientation.signs 7 0x70834083b243b043806282308130))).map Grid.toRows)
private def box6006_12_gram4_run16 : Option (Grid 12) := box6006_12_gram4_run16Rows.map Grid.ofRows
private theorem box6006_12_gram4_run16_eq : (box6006_12_gram4_run8.bind (run row6006Orientation.signs 7 0x70834083b243b043806282308130)) = box6006_12_gram4_run16 := by decide +kernel

private theorem box6006_12_gram4_run : box6006_12_gram3_left.bind (run row6006Orientation.signs 23 0x70834083b243b043806282308130b074b4834283408380628230423053b7b387a394428387438143804340313210) = box6006_12_gram4_run16 :=
  run_from_eq row6006Orientation.signs 8 15 0x70834083b243b043806282308130b074b4834283408380628230423053b7b387a394428387438143804340313210 box6006_12_gram4_run0_eq (run_from_eq row6006Orientation.signs 8 7 0x70834083b243b043806282308130b074b4834283408380628230423053b7 box6006_12_gram4_run8_eq (box6006_12_gram4_run16_eq))

private def box6006_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram4_run16 0 0 3 9 (-156997996683577) false).map Grid.toRows)
private def box6006_12_gram4_left : Option (Grid 12) := box6006_12_gram4_leftRows.map Grid.ofRows
private theorem box6006_12_gram4_left_eq : splitChild? row6006Orientation.signs box6006_12_gram4_run16 0 0 3 9 (-156997996683577) false = box6006_12_gram4_left := by decide +kernel

private def box6006_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6006Orientation.signs box6006_12_gram4_run16 0 0 3 9 (-156997996683577) true).map Grid.toRows)
private def box6006_12_gram4_right : Option (Grid 12) := box6006_12_gram4_rightRows.map Grid.ofRows
private theorem box6006_12_gram4_right_eq : splitChild? row6006Orientation.signs box6006_12_gram4_run16 0 0 3 9 (-156997996683577) true = box6006_12_gram4_right := by decide +kernel

private def box6006_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram4_left.bind (run row6006Orientation.signs 8 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a2869286a894a39491849873906398439043))).map Grid.toRows)
private def box6006_12_gram5_run0 : Option (Grid 12) := box6006_12_gram5_run0Rows.map Grid.ofRows
private theorem box6006_12_gram5_run0_eq : (box6006_12_gram4_left.bind (run row6006Orientation.signs 8 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a2869286a894a39491849873906398439043)) = box6006_12_gram5_run0 := by decide +kernel

private def box6006_12_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram5_run0.bind (run row6006Orientation.signs 8 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a286))).map Grid.toRows)
private def box6006_12_gram5_run8 : Option (Grid 12) := box6006_12_gram5_run8Rows.map Grid.ofRows
private theorem box6006_12_gram5_run8_eq : (box6006_12_gram5_run0.bind (run row6006Orientation.signs 8 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a286)) = box6006_12_gram5_run8 := by decide +kernel

private def box6006_12_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram5_run8.bind (run row6006Orientation.signs 8 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043))).map Grid.toRows)
private def box6006_12_gram5_run16 : Option (Grid 12) := box6006_12_gram5_run16Rows.map Grid.ofRows
private theorem box6006_12_gram5_run16_eq : (box6006_12_gram5_run8.bind (run row6006Orientation.signs 8 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043)) = box6006_12_gram5_run16 := by decide +kernel

private def box6006_12_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram5_run16.bind (run row6006Orientation.signs 6 0xb932b970b920321032979286))).map Grid.toRows)
private def box6006_12_gram5_run24 : Option (Grid 12) := box6006_12_gram5_run24Rows.map Grid.ofRows
private theorem box6006_12_gram5_run24_eq : (box6006_12_gram5_run16.bind (run row6006Orientation.signs 6 0xb932b970b920321032979286)) = box6006_12_gram5_run24 := by decide +kernel

private theorem box6006_12_gram5_run : box6006_12_gram4_left.bind (run row6006Orientation.signs 30 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a2869286a894a39491849873906398439043) = box6006_12_gram5_run24 :=
  run_from_eq row6006Orientation.signs 8 22 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a2869286a894a39491849873906398439043 box6006_12_gram5_run0_eq (run_from_eq row6006Orientation.signs 8 14 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a286 box6006_12_gram5_run8_eq (run_from_eq row6006Orientation.signs 8 6 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043 box6006_12_gram5_run16_eq (box6006_12_gram5_run24_eq)))

def box6006_12_gram5 : Tree 12 := .close 30 0xb932b970b92032103297928672b5b2a5b293ba83b083708398738043b0928062829172902190b9878396a2869286a894a39491849873906398439043
private theorem box6006_12_gram5_checked : box6006_12_gram5.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box6006_12_gram5_run (by decide +kernel)

private def box6006_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram4_right.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062603282302130839632969286a8949873))).map Grid.toRows)
private def box6006_12_gram6_run0 : Option (Grid 12) := box6006_12_gram6_run0Rows.map Grid.ofRows
private theorem box6006_12_gram6_run0_eq : (box6006_12_gram4_right.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062603282302130839632969286a8949873)) = box6006_12_gram6_run0 := by decide +kernel

private def box6006_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram6_run0.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062))).map Grid.toRows)
private def box6006_12_gram6_run8 : Option (Grid 12) := box6006_12_gram6_run8Rows.map Grid.ofRows
private theorem box6006_12_gram6_run8_eq : (box6006_12_gram6_run0.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062)) = box6006_12_gram6_run8 := by decide +kernel

private def box6006_12_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram6_run8.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a39732969286))).map Grid.toRows)
private def box6006_12_gram6_run16 : Option (Grid 12) := box6006_12_gram6_run16Rows.map Grid.ofRows
private theorem box6006_12_gram6_run16_eq : (box6006_12_gram6_run8.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a39732969286)) = box6006_12_gram6_run16 := by decide +kernel

private def box6006_12_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram6_run16.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a375835483708340838543536280625062914250426032))).map Grid.toRows)
private def box6006_12_gram6_run24 : Option (Grid 12) := box6006_12_gram6_run24Rows.map Grid.ofRows
private theorem box6006_12_gram6_run24_eq : (box6006_12_gram6_run16.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a375835483708340838543536280625062914250426032)) = box6006_12_gram6_run24 := by decide +kernel

private def box6006_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram6_run24.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a3758354837083))).map Grid.toRows)
private def box6006_12_gram6_run32 : Option (Grid 12) := box6006_12_gram6_run32Rows.map Grid.ofRows
private theorem box6006_12_gram6_run32_eq : (box6006_12_gram6_run24.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a3758354837083)) = box6006_12_gram6_run32 := by decide +kernel

private def box6006_12_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram6_run32.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a34283952175405340))).map Grid.toRows)
private def box6006_12_gram6_run40 : Option (Grid 12) := box6006_12_gram6_run40Rows.map Grid.ofRows
private theorem box6006_12_gram6_run40_eq : (box6006_12_gram6_run32.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a34283952175405340)) = box6006_12_gram6_run40 := by decide +kernel

private def box6006_12_gram6_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram6_run40.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9))).map Grid.toRows)
private def box6006_12_gram6_run48 : Option (Grid 12) := box6006_12_gram6_run48Rows.map Grid.ofRows
private theorem box6006_12_gram6_run48_eq : (box6006_12_gram6_run40.bind (run row6006Orientation.signs 8 0x219595a451a454a35483a3525342914251428532321054a9)) = box6006_12_gram6_run48 := by decide +kernel

private def box6006_12_gram6_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram6_run48.bind (run row6006Orientation.signs 4 0x219595a451a454a3))).map Grid.toRows)
private def box6006_12_gram6_run56 : Option (Grid 12) := box6006_12_gram6_run56Rows.map Grid.ofRows
private theorem box6006_12_gram6_run56_eq : (box6006_12_gram6_run48.bind (run row6006Orientation.signs 4 0x219595a451a454a3)) = box6006_12_gram6_run56 := by decide +kernel

private theorem box6006_12_gram6_run : box6006_12_gram4_right.bind (run row6006Orientation.signs 60 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062603282302130839632969286a8949873) = box6006_12_gram6_run56 :=
  run_from_eq row6006Orientation.signs 8 52 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062603282302130839632969286a8949873 box6006_12_gram6_run0_eq (run_from_eq row6006Orientation.signs 8 44 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062 box6006_12_gram6_run8_eq (run_from_eq row6006Orientation.signs 8 36 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a39732969286 box6006_12_gram6_run16_eq (run_from_eq row6006Orientation.signs 8 28 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a375835483708340838543536280625062914250426032 box6006_12_gram6_run24_eq (run_from_eq row6006Orientation.signs 8 20 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a3758354837083 box6006_12_gram6_run32_eq (run_from_eq row6006Orientation.signs 8 12 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a34283952175405340 box6006_12_gram6_run40_eq (run_from_eq row6006Orientation.signs 8 4 0x219595a451a454a35483a3525342914251428532321054a9 box6006_12_gram6_run48_eq (box6006_12_gram6_run56_eq)))))))

def box6006_12_gram6 : Tree 12 := .close 60 0x219595a451a454a35483a3525342914251428532321054a9539795a4a29454a3428395217540534021305120321053b754a37583548370834083854353628062506291425042603265214230213051203210a3973296928651a4a184a78342839873658285625062603282302130839632969286a8949873
private theorem box6006_12_gram6_checked : box6006_12_gram6.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box6006_12_gram6_run (by decide +kernel)

def box6006_12_gram4 : Tree 12 := .split 23 0x70834083b243b043806282308130b074b4834283408380628230423053b7b387a394428387438143804340313210 3 9 (-156997996683577) box6006_12_gram5 box6006_12_gram6
private theorem box6006_12_gram4_checked : box6006_12_gram4.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box6006_12_gram4_run box6006_12_gram4_left_eq box6006_12_gram4_right_eq box6006_12_gram5_checked box6006_12_gram6_checked

private def box6006_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram3_right.bind (run row6006Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6006_12_gram7_run0 : Option (Grid 12) := box6006_12_gram7_run0Rows.map Grid.ofRows
private theorem box6006_12_gram7_run0_eq : (box6006_12_gram3_right.bind (run row6006Orientation.signs 1 0x3041)) = box6006_12_gram7_run0 := by decide +kernel

private theorem box6006_12_gram7_run : box6006_12_gram3_right.bind (run row6006Orientation.signs 1 0x3041) = box6006_12_gram7_run0 :=
  box6006_12_gram7_run0_eq

def box6006_12_gram7 : Tree 12 := .close 1 0x3041
private theorem box6006_12_gram7_checked : box6006_12_gram7.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box6006_12_gram7_run (by decide +kernel)

def box6006_12_gram3 : Tree 12 := .split 17 0x213032969286a38440838062603282919873814383969286a8947483987382638396 3 4 (48262354558019) box6006_12_gram4 box6006_12_gram7
private theorem box6006_12_gram3_checked : box6006_12_gram3.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box6006_12_gram3_run box6006_12_gram3_left_eq box6006_12_gram3_right_eq box6006_12_gram4_checked box6006_12_gram7_checked

def box6006_12_gram1 : Tree 12 := .split 2 0x98437230 3 9 (-173208850075503) box6006_12_gram2 box6006_12_gram3
private theorem box6006_12_gram1_checked : box6006_12_gram1.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box6006_12_gram1_run box6006_12_gram1_left_eq box6006_12_gram1_right_eq box6006_12_gram2_checked box6006_12_gram3_checked

private def box6006_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram0_right.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a89482939873983282913261932121303210))).map Grid.toRows)
private def box6006_12_gram8_run0 : Option (Grid 12) := box6006_12_gram8_run0Rows.map Grid.ofRows
private theorem box6006_12_gram8_run0_eq : (box6006_12_gram0_right.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a89482939873983282913261932121303210)) = box6006_12_gram8_run0 := by decide +kernel

private def box6006_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run0.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a894))).map Grid.toRows)
private def box6006_12_gram8_run8 : Option (Grid 12) := box6006_12_gram8_run8Rows.map Grid.ofRows
private theorem box6006_12_gram8_run8_eq : (box6006_12_gram8_run0.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a894)) = box6006_12_gram8_run8 := by decide +kernel

private def box6006_12_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run8.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a89482939832))).map Grid.toRows)
private def box6006_12_gram8_run16 : Option (Grid 12) := box6006_12_gram8_run16Rows.map Grid.ofRows
private theorem box6006_12_gram8_run16_eq : (box6006_12_gram8_run8.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a89482939832)) = box6006_12_gram8_run16 := by decide +kernel

private def box6006_12_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run16.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a894829491846592816298328291403193214321423021304210))).map Grid.toRows)
private def box6006_12_gram8_run24 : Option (Grid 12) := box6006_12_gram8_run24Rows.map Grid.ofRows
private theorem box6006_12_gram8_run24_eq : (box6006_12_gram8_run16.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a894829491846592816298328291403193214321423021304210)) = box6006_12_gram8_run24 := by decide +kernel

private def box6006_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run24.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a8948294918465928162))).map Grid.toRows)
private def box6006_12_gram8_run32 : Option (Grid 12) := box6006_12_gram8_run32Rows.map Grid.ofRows
private theorem box6006_12_gram8_run32_eq : (box6006_12_gram8_run24.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a8948294918465928162)) = box6006_12_gram8_run32 := by decide +kernel

private def box6006_12_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run32.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a18491844283987381438162983291324031932143214230213032108396))).map Grid.toRows)
private def box6006_12_gram8_run40 : Option (Grid 12) := box6006_12_gram8_run40Rows.map Grid.ofRows
private theorem box6006_12_gram8_run40_eq : (box6006_12_gram8_run32.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a18491844283987381438162983291324031932143214230213032108396)) = box6006_12_gram8_run40 := by decide +kernel

private def box6006_12_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run40.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832))).map Grid.toRows)
private def box6006_12_gram8_run48 : Option (Grid 12) := box6006_12_gram8_run48Rows.map Grid.ofRows
private theorem box6006_12_gram8_run48_eq : (box6006_12_gram8_run40.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832)) = box6006_12_gram8_run48 := by decide +kernel

private def box6006_12_gram8_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run48.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294))).map Grid.toRows)
private def box6006_12_gram8_run56 : Option (Grid 12) := box6006_12_gram8_run56Rows.map Grid.ofRows
private theorem box6006_12_gram8_run56_eq : (box6006_12_gram8_run48.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294)) = box6006_12_gram8_run56 := by decide +kernel

private def box6006_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run56.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a2949184428398738243816261529832913243214230))).map Grid.toRows)
private def box6006_12_gram8_run64 : Option (Grid 12) := box6006_12_gram8_run64Rows.map Grid.ofRows
private theorem box6006_12_gram8_run64_eq : (box6006_12_gram8_run56.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a2949184428398738243816261529832913243214230)) = box6006_12_gram8_run64 := by decide +kernel

private def box6006_12_gram8_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run64.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a29491844283))).map Grid.toRows)
private def box6006_12_gram8_run72 : Option (Grid 12) := box6006_12_gram8_run72Rows.map Grid.ofRows
private theorem box6006_12_gram8_run72_eq : (box6006_12_gram8_run64.bind (run row6006Orientation.signs 8 0x3291324192319321213032103296928642a5a29491844283)) = box6006_12_gram8_run72 := by decide +kernel

private def box6006_12_gram8_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6006_12_gram8_run72.bind (run row6006Orientation.signs 4 0x3291324192319321))).map Grid.toRows)
private def box6006_12_gram8_run80 : Option (Grid 12) := box6006_12_gram8_run80Rows.map Grid.ofRows
private theorem box6006_12_gram8_run80_eq : (box6006_12_gram8_run72.bind (run row6006Orientation.signs 4 0x3291324192319321)) = box6006_12_gram8_run80 := by decide +kernel

private theorem box6006_12_gram8_run : box6006_12_gram0_right.bind (run row6006Orientation.signs 84 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a89482939873983282913261932121303210) = box6006_12_gram8_run80 :=
  run_from_eq row6006Orientation.signs 8 76 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a89482939873983282913261932121303210 box6006_12_gram8_run0_eq (run_from_eq row6006Orientation.signs 8 68 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a894 box6006_12_gram8_run8_eq (run_from_eq row6006Orientation.signs 8 60 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a89482939832 box6006_12_gram8_run16_eq (run_from_eq row6006Orientation.signs 8 52 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a894829491846592816298328291403193214321423021304210 box6006_12_gram8_run24_eq (run_from_eq row6006Orientation.signs 8 44 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a8948294918465928162 box6006_12_gram8_run32_eq (run_from_eq row6006Orientation.signs 8 36 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a18491844283987381438162983291324031932143214230213032108396 box6006_12_gram8_run40_eq (run_from_eq row6006Orientation.signs 8 28 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832 box6006_12_gram8_run48_eq (run_from_eq row6006Orientation.signs 8 20 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294 box6006_12_gram8_run56_eq (run_from_eq row6006Orientation.signs 8 12 0x3291324192319321213032103296928642a5a2949184428398738243816261529832913243214230 box6006_12_gram8_run64_eq (run_from_eq row6006Orientation.signs 8 4 0x3291324192319321213032103296928642a5a29491844283 box6006_12_gram8_run72_eq (box6006_12_gram8_run80_eq))))))))))

def box6006_12_gram8 : Tree 12 := .close 84 0x3291324192319321213032103296928642a5a294918442839873824381626152983291324321423021305120321083963296928651a48294a194a184918442839873814381629832913240319321432142302130321083963296928642a5a89482949184659281629832829140319321432142302130421032103296a286928642a5a8948293983282919321213032103296a2869286a89482939873983282913261932121303210
private theorem box6006_12_gram8_checked : box6006_12_gram8.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box6006_12_gram8_run (by decide +kernel)

def box6006_12_gram0 : Tree 12 := .split 42 0x98433261932121303210326121303210b3743261213032103261213081433261403121303210438775b4987483748074b4837483b07387438031403121303210b3874387b3748374817487434371326121303210 3 9 (-140787143291650) box6006_12_gram1 box6006_12_gram8
private theorem box6006_12_gram0_checked : box6006_12_gram0.checkToFrom row6006Orientation.signs (fun _ => false) box6006_12_start = true :=
  Tree.checkToFrom_split_eq box6006_12_gram0_run box6006_12_gram0_left_eq box6006_12_gram0_right_eq box6006_12_gram1_checked box6006_12_gram8_checked

def box6006_12 : CoherenceTree 12 := .box box6006_12_gram0

theorem box6006_12_checked : box6006_12.withAngles row6006Pattern row6006Orientation.signs row6006Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6006Pattern) (s := row6006Orientation.signs) (cuts := row6006Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box6006_12_gram0)
    box6006_12_start_eq box6006_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
