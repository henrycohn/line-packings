module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27997_14_start : Option (Grid 12) := box27997_14_startRows.map Grid.ofRows
private theorem box27997_14_start_eq : (some (angleStart row27997Pattern row27997Cuts (208959985835573, 209329421742506))) = box27997_14_start := by decide +kernel

private def box27997_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_start.bind (run row27997Orientation.signs 10 0x7140703232709764a083a2737032609176406340))).map Grid.toRows)
private def box27997_14_gram0_run0 : Option (Grid 12) := box27997_14_gram0_run0Rows.map Grid.ofRows
private theorem box27997_14_gram0_run0_eq : (box27997_14_start.bind (run row27997Orientation.signs 10 0x7140703232709764a083a2737032609176406340)) = box27997_14_gram0_run0 := by decide +kernel

private theorem box27997_14_gram0_run : box27997_14_start.bind (run row27997Orientation.signs 10 0x7140703232709764a083a2737032609176406340) = box27997_14_gram0_run0 :=
  box27997_14_gram0_run0_eq

private def box27997_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram0_run0 0 0 3 11 (-119053892000608) false).map Grid.toRows)
private def box27997_14_gram0_left : Option (Grid 12) := box27997_14_gram0_leftRows.map Grid.ofRows
private theorem box27997_14_gram0_left_eq : splitChild? row27997Orientation.signs box27997_14_gram0_run0 0 0 3 11 (-119053892000608) false = box27997_14_gram0_left := by decide +kernel

private def box27997_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram0_run0 0 0 3 11 (-119053892000608) true).map Grid.toRows)
private def box27997_14_gram0_right : Option (Grid 12) := box27997_14_gram0_rightRows.map Grid.ofRows
private theorem box27997_14_gram0_right_eq : splitChild? row27997Orientation.signs box27997_14_gram0_run0 0 0 3 11 (-119053892000608) true = box27997_14_gram0_right := by decide +kernel

private def box27997_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53))).map Grid.toRows)
private def box27997_14_gram1_run0 : Option (Grid 12) := box27997_14_gram1_run0Rows.map Grid.ofRows
private theorem box27997_14_gram1_run0_eq : (box27997_14_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53)) = box27997_14_gram1_run0 := by decide +kernel

private theorem box27997_14_gram1_run : box27997_14_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53) = box27997_14_gram1_run0 :=
  box27997_14_gram1_run0_eq

private def box27997_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram1_run0 0 0 1 11 (78627560752732) false).map Grid.toRows)
private def box27997_14_gram1_left : Option (Grid 12) := box27997_14_gram1_leftRows.map Grid.ofRows
private theorem box27997_14_gram1_left_eq : splitChild? row27997Orientation.signs box27997_14_gram1_run0 0 0 1 11 (78627560752732) false = box27997_14_gram1_left := by decide +kernel

private def box27997_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram1_run0 0 0 1 11 (78627560752732) true).map Grid.toRows)
private def box27997_14_gram1_right : Option (Grid 12) := box27997_14_gram1_rightRows.map Grid.ofRows
private theorem box27997_14_gram1_right_eq : splitChild? row27997Orientation.signs box27997_14_gram1_run0 0 0 1 11 (78627560752732) true = box27997_14_gram1_right := by decide +kernel

private def box27997_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram1_left.bind (run row27997Orientation.signs 22 0xb397b7649764b7939483b6917691b48197b0b4909430b7a8b398b784b0848793849397839183908398b1b091))).map Grid.toRows)
private def box27997_14_gram2_run0 : Option (Grid 12) := box27997_14_gram2_run0Rows.map Grid.ofRows
private theorem box27997_14_gram2_run0_eq : (box27997_14_gram1_left.bind (run row27997Orientation.signs 22 0xb397b7649764b7939483b6917691b48197b0b4909430b7a8b398b784b0848793849397839183908398b1b091)) = box27997_14_gram2_run0 := by decide +kernel

private theorem box27997_14_gram2_run : box27997_14_gram1_left.bind (run row27997Orientation.signs 22 0xb397b7649764b7939483b6917691b48197b0b4909430b7a8b398b784b0848793849397839183908398b1b091) = box27997_14_gram2_run0 :=
  box27997_14_gram2_run0_eq

def box27997_14_gram2 : Tree 12 := .close 22 0xb397b7649764b7939483b6917691b48197b0b4909430b7a8b398b784b0848793849397839183908398b1b091
private theorem box27997_14_gram2_checked : box27997_14_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_14_gram2_run (by decide +kernel)

private def box27997_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381))).map Grid.toRows)
private def box27997_14_gram3_run0 : Option (Grid 12) := box27997_14_gram3_run0Rows.map Grid.ofRows
private theorem box27997_14_gram3_run0_eq : (box27997_14_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381)) = box27997_14_gram3_run0 := by decide +kernel

private theorem box27997_14_gram3_run : box27997_14_gram1_right.bind (run row27997Orientation.signs 3 0x87a3a3b8b381) = box27997_14_gram3_run0 :=
  box27997_14_gram3_run0_eq

private def box27997_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram3_run0 0 0 3 11 (-149235918379934) false).map Grid.toRows)
private def box27997_14_gram3_left : Option (Grid 12) := box27997_14_gram3_leftRows.map Grid.ofRows
private theorem box27997_14_gram3_left_eq : splitChild? row27997Orientation.signs box27997_14_gram3_run0 0 0 3 11 (-149235918379934) false = box27997_14_gram3_left := by decide +kernel

private def box27997_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram3_run0 0 0 3 11 (-149235918379934) true).map Grid.toRows)
private def box27997_14_gram3_right : Option (Grid 12) := box27997_14_gram3_rightRows.map Grid.ofRows
private theorem box27997_14_gram3_right_eq : splitChild? row27997Orientation.signs box27997_14_gram3_run0 0 0 3 11 (-149235918379934) true = box27997_14_gram3_right := by decide +kernel

private def box27997_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_14_gram4_run0 : Option (Grid 12) := box27997_14_gram4_run0Rows.map Grid.ofRows
private theorem box27997_14_gram4_run0_eq : (box27997_14_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_14_gram4_run0 := by decide +kernel

private theorem box27997_14_gram4_run : box27997_14_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_14_gram4_run0 :=
  box27997_14_gram4_run0_eq

def box27997_14_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_14_gram4_checked : box27997_14_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_14_gram4_run (by decide +kernel)

private def box27997_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram3_right.bind (run row27997Orientation.signs 15 0xb3979764b793769197b09430b7a8b784879397839083b04398b3b493b083))).map Grid.toRows)
private def box27997_14_gram5_run0 : Option (Grid 12) := box27997_14_gram5_run0Rows.map Grid.ofRows
private theorem box27997_14_gram5_run0_eq : (box27997_14_gram3_right.bind (run row27997Orientation.signs 15 0xb3979764b793769197b09430b7a8b784879397839083b04398b3b493b083)) = box27997_14_gram5_run0 := by decide +kernel

private theorem box27997_14_gram5_run : box27997_14_gram3_right.bind (run row27997Orientation.signs 15 0xb3979764b793769197b09430b7a8b784879397839083b04398b3b493b083) = box27997_14_gram5_run0 :=
  box27997_14_gram5_run0_eq

def box27997_14_gram5 : Tree 12 := .close 15 0xb3979764b793769197b09430b7a8b784879397839083b04398b3b493b083
private theorem box27997_14_gram5_checked : box27997_14_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram5_run (by decide +kernel)

def box27997_14_gram3 : Tree 12 := .split 3 0x87a3a3b8b381 3 11 (-149235918379934) box27997_14_gram4 box27997_14_gram5
private theorem box27997_14_gram3_checked : box27997_14_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_14_gram3_run box27997_14_gram3_left_eq box27997_14_gram3_right_eq box27997_14_gram4_checked box27997_14_gram5_checked

def box27997_14_gram1 : Tree 12 := .split 4 0x87a3a3b8b493ba53 1 11 (78627560752732) box27997_14_gram2 box27997_14_gram3
private theorem box27997_14_gram1_checked : box27997_14_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_14_gram1_run box27997_14_gram1_left_eq box27997_14_gram1_right_eq box27997_14_gram2_checked box27997_14_gram3_checked

private def box27997_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram0_right.bind (run row27997Orientation.signs 1 0xb493))).map Grid.toRows)
private def box27997_14_gram6_run0 : Option (Grid 12) := box27997_14_gram6_run0Rows.map Grid.ofRows
private theorem box27997_14_gram6_run0_eq : (box27997_14_gram0_right.bind (run row27997Orientation.signs 1 0xb493)) = box27997_14_gram6_run0 := by decide +kernel

private theorem box27997_14_gram6_run : box27997_14_gram0_right.bind (run row27997Orientation.signs 1 0xb493) = box27997_14_gram6_run0 :=
  box27997_14_gram6_run0_eq

private def box27997_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram6_run0 0 0 1 11 (86383492911157) false).map Grid.toRows)
private def box27997_14_gram6_left : Option (Grid 12) := box27997_14_gram6_leftRows.map Grid.ofRows
private theorem box27997_14_gram6_left_eq : splitChild? row27997Orientation.signs box27997_14_gram6_run0 0 0 1 11 (86383492911157) false = box27997_14_gram6_left := by decide +kernel

private def box27997_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram6_run0 0 0 1 11 (86383492911157) true).map Grid.toRows)
private def box27997_14_gram6_right : Option (Grid 12) := box27997_14_gram6_rightRows.map Grid.ofRows
private theorem box27997_14_gram6_right_eq : splitChild? row27997Orientation.signs box27997_14_gram6_run0 0 0 1 11 (86383492911157) true = box27997_14_gram6_right := by decide +kernel

private def box27997_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram6_left.bind (run row27997Orientation.signs 8 0xb49094308493b0939783908398b1b091))).map Grid.toRows)
private def box27997_14_gram7_run0 : Option (Grid 12) := box27997_14_gram7_run0Rows.map Grid.ofRows
private theorem box27997_14_gram7_run0_eq : (box27997_14_gram6_left.bind (run row27997Orientation.signs 8 0xb49094308493b0939783908398b1b091)) = box27997_14_gram7_run0 := by decide +kernel

private theorem box27997_14_gram7_run : box27997_14_gram6_left.bind (run row27997Orientation.signs 8 0xb49094308493b0939783908398b1b091) = box27997_14_gram7_run0 :=
  box27997_14_gram7_run0_eq

private def box27997_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram7_run0 0 0 3 11 (-83958419140346) false).map Grid.toRows)
private def box27997_14_gram7_left : Option (Grid 12) := box27997_14_gram7_leftRows.map Grid.ofRows
private theorem box27997_14_gram7_left_eq : splitChild? row27997Orientation.signs box27997_14_gram7_run0 0 0 3 11 (-83958419140346) false = box27997_14_gram7_left := by decide +kernel

private def box27997_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram7_run0 0 0 3 11 (-83958419140346) true).map Grid.toRows)
private def box27997_14_gram7_right : Option (Grid 12) := box27997_14_gram7_rightRows.map Grid.ofRows
private theorem box27997_14_gram7_right_eq : splitChild? row27997Orientation.signs box27997_14_gram7_run0 0 0 3 11 (-83958419140346) true = box27997_14_gram7_right := by decide +kernel

private def box27997_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram7_left.bind (run row27997Orientation.signs 32 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091609197b0b7a860b497648793a193b14391437062b69197b0b490b1907640b7a860b4b784976487a387939483b043b691b481b410a9b8a3b898b3b493b083ba53))).map Grid.toRows)
private def box27997_14_gram8_run0 : Option (Grid 12) := box27997_14_gram8_run0Rows.map Grid.ofRows
private theorem box27997_14_gram8_run0_eq : (box27997_14_gram7_left.bind (run row27997Orientation.signs 32 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091609197b0b7a860b497648793a193b14391437062b69197b0b490b1907640b7a860b4b784976487a387939483b043b691b481b410a9b8a3b898b3b493b083ba53)) = box27997_14_gram8_run0 := by decide +kernel

private def box27997_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram8_run0.bind (run row27997Orientation.signs 32 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091))).map Grid.toRows)
private def box27997_14_gram8_run32 : Option (Grid 12) := box27997_14_gram8_run32Rows.map Grid.ofRows
private theorem box27997_14_gram8_run32_eq : (box27997_14_gram8_run0.bind (run row27997Orientation.signs 32 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091)) = box27997_14_gram8_run32 := by decide +kernel

private def box27997_14_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram8_run32.bind (run row27997Orientation.signs 32 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190))).map Grid.toRows)
private def box27997_14_gram8_run64 : Option (Grid 12) := box27997_14_gram8_run64Rows.map Grid.ofRows
private theorem box27997_14_gram8_run64_eq : (box27997_14_gram8_run32.bind (run row27997Orientation.signs 32 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190)) = box27997_14_gram8_run64 := by decide +kernel

private def box27997_14_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram8_run64.bind (run row27997Orientation.signs 5 0xa197a1b5a1749764ba73))).map Grid.toRows)
private def box27997_14_gram8_run96 : Option (Grid 12) := box27997_14_gram8_run96Rows.map Grid.ofRows
private theorem box27997_14_gram8_run96_eq : (box27997_14_gram8_run64.bind (run row27997Orientation.signs 5 0xa197a1b5a1749764ba73)) = box27997_14_gram8_run96 := by decide +kernel

private theorem box27997_14_gram8_run : box27997_14_gram7_left.bind (run row27997Orientation.signs 101 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091609197b0b7a860b497648793a193b14391437062b69197b0b490b1907640b7a860b4b784976487a387939483b043b691b481b410a9b8a3b898b3b493b083ba53) = box27997_14_gram8_run96 :=
  run_from_eq row27997Orientation.signs 32 69 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091609197b0b7a860b497648793a193b14391437062b69197b0b490b1907640b7a860b4b784976487a387939483b043b691b481b410a9b8a3b898b3b493b083ba53 box27997_14_gram8_run0_eq (run_from_eq row27997Orientation.signs 32 37 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091 box27997_14_gram8_run32_eq (run_from_eq row27997Orientation.signs 32 5 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190 box27997_14_gram8_run64_eq (box27997_14_gram8_run96_eq)))

def box27997_14_gram8 : Tree 12 := .close 101 0xa197a1b5a1749764ba73b143ba7197b094b0b790b4707140a9b8a4b8a3b8b7a873a8a1b571b48793b1437062ba71b4707140b7a873a876b471b460b48793b143b043706297b0b7907190b470b7a873a876b48793706297b0b7a876b460b487937062b69197b0b7a876b460b46184b7648793b1437062869197b076b0b490b7a860b487937062b691b091609197b0b7a860b497648793a193b14391437062b69197b0b490b1907640b7a860b4b784976487a387939483b043b691b481b410a9b8a3b898b3b493b083ba53
private theorem box27997_14_gram8_checked : box27997_14_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27997_14_gram8_run (by decide +kernel)

private def box27997_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram7_right.bind (run row27997Orientation.signs 3 0xb841b431b430))).map Grid.toRows)
private def box27997_14_gram9_run0 : Option (Grid 12) := box27997_14_gram9_run0Rows.map Grid.ofRows
private theorem box27997_14_gram9_run0_eq : (box27997_14_gram7_right.bind (run row27997Orientation.signs 3 0xb841b431b430)) = box27997_14_gram9_run0 := by decide +kernel

private theorem box27997_14_gram9_run : box27997_14_gram7_right.bind (run row27997Orientation.signs 3 0xb841b431b430) = box27997_14_gram9_run0 :=
  box27997_14_gram9_run0_eq

def box27997_14_gram9 : Tree 12 := .close 3 0xb841b431b430
private theorem box27997_14_gram9_checked : box27997_14_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram9_run (by decide +kernel)

def box27997_14_gram7 : Tree 12 := .split 8 0xb49094308493b0939783908398b1b091 3 11 (-83958419140346) box27997_14_gram8 box27997_14_gram9
private theorem box27997_14_gram7_checked : box27997_14_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27997_14_gram7_run box27997_14_gram7_left_eq box27997_14_gram7_right_eq box27997_14_gram8_checked box27997_14_gram9_checked

private theorem box27997_14_gram10_run : box27997_14_gram6_right.bind (run row27997Orientation.signs 0 0x0) = box27997_14_gram6_right :=
  run_from_zero row27997Orientation.signs 0 box27997_14_gram6_right

private def box27997_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram6_right 0 0 3 11 (-73916127129659) false).map Grid.toRows)
private def box27997_14_gram10_left : Option (Grid 12) := box27997_14_gram10_leftRows.map Grid.ofRows
private theorem box27997_14_gram10_left_eq : splitChild? row27997Orientation.signs box27997_14_gram6_right 0 0 3 11 (-73916127129659) false = box27997_14_gram10_left := by decide +kernel

private def box27997_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram6_right 0 0 3 11 (-73916127129659) true).map Grid.toRows)
private def box27997_14_gram10_right : Option (Grid 12) := box27997_14_gram10_rightRows.map Grid.ofRows
private theorem box27997_14_gram10_right_eq : splitChild? row27997Orientation.signs box27997_14_gram6_right 0 0 3 11 (-73916127129659) true = box27997_14_gram10_right := by decide +kernel

private theorem box27997_14_gram11_run : box27997_14_gram10_left.bind (run row27997Orientation.signs 0 0x0) = box27997_14_gram10_left :=
  run_from_zero row27997Orientation.signs 0 box27997_14_gram10_left

private def box27997_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram10_left 0 0 1 11 (110896905828060) false).map Grid.toRows)
private def box27997_14_gram11_left : Option (Grid 12) := box27997_14_gram11_leftRows.map Grid.ofRows
private theorem box27997_14_gram11_left_eq : splitChild? row27997Orientation.signs box27997_14_gram10_left 0 0 1 11 (110896905828060) false = box27997_14_gram11_left := by decide +kernel

private def box27997_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram10_left 0 0 1 11 (110896905828060) true).map Grid.toRows)
private def box27997_14_gram11_right : Option (Grid 12) := box27997_14_gram11_rightRows.map Grid.ofRows
private theorem box27997_14_gram11_right_eq : splitChild? row27997Orientation.signs box27997_14_gram10_left 0 0 1 11 (110896905828060) true = box27997_14_gram11_right := by decide +kernel

private def box27997_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram11_left.bind (run row27997Orientation.signs 8 0xa651541065b16591509195b1b691b091))).map Grid.toRows)
private def box27997_14_gram12_run0 : Option (Grid 12) := box27997_14_gram12_run0Rows.map Grid.ofRows
private theorem box27997_14_gram12_run0_eq : (box27997_14_gram11_left.bind (run row27997Orientation.signs 8 0xa651541065b16591509195b1b691b091)) = box27997_14_gram12_run0 := by decide +kernel

private theorem box27997_14_gram12_run : box27997_14_gram11_left.bind (run row27997Orientation.signs 8 0xa651541065b16591509195b1b691b091) = box27997_14_gram12_run0 :=
  box27997_14_gram12_run0_eq

private def box27997_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram12_run0 0 0 3 11 (-96485009565134) false).map Grid.toRows)
private def box27997_14_gram12_left : Option (Grid 12) := box27997_14_gram12_leftRows.map Grid.ofRows
private theorem box27997_14_gram12_left_eq : splitChild? row27997Orientation.signs box27997_14_gram12_run0 0 0 3 11 (-96485009565134) false = box27997_14_gram12_left := by decide +kernel

private def box27997_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram12_run0 0 0 3 11 (-96485009565134) true).map Grid.toRows)
private def box27997_14_gram12_right : Option (Grid 12) := box27997_14_gram12_rightRows.map Grid.ofRows
private theorem box27997_14_gram12_right_eq : splitChild? row27997Orientation.signs box27997_14_gram12_run0 0 0 3 11 (-96485009565134) true = box27997_14_gram12_right := by decide +kernel

private def box27997_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram12_left.bind (run row27997Orientation.signs 13 0x87939783943087a384939083b043a3b8a1b598b3b493b083ba53))).map Grid.toRows)
private def box27997_14_gram13_run0 : Option (Grid 12) := box27997_14_gram13_run0Rows.map Grid.ofRows
private theorem box27997_14_gram13_run0_eq : (box27997_14_gram12_left.bind (run row27997Orientation.signs 13 0x87939783943087a384939083b043a3b8a1b598b3b493b083ba53)) = box27997_14_gram13_run0 := by decide +kernel

private theorem box27997_14_gram13_run : box27997_14_gram12_left.bind (run row27997Orientation.signs 13 0x87939783943087a384939083b043a3b8a1b598b3b493b083ba53) = box27997_14_gram13_run0 :=
  box27997_14_gram13_run0_eq

private def box27997_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram13_run0 0 0 1 11 (98640199369608) false).map Grid.toRows)
private def box27997_14_gram13_left : Option (Grid 12) := box27997_14_gram13_leftRows.map Grid.ofRows
private theorem box27997_14_gram13_left_eq : splitChild? row27997Orientation.signs box27997_14_gram13_run0 0 0 1 11 (98640199369608) false = box27997_14_gram13_left := by decide +kernel

private def box27997_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram13_run0 0 0 1 11 (98640199369608) true).map Grid.toRows)
private def box27997_14_gram13_right : Option (Grid 12) := box27997_14_gram13_rightRows.map Grid.ofRows
private theorem box27997_14_gram13_right_eq : splitChild? row27997Orientation.signs box27997_14_gram13_run0 0 0 1 11 (98640199369608) true = box27997_14_gram13_right := by decide +kernel

private def box27997_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram13_left.bind (run row27997Orientation.signs 16 0x978387a3a3b8ba538541534185b154b185415410a6b195b150b1b691b091b481))).map Grid.toRows)
private def box27997_14_gram14_run0 : Option (Grid 12) := box27997_14_gram14_run0Rows.map Grid.ofRows
private theorem box27997_14_gram14_run0_eq : (box27997_14_gram13_left.bind (run row27997Orientation.signs 16 0x978387a3a3b8ba538541534185b154b185415410a6b195b150b1b691b091b481)) = box27997_14_gram14_run0 := by decide +kernel

private theorem box27997_14_gram14_run : box27997_14_gram13_left.bind (run row27997Orientation.signs 16 0x978387a3a3b8ba538541534185b154b185415410a6b195b150b1b691b091b481) = box27997_14_gram14_run0 :=
  box27997_14_gram14_run0_eq

private def box27997_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram14_run0 0 0 3 11 (-107769450782871) false).map Grid.toRows)
private def box27997_14_gram14_left : Option (Grid 12) := box27997_14_gram14_leftRows.map Grid.ofRows
private theorem box27997_14_gram14_left_eq : splitChild? row27997Orientation.signs box27997_14_gram14_run0 0 0 3 11 (-107769450782871) false = box27997_14_gram14_left := by decide +kernel

private def box27997_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram14_run0 0 0 3 11 (-107769450782871) true).map Grid.toRows)
private def box27997_14_gram14_right : Option (Grid 12) := box27997_14_gram14_rightRows.map Grid.ofRows
private theorem box27997_14_gram14_right_eq : splitChild? row27997Orientation.signs box27997_14_gram14_run0 0 0 3 11 (-107769450782871) true = box27997_14_gram14_right := by decide +kernel

private def box27997_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram14_left.bind (run row27997Orientation.signs 32 0x721071a970a970a8a097a0957095976497b375a3b79387938093978394839083a091a96176b0a9b8a3b8b7a8a1b560b4b784976498b394b380b38793b493b083ba53a672))).map Grid.toRows)
private def box27997_14_gram15_run0 : Option (Grid 12) := box27997_14_gram15_run0Rows.map Grid.ofRows
private theorem box27997_14_gram15_run0_eq : (box27997_14_gram14_left.bind (run row27997Orientation.signs 32 0x721071a970a970a8a097a0957095976497b375a3b79387938093978394839083a091a96176b0a9b8a3b8b7a8a1b560b4b784976498b394b380b38793b493b083ba53a672)) = box27997_14_gram15_run0 := by decide +kernel

private def box27997_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram15_run0.bind (run row27997Orientation.signs 2 0x721071a9))).map Grid.toRows)
private def box27997_14_gram15_run32 : Option (Grid 12) := box27997_14_gram15_run32Rows.map Grid.ofRows
private theorem box27997_14_gram15_run32_eq : (box27997_14_gram15_run0.bind (run row27997Orientation.signs 2 0x721071a9)) = box27997_14_gram15_run32 := by decide +kernel

private theorem box27997_14_gram15_run : box27997_14_gram14_left.bind (run row27997Orientation.signs 34 0x721071a970a970a8a097a0957095976497b375a3b79387938093978394839083a091a96176b0a9b8a3b8b7a8a1b560b4b784976498b394b380b38793b493b083ba53a672) = box27997_14_gram15_run32 :=
  run_from_eq row27997Orientation.signs 32 2 0x721071a970a970a8a097a0957095976497b375a3b79387938093978394839083a091a96176b0a9b8a3b8b7a8a1b560b4b784976498b394b380b38793b493b083ba53a672 box27997_14_gram15_run0_eq (box27997_14_gram15_run32_eq)

def box27997_14_gram15 : Tree 12 := .close 34 0x721071a970a970a8a097a0957095976497b375a3b79387938093978394839083a091a96176b0a9b8a3b8b7a8a1b560b4b784976498b394b380b38793b493b083ba53a672
private theorem box27997_14_gram15_checked : box27997_14_gram15.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27997_14_gram15_run (by decide +kernel)

private def box27997_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram14_right.bind (run row27997Orientation.signs 32 0x61a7a197a1b571b5b7a571b4a67475b3b793ba739753b7907590a4b8b7a875a8b7846184976476b3879384939783a691869163b9a9b8b7a863b4b784976498b394b3b493))).map Grid.toRows)
private def box27997_14_gram16_run0 : Option (Grid 12) := box27997_14_gram16_run0Rows.map Grid.ofRows
private theorem box27997_14_gram16_run0_eq : (box27997_14_gram14_right.bind (run row27997Orientation.signs 32 0x61a7a197a1b571b5b7a571b4a67475b3b793ba739753b7907590a4b8b7a875a8b7846184976476b3879384939783a691869163b9a9b8b7a863b4b784976498b394b3b493)) = box27997_14_gram16_run0 := by decide +kernel

private def box27997_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram16_run0.bind (run row27997Orientation.signs 2 0x61a7a197))).map Grid.toRows)
private def box27997_14_gram16_run32 : Option (Grid 12) := box27997_14_gram16_run32Rows.map Grid.ofRows
private theorem box27997_14_gram16_run32_eq : (box27997_14_gram16_run0.bind (run row27997Orientation.signs 2 0x61a7a197)) = box27997_14_gram16_run32 := by decide +kernel

private theorem box27997_14_gram16_run : box27997_14_gram14_right.bind (run row27997Orientation.signs 34 0x61a7a197a1b571b5b7a571b4a67475b3b793ba739753b7907590a4b8b7a875a8b7846184976476b3879384939783a691869163b9a9b8b7a863b4b784976498b394b3b493) = box27997_14_gram16_run32 :=
  run_from_eq row27997Orientation.signs 32 2 0x61a7a197a1b571b5b7a571b4a67475b3b793ba739753b7907590a4b8b7a875a8b7846184976476b3879384939783a691869163b9a9b8b7a863b4b784976498b394b3b493 box27997_14_gram16_run0_eq (box27997_14_gram16_run32_eq)

def box27997_14_gram16 : Tree 12 := .close 34 0x61a7a197a1b571b5b7a571b4a67475b3b793ba739753b7907590a4b8b7a875a8b7846184976476b3879384939783a691869163b9a9b8b7a863b4b784976498b394b3b493
private theorem box27997_14_gram16_checked : box27997_14_gram16.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram16_run (by decide +kernel)

def box27997_14_gram14 : Tree 12 := .split 16 0x978387a3a3b8ba538541534185b154b185415410a6b195b150b1b691b091b481 3 11 (-107769450782871) box27997_14_gram15 box27997_14_gram16
private theorem box27997_14_gram14_checked : box27997_14_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box27997_14_gram14_run box27997_14_gram14_left_eq box27997_14_gram14_right_eq box27997_14_gram15_checked box27997_14_gram16_checked

private def box27997_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram13_right.bind (run row27997Orientation.signs 32 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b46184a674976487a3b493849395b185b154b1b691a6918691b09160915091a481b451854194315410a9b8a4b8a3b8a1b591b5a6b195b150b1ba81b781b451b051))).map Grid.toRows)
private def box27997_14_gram17_run0 : Option (Grid 12) := box27997_14_gram17_run0Rows.map Grid.ofRows
private theorem box27997_14_gram17_run0_eq : (box27997_14_gram13_right.bind (run row27997Orientation.signs 32 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b46184a674976487a3b493849395b185b154b1b691a6918691b09160915091a481b451854194315410a9b8a4b8a3b8a1b591b5a6b195b150b1ba81b781b451b051)) = box27997_14_gram17_run0 := by decide +kernel

private def box27997_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram17_run0.bind (run row27997Orientation.signs 32 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b4))).map Grid.toRows)
private def box27997_14_gram17_run32 : Option (Grid 12) := box27997_14_gram17_run32Rows.map Grid.ofRows
private theorem box27997_14_gram17_run32_eq : (box27997_14_gram17_run0.bind (run row27997Orientation.signs 32 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b4)) = box27997_14_gram17_run32 := by decide +kernel

private def box27997_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram17_run32.bind (run row27997Orientation.signs 9 0x75a3754171a9a9b8a3b8a1b597a5ba73a961))).map Grid.toRows)
private def box27997_14_gram17_run64 : Option (Grid 12) := box27997_14_gram17_run64Rows.map Grid.ofRows
private theorem box27997_14_gram17_run64_eq : (box27997_14_gram17_run32.bind (run row27997Orientation.signs 9 0x75a3754171a9a9b8a3b8a1b597a5ba73a961)) = box27997_14_gram17_run64 := by decide +kernel

private theorem box27997_14_gram17_run : box27997_14_gram13_right.bind (run row27997Orientation.signs 73 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b46184a674976487a3b493849395b185b154b1b691a6918691b09160915091a481b451854194315410a9b8a4b8a3b8a1b591b5a6b195b150b1ba81b781b451b051) = box27997_14_gram17_run64 :=
  run_from_eq row27997Orientation.signs 32 41 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b46184a674976487a3b493849395b185b154b1b691a6918691b09160915091a481b451854194315410a9b8a4b8a3b8a1b591b5a6b195b150b1ba81b781b451b051 box27997_14_gram17_run0_eq (run_from_eq row27997Orientation.signs 32 9 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b4 box27997_14_gram17_run32_eq (box27997_14_gram17_run64_eq))

def box27997_14_gram17 : Tree 12 := .close 73 0x75a3754171a9a9b8a3b8a1b597a5ba73a9617590a9b8a3b8b7a875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976454b186a1b6915091a481a961854176b07590a4b8b7a860b46184a674976487a3b493849395b185b154b1b691a6918691b09160915091a481b451854194315410a9b8a4b8a3b8a1b591b5a6b195b150b1ba81b781b451b051
private theorem box27997_14_gram17_checked : box27997_14_gram17.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram17_run (by decide +kernel)

def box27997_14_gram13 : Tree 12 := .split 13 0x87939783943087a384939083b043a3b8a1b598b3b493b083ba53 1 11 (98640199369608) box27997_14_gram14 box27997_14_gram17
private theorem box27997_14_gram13_checked : box27997_14_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27997_14_gram13_run box27997_14_gram13_left_eq box27997_14_gram13_right_eq box27997_14_gram14_checked box27997_14_gram17_checked

private def box27997_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram12_right.bind (run row27997Orientation.signs 2 0x98b3b083))).map Grid.toRows)
private def box27997_14_gram18_run0 : Option (Grid 12) := box27997_14_gram18_run0Rows.map Grid.ofRows
private theorem box27997_14_gram18_run0_eq : (box27997_14_gram12_right.bind (run row27997Orientation.signs 2 0x98b3b083)) = box27997_14_gram18_run0 := by decide +kernel

private theorem box27997_14_gram18_run : box27997_14_gram12_right.bind (run row27997Orientation.signs 2 0x98b3b083) = box27997_14_gram18_run0 :=
  box27997_14_gram18_run0_eq

private def box27997_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram18_run0 0 0 1 11 (98640199369608) false).map Grid.toRows)
private def box27997_14_gram18_left : Option (Grid 12) := box27997_14_gram18_leftRows.map Grid.ofRows
private theorem box27997_14_gram18_left_eq : splitChild? row27997Orientation.signs box27997_14_gram18_run0 0 0 1 11 (98640199369608) false = box27997_14_gram18_left := by decide +kernel

private def box27997_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram18_run0 0 0 1 11 (98640199369608) true).map Grid.toRows)
private def box27997_14_gram18_right : Option (Grid 12) := box27997_14_gram18_rightRows.map Grid.ofRows
private theorem box27997_14_gram18_right_eq : splitChild? row27997Orientation.signs box27997_14_gram18_run0 0 0 1 11 (98640199369608) true = box27997_14_gram18_right := by decide +kernel

private def box27997_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram18_left.bind (run row27997Orientation.signs 11 0xb0535341504154b1b4305410b04350b1b091b481b451))).map Grid.toRows)
private def box27997_14_gram19_run0 : Option (Grid 12) := box27997_14_gram19_run0Rows.map Grid.ofRows
private theorem box27997_14_gram19_run0_eq : (box27997_14_gram18_left.bind (run row27997Orientation.signs 11 0xb0535341504154b1b4305410b04350b1b091b481b451)) = box27997_14_gram19_run0 := by decide +kernel

private theorem box27997_14_gram19_run : box27997_14_gram18_left.bind (run row27997Orientation.signs 11 0xb0535341504154b1b4305410b04350b1b091b481b451) = box27997_14_gram19_run0 :=
  box27997_14_gram19_run0_eq

private def box27997_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram19_run0 0 0 3 11 (-85200568347397) false).map Grid.toRows)
private def box27997_14_gram19_left : Option (Grid 12) := box27997_14_gram19_leftRows.map Grid.ofRows
private theorem box27997_14_gram19_left_eq : splitChild? row27997Orientation.signs box27997_14_gram19_run0 0 0 3 11 (-85200568347397) false = box27997_14_gram19_left := by decide +kernel

private def box27997_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram19_run0 0 0 3 11 (-85200568347397) true).map Grid.toRows)
private def box27997_14_gram19_right : Option (Grid 12) := box27997_14_gram19_rightRows.map Grid.ofRows
private theorem box27997_14_gram19_right_eq : splitChild? row27997Orientation.signs box27997_14_gram19_run0 0 0 3 11 (-85200568347397) true = box27997_14_gram19_right := by decide +kernel

private def box27997_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram19_left.bind (run row27997Orientation.signs 2 0x90b1b031))).map Grid.toRows)
private def box27997_14_gram20_run0 : Option (Grid 12) := box27997_14_gram20_run0Rows.map Grid.ofRows
private theorem box27997_14_gram20_run0_eq : (box27997_14_gram19_left.bind (run row27997Orientation.signs 2 0x90b1b031)) = box27997_14_gram20_run0 := by decide +kernel

private theorem box27997_14_gram20_run : box27997_14_gram19_left.bind (run row27997Orientation.signs 2 0x90b1b031) = box27997_14_gram20_run0 :=
  box27997_14_gram20_run0_eq

def box27997_14_gram20 : Tree 12 := .close 2 0x90b1b031
private theorem box27997_14_gram20_checked : box27997_14_gram20.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27997_14_gram20_run (by decide +kernel)

private def box27997_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram19_right.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_14_gram21_run0 : Option (Grid 12) := box27997_14_gram21_run0Rows.map Grid.ofRows
private theorem box27997_14_gram21_run0_eq : (box27997_14_gram19_right.bind (run row27997Orientation.signs 1 0xb031)) = box27997_14_gram21_run0 := by decide +kernel

private theorem box27997_14_gram21_run : box27997_14_gram19_right.bind (run row27997Orientation.signs 1 0xb031) = box27997_14_gram21_run0 :=
  box27997_14_gram21_run0_eq

def box27997_14_gram21 : Tree 12 := .close 1 0xb031
private theorem box27997_14_gram21_checked : box27997_14_gram21.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram21_run (by decide +kernel)

def box27997_14_gram19 : Tree 12 := .split 11 0xb0535341504154b1b4305410b04350b1b091b481b451 3 11 (-85200568347397) box27997_14_gram20 box27997_14_gram21
private theorem box27997_14_gram19_checked : box27997_14_gram19.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27997_14_gram19_run box27997_14_gram19_left_eq box27997_14_gram19_right_eq box27997_14_gram20_checked box27997_14_gram21_checked

private def box27997_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram18_right.bind (run row27997Orientation.signs 32 0xb7a597a5759397a597647653b781a9615341759063b49764876494b37653a67265b154b1b69165915091b45185417590541063b46184b493849395b1b691a69186916391b0915091b45194315410a9b8a1b591b595b150b1ba81b051))).map Grid.toRows)
private def box27997_14_gram22_run0 : Option (Grid 12) := box27997_14_gram22_run0Rows.map Grid.ofRows
private theorem box27997_14_gram22_run0_eq : (box27997_14_gram18_right.bind (run row27997Orientation.signs 32 0xb7a597a5759397a597647653b781a9615341759063b49764876494b37653a67265b154b1b69165915091b45185417590541063b46184b493849395b1b691a69186916391b0915091b45194315410a9b8a1b591b595b150b1ba81b051)) = box27997_14_gram22_run0 := by decide +kernel

private def box27997_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram22_run0.bind (run row27997Orientation.signs 14 0xb7a597a5759397a597647653b781a9615341759063b49764876494b3))).map Grid.toRows)
private def box27997_14_gram22_run32 : Option (Grid 12) := box27997_14_gram22_run32Rows.map Grid.ofRows
private theorem box27997_14_gram22_run32_eq : (box27997_14_gram22_run0.bind (run row27997Orientation.signs 14 0xb7a597a5759397a597647653b781a9615341759063b49764876494b3)) = box27997_14_gram22_run32 := by decide +kernel

private theorem box27997_14_gram22_run : box27997_14_gram18_right.bind (run row27997Orientation.signs 46 0xb7a597a5759397a597647653b781a9615341759063b49764876494b37653a67265b154b1b69165915091b45185417590541063b46184b493849395b1b691a69186916391b0915091b45194315410a9b8a1b591b595b150b1ba81b051) = box27997_14_gram22_run32 :=
  run_from_eq row27997Orientation.signs 32 14 0xb7a597a5759397a597647653b781a9615341759063b49764876494b37653a67265b154b1b69165915091b45185417590541063b46184b493849395b1b691a69186916391b0915091b45194315410a9b8a1b591b595b150b1ba81b051 box27997_14_gram22_run0_eq (box27997_14_gram22_run32_eq)

private def box27997_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram22_run32 0 0 3 11 (-85200568347397) false).map Grid.toRows)
private def box27997_14_gram22_left : Option (Grid 12) := box27997_14_gram22_leftRows.map Grid.ofRows
private theorem box27997_14_gram22_left_eq : splitChild? row27997Orientation.signs box27997_14_gram22_run32 0 0 3 11 (-85200568347397) false = box27997_14_gram22_left := by decide +kernel

private def box27997_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_14_gram22_run32 0 0 3 11 (-85200568347397) true).map Grid.toRows)
private def box27997_14_gram22_right : Option (Grid 12) := box27997_14_gram22_rightRows.map Grid.ofRows
private theorem box27997_14_gram22_right_eq : splitChild? row27997Orientation.signs box27997_14_gram22_run32 0 0 3 11 (-85200568347397) true = box27997_14_gram22_right := by decide +kernel

private def box27997_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram22_left.bind (run row27997Orientation.signs 32 0x817671b587a576b471b4618485b375b3b793b4938493b753975395b1b69186915341943175a887a56184876475b3b7938493914354b1869185b9b7a597a576b4976498b385b375b394b3b793b493))).map Grid.toRows)
private def box27997_14_gram23_run0 : Option (Grid 12) := box27997_14_gram23_run0Rows.map Grid.ofRows
private theorem box27997_14_gram23_run0_eq : (box27997_14_gram22_left.bind (run row27997Orientation.signs 32 0x817671b587a576b471b4618485b375b3b793b4938493b753975395b1b69186915341943175a887a56184876475b3b7938493914354b1869185b9b7a597a576b4976498b385b375b394b3b793b493)) = box27997_14_gram23_run0 := by decide +kernel

private def box27997_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram23_run0.bind (run row27997Orientation.signs 7 0x817671b587a576b471b4618485b3))).map Grid.toRows)
private def box27997_14_gram23_run32 : Option (Grid 12) := box27997_14_gram23_run32Rows.map Grid.ofRows
private theorem box27997_14_gram23_run32_eq : (box27997_14_gram23_run0.bind (run row27997Orientation.signs 7 0x817671b587a576b471b4618485b3)) = box27997_14_gram23_run32 := by decide +kernel

private theorem box27997_14_gram23_run : box27997_14_gram22_left.bind (run row27997Orientation.signs 39 0x817671b587a576b471b4618485b375b3b793b4938493b753975395b1b69186915341943175a887a56184876475b3b7938493914354b1869185b9b7a597a576b4976498b385b375b394b3b793b493) = box27997_14_gram23_run32 :=
  run_from_eq row27997Orientation.signs 32 7 0x817671b587a576b471b4618485b375b3b793b4938493b753975395b1b69186915341943175a887a56184876475b3b7938493914354b1869185b9b7a597a576b4976498b385b375b394b3b793b493 box27997_14_gram23_run0_eq (box27997_14_gram23_run32_eq)

def box27997_14_gram23 : Tree 12 := .close 39 0x817671b587a576b471b4618485b375b3b793b4938493b753975395b1b69186915341943175a887a56184876475b3b7938493914354b1869185b9b7a597a576b4976498b385b375b394b3b793b493
private theorem box27997_14_gram23_checked : box27997_14_gram23.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box27997_14_gram23_run (by decide +kernel)

private def box27997_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram22_right.bind (run row27997Orientation.signs 2 0xb053b031))).map Grid.toRows)
private def box27997_14_gram24_run0 : Option (Grid 12) := box27997_14_gram24_run0Rows.map Grid.ofRows
private theorem box27997_14_gram24_run0_eq : (box27997_14_gram22_right.bind (run row27997Orientation.signs 2 0xb053b031)) = box27997_14_gram24_run0 := by decide +kernel

private theorem box27997_14_gram24_run : box27997_14_gram22_right.bind (run row27997Orientation.signs 2 0xb053b031) = box27997_14_gram24_run0 :=
  box27997_14_gram24_run0_eq

def box27997_14_gram24 : Tree 12 := .close 2 0xb053b031
private theorem box27997_14_gram24_checked : box27997_14_gram24.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram24_run (by decide +kernel)

def box27997_14_gram22 : Tree 12 := .split 46 0xb7a597a5759397a597647653b781a9615341759063b49764876494b37653a67265b154b1b69165915091b45185417590541063b46184b493849395b1b691a69186916391b0915091b45194315410a9b8a1b591b595b150b1ba81b051 3 11 (-85200568347397) box27997_14_gram23 box27997_14_gram24
private theorem box27997_14_gram22_checked : box27997_14_gram22.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27997_14_gram22_run box27997_14_gram22_left_eq box27997_14_gram22_right_eq box27997_14_gram23_checked box27997_14_gram24_checked

def box27997_14_gram18 : Tree 12 := .split 2 0x98b3b083 1 11 (98640199369608) box27997_14_gram19 box27997_14_gram22
private theorem box27997_14_gram18_checked : box27997_14_gram18.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27997_14_gram18_run box27997_14_gram18_left_eq box27997_14_gram18_right_eq box27997_14_gram19_checked box27997_14_gram22_checked

def box27997_14_gram12 : Tree 12 := .split 8 0xa651541065b16591509195b1b691b091 3 11 (-96485009565134) box27997_14_gram13 box27997_14_gram18
private theorem box27997_14_gram12_checked : box27997_14_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27997_14_gram12_run box27997_14_gram12_left_eq box27997_14_gram12_right_eq box27997_14_gram13_checked box27997_14_gram18_checked

private def box27997_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram11_right.bind (run row27997Orientation.signs 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81))).map Grid.toRows)
private def box27997_14_gram25_run0 : Option (Grid 12) := box27997_14_gram25_run0Rows.map Grid.ofRows
private theorem box27997_14_gram25_run0_eq : (box27997_14_gram11_right.bind (run row27997Orientation.signs 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81)) = box27997_14_gram25_run0 := by decide +kernel

private theorem box27997_14_gram25_run : box27997_14_gram11_right.bind (run row27997Orientation.signs 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81) = box27997_14_gram25_run0 :=
  box27997_14_gram25_run0_eq

def box27997_14_gram25 : Tree 12 := .close 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81
private theorem box27997_14_gram25_checked : box27997_14_gram25.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram25_run (by decide +kernel)

def box27997_14_gram11 : Tree 12 := .split 0 0x0 1 11 (110896905828060) box27997_14_gram12 box27997_14_gram25
private theorem box27997_14_gram11_checked : box27997_14_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box27997_14_gram11_run box27997_14_gram11_left_eq box27997_14_gram11_right_eq box27997_14_gram12_checked box27997_14_gram25_checked

private def box27997_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_14_gram10_right.bind (run row27997Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27997_14_gram26_run0 : Option (Grid 12) := box27997_14_gram26_run0Rows.map Grid.ofRows
private theorem box27997_14_gram26_run0_eq : (box27997_14_gram10_right.bind (run row27997Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3)) = box27997_14_gram26_run0 := by decide +kernel

private theorem box27997_14_gram26_run : box27997_14_gram10_right.bind (run row27997Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3) = box27997_14_gram26_run0 :=
  box27997_14_gram26_run0_eq

def box27997_14_gram26 : Tree 12 := .close 9 0x98b3b39898b3b39898b3b39898b3b39898b3
private theorem box27997_14_gram26_checked : box27997_14_gram26.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27997_14_gram26_run (by decide +kernel)

def box27997_14_gram10 : Tree 12 := .split 0 0x0 3 11 (-73916127129659) box27997_14_gram11 box27997_14_gram26
private theorem box27997_14_gram10_checked : box27997_14_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_14_gram10_run box27997_14_gram10_left_eq box27997_14_gram10_right_eq box27997_14_gram11_checked box27997_14_gram26_checked

def box27997_14_gram6 : Tree 12 := .split 1 0xb493 1 11 (86383492911157) box27997_14_gram7 box27997_14_gram10
private theorem box27997_14_gram6_checked : box27997_14_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_14_gram6_run box27997_14_gram6_left_eq box27997_14_gram6_right_eq box27997_14_gram7_checked box27997_14_gram10_checked

def box27997_14_gram0 : Tree 12 := .split 10 0x7140703232709764a083a2737032609176406340 3 11 (-119053892000608) box27997_14_gram1 box27997_14_gram6
private theorem box27997_14_gram0_checked : box27997_14_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_14_start = true :=
  Tree.checkToFrom_split_eq box27997_14_gram0_run box27997_14_gram0_left_eq box27997_14_gram0_right_eq box27997_14_gram1_checked box27997_14_gram6_checked

def box27997_14 : CoherenceTree 12 := .box box27997_14_gram0

theorem box27997_14_checked : box27997_14.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27997_14_gram0)
    box27997_14_start_eq box27997_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
