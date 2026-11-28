module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box5382_7_start : Option (Grid 12) := box5382_7_startRows.map Grid.ofRows
private theorem box5382_7_start_eq : (some (angleStart row5382Pattern row5382Cuts (206373934487043, 206743370393976))) = box5382_7_start := by decide +kernel

private def box5382_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_start.bind (run row5382Orientation.signs 8 0x6572326121303210b2a5a295326121303210326121303210516332612130))).map Grid.toRows)
private def box5382_7_gram0_run0 : Option (Grid 12) := box5382_7_gram0_run0Rows.map Grid.ofRows
private theorem box5382_7_gram0_run0_eq : (box5382_7_start.bind (run row5382Orientation.signs 8 0x6572326121303210b2a5a295326121303210326121303210516332612130)) = box5382_7_gram0_run0 := by decide +kernel

private def box5382_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram0_run0.bind (run row5382Orientation.signs 7 0x6572326121303210b2a5a2953261))).map Grid.toRows)
private def box5382_7_gram0_run8 : Option (Grid 12) := box5382_7_gram0_run8Rows.map Grid.ofRows
private theorem box5382_7_gram0_run8_eq : (box5382_7_gram0_run0.bind (run row5382Orientation.signs 7 0x6572326121303210b2a5a2953261)) = box5382_7_gram0_run8 := by decide +kernel

private theorem box5382_7_gram0_run : box5382_7_start.bind (run row5382Orientation.signs 15 0x6572326121303210b2a5a295326121303210326121303210516332612130) = box5382_7_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 7 0x6572326121303210b2a5a295326121303210326121303210516332612130 box5382_7_gram0_run0_eq (box5382_7_gram0_run8_eq)

private def box5382_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram0_run8 0 0 5 6 (112201673409199) false).map Grid.toRows)
private def box5382_7_gram0_left : Option (Grid 12) := box5382_7_gram0_leftRows.map Grid.ofRows
private theorem box5382_7_gram0_left_eq : splitChild? row5382Orientation.signs box5382_7_gram0_run8 0 0 5 6 (112201673409199) false = box5382_7_gram0_left := by decide +kernel

private def box5382_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram0_run8 0 0 5 6 (112201673409199) true).map Grid.toRows)
private def box5382_7_gram0_right : Option (Grid 12) := box5382_7_gram0_rightRows.map Grid.ofRows
private theorem box5382_7_gram0_right_eq : splitChild? row5382Orientation.signs box5382_7_gram0_run8 0 0 5 6 (112201673409199) true = box5382_7_gram0_right := by decide +kernel

private def box5382_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram0_left.bind (run row5382Orientation.signs 8 0x7620936232106032213032103261213032103261213032612130321076b5326121303210))).map Grid.toRows)
private def box5382_7_gram1_run0 : Option (Grid 12) := box5382_7_gram1_run0Rows.map Grid.ofRows
private theorem box5382_7_gram1_run0_eq : (box5382_7_gram0_left.bind (run row5382Orientation.signs 8 0x7620936232106032213032103261213032103261213032612130321076b5326121303210)) = box5382_7_gram1_run0 := by decide +kernel

private def box5382_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram1_run0.bind (run row5382Orientation.signs 8 0x7620936232106032213032103261213032103261))).map Grid.toRows)
private def box5382_7_gram1_run8 : Option (Grid 12) := box5382_7_gram1_run8Rows.map Grid.ofRows
private theorem box5382_7_gram1_run8_eq : (box5382_7_gram1_run0.bind (run row5382Orientation.signs 8 0x7620936232106032213032103261213032103261)) = box5382_7_gram1_run8 := by decide +kernel

private def box5382_7_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram1_run8.bind (run row5382Orientation.signs 2 0x76209362))).map Grid.toRows)
private def box5382_7_gram1_run16 : Option (Grid 12) := box5382_7_gram1_run16Rows.map Grid.ofRows
private theorem box5382_7_gram1_run16_eq : (box5382_7_gram1_run8.bind (run row5382Orientation.signs 2 0x76209362)) = box5382_7_gram1_run16 := by decide +kernel

private theorem box5382_7_gram1_run : box5382_7_gram0_left.bind (run row5382Orientation.signs 18 0x7620936232106032213032103261213032103261213032612130321076b5326121303210) = box5382_7_gram1_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0x7620936232106032213032103261213032103261213032612130321076b5326121303210 box5382_7_gram1_run0_eq (run_from_eq row5382Orientation.signs 8 2 0x7620936232106032213032103261213032103261 box5382_7_gram1_run8_eq (box5382_7_gram1_run16_eq))

private def box5382_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram1_run16 0 0 6 7 (106581915739711) false).map Grid.toRows)
private def box5382_7_gram1_left : Option (Grid 12) := box5382_7_gram1_leftRows.map Grid.ofRows
private theorem box5382_7_gram1_left_eq : splitChild? row5382Orientation.signs box5382_7_gram1_run16 0 0 6 7 (106581915739711) false = box5382_7_gram1_left := by decide +kernel

private def box5382_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram1_run16 0 0 6 7 (106581915739711) true).map Grid.toRows)
private def box5382_7_gram1_right : Option (Grid 12) := box5382_7_gram1_rightRows.map Grid.ofRows
private theorem box5382_7_gram1_right_eq : splitChild? row5382Orientation.signs box5382_7_gram1_run16 0 0 6 7 (106581915739711) true = box5382_7_gram1_right := by decide +kernel

private def box5382_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram1_left.bind (run row5382Orientation.signs 8 0x71327130321021737062603272313260713021307162706260323260321060323260213032106032213032606072))).map Grid.toRows)
private def box5382_7_gram2_run0 : Option (Grid 12) := box5382_7_gram2_run0Rows.map Grid.ofRows
private theorem box5382_7_gram2_run0_eq : (box5382_7_gram1_left.bind (run row5382Orientation.signs 8 0x71327130321021737062603272313260713021307162706260323260321060323260213032106032213032606072)) = box5382_7_gram2_run0 := by decide +kernel

private def box5382_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram2_run0.bind (run row5382Orientation.signs 8 0x713271303210217370626032723132607130213071627062603232603210))).map Grid.toRows)
private def box5382_7_gram2_run8 : Option (Grid 12) := box5382_7_gram2_run8Rows.map Grid.ofRows
private theorem box5382_7_gram2_run8_eq : (box5382_7_gram2_run0.bind (run row5382Orientation.signs 8 0x713271303210217370626032723132607130213071627062603232603210)) = box5382_7_gram2_run8 := by decide +kernel

private def box5382_7_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram2_run8.bind (run row5382Orientation.signs 7 0x7132713032102173706260327231))).map Grid.toRows)
private def box5382_7_gram2_run16 : Option (Grid 12) := box5382_7_gram2_run16Rows.map Grid.ofRows
private theorem box5382_7_gram2_run16_eq : (box5382_7_gram2_run8.bind (run row5382Orientation.signs 7 0x7132713032102173706260327231)) = box5382_7_gram2_run16 := by decide +kernel

private theorem box5382_7_gram2_run : box5382_7_gram1_left.bind (run row5382Orientation.signs 23 0x71327130321021737062603272313260713021307162706260323260321060323260213032106032213032606072) = box5382_7_gram2_run16 :=
  run_from_eq row5382Orientation.signs 8 15 0x71327130321021737062603272313260713021307162706260323260321060323260213032106032213032606072 box5382_7_gram2_run0_eq (run_from_eq row5382Orientation.signs 8 7 0x713271303210217370626032723132607130213071627062603232603210 box5382_7_gram2_run8_eq (box5382_7_gram2_run16_eq))

def box5382_7_gram2 : Tree 12 := .close 23 0x71327130321021737062603272313260713021307162706260323260321060323260213032106032213032606072
private theorem box5382_7_gram2_checked : box5382_7_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box5382_7_gram2_run (by decide +kernel)

private def box5382_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762))).map Grid.toRows)
private def box5382_7_gram3_run0 : Option (Grid 12) := box5382_7_gram3_run0Rows.map Grid.ofRows
private theorem box5382_7_gram3_run0_eq : (box5382_7_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762)) = box5382_7_gram3_run0 := by decide +kernel

private theorem box5382_7_gram3_run : box5382_7_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762) = box5382_7_gram3_run0 :=
  box5382_7_gram3_run0_eq

private def box5382_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram3_run0 0 0 5 6 (66255894799443) false).map Grid.toRows)
private def box5382_7_gram3_left : Option (Grid 12) := box5382_7_gram3_leftRows.map Grid.ofRows
private theorem box5382_7_gram3_left_eq : splitChild? row5382Orientation.signs box5382_7_gram3_run0 0 0 5 6 (66255894799443) false = box5382_7_gram3_left := by decide +kernel

private def box5382_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram3_run0 0 0 5 6 (66255894799443) true).map Grid.toRows)
private def box5382_7_gram3_right : Option (Grid 12) := box5382_7_gram3_rightRows.map Grid.ofRows
private theorem box5382_7_gram3_right_eq : splitChild? row5382Orientation.signs box5382_7_gram3_run0 0 0 5 6 (66255894799443) true = box5382_7_gram3_right := by decide +kernel

private def box5382_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram3_left.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b5))).map Grid.toRows)
private def box5382_7_gram4_run0 : Option (Grid 12) := box5382_7_gram4_run0Rows.map Grid.ofRows
private theorem box5382_7_gram4_run0_eq : (box5382_7_gram3_left.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b5)) = box5382_7_gram4_run0 := by decide +kernel

private def box5382_7_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram4_run0.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5))).map Grid.toRows)
private def box5382_7_gram4_run8 : Option (Grid 12) := box5382_7_gram4_run8Rows.map Grid.ofRows
private theorem box5382_7_gram4_run8_eq : (box5382_7_gram4_run0.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5)) = box5382_7_gram4_run8 := by decide +kernel

private def box5382_7_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram4_run8.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a5))).map Grid.toRows)
private def box5382_7_gram4_run16 : Option (Grid 12) := box5382_7_gram4_run16Rows.map Grid.ofRows
private theorem box5382_7_gram4_run16_eq : (box5382_7_gram4_run8.bind (run row5382Orientation.signs 8 0x95a797a595a797a595a797a595a797a5)) = box5382_7_gram4_run16 := by decide +kernel

private theorem box5382_7_gram4_run : box5382_7_gram3_left.bind (run row5382Orientation.signs 24 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b5) = box5382_7_gram4_run16 :=
  run_from_eq row5382Orientation.signs 8 16 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b5 box5382_7_gram4_run0_eq (run_from_eq row5382Orientation.signs 8 8 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5 box5382_7_gram4_run8_eq (box5382_7_gram4_run16_eq))

private def box5382_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram4_run16 0 0 6 7 (138444820042548) false).map Grid.toRows)
private def box5382_7_gram4_left : Option (Grid 12) := box5382_7_gram4_leftRows.map Grid.ofRows
private theorem box5382_7_gram4_left_eq : splitChild? row5382Orientation.signs box5382_7_gram4_run16 0 0 6 7 (138444820042548) false = box5382_7_gram4_left := by decide +kernel

private def box5382_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_7_gram4_run16 0 0 6 7 (138444820042548) true).map Grid.toRows)
private def box5382_7_gram4_right : Option (Grid 12) := box5382_7_gram4_rightRows.map Grid.ofRows
private theorem box5382_7_gram4_right_eq : splitChild? row5382Orientation.signs box5382_7_gram4_run16 0 0 6 7 (138444820042548) true = box5382_7_gram4_right := by decide +kernel

private def box5382_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram4_left.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a591849763936281629832213095a732969376827697a5))).map Grid.toRows)
private def box5382_7_gram5_run0 : Option (Grid 12) := box5382_7_gram5_run0Rows.map Grid.ofRows
private theorem box5382_7_gram5_run0_eq : (box5382_7_gram4_left.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a591849763936281629832213095a732969376827697a5)) = box5382_7_gram5_run0 := by decide +kernel

private def box5382_7_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram5_run0.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a5918497639362))).map Grid.toRows)
private def box5382_7_gram5_run8 : Option (Grid 12) := box5382_7_gram5_run8Rows.map Grid.ofRows
private theorem box5382_7_gram5_run8_eq : (box5382_7_gram5_run0.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a5918497639362)) = box5382_7_gram5_run8 := by decide +kernel

private def box5382_7_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram5_run8.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130))).map Grid.toRows)
private def box5382_7_gram5_run16 : Option (Grid 12) := box5382_7_gram5_run16Rows.map Grid.ofRows
private theorem box5382_7_gram5_run16_eq : (box5382_7_gram5_run8.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130)) = box5382_7_gram5_run16 := by decide +kernel

private def box5382_7_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram5_run16.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a732969376))).map Grid.toRows)
private def box5382_7_gram5_run24 : Option (Grid 12) := box5382_7_gram5_run24Rows.map Grid.ofRows
private theorem box5382_7_gram5_run24_eq : (box5382_7_gram5_run16.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a732969376)) = box5382_7_gram5_run24 := by decide +kernel

private def box5382_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram5_run24.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a59763))).map Grid.toRows)
private def box5382_7_gram5_run32 : Option (Grid 12) := box5382_7_gram5_run32Rows.map Grid.ofRows
private theorem box5382_7_gram5_run32_eq : (box5382_7_gram5_run24.bind (run row5382Orientation.signs 8 0x539885b783b753b795a7b3a7a397b38787968596937697a59763)) = box5382_7_gram5_run32 := by decide +kernel

private def box5382_7_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram5_run32.bind (run row5382Orientation.signs 5 0x539885b783b753b795a7))).map Grid.toRows)
private def box5382_7_gram5_run40 : Option (Grid 12) := box5382_7_gram5_run40Rows.map Grid.ofRows
private theorem box5382_7_gram5_run40_eq : (box5382_7_gram5_run32.bind (run row5382Orientation.signs 5 0x539885b783b753b795a7)) = box5382_7_gram5_run40 := by decide +kernel

private theorem box5382_7_gram5_run : box5382_7_gram4_left.bind (run row5382Orientation.signs 45 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a591849763936281629832213095a732969376827697a5) = box5382_7_gram5_run40 :=
  run_from_eq row5382Orientation.signs 8 37 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a591849763936281629832213095a732969376827697a5 box5382_7_gram5_run0_eq (run_from_eq row5382Orientation.signs 8 29 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a5918497639362 box5382_7_gram5_run8_eq (run_from_eq row5382Orientation.signs 8 21 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130 box5382_7_gram5_run16_eq (run_from_eq row5382Orientation.signs 8 13 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a732969376 box5382_7_gram5_run24_eq (run_from_eq row5382Orientation.signs 8 5 0x539885b783b753b795a7b3a7a397b38787968596937697a59763 box5382_7_gram5_run32_eq (box5382_7_gram5_run40_eq)))))

def box5382_7_gram5 : Tree 12 := .close 45 0x539885b783b753b795a7b3a7a397b38787968596937697a597639832953293212130321095a73296937697a59184976381629832953293212130321095a73296937697a591849763936281629832213095a732969376827697a5
private theorem box5382_7_gram5_checked : box5382_7_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box5382_7_gram5_run (by decide +kernel)

private def box5382_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram4_right.bind (run row5382Orientation.signs 8 0x81949184985381629352953285329132213085b795a793a753a7a3963296a37693768276a675a67397638762))).map Grid.toRows)
private def box5382_7_gram6_run0 : Option (Grid 12) := box5382_7_gram6_run0Rows.map Grid.ofRows
private theorem box5382_7_gram6_run0_eq : (box5382_7_gram4_right.bind (run row5382Orientation.signs 8 0x81949184985381629352953285329132213085b795a793a753a7a3963296a37693768276a675a67397638762)) = box5382_7_gram6_run0 := by decide +kernel

private def box5382_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram6_run0.bind (run row5382Orientation.signs 8 0x81949184985381629352953285329132213085b795a793a753a7a396))).map Grid.toRows)
private def box5382_7_gram6_run8 : Option (Grid 12) := box5382_7_gram6_run8Rows.map Grid.ofRows
private theorem box5382_7_gram6_run8_eq : (box5382_7_gram6_run0.bind (run row5382Orientation.signs 8 0x81949184985381629352953285329132213085b795a793a753a7a396)) = box5382_7_gram6_run8 := by decide +kernel

private def box5382_7_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram6_run8.bind (run row5382Orientation.signs 6 0x819491849853816293529532))).map Grid.toRows)
private def box5382_7_gram6_run16 : Option (Grid 12) := box5382_7_gram6_run16Rows.map Grid.ofRows
private theorem box5382_7_gram6_run16_eq : (box5382_7_gram6_run8.bind (run row5382Orientation.signs 6 0x819491849853816293529532)) = box5382_7_gram6_run16 := by decide +kernel

private theorem box5382_7_gram6_run : box5382_7_gram4_right.bind (run row5382Orientation.signs 22 0x81949184985381629352953285329132213085b795a793a753a7a3963296a37693768276a675a67397638762) = box5382_7_gram6_run16 :=
  run_from_eq row5382Orientation.signs 8 14 0x81949184985381629352953285329132213085b795a793a753a7a3963296a37693768276a675a67397638762 box5382_7_gram6_run0_eq (run_from_eq row5382Orientation.signs 8 6 0x81949184985381629352953285329132213085b795a793a753a7a396 box5382_7_gram6_run8_eq (box5382_7_gram6_run16_eq))

def box5382_7_gram6 : Tree 12 := .close 22 0x81949184985381629352953285329132213085b795a793a753a7a3963296a37693768276a675a67397638762
private theorem box5382_7_gram6_checked : box5382_7_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box5382_7_gram6_run (by decide +kernel)

def box5382_7_gram4 : Tree 12 := .split 24 0x95a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a776b5 6 7 (138444820042548) box5382_7_gram5 box5382_7_gram6
private theorem box5382_7_gram4_checked : box5382_7_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box5382_7_gram4_run box5382_7_gram4_left_eq box5382_7_gram4_right_eq box5382_7_gram5_checked box5382_7_gram6_checked

private def box5382_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram3_right.bind (run row5382Orientation.signs 8 0x70b5b075b07370636053b062506265a776b5b265))).map Grid.toRows)
private def box5382_7_gram7_run0 : Option (Grid 12) := box5382_7_gram7_run0Rows.map Grid.ofRows
private theorem box5382_7_gram7_run0_eq : (box5382_7_gram3_right.bind (run row5382Orientation.signs 8 0x70b5b075b07370636053b062506265a776b5b265)) = box5382_7_gram7_run0 := by decide +kernel

private def box5382_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram7_run0.bind (run row5382Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box5382_7_gram7_run8 : Option (Grid 12) := box5382_7_gram7_run8Rows.map Grid.ofRows
private theorem box5382_7_gram7_run8_eq : (box5382_7_gram7_run0.bind (run row5382Orientation.signs 2 0x70b5b075)) = box5382_7_gram7_run8 := by decide +kernel

private theorem box5382_7_gram7_run : box5382_7_gram3_right.bind (run row5382Orientation.signs 10 0x70b5b075b07370636053b062506265a776b5b265) = box5382_7_gram7_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0x70b5b075b07370636053b062506265a776b5b265 box5382_7_gram7_run0_eq (box5382_7_gram7_run8_eq)

def box5382_7_gram7 : Tree 12 := .close 10 0x70b5b075b07370636053b062506265a776b5b265
private theorem box5382_7_gram7_checked : box5382_7_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_7_gram7_run (by decide +kernel)

def box5382_7_gram3 : Tree 12 := .split 6 0xa673a3b7b6a7b38797638762 5 6 (66255894799443) box5382_7_gram4 box5382_7_gram7
private theorem box5382_7_gram3_checked : box5382_7_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_7_gram3_run box5382_7_gram3_left_eq box5382_7_gram3_right_eq box5382_7_gram4_checked box5382_7_gram7_checked

def box5382_7_gram1 : Tree 12 := .split 18 0x7620936232106032213032103261213032103261213032612130321076b5326121303210 6 7 (106581915739711) box5382_7_gram2 box5382_7_gram3
private theorem box5382_7_gram1_checked : box5382_7_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_7_gram1_run box5382_7_gram1_left_eq box5382_7_gram1_right_eq box5382_7_gram2_checked box5382_7_gram3_checked

private def box5382_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram0_right.bind (run row5382Orientation.signs 8 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365956351625062b6526052603221303210))).map Grid.toRows)
private def box5382_7_gram8_run0 : Option (Grid 12) := box5382_7_gram8_run0Rows.map Grid.ofRows
private theorem box5382_7_gram8_run0_eq : (box5382_7_gram0_right.bind (run row5382Orientation.signs 8 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365956351625062b6526052603221303210)) = box5382_7_gram8_run0 := by decide +kernel

private def box5382_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram8_run0.bind (run row5382Orientation.signs 8 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365))).map Grid.toRows)
private def box5382_7_gram8_run8 : Option (Grid 12) := box5382_7_gram8_run8Rows.map Grid.ofRows
private theorem box5382_7_gram8_run8_eq : (box5382_7_gram8_run0.bind (run row5382Orientation.signs 8 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365)) = box5382_7_gram8_run8 := by decide +kernel

private def box5382_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_7_gram8_run8.bind (run row5382Orientation.signs 8 0xa095a075907590635062a05260329561))).map Grid.toRows)
private def box5382_7_gram8_run16 : Option (Grid 12) := box5382_7_gram8_run16Rows.map Grid.ofRows
private theorem box5382_7_gram8_run16_eq : (box5382_7_gram8_run8.bind (run row5382Orientation.signs 8 0xa095a075907590635062a05260329561)) = box5382_7_gram8_run16 := by decide +kernel

private theorem box5382_7_gram8_run : box5382_7_gram0_right.bind (run row5382Orientation.signs 24 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365956351625062b6526052603221303210) = box5382_7_gram8_run16 :=
  run_from_eq row5382Orientation.signs 8 16 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365956351625062b6526052603221303210 box5382_7_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 8 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365 box5382_7_gram8_run8_eq (box5382_7_gram8_run16_eq))

def box5382_7_gram8 : Tree 12 := .close 24 0xa095a075907590635062a0526032956132615130321065a776b597a5a2959365956351625062b6526052603221303210
private theorem box5382_7_gram8_checked : box5382_7_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_7_gram8_run (by decide +kernel)

def box5382_7_gram0 : Tree 12 := .split 15 0x6572326121303210b2a5a295326121303210326121303210516332612130 5 6 (112201673409199) box5382_7_gram1 box5382_7_gram8
private theorem box5382_7_gram0_checked : box5382_7_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_7_start = true :=
  Tree.checkToFrom_split_eq box5382_7_gram0_run box5382_7_gram0_left_eq box5382_7_gram0_right_eq box5382_7_gram1_checked box5382_7_gram8_checked

def box5382_7 : CoherenceTree 12 := .box box5382_7_gram0

theorem box5382_7_checked : box5382_7.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5382_7_gram0)
    box5382_7_start_eq box5382_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
