module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5382_6_start : Option (Grid 12) := box5382_6_startRows.map Grid.ofRows
private theorem box5382_6_start_eq : (some (angleStart row5382Pattern row5382Cuts (206004498580110, 206373934487043))) = box5382_6_start := by decide +kernel

private def box5382_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_start.bind (run row5382Orientation.signs 8 0x657276206032326121303210326121303210b2a5a2953261213032105163326121303210))).map Grid.toRows)
private def box5382_6_gram0_run0 : Option (Grid 12) := box5382_6_gram0_run0Rows.map Grid.ofRows
private theorem box5382_6_gram0_run0_eq : (box5382_6_start.bind (run row5382Orientation.signs 8 0x657276206032326121303210326121303210b2a5a2953261213032105163326121303210)) = box5382_6_gram0_run0 := by decide +kernel

private def box5382_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram0_run0.bind (run row5382Orientation.signs 8 0x657276206032326121303210326121303210b2a5))).map Grid.toRows)
private def box5382_6_gram0_run8 : Option (Grid 12) := box5382_6_gram0_run8Rows.map Grid.ofRows
private theorem box5382_6_gram0_run8_eq : (box5382_6_gram0_run0.bind (run row5382Orientation.signs 8 0x657276206032326121303210326121303210b2a5)) = box5382_6_gram0_run8 := by decide +kernel

private def box5382_6_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram0_run8.bind (run row5382Orientation.signs 2 0x65727620))).map Grid.toRows)
private def box5382_6_gram0_run16 : Option (Grid 12) := box5382_6_gram0_run16Rows.map Grid.ofRows
private theorem box5382_6_gram0_run16_eq : (box5382_6_gram0_run8.bind (run row5382Orientation.signs 2 0x65727620)) = box5382_6_gram0_run16 := by decide +kernel

private theorem box5382_6_gram0_run : box5382_6_start.bind (run row5382Orientation.signs 18 0x657276206032326121303210326121303210b2a5a2953261213032105163326121303210) = box5382_6_gram0_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0x657276206032326121303210326121303210b2a5a2953261213032105163326121303210 box5382_6_gram0_run0_eq (run_from_eq row5382Orientation.signs 8 2 0x657276206032326121303210326121303210b2a5 box5382_6_gram0_run8_eq (box5382_6_gram0_run16_eq))

private def box5382_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram0_run16 0 0 5 6 (110521575837994) false).map Grid.toRows)
private def box5382_6_gram0_left : Option (Grid 12) := box5382_6_gram0_leftRows.map Grid.ofRows
private theorem box5382_6_gram0_left_eq : splitChild? row5382Orientation.signs box5382_6_gram0_run16 0 0 5 6 (110521575837994) false = box5382_6_gram0_left := by decide +kernel

private def box5382_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram0_run16 0 0 5 6 (110521575837994) true).map Grid.toRows)
private def box5382_6_gram0_right : Option (Grid 12) := box5382_6_gram0_rightRows.map Grid.ofRows
private theorem box5382_6_gram0_right_eq : splitChild? row5382Orientation.signs box5382_6_gram0_run16 0 0 5 6 (110521575837994) true = box5382_6_gram0_right := by decide +kernel

private def box5382_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram0_left.bind (run row5382Orientation.signs 8 0x936232102130321032612130321032612130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_6_gram1_run0 : Option (Grid 12) := box5382_6_gram1_run0Rows.map Grid.ofRows
private theorem box5382_6_gram1_run0_eq : (box5382_6_gram0_left.bind (run row5382Orientation.signs 8 0x936232102130321032612130321032612130321032612130321076b5326121303210)) = box5382_6_gram1_run0 := by decide +kernel

private def box5382_6_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram1_run0.bind (run row5382Orientation.signs 8 0x936232102130321032612130321032612130))).map Grid.toRows)
private def box5382_6_gram1_run8 : Option (Grid 12) := box5382_6_gram1_run8Rows.map Grid.ofRows
private theorem box5382_6_gram1_run8_eq : (box5382_6_gram1_run0.bind (run row5382Orientation.signs 8 0x936232102130321032612130321032612130)) = box5382_6_gram1_run8 := by decide +kernel

private def box5382_6_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram1_run8.bind (run row5382Orientation.signs 1 0x9362))).map Grid.toRows)
private def box5382_6_gram1_run16 : Option (Grid 12) := box5382_6_gram1_run16Rows.map Grid.ofRows
private theorem box5382_6_gram1_run16_eq : (box5382_6_gram1_run8.bind (run row5382Orientation.signs 1 0x9362)) = box5382_6_gram1_run16 := by decide +kernel

private theorem box5382_6_gram1_run : box5382_6_gram0_left.bind (run row5382Orientation.signs 17 0x936232102130321032612130321032612130321032612130321076b5326121303210) = box5382_6_gram1_run16 :=
  run_from_eq row5382Orientation.signs 8 9 0x936232102130321032612130321032612130321032612130321076b5326121303210 box5382_6_gram1_run0_eq (run_from_eq row5382Orientation.signs 8 1 0x936232102130321032612130321032612130 box5382_6_gram1_run8_eq (box5382_6_gram1_run16_eq))

private def box5382_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram1_run16 0 0 6 7 (108898195338819) false).map Grid.toRows)
private def box5382_6_gram1_left : Option (Grid 12) := box5382_6_gram1_leftRows.map Grid.ofRows
private theorem box5382_6_gram1_left_eq : splitChild? row5382Orientation.signs box5382_6_gram1_run16 0 0 6 7 (108898195338819) false = box5382_6_gram1_left := by decide +kernel

private def box5382_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram1_run16 0 0 6 7 (108898195338819) true).map Grid.toRows)
private def box5382_6_gram1_right : Option (Grid 12) := box5382_6_gram1_rightRows.map Grid.ofRows
private theorem box5382_6_gram1_right_eq : splitChild? row5382Orientation.signs box5382_6_gram1_run16 0 0 6 7 (108898195338819) true = box5382_6_gram1_right := by decide +kernel

private theorem box5382_6_gram2_run : box5382_6_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_6_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_6_gram1_left

private def box5382_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram1_left 0 0 5 6 (65292841961986) false).map Grid.toRows)
private def box5382_6_gram2_left : Option (Grid 12) := box5382_6_gram2_leftRows.map Grid.ofRows
private theorem box5382_6_gram2_left_eq : splitChild? row5382Orientation.signs box5382_6_gram1_left 0 0 5 6 (65292841961986) false = box5382_6_gram2_left := by decide +kernel

private def box5382_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram1_left 0 0 5 6 (65292841961986) true).map Grid.toRows)
private def box5382_6_gram2_right : Option (Grid 12) := box5382_6_gram2_rightRows.map Grid.ofRows
private theorem box5382_6_gram2_right_eq : splitChild? row5382Orientation.signs box5382_6_gram1_left 0 0 5 6 (65292841961986) true = box5382_6_gram2_right := by decide +kernel

private def box5382_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675))).map Grid.toRows)
private def box5382_6_gram3_run0 : Option (Grid 12) := box5382_6_gram3_run0Rows.map Grid.ofRows
private theorem box5382_6_gram3_run0_eq : (box5382_6_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675)) = box5382_6_gram3_run0 := by decide +kernel

private theorem box5382_6_gram3_run : box5382_6_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675) = box5382_6_gram3_run0 :=
  box5382_6_gram3_run0_eq

private def box5382_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram3_run0 0 0 6 7 (70423424541819) false).map Grid.toRows)
private def box5382_6_gram3_left : Option (Grid 12) := box5382_6_gram3_leftRows.map Grid.ofRows
private theorem box5382_6_gram3_left_eq : splitChild? row5382Orientation.signs box5382_6_gram3_run0 0 0 6 7 (70423424541819) false = box5382_6_gram3_left := by decide +kernel

private def box5382_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram3_run0 0 0 6 7 (70423424541819) true).map Grid.toRows)
private def box5382_6_gram3_right : Option (Grid 12) := box5382_6_gram3_rightRows.map Grid.ofRows
private theorem box5382_6_gram3_right_eq : splitChild? row5382Orientation.signs box5382_6_gram3_run0 0 0 6 7 (70423424541819) true = box5382_6_gram3_right := by decide +kernel

private def box5382_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_6_gram4_run0 : Option (Grid 12) := box5382_6_gram4_run0Rows.map Grid.ofRows
private theorem box5382_6_gram4_run0_eq : (box5382_6_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_6_gram4_run0 := by decide +kernel

private theorem box5382_6_gram4_run : box5382_6_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_6_gram4_run0 :=
  box5382_6_gram4_run0_eq

def box5382_6_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_6_gram4_checked : box5382_6_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_6_gram4_run (by decide +kernel)

private def box5382_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram3_right.bind (run row5382Orientation.signs 8 0x713272307130329793767263706397a293627062603232603210a2757263716260322130321032602130603232606072))).map Grid.toRows)
private def box5382_6_gram5_run0 : Option (Grid 12) := box5382_6_gram5_run0Rows.map Grid.ofRows
private theorem box5382_6_gram5_run0_eq : (box5382_6_gram3_right.bind (run row5382Orientation.signs 8 0x713272307130329793767263706397a293627062603232603210a2757263716260322130321032602130603232606072)) = box5382_6_gram5_run0 := by decide +kernel

private def box5382_6_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram5_run0.bind (run row5382Orientation.signs 8 0x713272307130329793767263706397a293627062603232603210a27572637162))).map Grid.toRows)
private def box5382_6_gram5_run8 : Option (Grid 12) := box5382_6_gram5_run8Rows.map Grid.ofRows
private theorem box5382_6_gram5_run8_eq : (box5382_6_gram5_run0.bind (run row5382Orientation.signs 8 0x713272307130329793767263706397a293627062603232603210a27572637162)) = box5382_6_gram5_run8 := by decide +kernel

private def box5382_6_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram5_run8.bind (run row5382Orientation.signs 8 0x713272307130329793767263706397a2))).map Grid.toRows)
private def box5382_6_gram5_run16 : Option (Grid 12) := box5382_6_gram5_run16Rows.map Grid.ofRows
private theorem box5382_6_gram5_run16_eq : (box5382_6_gram5_run8.bind (run row5382Orientation.signs 8 0x713272307130329793767263706397a2)) = box5382_6_gram5_run16 := by decide +kernel

private theorem box5382_6_gram5_run : box5382_6_gram3_right.bind (run row5382Orientation.signs 24 0x713272307130329793767263706397a293627062603232603210a2757263716260322130321032602130603232606072) = box5382_6_gram5_run16 :=
  run_from_eq row5382Orientation.signs 8 16 0x713272307130329793767263706397a293627062603232603210a2757263716260322130321032602130603232606072 box5382_6_gram5_run0_eq (run_from_eq row5382Orientation.signs 8 8 0x713272307130329793767263706397a293627062603232603210a27572637162 box5382_6_gram5_run8_eq (box5382_6_gram5_run16_eq))

def box5382_6_gram5 : Tree 12 := .close 24 0x713272307130329793767263706397a293627062603232603210a2757263716260322130321032602130603232606072
private theorem box5382_6_gram5_checked : box5382_6_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_6_gram5_run (by decide +kernel)

def box5382_6_gram3 : Tree 12 := .split 3 0xa2b5b265b675 6 7 (70423424541819) box5382_6_gram4 box5382_6_gram5
private theorem box5382_6_gram3_checked : box5382_6_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_6_gram3_run box5382_6_gram3_left_eq box5382_6_gram3_right_eq box5382_6_gram4_checked box5382_6_gram5_checked

private def box5382_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram2_right.bind (run row5382Orientation.signs 1 0x5162))).map Grid.toRows)
private def box5382_6_gram6_run0 : Option (Grid 12) := box5382_6_gram6_run0Rows.map Grid.ofRows
private theorem box5382_6_gram6_run0_eq : (box5382_6_gram2_right.bind (run row5382Orientation.signs 1 0x5162)) = box5382_6_gram6_run0 := by decide +kernel

private theorem box5382_6_gram6_run : box5382_6_gram2_right.bind (run row5382Orientation.signs 1 0x5162) = box5382_6_gram6_run0 :=
  box5382_6_gram6_run0_eq

private def box5382_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram6_run0 0 0 6 7 (70423424541819) false).map Grid.toRows)
private def box5382_6_gram6_left : Option (Grid 12) := box5382_6_gram6_leftRows.map Grid.ofRows
private theorem box5382_6_gram6_left_eq : splitChild? row5382Orientation.signs box5382_6_gram6_run0 0 0 6 7 (70423424541819) false = box5382_6_gram6_left := by decide +kernel

private def box5382_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram6_run0 0 0 6 7 (70423424541819) true).map Grid.toRows)
private def box5382_6_gram6_right : Option (Grid 12) := box5382_6_gram6_rightRows.map Grid.ofRows
private theorem box5382_6_gram6_right_eq : splitChild? row5382Orientation.signs box5382_6_gram6_run0 0 0 6 7 (70423424541819) true = box5382_6_gram6_right := by decide +kernel

private def box5382_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram6_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_6_gram7_run0 : Option (Grid 12) := box5382_6_gram7_run0Rows.map Grid.ofRows
private theorem box5382_6_gram7_run0_eq : (box5382_6_gram6_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_6_gram7_run0 := by decide +kernel

private theorem box5382_6_gram7_run : box5382_6_gram6_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_6_gram7_run0 :=
  box5382_6_gram7_run0_eq

def box5382_6_gram7 : Tree 12 := .close 2 0x20636072
private theorem box5382_6_gram7_checked : box5382_6_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box5382_6_gram7_run (by decide +kernel)

private def box5382_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram6_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b062b2a5a295b265b0735062603295613260b387b6756072))).map Grid.toRows)
private def box5382_6_gram8_run0 : Option (Grid 12) := box5382_6_gram8_run0Rows.map Grid.ofRows
private theorem box5382_6_gram8_run0_eq : (box5382_6_gram6_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b062b2a5a295b265b0735062603295613260b387b6756072)) = box5382_6_gram8_run0 := by decide +kernel

private def box5382_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram8_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b062b2a5a295b265))).map Grid.toRows)
private def box5382_6_gram8_run8 : Option (Grid 12) := box5382_6_gram8_run8Rows.map Grid.ofRows
private theorem box5382_6_gram8_run8_eq : (box5382_6_gram8_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b062b2a5a295b265)) = box5382_6_gram8_run8 := by decide +kernel

private def box5382_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram8_run8.bind (run row5382Orientation.signs 1 0xb031))).map Grid.toRows)
private def box5382_6_gram8_run16 : Option (Grid 12) := box5382_6_gram8_run16Rows.map Grid.ofRows
private theorem box5382_6_gram8_run16_eq : (box5382_6_gram8_run8.bind (run row5382Orientation.signs 1 0xb031)) = box5382_6_gram8_run16 := by decide +kernel

private theorem box5382_6_gram8_run : box5382_6_gram6_right.bind (run row5382Orientation.signs 17 0xb031b370b130b120b075b062b2a5a295b265b0735062603295613260b387b6756072) = box5382_6_gram8_run16 :=
  run_from_eq row5382Orientation.signs 8 9 0xb031b370b130b120b075b062b2a5a295b265b0735062603295613260b387b6756072 box5382_6_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 1 0xb031b370b130b120b075b062b2a5a295b265 box5382_6_gram8_run8_eq (box5382_6_gram8_run16_eq))

def box5382_6_gram8 : Tree 12 := .close 17 0xb031b370b130b120b075b062b2a5a295b265b0735062603295613260b387b6756072
private theorem box5382_6_gram8_checked : box5382_6_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box5382_6_gram8_run (by decide +kernel)

def box5382_6_gram6 : Tree 12 := .split 1 0x5162 6 7 (70423424541819) box5382_6_gram7 box5382_6_gram8
private theorem box5382_6_gram6_checked : box5382_6_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_6_gram6_run box5382_6_gram6_left_eq box5382_6_gram6_right_eq box5382_6_gram7_checked box5382_6_gram8_checked

def box5382_6_gram2 : Tree 12 := .split 0 0x0 5 6 (65292841961986) box5382_6_gram3 box5382_6_gram6
private theorem box5382_6_gram2_checked : box5382_6_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_6_gram2_run box5382_6_gram2_left_eq box5382_6_gram2_right_eq box5382_6_gram3_checked box5382_6_gram6_checked

private def box5382_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram1_right.bind (run row5382Orientation.signs 8 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5b6a795a79763))).map Grid.toRows)
private def box5382_6_gram9_run0 : Option (Grid 12) := box5382_6_gram9_run0Rows.map Grid.ofRows
private theorem box5382_6_gram9_run0_eq : (box5382_6_gram1_right.bind (run row5382Orientation.signs 8 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5b6a795a79763)) = box5382_6_gram9_run0 := by decide +kernel

private def box5382_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram9_run0.bind (run row5382Orientation.signs 8 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a7))).map Grid.toRows)
private def box5382_6_gram9_run8 : Option (Grid 12) := box5382_6_gram9_run8Rows.map Grid.ofRows
private theorem box5382_6_gram9_run8_eq : (box5382_6_gram9_run0.bind (run row5382Orientation.signs 8 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a7)) = box5382_6_gram9_run8 := by decide +kernel

private def box5382_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram9_run8.bind (run row5382Orientation.signs 8 0xa3b795a797a595a7b38797a595a797a595a7))).map Grid.toRows)
private def box5382_6_gram9_run16 : Option (Grid 12) := box5382_6_gram9_run16Rows.map Grid.ofRows
private theorem box5382_6_gram9_run16_eq : (box5382_6_gram9_run8.bind (run row5382Orientation.signs 8 0xa3b795a797a595a7b38797a595a797a595a7)) = box5382_6_gram9_run16 := by decide +kernel

private def box5382_6_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram9_run16.bind (run row5382Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box5382_6_gram9_run24 : Option (Grid 12) := box5382_6_gram9_run24Rows.map Grid.ofRows
private theorem box5382_6_gram9_run24_eq : (box5382_6_gram9_run16.bind (run row5382Orientation.signs 1 0xa3b7)) = box5382_6_gram9_run24 := by decide +kernel

private theorem box5382_6_gram9_run : box5382_6_gram1_right.bind (run row5382Orientation.signs 25 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5b6a795a79763) = box5382_6_gram9_run24 :=
  run_from_eq row5382Orientation.signs 8 17 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5b6a795a79763 box5382_6_gram9_run0_eq (run_from_eq row5382Orientation.signs 8 9 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a7 box5382_6_gram9_run8_eq (run_from_eq row5382Orientation.signs 8 1 0xa3b795a797a595a7b38797a595a797a595a7 box5382_6_gram9_run16_eq (box5382_6_gram9_run24_eq)))

private def box5382_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram9_run24 0 0 5 6 (64000621660120) false).map Grid.toRows)
private def box5382_6_gram9_left : Option (Grid 12) := box5382_6_gram9_leftRows.map Grid.ofRows
private theorem box5382_6_gram9_left_eq : splitChild? row5382Orientation.signs box5382_6_gram9_run24 0 0 5 6 (64000621660120) false = box5382_6_gram9_left := by decide +kernel

private def box5382_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_6_gram9_run24 0 0 5 6 (64000621660120) true).map Grid.toRows)
private def box5382_6_gram9_right : Option (Grid 12) := box5382_6_gram9_rightRows.map Grid.ofRows
private theorem box5382_6_gram9_right_eq : splitChild? row5382Orientation.signs box5382_6_gram9_run24 0 0 5 6 (64000621660120) true = box5382_6_gram9_right := by decide +kernel

private def box5382_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram9_left.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a597639362213095a732969376827676b597a5))).map Grid.toRows)
private def box5382_6_gram10_run0 : Option (Grid 12) := box5382_6_gram10_run0Rows.map Grid.ofRows
private theorem box5382_6_gram10_run0_eq : (box5382_6_gram9_left.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a597639362213095a732969376827676b597a5)) = box5382_6_gram10_run0 := by decide +kernel

private def box5382_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram10_run0.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a59763))).map Grid.toRows)
private def box5382_6_gram10_run8 : Option (Grid 12) := box5382_6_gram10_run8Rows.map Grid.ofRows
private theorem box5382_6_gram10_run8_eq : (box5382_6_gram10_run0.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a59763)) = box5382_6_gram10_run8 := by decide +kernel

private def box5382_6_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram10_run8.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a597639362))).map Grid.toRows)
private def box5382_6_gram10_run16 : Option (Grid 12) := box5382_6_gram10_run16Rows.map Grid.ofRows
private theorem box5382_6_gram10_run16_eq : (box5382_6_gram10_run8.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a597639362)) = box5382_6_gram10_run16 := by decide +kernel

private def box5382_6_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram10_run16.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a591848162983297329532))).map Grid.toRows)
private def box5382_6_gram10_run24 : Option (Grid 12) := box5382_6_gram10_run24Rows.map Grid.ofRows
private theorem box5382_6_gram10_run24_eq : (box5382_6_gram10_run16.bind (run row5382Orientation.signs 8 0x9352953293212130321095a73296937697a591848162983297329532)) = box5382_6_gram10_run24 := by decide +kernel

private def box5382_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram10_run24.bind (run row5382Orientation.signs 6 0x9352953293212130321095a7))).map Grid.toRows)
private def box5382_6_gram10_run32 : Option (Grid 12) := box5382_6_gram10_run32Rows.map Grid.ofRows
private theorem box5382_6_gram10_run32_eq : (box5382_6_gram10_run24.bind (run row5382Orientation.signs 6 0x9352953293212130321095a7)) = box5382_6_gram10_run32 := by decide +kernel

private theorem box5382_6_gram10_run : box5382_6_gram9_left.bind (run row5382Orientation.signs 38 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a597639362213095a732969376827676b597a5) = box5382_6_gram10_run32 :=
  run_from_eq row5382Orientation.signs 8 30 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a597639362213095a732969376827676b597a5 box5382_6_gram10_run0_eq (run_from_eq row5382Orientation.signs 8 22 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a59763 box5382_6_gram10_run8_eq (run_from_eq row5382Orientation.signs 8 14 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a597639362 box5382_6_gram10_run16_eq (run_from_eq row5382Orientation.signs 8 6 0x9352953293212130321095a73296937697a591848162983297329532 box5382_6_gram10_run24_eq (box5382_6_gram10_run32_eq))))

def box5382_6_gram10 : Tree 12 := .close 38 0x9352953293212130321095a73296937697a5918481629832973295322130321095a73296937697a59763936295322130321095a73296937697a597639362213095a732969376827676b597a5
private theorem box5382_6_gram10_checked : box5382_6_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box5382_6_gram10_run (by decide +kernel)

private def box5382_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram9_right.bind (run row5382Orientation.signs 8 0xb075b073706350636053b0625062603265a73296937676b5b265a673))).map Grid.toRows)
private def box5382_6_gram11_run0 : Option (Grid 12) := box5382_6_gram11_run0Rows.map Grid.ofRows
private theorem box5382_6_gram11_run0_eq : (box5382_6_gram9_right.bind (run row5382Orientation.signs 8 0xb075b073706350636053b0625062603265a73296937676b5b265a673)) = box5382_6_gram11_run0 := by decide +kernel

private def box5382_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram11_run0.bind (run row5382Orientation.signs 6 0xb075b073706350636053b062))).map Grid.toRows)
private def box5382_6_gram11_run8 : Option (Grid 12) := box5382_6_gram11_run8Rows.map Grid.ofRows
private theorem box5382_6_gram11_run8_eq : (box5382_6_gram11_run0.bind (run row5382Orientation.signs 6 0xb075b073706350636053b062)) = box5382_6_gram11_run8 := by decide +kernel

private theorem box5382_6_gram11_run : box5382_6_gram9_right.bind (run row5382Orientation.signs 14 0xb075b073706350636053b0625062603265a73296937676b5b265a673) = box5382_6_gram11_run8 :=
  run_from_eq row5382Orientation.signs 8 6 0xb075b073706350636053b0625062603265a73296937676b5b265a673 box5382_6_gram11_run0_eq (box5382_6_gram11_run8_eq)

def box5382_6_gram11 : Tree 12 := .close 14 0xb075b073706350636053b0625062603265a73296937676b5b265a673
private theorem box5382_6_gram11_checked : box5382_6_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box5382_6_gram11_run (by decide +kernel)

def box5382_6_gram9 : Tree 12 := .split 25 0xa3b795a797a595a7b38797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a595a797a5b6a795a79763 5 6 (64000621660120) box5382_6_gram10 box5382_6_gram11
private theorem box5382_6_gram9_checked : box5382_6_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_6_gram9_run box5382_6_gram9_left_eq box5382_6_gram9_right_eq box5382_6_gram10_checked box5382_6_gram11_checked

def box5382_6_gram1 : Tree 12 := .split 17 0x936232102130321032612130321032612130321032612130321076b5326121303210 6 7 (108898195338819) box5382_6_gram2 box5382_6_gram9
private theorem box5382_6_gram1_checked : box5382_6_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_6_gram1_run box5382_6_gram1_left_eq box5382_6_gram1_right_eq box5382_6_gram2_checked box5382_6_gram9_checked

private def box5382_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram0_right.bind (run row5382Orientation.signs 8 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a2959365956351625062b652605221303210))).map Grid.toRows)
private def box5382_6_gram12_run0 : Option (Grid 12) := box5382_6_gram12_run0Rows.map Grid.ofRows
private theorem box5382_6_gram12_run0_eq : (box5382_6_gram0_right.bind (run row5382Orientation.signs 8 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a2959365956351625062b652605221303210)) = box5382_6_gram12_run0 := by decide +kernel

private def box5382_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram12_run0.bind (run row5382Orientation.signs 8 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a295))).map Grid.toRows)
private def box5382_6_gram12_run8 : Option (Grid 12) := box5382_6_gram12_run8Rows.map Grid.ofRows
private theorem box5382_6_gram12_run8_eq : (box5382_6_gram12_run0.bind (run row5382Orientation.signs 8 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a295)) = box5382_6_gram12_run8 := by decide +kernel

private def box5382_6_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_6_gram12_run8.bind (run row5382Orientation.signs 8 0xa095a0759075906360725062a0526032))).map Grid.toRows)
private def box5382_6_gram12_run16 : Option (Grid 12) := box5382_6_gram12_run16Rows.map Grid.ofRows
private theorem box5382_6_gram12_run16_eq : (box5382_6_gram12_run8.bind (run row5382Orientation.signs 8 0xa095a0759075906360725062a0526032)) = box5382_6_gram12_run16 := by decide +kernel

private theorem box5382_6_gram12_run : box5382_6_gram0_right.bind (run row5382Orientation.signs 24 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a2959365956351625062b652605221303210) = box5382_6_gram12_run16 :=
  run_from_eq row5382Orientation.signs 8 16 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a2959365956351625062b652605221303210 box5382_6_gram12_run0_eq (run_from_eq row5382Orientation.signs 8 8 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a295 box5382_6_gram12_run8_eq (box5382_6_gram12_run16_eq))

def box5382_6_gram12 : Tree 12 := .close 24 0xa095a0759075906360725062a0526032956132615130321065a776b597a5a2959365956351625062b652605221303210
private theorem box5382_6_gram12_checked : box5382_6_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_6_gram12_run (by decide +kernel)

def box5382_6_gram0 : Tree 12 := .split 18 0x657276206032326121303210326121303210b2a5a2953261213032105163326121303210 5 6 (110521575837994) box5382_6_gram1 box5382_6_gram12
private theorem box5382_6_gram0_checked : box5382_6_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_6_start = true :=
  Tree.checkToFrom_split_eq box5382_6_gram0_run box5382_6_gram0_left_eq box5382_6_gram0_right_eq box5382_6_gram1_checked box5382_6_gram12_checked

def box5382_6 : CoherenceTree 12 := .box box5382_6_gram0

theorem box5382_6_checked : box5382_6.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5382_6_gram0)
    box5382_6_start_eq box5382_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
