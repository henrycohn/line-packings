module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box5091_5_start : Option (Grid 12) := box5091_5_startRows.map Grid.ofRows
private theorem box5091_5_start_eq : (some (angleStart row5091Pattern row5091Cuts (205635062673177, 206004498580110))) = box5091_5_start := by decide +kernel

private def box5091_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_start.bind (run row5091Orientation.signs 8 0x65b240312130b5a97483516343813261))).map Grid.toRows)
private def box5091_5_gram0_run0 : Option (Grid 12) := box5091_5_gram0_run0Rows.map Grid.ofRows
private theorem box5091_5_gram0_run0_eq : (box5091_5_start.bind (run row5091Orientation.signs 8 0x65b240312130b5a97483516343813261)) = box5091_5_gram0_run0 := by decide +kernel

private theorem box5091_5_gram0_run : box5091_5_start.bind (run row5091Orientation.signs 8 0x65b240312130b5a97483516343813261) = box5091_5_gram0_run0 :=
  box5091_5_gram0_run0_eq

private def box5091_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram0_run0 0 0 6 7 (120701740831308) false).map Grid.toRows)
private def box5091_5_gram0_left : Option (Grid 12) := box5091_5_gram0_leftRows.map Grid.ofRows
private theorem box5091_5_gram0_left_eq : splitChild? row5091Orientation.signs box5091_5_gram0_run0 0 0 6 7 (120701740831308) false = box5091_5_gram0_left := by decide +kernel

private def box5091_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram0_run0 0 0 6 7 (120701740831308) true).map Grid.toRows)
private def box5091_5_gram0_right : Option (Grid 12) := box5091_5_gram0_rightRows.map Grid.ofRows
private theorem box5091_5_gram0_right_eq : splitChild? row5091Orientation.signs box5091_5_gram0_run0 0 0 6 7 (120701740831308) true = box5091_5_gram0_right := by decide +kernel

private def box5091_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram0_left.bind (run row5091Orientation.signs 6 0x2130321032b7b37621303210))).map Grid.toRows)
private def box5091_5_gram1_run0 : Option (Grid 12) := box5091_5_gram1_run0Rows.map Grid.ofRows
private theorem box5091_5_gram1_run0_eq : (box5091_5_gram0_left.bind (run row5091Orientation.signs 6 0x2130321032b7b37621303210)) = box5091_5_gram1_run0 := by decide +kernel

private theorem box5091_5_gram1_run : box5091_5_gram0_left.bind (run row5091Orientation.signs 6 0x2130321032b7b37621303210) = box5091_5_gram1_run0 :=
  box5091_5_gram1_run0_eq

private def box5091_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram1_run0 0 0 5 6 (104008834392724) false).map Grid.toRows)
private def box5091_5_gram1_left : Option (Grid 12) := box5091_5_gram1_leftRows.map Grid.ofRows
private theorem box5091_5_gram1_left_eq : splitChild? row5091Orientation.signs box5091_5_gram1_run0 0 0 5 6 (104008834392724) false = box5091_5_gram1_left := by decide +kernel

private def box5091_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram1_run0 0 0 5 6 (104008834392724) true).map Grid.toRows)
private def box5091_5_gram1_right : Option (Grid 12) := box5091_5_gram1_rightRows.map Grid.ofRows
private theorem box5091_5_gram1_right_eq : splitChild? row5091Orientation.signs box5091_5_gram1_run0 0 0 5 6 (104008834392724) true = box5091_5_gram1_right := by decide +kernel

private def box5091_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram1_left.bind (run row5091Orientation.signs 8 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b3762130762032b7b376603276203210603221303210))).map Grid.toRows)
private def box5091_5_gram2_run0 : Option (Grid 12) := box5091_5_gram2_run0Rows.map Grid.ofRows
private theorem box5091_5_gram2_run0_eq : (box5091_5_gram1_left.bind (run row5091Orientation.signs 8 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b3762130762032b7b376603276203210603221303210)) = box5091_5_gram2_run0 := by decide +kernel

private def box5091_5_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram2_run0.bind (run row5091Orientation.signs 8 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b37621307620))).map Grid.toRows)
private def box5091_5_gram2_run8 : Option (Grid 12) := box5091_5_gram2_run8Rows.map Grid.ofRows
private theorem box5091_5_gram2_run8_eq : (box5091_5_gram2_run0.bind (run row5091Orientation.signs 8 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b37621307620)) = box5091_5_gram2_run8 := by decide +kernel

private def box5091_5_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram2_run8.bind (run row5091Orientation.signs 8 0xa38732102130321032b7b3762130762032b7b37660327620))).map Grid.toRows)
private def box5091_5_gram2_run16 : Option (Grid 12) := box5091_5_gram2_run16Rows.map Grid.ofRows
private theorem box5091_5_gram2_run16_eq : (box5091_5_gram2_run8.bind (run row5091Orientation.signs 8 0xa38732102130321032b7b3762130762032b7b37660327620)) = box5091_5_gram2_run16 := by decide +kernel

private def box5091_5_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram2_run16.bind (run row5091Orientation.signs 4 0xa387321021303210))).map Grid.toRows)
private def box5091_5_gram2_run24 : Option (Grid 12) := box5091_5_gram2_run24Rows.map Grid.ofRows
private theorem box5091_5_gram2_run24_eq : (box5091_5_gram2_run16.bind (run row5091Orientation.signs 4 0xa387321021303210)) = box5091_5_gram2_run24 := by decide +kernel

private theorem box5091_5_gram2_run : box5091_5_gram1_left.bind (run row5091Orientation.signs 28 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b3762130762032b7b376603276203210603221303210) = box5091_5_gram2_run24 :=
  run_from_eq row5091Orientation.signs 8 20 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b3762130762032b7b376603276203210603221303210 box5091_5_gram2_run0_eq (run_from_eq row5091Orientation.signs 8 12 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b37621307620 box5091_5_gram2_run8_eq (run_from_eq row5091Orientation.signs 8 4 0xa38732102130321032b7b3762130762032b7b37660327620 box5091_5_gram2_run16_eq (box5091_5_gram2_run24_eq)))

private def box5091_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram2_run24 0 0 5 6 (61496194315205) false).map Grid.toRows)
private def box5091_5_gram2_left : Option (Grid 12) := box5091_5_gram2_leftRows.map Grid.ofRows
private theorem box5091_5_gram2_left_eq : splitChild? row5091Orientation.signs box5091_5_gram2_run24 0 0 5 6 (61496194315205) false = box5091_5_gram2_left := by decide +kernel

private def box5091_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram2_run24 0 0 5 6 (61496194315205) true).map Grid.toRows)
private def box5091_5_gram2_right : Option (Grid 12) := box5091_5_gram2_rightRows.map Grid.ofRows
private theorem box5091_5_gram2_right_eq : splitChild? row5091Orientation.signs box5091_5_gram2_run24 0 0 5 6 (61496194315205) true = box5091_5_gram2_right := by decide +kernel

private theorem box5091_5_gram3_run : box5091_5_gram2_left.bind (run row5091Orientation.signs 0 0x0) = box5091_5_gram2_left :=
  run_from_zero row5091Orientation.signs 0 box5091_5_gram2_left

private def box5091_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram2_left 0 0 6 7 (79957778182063) false).map Grid.toRows)
private def box5091_5_gram3_left : Option (Grid 12) := box5091_5_gram3_leftRows.map Grid.ofRows
private theorem box5091_5_gram3_left_eq : splitChild? row5091Orientation.signs box5091_5_gram2_left 0 0 6 7 (79957778182063) false = box5091_5_gram3_left := by decide +kernel

private def box5091_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram2_left 0 0 6 7 (79957778182063) true).map Grid.toRows)
private def box5091_5_gram3_right : Option (Grid 12) := box5091_5_gram3_rightRows.map Grid.ofRows
private theorem box5091_5_gram3_right_eq : splitChild? row5091Orientation.signs box5091_5_gram2_left 0 0 6 7 (79957778182063) true = box5091_5_gram3_right := by decide +kernel

private def box5091_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram3_left.bind (run row5091Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5091_5_gram4_run0 : Option (Grid 12) := box5091_5_gram4_run0Rows.map Grid.ofRows
private theorem box5091_5_gram4_run0_eq : (box5091_5_gram3_left.bind (run row5091Orientation.signs 2 0x20636072)) = box5091_5_gram4_run0 := by decide +kernel

private theorem box5091_5_gram4_run : box5091_5_gram3_left.bind (run row5091Orientation.signs 2 0x20636072) = box5091_5_gram4_run0 :=
  box5091_5_gram4_run0_eq

def box5091_5_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5091_5_gram4_checked : box5091_5_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box5091_5_gram4_run (by decide +kernel)

private def box5091_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram3_right.bind (run row5091Orientation.signs 8 0x3210217661732173716361727132213032102130321032b77263b372213032b7b376))).map Grid.toRows)
private def box5091_5_gram5_run0 : Option (Grid 12) := box5091_5_gram5_run0Rows.map Grid.ofRows
private theorem box5091_5_gram5_run0_eq : (box5091_5_gram3_right.bind (run row5091Orientation.signs 8 0x3210217661732173716361727132213032102130321032b77263b372213032b7b376)) = box5091_5_gram5_run0 := by decide +kernel

private def box5091_5_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram5_run0.bind (run row5091Orientation.signs 8 0x321021766173217371636172713221303210))).map Grid.toRows)
private def box5091_5_gram5_run8 : Option (Grid 12) := box5091_5_gram5_run8Rows.map Grid.ofRows
private theorem box5091_5_gram5_run8_eq : (box5091_5_gram5_run0.bind (run row5091Orientation.signs 8 0x321021766173217371636172713221303210)) = box5091_5_gram5_run8 := by decide +kernel

private def box5091_5_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram5_run8.bind (run row5091Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5091_5_gram5_run16 : Option (Grid 12) := box5091_5_gram5_run16Rows.map Grid.ofRows
private theorem box5091_5_gram5_run16_eq : (box5091_5_gram5_run8.bind (run row5091Orientation.signs 1 0x3210)) = box5091_5_gram5_run16 := by decide +kernel

private theorem box5091_5_gram5_run : box5091_5_gram3_right.bind (run row5091Orientation.signs 17 0x3210217661732173716361727132213032102130321032b77263b372213032b7b376) = box5091_5_gram5_run16 :=
  run_from_eq row5091Orientation.signs 8 9 0x3210217661732173716361727132213032102130321032b77263b372213032b7b376 box5091_5_gram5_run0_eq (run_from_eq row5091Orientation.signs 8 1 0x321021766173217371636172713221303210 box5091_5_gram5_run8_eq (box5091_5_gram5_run16_eq))

def box5091_5_gram5 : Tree 12 := .close 17 0x3210217661732173716361727132213032102130321032b77263b372213032b7b376
private theorem box5091_5_gram5_checked : box5091_5_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box5091_5_gram5_run (by decide +kernel)

def box5091_5_gram3 : Tree 12 := .split 0 0x0 6 7 (79957778182063) box5091_5_gram4 box5091_5_gram5
private theorem box5091_5_gram3_checked : box5091_5_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box5091_5_gram3_run box5091_5_gram3_left_eq box5091_5_gram3_right_eq box5091_5_gram4_checked box5091_5_gram5_checked

private def box5091_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram2_right.bind (run row5091Orientation.signs 8 0xb3a5a375b573b5635341513051205062))).map Grid.toRows)
private def box5091_5_gram6_run0 : Option (Grid 12) := box5091_5_gram6_run0Rows.map Grid.ofRows
private theorem box5091_5_gram6_run0_eq : (box5091_5_gram2_right.bind (run row5091Orientation.signs 8 0xb3a5a375b573b5635341513051205062)) = box5091_5_gram6_run0 := by decide +kernel

private theorem box5091_5_gram6_run : box5091_5_gram2_right.bind (run row5091Orientation.signs 8 0xb3a5a375b573b5635341513051205062) = box5091_5_gram6_run0 :=
  box5091_5_gram6_run0_eq

def box5091_5_gram6 : Tree 12 := .close 8 0xb3a5a375b573b5635341513051205062
private theorem box5091_5_gram6_checked : box5091_5_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box5091_5_gram6_run (by decide +kernel)

def box5091_5_gram2 : Tree 12 := .split 28 0xa38732102130321032b7b3762130762032b7b37660327620321060322130321032b7b3762130762032b7b376603276203210603221303210 5 6 (61496194315205) box5091_5_gram3 box5091_5_gram6
private theorem box5091_5_gram2_checked : box5091_5_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_5_gram2_run box5091_5_gram2_left_eq box5091_5_gram2_right_eq box5091_5_gram3_checked box5091_5_gram6_checked

private def box5091_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram1_right.bind (run row5091Orientation.signs 8 0x743174b0b45043505410b075b563b0637153516250626052603221303210))).map Grid.toRows)
private def box5091_5_gram7_run0 : Option (Grid 12) := box5091_5_gram7_run0Rows.map Grid.ofRows
private theorem box5091_5_gram7_run0_eq : (box5091_5_gram1_right.bind (run row5091Orientation.signs 8 0x743174b0b45043505410b075b563b0637153516250626052603221303210)) = box5091_5_gram7_run0 := by decide +kernel

private def box5091_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram7_run0.bind (run row5091Orientation.signs 7 0x743174b0b45043505410b075b563))).map Grid.toRows)
private def box5091_5_gram7_run8 : Option (Grid 12) := box5091_5_gram7_run8Rows.map Grid.ofRows
private theorem box5091_5_gram7_run8_eq : (box5091_5_gram7_run0.bind (run row5091Orientation.signs 7 0x743174b0b45043505410b075b563)) = box5091_5_gram7_run8 := by decide +kernel

private theorem box5091_5_gram7_run : box5091_5_gram1_right.bind (run row5091Orientation.signs 15 0x743174b0b45043505410b075b563b0637153516250626052603221303210) = box5091_5_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0x743174b0b45043505410b075b563b0637153516250626052603221303210 box5091_5_gram7_run0_eq (box5091_5_gram7_run8_eq)

def box5091_5_gram7 : Tree 12 := .close 15 0x743174b0b45043505410b075b563b0637153516250626052603221303210
private theorem box5091_5_gram7_checked : box5091_5_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_5_gram7_run (by decide +kernel)

def box5091_5_gram1 : Tree 12 := .split 6 0x2130321032b7b37621303210 5 6 (104008834392724) box5091_5_gram2 box5091_5_gram7
private theorem box5091_5_gram1_checked : box5091_5_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_5_gram1_run box5091_5_gram1_left_eq box5091_5_gram1_right_eq box5091_5_gram2_checked box5091_5_gram7_checked

private def box5091_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram0_right.bind (run row5091Orientation.signs 8 0x321021306032326121303210213032103261213032108062603232612130321085a7a387827665728762326121303210))).map Grid.toRows)
private def box5091_5_gram8_run0 : Option (Grid 12) := box5091_5_gram8_run0Rows.map Grid.ofRows
private theorem box5091_5_gram8_run0_eq : (box5091_5_gram0_right.bind (run row5091Orientation.signs 8 0x321021306032326121303210213032103261213032108062603232612130321085a7a387827665728762326121303210)) = box5091_5_gram8_run0 := by decide +kernel

private def box5091_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram8_run0.bind (run row5091Orientation.signs 8 0x3210213060323261213032102130321032612130321080626032326121303210))).map Grid.toRows)
private def box5091_5_gram8_run8 : Option (Grid 12) := box5091_5_gram8_run8Rows.map Grid.ofRows
private theorem box5091_5_gram8_run8_eq : (box5091_5_gram8_run0.bind (run row5091Orientation.signs 8 0x3210213060323261213032102130321032612130321080626032326121303210)) = box5091_5_gram8_run8 := by decide +kernel

private def box5091_5_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram8_run8.bind (run row5091Orientation.signs 8 0x32102130603232612130321021303210))).map Grid.toRows)
private def box5091_5_gram8_run16 : Option (Grid 12) := box5091_5_gram8_run16Rows.map Grid.ofRows
private theorem box5091_5_gram8_run16_eq : (box5091_5_gram8_run8.bind (run row5091Orientation.signs 8 0x32102130603232612130321021303210)) = box5091_5_gram8_run16 := by decide +kernel

private theorem box5091_5_gram8_run : box5091_5_gram0_right.bind (run row5091Orientation.signs 24 0x321021306032326121303210213032103261213032108062603232612130321085a7a387827665728762326121303210) = box5091_5_gram8_run16 :=
  run_from_eq row5091Orientation.signs 8 16 0x321021306032326121303210213032103261213032108062603232612130321085a7a387827665728762326121303210 box5091_5_gram8_run0_eq (run_from_eq row5091Orientation.signs 8 8 0x3210213060323261213032102130321032612130321080626032326121303210 box5091_5_gram8_run8_eq (box5091_5_gram8_run16_eq))

private def box5091_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram8_run16 0 0 5 6 (74147324608009) false).map Grid.toRows)
private def box5091_5_gram8_left : Option (Grid 12) := box5091_5_gram8_leftRows.map Grid.ofRows
private theorem box5091_5_gram8_left_eq : splitChild? row5091Orientation.signs box5091_5_gram8_run16 0 0 5 6 (74147324608009) false = box5091_5_gram8_left := by decide +kernel

private def box5091_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram8_run16 0 0 5 6 (74147324608009) true).map Grid.toRows)
private def box5091_5_gram8_right : Option (Grid 12) := box5091_5_gram8_rightRows.map Grid.ofRows
private theorem box5091_5_gram8_right_eq : splitChild? row5091Orientation.signs box5091_5_gram8_run16 0 0 5 6 (74147324608009) true = box5091_5_gram8_right := by decide +kernel

private def box5091_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram8_left.bind (run row5091Orientation.signs 8 0xb8324031b3a74381b372816293b7b376827676a5a6755063))).map Grid.toRows)
private def box5091_5_gram9_run0 : Option (Grid 12) := box5091_5_gram9_run0Rows.map Grid.ofRows
private theorem box5091_5_gram9_run0_eq : (box5091_5_gram8_left.bind (run row5091Orientation.signs 8 0xb8324031b3a74381b372816293b7b376827676a5a6755063)) = box5091_5_gram9_run0 := by decide +kernel

private def box5091_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram9_run0.bind (run row5091Orientation.signs 4 0xb8324031b3a74381))).map Grid.toRows)
private def box5091_5_gram9_run8 : Option (Grid 12) := box5091_5_gram9_run8Rows.map Grid.ofRows
private theorem box5091_5_gram9_run8_eq : (box5091_5_gram9_run0.bind (run row5091Orientation.signs 4 0xb8324031b3a74381)) = box5091_5_gram9_run8 := by decide +kernel

private theorem box5091_5_gram9_run : box5091_5_gram8_left.bind (run row5091Orientation.signs 12 0xb8324031b3a74381b372816293b7b376827676a5a6755063) = box5091_5_gram9_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0xb8324031b3a74381b372816293b7b376827676a5a6755063 box5091_5_gram9_run0_eq (box5091_5_gram9_run8_eq)

private def box5091_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram9_run8 0 0 6 7 (148407831640891) false).map Grid.toRows)
private def box5091_5_gram9_left : Option (Grid 12) := box5091_5_gram9_leftRows.map Grid.ofRows
private theorem box5091_5_gram9_left_eq : splitChild? row5091Orientation.signs box5091_5_gram9_run8 0 0 6 7 (148407831640891) false = box5091_5_gram9_left := by decide +kernel

private def box5091_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram9_run8 0 0 6 7 (148407831640891) true).map Grid.toRows)
private def box5091_5_gram9_right : Option (Grid 12) := box5091_5_gram9_rightRows.map Grid.ofRows
private theorem box5091_5_gram9_right_eq : splitChild? row5091Orientation.signs box5091_5_gram9_run8 0 0 6 7 (148407831640891) true = box5091_5_gram9_right := by decide +kernel

private def box5091_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram9_left.bind (run row5091Orientation.signs 8 0xb832b286a2b3b5a3b832b876b3768276))).map Grid.toRows)
private def box5091_5_gram10_run0 : Option (Grid 12) := box5091_5_gram10_run0Rows.map Grid.ofRows
private theorem box5091_5_gram10_run0_eq : (box5091_5_gram9_left.bind (run row5091Orientation.signs 8 0xb832b286a2b3b5a3b832b876b3768276)) = box5091_5_gram10_run0 := by decide +kernel

private theorem box5091_5_gram10_run : box5091_5_gram9_left.bind (run row5091Orientation.signs 8 0xb832b286a2b3b5a3b832b876b3768276) = box5091_5_gram10_run0 :=
  box5091_5_gram10_run0_eq

private def box5091_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram10_run0 0 0 5 6 (46565439422847) false).map Grid.toRows)
private def box5091_5_gram10_left : Option (Grid 12) := box5091_5_gram10_leftRows.map Grid.ofRows
private theorem box5091_5_gram10_left_eq : splitChild? row5091Orientation.signs box5091_5_gram10_run0 0 0 5 6 (46565439422847) false = box5091_5_gram10_left := by decide +kernel

private def box5091_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram10_run0 0 0 5 6 (46565439422847) true).map Grid.toRows)
private def box5091_5_gram10_right : Option (Grid 12) := box5091_5_gram10_rightRows.map Grid.ofRows
private theorem box5091_5_gram10_right_eq : splitChild? row5091Orientation.signs box5091_5_gram10_run0 0 0 5 6 (46565439422847) true = box5091_5_gram10_right := by decide +kernel

private def box5091_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram10_left.bind (run row5091Orientation.signs 1 0x9365))).map Grid.toRows)
private def box5091_5_gram11_run0 : Option (Grid 12) := box5091_5_gram11_run0Rows.map Grid.ofRows
private theorem box5091_5_gram11_run0_eq : (box5091_5_gram10_left.bind (run row5091Orientation.signs 1 0x9365)) = box5091_5_gram11_run0 := by decide +kernel

private theorem box5091_5_gram11_run : box5091_5_gram10_left.bind (run row5091Orientation.signs 1 0x9365) = box5091_5_gram11_run0 :=
  box5091_5_gram11_run0_eq

private def box5091_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram11_run0 0 0 6 7 (134554786236099) false).map Grid.toRows)
private def box5091_5_gram11_left : Option (Grid 12) := box5091_5_gram11_leftRows.map Grid.ofRows
private theorem box5091_5_gram11_left_eq : splitChild? row5091Orientation.signs box5091_5_gram11_run0 0 0 6 7 (134554786236099) false = box5091_5_gram11_left := by decide +kernel

private def box5091_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_5_gram11_run0 0 0 6 7 (134554786236099) true).map Grid.toRows)
private def box5091_5_gram11_right : Option (Grid 12) := box5091_5_gram11_rightRows.map Grid.ofRows
private theorem box5091_5_gram11_right_eq : splitChild? row5091Orientation.signs box5091_5_gram11_run0 0 0 6 7 (134554786236099) true = box5091_5_gram11_right := by decide +kernel

private def box5091_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram11_left.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276))).map Grid.toRows)
private def box5091_5_gram12_run0 : Option (Grid 12) := box5091_5_gram12_run0Rows.map Grid.ofRows
private theorem box5091_5_gram12_run0_eq : (box5091_5_gram11_left.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276)) = box5091_5_gram12_run0 := by decide +kernel

private def box5091_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram12_run0.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b7))).map Grid.toRows)
private def box5091_5_gram12_run8 : Option (Grid 12) := box5091_5_gram12_run8Rows.map Grid.ofRows
private theorem box5091_5_gram12_run8_eq : (box5091_5_gram12_run0.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b7)) = box5091_5_gram12_run8 := by decide +kernel

private def box5091_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram12_run8.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b563))).map Grid.toRows)
private def box5091_5_gram12_run16 : Option (Grid 12) := box5091_5_gram12_run16Rows.map Grid.ofRows
private theorem box5091_5_gram12_run16_eq : (box5091_5_gram12_run8.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b563)) = box5091_5_gram12_run16 := by decide +kernel

private def box5091_5_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram12_run16.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120))).map Grid.toRows)
private def box5091_5_gram12_run24 : Option (Grid 12) := box5091_5_gram12_run24Rows.map Grid.ofRows
private theorem box5091_5_gram12_run24_eq : (box5091_5_gram12_run16.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120)) = box5091_5_gram12_run24 := by decide +kernel

private def box5091_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram12_run24.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b56351639853))).map Grid.toRows)
private def box5091_5_gram12_run32 : Option (Grid 12) := box5091_5_gram12_run32Rows.map Grid.ofRows
private theorem box5091_5_gram12_run32_eq : (box5091_5_gram12_run24.bind (run row5091Orientation.signs 8 0x71b6b1959184b1736173b56351639853)) = box5091_5_gram12_run32 := by decide +kernel

private theorem box5091_5_gram12_run : box5091_5_gram11_left.bind (run row5091Orientation.signs 40 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276) = box5091_5_gram12_run32 :=
  run_from_eq row5091Orientation.signs 8 32 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276 box5091_5_gram12_run0_eq (run_from_eq row5091Orientation.signs 8 24 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b7 box5091_5_gram12_run8_eq (run_from_eq row5091Orientation.signs 8 16 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b563 box5091_5_gram12_run16_eq (run_from_eq row5091Orientation.signs 8 8 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120 box5091_5_gram12_run24_eq (box5091_5_gram12_run32_eq))))

def box5091_5_gram12 : Tree 12 := .close 40 0x71b6b1959184b1736173b5635163985353628162615285327132513221305120321053b732b783b6b286827672a5b5635063a253b832213093baa3b753b732b785a7a38787b6b286b876b576b3768276
private theorem box5091_5_gram12_checked : box5091_5_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box5091_5_gram12_run (by decide +kernel)

private def box5091_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram11_right.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6b286b8768576b3768276a67574657063))).map Grid.toRows)
private def box5091_5_gram13_run0 : Option (Grid 12) := box5091_5_gram13_run0Rows.map Grid.ofRows
private theorem box5091_5_gram13_run0_eq : (box5091_5_gram11_right.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6b286b8768576b3768276a67574657063)) = box5091_5_gram13_run0 := by decide +kernel

private def box5091_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram13_run0.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6))).map Grid.toRows)
private def box5091_5_gram13_run8 : Option (Grid 12) := box5091_5_gram13_run8Rows.map Grid.ofRows
private theorem box5091_5_gram13_run8_eq : (box5091_5_gram13_run0.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6)) = box5091_5_gram13_run8 := by decide +kernel

private def box5091_5_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram13_run8.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365))).map Grid.toRows)
private def box5091_5_gram13_run16 : Option (Grid 12) := box5091_5_gram13_run16Rows.map Grid.ofRows
private theorem box5091_5_gram13_run16_eq : (box5091_5_gram13_run8.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365)) = box5091_5_gram13_run16 := by decide +kernel

private def box5091_5_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram13_run16.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387))).map Grid.toRows)
private def box5091_5_gram13_run24 : Option (Grid 12) := box5091_5_gram13_run24Rows.map Grid.ofRows
private theorem box5091_5_gram13_run24_eq : (box5091_5_gram13_run16.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387)) = box5091_5_gram13_run24 := by decide +kernel

private def box5091_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram13_run24.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321))).map Grid.toRows)
private def box5091_5_gram13_run32 : Option (Grid 12) := box5091_5_gram13_run32Rows.map Grid.ofRows
private theorem box5091_5_gram13_run32_eq : (box5091_5_gram13_run24.bind (run row5091Orientation.signs 8 0x40877495978554939783748354839843837280728732853240314321)) = box5091_5_gram13_run32 := by decide +kernel

private def box5091_5_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram13_run32.bind (run row5091Orientation.signs 6 0x408774959785549397837483))).map Grid.toRows)
private def box5091_5_gram13_run40 : Option (Grid 12) := box5091_5_gram13_run40Rows.map Grid.ofRows
private theorem box5091_5_gram13_run40_eq : (box5091_5_gram13_run32.bind (run row5091Orientation.signs 6 0x408774959785549397837483)) = box5091_5_gram13_run40 := by decide +kernel

private theorem box5091_5_gram13_run : box5091_5_gram11_right.bind (run row5091Orientation.signs 46 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6b286b8768576b3768276a67574657063) = box5091_5_gram13_run40 :=
  run_from_eq row5091Orientation.signs 8 38 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6b286b8768576b3768276a67574657063 box5091_5_gram13_run0_eq (run_from_eq row5091Orientation.signs 8 30 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6 box5091_5_gram13_run8_eq (run_from_eq row5091Orientation.signs 8 22 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365 box5091_5_gram13_run16_eq (run_from_eq row5091Orientation.signs 8 14 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387 box5091_5_gram13_run24_eq (run_from_eq row5091Orientation.signs 8 6 0x40877495978554939783748354839843837280728732853240314321 box5091_5_gram13_run32_eq (box5091_5_gram13_run40_eq)))))

def box5091_5_gram13 : Tree 12 := .close 46 0x40877495978554939783748354839843837280728732853240314321427021304210321093ba85a753a7a387408787b683b632b6b286807672a5a365a265a2b398538072b832213087b632b6b286b8768576b3768276a67574657063
private theorem box5091_5_gram13_checked : box5091_5_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box5091_5_gram13_run (by decide +kernel)

def box5091_5_gram11 : Tree 12 := .split 1 0x9365 6 7 (134554786236099) box5091_5_gram12 box5091_5_gram13
private theorem box5091_5_gram11_checked : box5091_5_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box5091_5_gram11_run box5091_5_gram11_left_eq box5091_5_gram11_right_eq box5091_5_gram12_checked box5091_5_gram13_checked

private def box5091_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram10_right.bind (run row5091Orientation.signs 8 0xa075a065a073706360535062a652a0526052))).map Grid.toRows)
private def box5091_5_gram14_run0 : Option (Grid 12) := box5091_5_gram14_run0Rows.map Grid.ofRows
private theorem box5091_5_gram14_run0_eq : (box5091_5_gram10_right.bind (run row5091Orientation.signs 8 0xa075a065a073706360535062a652a0526052)) = box5091_5_gram14_run0 := by decide +kernel

private def box5091_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram14_run0.bind (run row5091Orientation.signs 1 0xa075))).map Grid.toRows)
private def box5091_5_gram14_run8 : Option (Grid 12) := box5091_5_gram14_run8Rows.map Grid.ofRows
private theorem box5091_5_gram14_run8_eq : (box5091_5_gram14_run0.bind (run row5091Orientation.signs 1 0xa075)) = box5091_5_gram14_run8 := by decide +kernel

private theorem box5091_5_gram14_run : box5091_5_gram10_right.bind (run row5091Orientation.signs 9 0xa075a065a073706360535062a652a0526052) = box5091_5_gram14_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0xa075a065a073706360535062a652a0526052 box5091_5_gram14_run0_eq (box5091_5_gram14_run8_eq)

def box5091_5_gram14 : Tree 12 := .close 9 0xa075a065a073706360535062a652a0526052
private theorem box5091_5_gram14_checked : box5091_5_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box5091_5_gram14_run (by decide +kernel)

def box5091_5_gram10 : Tree 12 := .split 8 0xb832b286a2b3b5a3b832b876b3768276 5 6 (46565439422847) box5091_5_gram11 box5091_5_gram14
private theorem box5091_5_gram10_checked : box5091_5_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box5091_5_gram10_run box5091_5_gram10_left_eq box5091_5_gram10_right_eq box5091_5_gram11_checked box5091_5_gram14_checked

private def box5091_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram9_right.bind (run row5091Orientation.signs 8 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a38787b632b6b286b8768576b37682767063))).map Grid.toRows)
private def box5091_5_gram15_run0 : Option (Grid 12) := box5091_5_gram15_run0Rows.map Grid.ofRows
private theorem box5091_5_gram15_run0_eq : (box5091_5_gram9_right.bind (run row5091Orientation.signs 8 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a38787b632b6b286b8768576b37682767063)) = box5091_5_gram15_run0 := by decide +kernel

private def box5091_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram15_run0.bind (run row5091Orientation.signs 8 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a387))).map Grid.toRows)
private def box5091_5_gram15_run8 : Option (Grid 12) := box5091_5_gram15_run8Rows.map Grid.ofRows
private theorem box5091_5_gram15_run8_eq : (box5091_5_gram15_run0.bind (run row5091Orientation.signs 8 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a387)) = box5091_5_gram15_run8 := by decide +kernel

private def box5091_5_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram15_run8.bind (run row5091Orientation.signs 8 0x10838143804383728072873243214270213032104287328787a572a54295))).map Grid.toRows)
private def box5091_5_gram15_run16 : Option (Grid 12) := box5091_5_gram15_run16Rows.map Grid.ofRows
private theorem box5091_5_gram15_run16_eq : (box5091_5_gram15_run8.bind (run row5091Orientation.signs 8 0x10838143804383728072873243214270213032104287328787a572a54295)) = box5091_5_gram15_run16 := by decide +kernel

private def box5091_5_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram15_run16.bind (run row5091Orientation.signs 7 0x1083814380438372807287324321))).map Grid.toRows)
private def box5091_5_gram15_run24 : Option (Grid 12) := box5091_5_gram15_run24Rows.map Grid.ofRows
private theorem box5091_5_gram15_run24_eq : (box5091_5_gram15_run16.bind (run row5091Orientation.signs 7 0x1083814380438372807287324321)) = box5091_5_gram15_run24 := by decide +kernel

private theorem box5091_5_gram15_run : box5091_5_gram9_right.bind (run row5091Orientation.signs 31 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a38787b632b6b286b8768576b37682767063) = box5091_5_gram15_run24 :=
  run_from_eq row5091Orientation.signs 8 23 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a38787b632b6b286b8768576b37682767063 box5091_5_gram15_run0_eq (run_from_eq row5091Orientation.signs 8 15 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a387 box5091_5_gram15_run8_eq (run_from_eq row5091Orientation.signs 8 7 0x10838143804383728072873243214270213032104287328787a572a54295 box5091_5_gram15_run16_eq (box5091_5_gram15_run24_eq)))

def box5091_5_gram15 : Tree 12 := .close 31 0x10838143804383728072873243214270213032104287328787a572a54295a2857465a2b385322130a3b785a7a38787b632b6b286b8768576b37682767063
private theorem box5091_5_gram15_checked : box5091_5_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box5091_5_gram15_run (by decide +kernel)

def box5091_5_gram9 : Tree 12 := .split 12 0xb8324031b3a74381b372816293b7b376827676a5a6755063 6 7 (148407831640891) box5091_5_gram10 box5091_5_gram15
private theorem box5091_5_gram9_checked : box5091_5_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box5091_5_gram9_run box5091_5_gram9_left_eq box5091_5_gram9_right_eq box5091_5_gram10_checked box5091_5_gram15_checked

private def box5091_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram8_right.bind (run row5091Orientation.signs 8 0xa086a675a07580758765a0737063765380535062))).map Grid.toRows)
private def box5091_5_gram16_run0 : Option (Grid 12) := box5091_5_gram16_run0Rows.map Grid.ofRows
private theorem box5091_5_gram16_run0_eq : (box5091_5_gram8_right.bind (run row5091Orientation.signs 8 0xa086a675a07580758765a0737063765380535062)) = box5091_5_gram16_run0 := by decide +kernel

private def box5091_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_5_gram16_run0.bind (run row5091Orientation.signs 2 0xa086a675))).map Grid.toRows)
private def box5091_5_gram16_run8 : Option (Grid 12) := box5091_5_gram16_run8Rows.map Grid.ofRows
private theorem box5091_5_gram16_run8_eq : (box5091_5_gram16_run0.bind (run row5091Orientation.signs 2 0xa086a675)) = box5091_5_gram16_run8 := by decide +kernel

private theorem box5091_5_gram16_run : box5091_5_gram8_right.bind (run row5091Orientation.signs 10 0xa086a675a07580758765a0737063765380535062) = box5091_5_gram16_run8 :=
  run_from_eq row5091Orientation.signs 8 2 0xa086a675a07580758765a0737063765380535062 box5091_5_gram16_run0_eq (box5091_5_gram16_run8_eq)

def box5091_5_gram16 : Tree 12 := .close 10 0xa086a675a07580758765a0737063765380535062
private theorem box5091_5_gram16_checked : box5091_5_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box5091_5_gram16_run (by decide +kernel)

def box5091_5_gram8 : Tree 12 := .split 24 0x321021306032326121303210213032103261213032108062603232612130321085a7a387827665728762326121303210 5 6 (74147324608009) box5091_5_gram9 box5091_5_gram16
private theorem box5091_5_gram8_checked : box5091_5_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_5_gram8_run box5091_5_gram8_left_eq box5091_5_gram8_right_eq box5091_5_gram9_checked box5091_5_gram16_checked

def box5091_5_gram0 : Tree 12 := .split 8 0x65b240312130b5a97483516343813261 6 7 (120701740831308) box5091_5_gram1 box5091_5_gram8
private theorem box5091_5_gram0_checked : box5091_5_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_5_start = true :=
  Tree.checkToFrom_split_eq box5091_5_gram0_run box5091_5_gram0_left_eq box5091_5_gram0_right_eq box5091_5_gram1_checked box5091_5_gram8_checked

def box5091_5 : CoherenceTree 12 := .box box5091_5_gram0

theorem box5091_5_checked : box5091_5.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5091_5_gram0)
    box5091_5_start_eq box5091_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
