module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box5382_4_start : Option (Grid 12) := box5382_4_startRows.map Grid.ofRows
private theorem box5382_4_start_eq : (some (angleStart row5382Pattern row5382Cuts (205265626766245, 205635062673177))) = box5382_4_start := by decide +kernel

private def box5382_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_start.bind (run row5382Orientation.signs 8 0x6572213076206032326121303210b2a5a295213032103261213051633261213051203210))).map Grid.toRows)
private def box5382_4_gram0_run0 : Option (Grid 12) := box5382_4_gram0_run0Rows.map Grid.ofRows
private theorem box5382_4_gram0_run0_eq : (box5382_4_start.bind (run row5382Orientation.signs 8 0x6572213076206032326121303210b2a5a295213032103261213051633261213051203210)) = box5382_4_gram0_run0 := by decide +kernel

private def box5382_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram0_run0.bind (run row5382Orientation.signs 8 0x6572213076206032326121303210b2a5a2952130))).map Grid.toRows)
private def box5382_4_gram0_run8 : Option (Grid 12) := box5382_4_gram0_run8Rows.map Grid.ofRows
private theorem box5382_4_gram0_run8_eq : (box5382_4_gram0_run0.bind (run row5382Orientation.signs 8 0x6572213076206032326121303210b2a5a2952130)) = box5382_4_gram0_run8 := by decide +kernel

private def box5382_4_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram0_run8.bind (run row5382Orientation.signs 2 0x65722130))).map Grid.toRows)
private def box5382_4_gram0_run16 : Option (Grid 12) := box5382_4_gram0_run16Rows.map Grid.ofRows
private theorem box5382_4_gram0_run16_eq : (box5382_4_gram0_run8.bind (run row5382Orientation.signs 2 0x65722130)) = box5382_4_gram0_run16 := by decide +kernel

private theorem box5382_4_gram0_run : box5382_4_start.bind (run row5382Orientation.signs 18 0x6572213076206032326121303210b2a5a295213032103261213051633261213051203210) = box5382_4_gram0_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0x6572213076206032326121303210b2a5a295213032103261213051633261213051203210 box5382_4_gram0_run0_eq (run_from_eq row5382Orientation.signs 8 2 0x6572213076206032326121303210b2a5a2952130 box5382_4_gram0_run8_eq (box5382_4_gram0_run16_eq))

private def box5382_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram0_run16 0 0 5 6 (107204605172612) false).map Grid.toRows)
private def box5382_4_gram0_left : Option (Grid 12) := box5382_4_gram0_leftRows.map Grid.ofRows
private theorem box5382_4_gram0_left_eq : splitChild? row5382Orientation.signs box5382_4_gram0_run16 0 0 5 6 (107204605172612) false = box5382_4_gram0_left := by decide +kernel

private def box5382_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram0_run16 0 0 5 6 (107204605172612) true).map Grid.toRows)
private def box5382_4_gram0_right : Option (Grid 12) := box5382_4_gram0_rightRows.map Grid.ofRows
private theorem box5382_4_gram0_right_eq : splitChild? row5382Orientation.signs box5382_4_gram0_run16 0 0 5 6 (107204605172612) true = box5382_4_gram0_right := by decide +kernel

private def box5382_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram0_left.bind (run row5382Orientation.signs 8 0x9362321060322130321032612130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_4_gram1_run0 : Option (Grid 12) := box5382_4_gram1_run0Rows.map Grid.ofRows
private theorem box5382_4_gram1_run0_eq : (box5382_4_gram0_left.bind (run row5382Orientation.signs 8 0x9362321060322130321032612130321032612130321076b5326121303210)) = box5382_4_gram1_run0 := by decide +kernel

private def box5382_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram1_run0.bind (run row5382Orientation.signs 7 0x9362321060322130321032612130))).map Grid.toRows)
private def box5382_4_gram1_run8 : Option (Grid 12) := box5382_4_gram1_run8Rows.map Grid.ofRows
private theorem box5382_4_gram1_run8_eq : (box5382_4_gram1_run0.bind (run row5382Orientation.signs 7 0x9362321060322130321032612130)) = box5382_4_gram1_run8 := by decide +kernel

private theorem box5382_4_gram1_run : box5382_4_gram0_left.bind (run row5382Orientation.signs 15 0x9362321060322130321032612130321032612130321076b5326121303210) = box5382_4_gram1_run8 :=
  run_from_eq row5382Orientation.signs 8 7 0x9362321060322130321032612130321032612130321076b5326121303210 box5382_4_gram1_run0_eq (box5382_4_gram1_run8_eq)

private def box5382_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram1_run8 0 0 6 7 (113421392073947) false).map Grid.toRows)
private def box5382_4_gram1_left : Option (Grid 12) := box5382_4_gram1_leftRows.map Grid.ofRows
private theorem box5382_4_gram1_left_eq : splitChild? row5382Orientation.signs box5382_4_gram1_run8 0 0 6 7 (113421392073947) false = box5382_4_gram1_left := by decide +kernel

private def box5382_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram1_run8 0 0 6 7 (113421392073947) true).map Grid.toRows)
private def box5382_4_gram1_right : Option (Grid 12) := box5382_4_gram1_rightRows.map Grid.ofRows
private theorem box5382_4_gram1_right_eq : splitChild? row5382Orientation.signs box5382_4_gram1_run8 0 0 6 7 (113421392073947) true = box5382_4_gram1_right := by decide +kernel

private theorem box5382_4_gram2_run : box5382_4_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_4_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_4_gram1_left

private def box5382_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram1_left 0 0 5 6 (62554772550261) false).map Grid.toRows)
private def box5382_4_gram2_left : Option (Grid 12) := box5382_4_gram2_leftRows.map Grid.ofRows
private theorem box5382_4_gram2_left_eq : splitChild? row5382Orientation.signs box5382_4_gram1_left 0 0 5 6 (62554772550261) false = box5382_4_gram2_left := by decide +kernel

private def box5382_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram1_left 0 0 5 6 (62554772550261) true).map Grid.toRows)
private def box5382_4_gram2_right : Option (Grid 12) := box5382_4_gram2_rightRows.map Grid.ofRows
private theorem box5382_4_gram2_right_eq : splitChild? row5382Orientation.signs box5382_4_gram1_left 0 0 5 6 (62554772550261) true = box5382_4_gram2_right := by decide +kernel

private def box5382_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675))).map Grid.toRows)
private def box5382_4_gram3_run0 : Option (Grid 12) := box5382_4_gram3_run0Rows.map Grid.ofRows
private theorem box5382_4_gram3_run0_eq : (box5382_4_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675)) = box5382_4_gram3_run0 := by decide +kernel

private theorem box5382_4_gram3_run : box5382_4_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675) = box5382_4_gram3_run0 :=
  box5382_4_gram3_run0_eq

private def box5382_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram3_run0 0 0 6 7 (76103305925995) false).map Grid.toRows)
private def box5382_4_gram3_left : Option (Grid 12) := box5382_4_gram3_leftRows.map Grid.ofRows
private theorem box5382_4_gram3_left_eq : splitChild? row5382Orientation.signs box5382_4_gram3_run0 0 0 6 7 (76103305925995) false = box5382_4_gram3_left := by decide +kernel

private def box5382_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_4_gram3_run0 0 0 6 7 (76103305925995) true).map Grid.toRows)
private def box5382_4_gram3_right : Option (Grid 12) := box5382_4_gram3_rightRows.map Grid.ofRows
private theorem box5382_4_gram3_right_eq : splitChild? row5382Orientation.signs box5382_4_gram3_run0 0 0 6 7 (76103305925995) true = box5382_4_gram3_right := by decide +kernel

private def box5382_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_4_gram4_run0 : Option (Grid 12) := box5382_4_gram4_run0Rows.map Grid.ofRows
private theorem box5382_4_gram4_run0_eq : (box5382_4_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_4_gram4_run0 := by decide +kernel

private theorem box5382_4_gram4_run : box5382_4_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_4_gram4_run0 :=
  box5382_4_gram4_run0_eq

def box5382_4_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_4_gram4_checked : box5382_4_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_4_gram4_run (by decide +kernel)

private def box5382_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram3_right.bind (run row5382Orientation.signs 7 0x9732937697a2a275726332606072))).map Grid.toRows)
private def box5382_4_gram5_run0 : Option (Grid 12) := box5382_4_gram5_run0Rows.map Grid.ofRows
private theorem box5382_4_gram5_run0_eq : (box5382_4_gram3_right.bind (run row5382Orientation.signs 7 0x9732937697a2a275726332606072)) = box5382_4_gram5_run0 := by decide +kernel

private theorem box5382_4_gram5_run : box5382_4_gram3_right.bind (run row5382Orientation.signs 7 0x9732937697a2a275726332606072) = box5382_4_gram5_run0 :=
  box5382_4_gram5_run0_eq

def box5382_4_gram5 : Tree 12 := .close 7 0x9732937697a2a275726332606072
private theorem box5382_4_gram5_checked : box5382_4_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_4_gram5_run (by decide +kernel)

def box5382_4_gram3 : Tree 12 := .split 3 0xa2b5b265b675 6 7 (76103305925995) box5382_4_gram4 box5382_4_gram5
private theorem box5382_4_gram3_checked : box5382_4_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_4_gram3_run box5382_4_gram3_left_eq box5382_4_gram3_right_eq box5382_4_gram4_checked box5382_4_gram5_checked

private def box5382_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram2_right.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b0526032326076203210a2956053506260329561326061305130213051203210603232602130607250623261613060535062))).map Grid.toRows)
private def box5382_4_gram6_run0 : Option (Grid 12) := box5382_4_gram6_run0Rows.map Grid.ofRows
private theorem box5382_4_gram6_run0_eq : (box5382_4_gram2_right.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b0526032326076203210a2956053506260329561326061305130213051203210603232602130607250623261613060535062)) = box5382_4_gram6_run0 := by decide +kernel

private def box5382_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram6_run0.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b0526032326076203210a29560535062603295613260613051302130512032106032))).map Grid.toRows)
private def box5382_4_gram6_run8 : Option (Grid 12) := box5382_4_gram6_run8Rows.map Grid.ofRows
private theorem box5382_4_gram6_run8_eq : (box5382_4_gram6_run0.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b0526032326076203210a29560535062603295613260613051302130512032106032)) = box5382_4_gram6_run8 := by decide +kernel

private def box5382_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram6_run8.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b0526032326076203210a295605350626032))).map Grid.toRows)
private def box5382_4_gram6_run16 : Option (Grid 12) := box5382_4_gram6_run16Rows.map Grid.ofRows
private theorem box5382_4_gram6_run16_eq : (box5382_4_gram6_run8.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b0526032326076203210a295605350626032)) = box5382_4_gram6_run16 := by decide +kernel

private def box5382_4_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram6_run16.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b052))).map Grid.toRows)
private def box5382_4_gram6_run24 : Option (Grid 12) := box5382_4_gram6_run24Rows.map Grid.ofRows
private theorem box5382_4_gram6_run24_eq : (box5382_4_gram6_run16.bind (run row5382Orientation.signs 8 0x20b7b2a7a275b075726350635062b052)) = box5382_4_gram6_run24 := by decide +kernel

private theorem box5382_4_gram6_run : box5382_4_gram2_right.bind (run row5382Orientation.signs 32 0x20b7b2a7a275b075726350635062b0526032326076203210a2956053506260329561326061305130213051203210603232602130607250623261613060535062) = box5382_4_gram6_run24 :=
  run_from_eq row5382Orientation.signs 8 24 0x20b7b2a7a275b075726350635062b0526032326076203210a2956053506260329561326061305130213051203210603232602130607250623261613060535062 box5382_4_gram6_run0_eq (run_from_eq row5382Orientation.signs 8 16 0x20b7b2a7a275b075726350635062b0526032326076203210a29560535062603295613260613051302130512032106032 box5382_4_gram6_run8_eq (run_from_eq row5382Orientation.signs 8 8 0x20b7b2a7a275b075726350635062b0526032326076203210a295605350626032 box5382_4_gram6_run16_eq (box5382_4_gram6_run24_eq)))

def box5382_4_gram6 : Tree 12 := .close 32 0x20b7b2a7a275b075726350635062b0526032326076203210a2956053506260329561326061305130213051203210603232602130607250623261613060535062
private theorem box5382_4_gram6_checked : box5382_4_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box5382_4_gram6_run (by decide +kernel)

def box5382_4_gram2 : Tree 12 := .split 0 0x0 5 6 (62554772550261) box5382_4_gram3 box5382_4_gram6
private theorem box5382_4_gram2_checked : box5382_4_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_4_gram2_run box5382_4_gram2_left_eq box5382_4_gram2_right_eq box5382_4_gram3_checked box5382_4_gram6_checked

private def box5382_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram1_right.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a765a797a5a673a3b795a7b38797638762))).map Grid.toRows)
private def box5382_4_gram7_run0 : Option (Grid 12) := box5382_4_gram7_run0Rows.map Grid.ofRows
private theorem box5382_4_gram7_run0_eq : (box5382_4_gram1_right.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a765a797a5a673a3b795a7b38797638762)) = box5382_4_gram7_run0 := by decide +kernel

private def box5382_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram7_run0.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a7))).map Grid.toRows)
private def box5382_4_gram7_run8 : Option (Grid 12) := box5382_4_gram7_run8Rows.map Grid.ofRows
private theorem box5382_4_gram7_run8_eq : (box5382_4_gram7_run0.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a7)) = box5382_4_gram7_run8 := by decide +kernel

private def box5382_4_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram7_run8.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a591848162983297329532))).map Grid.toRows)
private def box5382_4_gram7_run16 : Option (Grid 12) := box5382_4_gram7_run16Rows.map Grid.ofRows
private theorem box5382_4_gram7_run16_eq : (box5382_4_gram7_run8.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a591848162983297329532)) = box5382_4_gram7_run16 := by decide +kernel

private def box5382_4_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram7_run16.bind (run row5382Orientation.signs 6 0x953293212130321095a75397))).map Grid.toRows)
private def box5382_4_gram7_run24 : Option (Grid 12) := box5382_4_gram7_run24Rows.map Grid.ofRows
private theorem box5382_4_gram7_run24_eq : (box5382_4_gram7_run16.bind (run row5382Orientation.signs 6 0x953293212130321095a75397)) = box5382_4_gram7_run24 := by decide +kernel

private theorem box5382_4_gram7_run : box5382_4_gram1_right.bind (run row5382Orientation.signs 30 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a765a797a5a673a3b795a7b38797638762) = box5382_4_gram7_run24 :=
  run_from_eq row5382Orientation.signs 8 22 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a765a797a5a673a3b795a7b38797638762 box5382_4_gram7_run0_eq (run_from_eq row5382Orientation.signs 8 14 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a7 box5382_4_gram7_run8_eq (run_from_eq row5382Orientation.signs 8 6 0x953293212130321095a753973297937697a591848162983297329532 box5382_4_gram7_run16_eq (box5382_4_gram7_run24_eq)))

def box5382_4_gram7 : Tree 12 := .close 30 0x953293212130321095a753973297937697a591848162983297329532213095a732969376827676b597a595a765a797a5a673a3b795a7b38797638762
private theorem box5382_4_gram7_checked : box5382_4_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box5382_4_gram7_run (by decide +kernel)

def box5382_4_gram1 : Tree 12 := .split 15 0x9362321060322130321032612130321032612130321076b5326121303210 6 7 (113421392073947) box5382_4_gram2 box5382_4_gram7
private theorem box5382_4_gram1_checked : box5382_4_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_4_gram1_run box5382_4_gram1_left_eq box5382_4_gram1_right_eq box5382_4_gram2_checked box5382_4_gram7_checked

private def box5382_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b6526052))).map Grid.toRows)
private def box5382_4_gram8_run0 : Option (Grid 12) := box5382_4_gram8_run0Rows.map Grid.ofRows
private theorem box5382_4_gram8_run0_eq : (box5382_4_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b6526052)) = box5382_4_gram8_run0 := by decide +kernel

private def box5382_4_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram8_run0.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7))).map Grid.toRows)
private def box5382_4_gram8_run8 : Option (Grid 12) := box5382_4_gram8_run8Rows.map Grid.ofRows
private theorem box5382_4_gram8_run8_eq : (box5382_4_gram8_run0.bind (run row5382Orientation.signs 8 0x10a5a175a075a17371535062a052603251303210a3b765a7)) = box5382_4_gram8_run8 := by decide +kernel

private def box5382_4_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_4_gram8_run8.bind (run row5382Orientation.signs 4 0x10a5a175a075a173))).map Grid.toRows)
private def box5382_4_gram8_run16 : Option (Grid 12) := box5382_4_gram8_run16Rows.map Grid.ofRows
private theorem box5382_4_gram8_run16_eq : (box5382_4_gram8_run8.bind (run row5382Orientation.signs 4 0x10a5a175a075a173)) = box5382_4_gram8_run16 := by decide +kernel

private theorem box5382_4_gram8_run : box5382_4_gram0_right.bind (run row5382Orientation.signs 20 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b6526052) = box5382_4_gram8_run16 :=
  run_from_eq row5382Orientation.signs 8 12 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b6526052 box5382_4_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 4 0x10a5a175a075a17371535062a052603251303210a3b765a7 box5382_4_gram8_run8_eq (box5382_4_gram8_run16_eq))

def box5382_4_gram8 : Tree 12 := .close 20 0x10a5a175a075a17371535062a052603251303210a3b765a7b38776b5a295956351625062b6526052
private theorem box5382_4_gram8_checked : box5382_4_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_4_gram8_run (by decide +kernel)

def box5382_4_gram0 : Tree 12 := .split 18 0x6572213076206032326121303210b2a5a295213032103261213051633261213051203210 5 6 (107204605172612) box5382_4_gram1 box5382_4_gram8
private theorem box5382_4_gram0_checked : box5382_4_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_4_start = true :=
  Tree.checkToFrom_split_eq box5382_4_gram0_run box5382_4_gram0_left_eq box5382_4_gram0_right_eq box5382_4_gram1_checked box5382_4_gram8_checked

def box5382_4 : CoherenceTree 12 := .box box5382_4_gram0

theorem box5382_4_checked : box5382_4.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5382_4_gram0)
    box5382_4_start_eq box5382_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
