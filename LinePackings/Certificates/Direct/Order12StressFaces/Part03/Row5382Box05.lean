module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box5382_5_start : Option (Grid 12) := box5382_5_startRows.map Grid.ofRows
private theorem box5382_5_start_eq : (some (angleStart row5382Pattern row5382Cuts (205635062673177, 206004498580110))) = box5382_5_start := by decide +kernel

private def box5382_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_start.bind (run row5382Orientation.signs 8 0x6572762060323261321021303210b2a5a2953261213032105163326121305120))).map Grid.toRows)
private def box5382_5_gram0_run0 : Option (Grid 12) := box5382_5_gram0_run0Rows.map Grid.ofRows
private theorem box5382_5_gram0_run0_eq : (box5382_5_start.bind (run row5382Orientation.signs 8 0x6572762060323261321021303210b2a5a2953261213032105163326121305120)) = box5382_5_gram0_run0 := by decide +kernel

private def box5382_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram0_run0.bind (run row5382Orientation.signs 8 0x6572762060323261321021303210b2a5))).map Grid.toRows)
private def box5382_5_gram0_run8 : Option (Grid 12) := box5382_5_gram0_run8Rows.map Grid.ofRows
private theorem box5382_5_gram0_run8_eq : (box5382_5_gram0_run0.bind (run row5382Orientation.signs 8 0x6572762060323261321021303210b2a5)) = box5382_5_gram0_run8 := by decide +kernel

private theorem box5382_5_gram0_run : box5382_5_start.bind (run row5382Orientation.signs 16 0x6572762060323261321021303210b2a5a2953261213032105163326121305120) = box5382_5_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 8 0x6572762060323261321021303210b2a5a2953261213032105163326121305120 box5382_5_gram0_run0_eq (box5382_5_gram0_run8_eq)

private def box5382_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram0_run8 0 0 5 6 (108856037893116) false).map Grid.toRows)
private def box5382_5_gram0_left : Option (Grid 12) := box5382_5_gram0_leftRows.map Grid.ofRows
private theorem box5382_5_gram0_left_eq : splitChild? row5382Orientation.signs box5382_5_gram0_run8 0 0 5 6 (108856037893116) false = box5382_5_gram0_left := by decide +kernel

private def box5382_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram0_run8 0 0 5 6 (108856037893116) true).map Grid.toRows)
private def box5382_5_gram0_right : Option (Grid 12) := box5382_5_gram0_rightRows.map Grid.ofRows
private theorem box5382_5_gram0_right_eq : splitChild? row5382Orientation.signs box5382_5_gram0_run8 0 0 5 6 (108856037893116) true = box5382_5_gram0_right := by decide +kernel

private def box5382_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram0_left.bind (run row5382Orientation.signs 8 0x93626032321021303261213032102130321032612130321076b532612130))).map Grid.toRows)
private def box5382_5_gram1_run0 : Option (Grid 12) := box5382_5_gram1_run0Rows.map Grid.ofRows
private theorem box5382_5_gram1_run0_eq : (box5382_5_gram0_left.bind (run row5382Orientation.signs 8 0x93626032321021303261213032102130321032612130321076b532612130)) = box5382_5_gram1_run0 := by decide +kernel

private def box5382_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram1_run0.bind (run row5382Orientation.signs 7 0x9362603232102130326121303210))).map Grid.toRows)
private def box5382_5_gram1_run8 : Option (Grid 12) := box5382_5_gram1_run8Rows.map Grid.ofRows
private theorem box5382_5_gram1_run8_eq : (box5382_5_gram1_run0.bind (run row5382Orientation.signs 7 0x9362603232102130326121303210)) = box5382_5_gram1_run8 := by decide +kernel

private theorem box5382_5_gram1_run : box5382_5_gram0_left.bind (run row5382Orientation.signs 15 0x93626032321021303261213032102130321032612130321076b532612130) = box5382_5_gram1_run8 :=
  run_from_eq row5382Orientation.signs 8 7 0x93626032321021303261213032102130321032612130321076b532612130 box5382_5_gram1_run0_eq (box5382_5_gram1_run8_eq)

private def box5382_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram1_run8 0 0 6 7 (111177535319320) false).map Grid.toRows)
private def box5382_5_gram1_left : Option (Grid 12) := box5382_5_gram1_leftRows.map Grid.ofRows
private theorem box5382_5_gram1_left_eq : splitChild? row5382Orientation.signs box5382_5_gram1_run8 0 0 6 7 (111177535319320) false = box5382_5_gram1_left := by decide +kernel

private def box5382_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram1_run8 0 0 6 7 (111177535319320) true).map Grid.toRows)
private def box5382_5_gram1_right : Option (Grid 12) := box5382_5_gram1_rightRows.map Grid.ofRows
private theorem box5382_5_gram1_right_eq : splitChild? row5382Orientation.signs box5382_5_gram1_run8 0 0 6 7 (111177535319320) true = box5382_5_gram1_right := by decide +kernel

private theorem box5382_5_gram2_run : box5382_5_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_5_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_5_gram1_left

private def box5382_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram1_left 0 0 5 6 (63919796065401) false).map Grid.toRows)
private def box5382_5_gram2_left : Option (Grid 12) := box5382_5_gram2_leftRows.map Grid.ofRows
private theorem box5382_5_gram2_left_eq : splitChild? row5382Orientation.signs box5382_5_gram1_left 0 0 5 6 (63919796065401) false = box5382_5_gram2_left := by decide +kernel

private def box5382_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram1_left 0 0 5 6 (63919796065401) true).map Grid.toRows)
private def box5382_5_gram2_right : Option (Grid 12) := box5382_5_gram2_rightRows.map Grid.ofRows
private theorem box5382_5_gram2_right_eq : splitChild? row5382Orientation.signs box5382_5_gram1_left 0 0 5 6 (63919796065401) true = box5382_5_gram2_right := by decide +kernel

private def box5382_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675))).map Grid.toRows)
private def box5382_5_gram3_run0 : Option (Grid 12) := box5382_5_gram3_run0Rows.map Grid.ofRows
private theorem box5382_5_gram3_run0_eq : (box5382_5_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675)) = box5382_5_gram3_run0 := by decide +kernel

private theorem box5382_5_gram3_run : box5382_5_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675) = box5382_5_gram3_run0 :=
  box5382_5_gram3_run0_eq

private def box5382_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram3_run0 0 0 6 7 (73289417960948) false).map Grid.toRows)
private def box5382_5_gram3_left : Option (Grid 12) := box5382_5_gram3_leftRows.map Grid.ofRows
private theorem box5382_5_gram3_left_eq : splitChild? row5382Orientation.signs box5382_5_gram3_run0 0 0 6 7 (73289417960948) false = box5382_5_gram3_left := by decide +kernel

private def box5382_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram3_run0 0 0 6 7 (73289417960948) true).map Grid.toRows)
private def box5382_5_gram3_right : Option (Grid 12) := box5382_5_gram3_rightRows.map Grid.ofRows
private theorem box5382_5_gram3_right_eq : splitChild? row5382Orientation.signs box5382_5_gram3_run0 0 0 6 7 (73289417960948) true = box5382_5_gram3_right := by decide +kernel

private def box5382_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_5_gram4_run0 : Option (Grid 12) := box5382_5_gram4_run0Rows.map Grid.ofRows
private theorem box5382_5_gram4_run0_eq : (box5382_5_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_5_gram4_run0 := by decide +kernel

private theorem box5382_5_gram4_run : box5382_5_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_5_gram4_run0 :=
  box5382_5_gram4_run0_eq

def box5382_5_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_5_gram4_checked : box5382_5_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_5_gram4_run (by decide +kernel)

private def box5382_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram3_right.bind (run row5382Orientation.signs 8 0x7132723171302130321032979376706397a2716270626032326021303210a27572636072326021307063603232606072))).map Grid.toRows)
private def box5382_5_gram5_run0 : Option (Grid 12) := box5382_5_gram5_run0Rows.map Grid.ofRows
private theorem box5382_5_gram5_run0_eq : (box5382_5_gram3_right.bind (run row5382Orientation.signs 8 0x7132723171302130321032979376706397a2716270626032326021303210a27572636072326021307063603232606072)) = box5382_5_gram5_run0 := by decide +kernel

private def box5382_5_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram5_run0.bind (run row5382Orientation.signs 8 0x7132723171302130321032979376706397a2716270626032326021303210a275))).map Grid.toRows)
private def box5382_5_gram5_run8 : Option (Grid 12) := box5382_5_gram5_run8Rows.map Grid.ofRows
private theorem box5382_5_gram5_run8_eq : (box5382_5_gram5_run0.bind (run row5382Orientation.signs 8 0x7132723171302130321032979376706397a2716270626032326021303210a275)) = box5382_5_gram5_run8 := by decide +kernel

private def box5382_5_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram5_run8.bind (run row5382Orientation.signs 8 0x71327231713021303210329793767063))).map Grid.toRows)
private def box5382_5_gram5_run16 : Option (Grid 12) := box5382_5_gram5_run16Rows.map Grid.ofRows
private theorem box5382_5_gram5_run16_eq : (box5382_5_gram5_run8.bind (run row5382Orientation.signs 8 0x71327231713021303210329793767063)) = box5382_5_gram5_run16 := by decide +kernel

private theorem box5382_5_gram5_run : box5382_5_gram3_right.bind (run row5382Orientation.signs 24 0x7132723171302130321032979376706397a2716270626032326021303210a27572636072326021307063603232606072) = box5382_5_gram5_run16 :=
  run_from_eq row5382Orientation.signs 8 16 0x7132723171302130321032979376706397a2716270626032326021303210a27572636072326021307063603232606072 box5382_5_gram5_run0_eq (run_from_eq row5382Orientation.signs 8 8 0x7132723171302130321032979376706397a2716270626032326021303210a275 box5382_5_gram5_run8_eq (box5382_5_gram5_run16_eq))

def box5382_5_gram5 : Tree 12 := .close 24 0x7132723171302130321032979376706397a2716270626032326021303210a27572636072326021307063603232606072
private theorem box5382_5_gram5_checked : box5382_5_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_5_gram5_run (by decide +kernel)

def box5382_5_gram3 : Tree 12 := .split 3 0xa2b5b265b675 6 7 (73289417960948) box5382_5_gram4 box5382_5_gram5
private theorem box5382_5_gram3_checked : box5382_5_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_5_gram3_run box5382_5_gram3_left_eq box5382_5_gram3_right_eq box5382_5_gram4_checked box5382_5_gram5_checked

private theorem box5382_5_gram6_run : box5382_5_gram2_right.bind (run row5382Orientation.signs 0 0x0) = box5382_5_gram2_right :=
  run_from_zero row5382Orientation.signs 0 box5382_5_gram2_right

private def box5382_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram2_right 0 0 6 7 (73289417960948) false).map Grid.toRows)
private def box5382_5_gram6_left : Option (Grid 12) := box5382_5_gram6_leftRows.map Grid.ofRows
private theorem box5382_5_gram6_left_eq : splitChild? row5382Orientation.signs box5382_5_gram2_right 0 0 6 7 (73289417960948) false = box5382_5_gram6_left := by decide +kernel

private def box5382_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_5_gram2_right 0 0 6 7 (73289417960948) true).map Grid.toRows)
private def box5382_5_gram6_right : Option (Grid 12) := box5382_5_gram6_rightRows.map Grid.ofRows
private theorem box5382_5_gram6_right_eq : splitChild? row5382Orientation.signs box5382_5_gram2_right 0 0 6 7 (73289417960948) true = box5382_5_gram6_right := by decide +kernel

private def box5382_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram6_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_5_gram7_run0 : Option (Grid 12) := box5382_5_gram7_run0Rows.map Grid.ofRows
private theorem box5382_5_gram7_run0_eq : (box5382_5_gram6_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_5_gram7_run0 := by decide +kernel

private theorem box5382_5_gram7_run : box5382_5_gram6_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_5_gram7_run0 :=
  box5382_5_gram7_run0_eq

def box5382_5_gram7 : Tree 12 := .close 2 0x20636072
private theorem box5382_5_gram7_checked : box5382_5_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box5382_5_gram7_run (by decide +kernel)

private def box5382_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram6_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b073b0625062b265b387b6756072))).map Grid.toRows)
private def box5382_5_gram8_run0 : Option (Grid 12) := box5382_5_gram8_run0Rows.map Grid.ofRows
private theorem box5382_5_gram8_run0_eq : (box5382_5_gram6_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b073b0625062b265b387b6756072)) = box5382_5_gram8_run0 := by decide +kernel

private def box5382_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram8_run0.bind (run row5382Orientation.signs 4 0xb031b370b130b120))).map Grid.toRows)
private def box5382_5_gram8_run8 : Option (Grid 12) := box5382_5_gram8_run8Rows.map Grid.ofRows
private theorem box5382_5_gram8_run8_eq : (box5382_5_gram8_run0.bind (run row5382Orientation.signs 4 0xb031b370b130b120)) = box5382_5_gram8_run8 := by decide +kernel

private theorem box5382_5_gram8_run : box5382_5_gram6_right.bind (run row5382Orientation.signs 12 0xb031b370b130b120b075b073b0625062b265b387b6756072) = box5382_5_gram8_run8 :=
  run_from_eq row5382Orientation.signs 8 4 0xb031b370b130b120b075b073b0625062b265b387b6756072 box5382_5_gram8_run0_eq (box5382_5_gram8_run8_eq)

def box5382_5_gram8 : Tree 12 := .close 12 0xb031b370b130b120b075b073b0625062b265b387b6756072
private theorem box5382_5_gram8_checked : box5382_5_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box5382_5_gram8_run (by decide +kernel)

def box5382_5_gram6 : Tree 12 := .split 0 0x0 6 7 (73289417960948) box5382_5_gram7 box5382_5_gram8
private theorem box5382_5_gram6_checked : box5382_5_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_5_gram6_run box5382_5_gram6_left_eq box5382_5_gram6_right_eq box5382_5_gram7_checked box5382_5_gram8_checked

def box5382_5_gram2 : Tree 12 := .split 0 0x0 5 6 (63919796065401) box5382_5_gram3 box5382_5_gram6
private theorem box5382_5_gram2_checked : box5382_5_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_5_gram2_run box5382_5_gram2_left_eq box5382_5_gram2_right_eq box5382_5_gram3_checked box5382_5_gram6_checked

private def box5382_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram1_right.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a765a797a5a673a3b795a7b38797638762))).map Grid.toRows)
private def box5382_5_gram9_run0 : Option (Grid 12) := box5382_5_gram9_run0Rows.map Grid.ofRows
private theorem box5382_5_gram9_run0_eq : (box5382_5_gram1_right.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a765a797a5a673a3b795a7b38797638762)) = box5382_5_gram9_run0 := by decide +kernel

private def box5382_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram9_run0.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a7))).map Grid.toRows)
private def box5382_5_gram9_run8 : Option (Grid 12) := box5382_5_gram9_run8Rows.map Grid.ofRows
private theorem box5382_5_gram9_run8_eq : (box5382_5_gram9_run0.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a7)) = box5382_5_gram9_run8 := by decide +kernel

private def box5382_5_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram9_run8.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a59532))).map Grid.toRows)
private def box5382_5_gram9_run16 : Option (Grid 12) := box5382_5_gram9_run16Rows.map Grid.ofRows
private theorem box5382_5_gram9_run16_eq : (box5382_5_gram9_run8.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a59532)) = box5382_5_gram9_run16 := by decide +kernel

private def box5382_5_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram9_run16.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a597639362))).map Grid.toRows)
private def box5382_5_gram9_run24 : Option (Grid 12) := box5382_5_gram9_run24Rows.map Grid.ofRows
private theorem box5382_5_gram9_run24_eq : (box5382_5_gram9_run16.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a597639362)) = box5382_5_gram9_run24 := by decide +kernel

private def box5382_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram9_run24.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130))).map Grid.toRows)
private def box5382_5_gram9_run32 : Option (Grid 12) := box5382_5_gram9_run32Rows.map Grid.ofRows
private theorem box5382_5_gram9_run32_eq : (box5382_5_gram9_run24.bind (run row5382Orientation.signs 8 0x953293212130321095a753973297937697a5918481629832973295322130)) = box5382_5_gram9_run32 := by decide +kernel

private def box5382_5_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram9_run32.bind (run row5382Orientation.signs 7 0x953293212130321095a753973297))).map Grid.toRows)
private def box5382_5_gram9_run40 : Option (Grid 12) := box5382_5_gram9_run40Rows.map Grid.ofRows
private theorem box5382_5_gram9_run40_eq : (box5382_5_gram9_run32.bind (run row5382Orientation.signs 7 0x953293212130321095a753973297)) = box5382_5_gram9_run40 := by decide +kernel

private theorem box5382_5_gram9_run : box5382_5_gram1_right.bind (run row5382Orientation.signs 47 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a765a797a5a673a3b795a7b38797638762) = box5382_5_gram9_run40 :=
  run_from_eq row5382Orientation.signs 8 39 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a765a797a5a673a3b795a7b38797638762 box5382_5_gram9_run0_eq (run_from_eq row5382Orientation.signs 8 31 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a7 box5382_5_gram9_run8_eq (run_from_eq row5382Orientation.signs 8 23 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a59532 box5382_5_gram9_run16_eq (run_from_eq row5382Orientation.signs 8 15 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a597639362 box5382_5_gram9_run24_eq (run_from_eq row5382Orientation.signs 8 7 0x953293212130321095a753973297937697a5918481629832973295322130 box5382_5_gram9_run32_eq (box5382_5_gram9_run40_eq)))))

def box5382_5_gram9 : Tree 12 := .close 47 0x953293212130321095a753973297937697a5918481629832973295322130321095a732969376827697a5976393629532213095a73296937676b597a5953295a765a7937676b597a595a797a595a765a797a5a673a3b795a7b38797638762
private theorem box5382_5_gram9_checked : box5382_5_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box5382_5_gram9_run (by decide +kernel)

def box5382_5_gram1 : Tree 12 := .split 15 0x93626032321021303261213032102130321032612130321076b532612130 6 7 (111177535319320) box5382_5_gram2 box5382_5_gram9
private theorem box5382_5_gram1_checked : box5382_5_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_5_gram1_run box5382_5_gram1_left_eq box5382_5_gram1_right_eq box5382_5_gram2_checked box5382_5_gram9_checked

private def box5382_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5a2959365956351625062b65260522130))).map Grid.toRows)
private def box5382_5_gram10_run0 : Option (Grid 12) := box5382_5_gram10_run0Rows.map Grid.ofRows
private theorem box5382_5_gram10_run0_eq : (box5382_5_gram0_right.bind (run row5382Orientation.signs 8 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5a2959365956351625062b65260522130)) = box5382_5_gram10_run0 := by decide +kernel

private def box5382_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram10_run0.bind (run row5382Orientation.signs 8 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5))).map Grid.toRows)
private def box5382_5_gram10_run8 : Option (Grid 12) := box5382_5_gram10_run8Rows.map Grid.ofRows
private theorem box5382_5_gram10_run8_eq : (box5382_5_gram10_run0.bind (run row5382Orientation.signs 8 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5)) = box5382_5_gram10_run8 := by decide +kernel

private def box5382_5_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram10_run8.bind (run row5382Orientation.signs 8 0x10a5a095a175a075a173906371535062a0526032))).map Grid.toRows)
private def box5382_5_gram10_run16 : Option (Grid 12) := box5382_5_gram10_run16Rows.map Grid.ofRows
private theorem box5382_5_gram10_run16_eq : (box5382_5_gram10_run8.bind (run row5382Orientation.signs 8 0x10a5a095a175a075a173906371535062a0526032)) = box5382_5_gram10_run16 := by decide +kernel

private def box5382_5_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_5_gram10_run16.bind (run row5382Orientation.signs 2 0x10a5a095))).map Grid.toRows)
private def box5382_5_gram10_run24 : Option (Grid 12) := box5382_5_gram10_run24Rows.map Grid.ofRows
private theorem box5382_5_gram10_run24_eq : (box5382_5_gram10_run16.bind (run row5382Orientation.signs 2 0x10a5a095)) = box5382_5_gram10_run24 := by decide +kernel

private theorem box5382_5_gram10_run : box5382_5_gram0_right.bind (run row5382Orientation.signs 26 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5a2959365956351625062b65260522130) = box5382_5_gram10_run24 :=
  run_from_eq row5382Orientation.signs 8 18 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5a2959365956351625062b65260522130 box5382_5_gram10_run0_eq (run_from_eq row5382Orientation.signs 8 10 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5 box5382_5_gram10_run8_eq (run_from_eq row5382Orientation.signs 8 2 0x10a5a095a175a075a173906371535062a0526032 box5382_5_gram10_run16_eq (box5382_5_gram10_run24_eq)))

def box5382_5_gram10 : Tree 12 := .close 26 0x10a5a095a175a075a173906371535062a05260329561326151303210a3b765a7b38776b5a2959365956351625062b65260522130
private theorem box5382_5_gram10_checked : box5382_5_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_5_gram10_run (by decide +kernel)

def box5382_5_gram0 : Tree 12 := .split 16 0x6572762060323261321021303210b2a5a2953261213032105163326121305120 5 6 (108856037893116) box5382_5_gram1 box5382_5_gram10
private theorem box5382_5_gram0_checked : box5382_5_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_5_start = true :=
  Tree.checkToFrom_split_eq box5382_5_gram0_run box5382_5_gram0_left_eq box5382_5_gram0_right_eq box5382_5_gram1_checked box5382_5_gram10_checked

def box5382_5 : CoherenceTree 12 := .box box5382_5_gram0

theorem box5382_5_checked : box5382_5.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5382_5_gram0)
    box5382_5_start_eq box5382_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
