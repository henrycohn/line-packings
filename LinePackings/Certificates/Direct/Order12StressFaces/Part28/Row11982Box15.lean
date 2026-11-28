module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11982_15_start : Option (Grid 12) := box11982_15_startRows.map Grid.ofRows
private theorem box11982_15_start_eq : (some (angleStart row11982Pattern row11982Cuts (209329421742506, 209698857649439))) = box11982_15_start := by decide +kernel

private def box11982_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_start.bind (run row11982Orientation.signs 32 0x92b5a2758763b263726381637063b37263726072536276327132613270326032213053b792b6b376b2763276b263706396726572b37260727632b26372637063b372637291726172607297326130213092b6b276327692b596b3b26372637063b372637276323270))).map Grid.toRows)
private def box11982_15_gram0_run0 : Option (Grid 12) := box11982_15_gram0_run0Rows.map Grid.ofRows
private theorem box11982_15_gram0_run0_eq : (box11982_15_start.bind (run row11982Orientation.signs 32 0x92b5a2758763b263726381637063b37263726072536276327132613270326032213053b792b6b376b2763276b263706396726572b37260727632b26372637063b372637291726172607297326130213092b6b276327692b596b3b26372637063b372637276323270)) = box11982_15_gram0_run0 := by decide +kernel

private def box11982_15_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram0_run0.bind (run row11982Orientation.signs 20 0x92b5a2758763b263726381637063b37263726072536276327132613270326032213053b792b6b376))).map Grid.toRows)
private def box11982_15_gram0_run32 : Option (Grid 12) := box11982_15_gram0_run32Rows.map Grid.ofRows
private theorem box11982_15_gram0_run32_eq : (box11982_15_gram0_run0.bind (run row11982Orientation.signs 20 0x92b5a2758763b263726381637063b37263726072536276327132613270326032213053b792b6b376)) = box11982_15_gram0_run32 := by decide +kernel

private theorem box11982_15_gram0_run : box11982_15_start.bind (run row11982Orientation.signs 52 0x92b5a2758763b263726381637063b37263726072536276327132613270326032213053b792b6b376b2763276b263706396726572b37260727632b26372637063b372637291726172607297326130213092b6b276327692b596b3b26372637063b372637276323270) = box11982_15_gram0_run32 :=
  run_from_eq row11982Orientation.signs 32 20 0x92b5a2758763b263726381637063b37263726072536276327132613270326032213053b792b6b376b2763276b263706396726572b37260727632b26372637063b372637291726172607297326130213092b6b276327692b596b3b26372637063b372637276323270 box11982_15_gram0_run0_eq (box11982_15_gram0_run32_eq)

private def box11982_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram0_run32 0 0 0 5 (87943219377852) false).map Grid.toRows)
private def box11982_15_gram0_left : Option (Grid 12) := box11982_15_gram0_leftRows.map Grid.ofRows
private theorem box11982_15_gram0_left_eq : splitChild? row11982Orientation.signs box11982_15_gram0_run32 0 0 0 5 (87943219377852) false = box11982_15_gram0_left := by decide +kernel

private def box11982_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram0_run32 0 0 0 5 (87943219377852) true).map Grid.toRows)
private def box11982_15_gram0_right : Option (Grid 12) := box11982_15_gram0_rightRows.map Grid.ofRows
private theorem box11982_15_gram0_right_eq : splitChild? row11982Orientation.signs box11982_15_gram0_run32 0 0 0 5 (87943219377852) true = box11982_15_gram0_right := by decide +kernel

private def box11982_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram0_left.bind (run row11982Orientation.signs 11 0x913292b6907692b59085b2639672b372937260729752))).map Grid.toRows)
private def box11982_15_gram1_run0 : Option (Grid 12) := box11982_15_gram1_run0Rows.map Grid.ofRows
private theorem box11982_15_gram1_run0_eq : (box11982_15_gram0_left.bind (run row11982Orientation.signs 11 0x913292b6907692b59085b2639672b372937260729752)) = box11982_15_gram1_run0 := by decide +kernel

private theorem box11982_15_gram1_run : box11982_15_gram0_left.bind (run row11982Orientation.signs 11 0x913292b6907692b59085b2639672b372937260729752) = box11982_15_gram1_run0 :=
  box11982_15_gram1_run0_eq

private def box11982_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram1_run0 0 0 3 5 (-125924224752244) false).map Grid.toRows)
private def box11982_15_gram1_left : Option (Grid 12) := box11982_15_gram1_leftRows.map Grid.ofRows
private theorem box11982_15_gram1_left_eq : splitChild? row11982Orientation.signs box11982_15_gram1_run0 0 0 3 5 (-125924224752244) false = box11982_15_gram1_left := by decide +kernel

private def box11982_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram1_run0 0 0 3 5 (-125924224752244) true).map Grid.toRows)
private def box11982_15_gram1_right : Option (Grid 12) := box11982_15_gram1_rightRows.map Grid.ofRows
private theorem box11982_15_gram1_right_eq : splitChild? row11982Orientation.signs box11982_15_gram1_run0 0 0 3 5 (-125924224752244) true = box11982_15_gram1_right := by decide +kernel

private def box11982_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram1_left.bind (run row11982Orientation.signs 1 0x6532))).map Grid.toRows)
private def box11982_15_gram2_run0 : Option (Grid 12) := box11982_15_gram2_run0Rows.map Grid.ofRows
private theorem box11982_15_gram2_run0_eq : (box11982_15_gram1_left.bind (run row11982Orientation.signs 1 0x6532)) = box11982_15_gram2_run0 := by decide +kernel

private theorem box11982_15_gram2_run : box11982_15_gram1_left.bind (run row11982Orientation.signs 1 0x6532) = box11982_15_gram2_run0 :=
  box11982_15_gram2_run0_eq

private def box11982_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram2_run0 0 0 0 5 (58909795665727) false).map Grid.toRows)
private def box11982_15_gram2_left : Option (Grid 12) := box11982_15_gram2_leftRows.map Grid.ofRows
private theorem box11982_15_gram2_left_eq : splitChild? row11982Orientation.signs box11982_15_gram2_run0 0 0 0 5 (58909795665727) false = box11982_15_gram2_left := by decide +kernel

private def box11982_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram2_run0 0 0 0 5 (58909795665727) true).map Grid.toRows)
private def box11982_15_gram2_right : Option (Grid 12) := box11982_15_gram2_rightRows.map Grid.ofRows
private theorem box11982_15_gram2_right_eq : splitChild? row11982Orientation.signs box11982_15_gram2_run0 0 0 0 5 (58909795665727) true = box11982_15_gram2_right := by decide +kernel

private theorem box11982_15_gram3_run : box11982_15_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_15_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_15_gram2_left

private def box11982_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram2_left 0 0 3 5 (-151498984868751) false).map Grid.toRows)
private def box11982_15_gram3_left : Option (Grid 12) := box11982_15_gram3_leftRows.map Grid.ofRows
private theorem box11982_15_gram3_left_eq : splitChild? row11982Orientation.signs box11982_15_gram2_left 0 0 3 5 (-151498984868751) false = box11982_15_gram3_left := by decide +kernel

private def box11982_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram2_left 0 0 3 5 (-151498984868751) true).map Grid.toRows)
private def box11982_15_gram3_right : Option (Grid 12) := box11982_15_gram3_rightRows.map Grid.ofRows
private theorem box11982_15_gram3_right_eq : splitChild? row11982Orientation.signs box11982_15_gram2_left 0 0 3 5 (-151498984868751) true = box11982_15_gram3_right := by decide +kernel

private def box11982_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram3_left.bind (run row11982Orientation.signs 32 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a121309286327692b57285a875a375a2758275a15487a3a18351838273b26372638753a2536572b37293726372536276325132817032767285a875a37582738753))).map Grid.toRows)
private def box11982_15_gram4_run0 : Option (Grid 12) := box11982_15_gram4_run0Rows.map Grid.ofRows
private theorem box11982_15_gram4_run0_eq : (box11982_15_gram3_left.bind (run row11982Orientation.signs 32 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a121309286327692b57285a875a375a2758275a15487a3a18351838273b26372638753a2536572b37293726372536276325132817032767285a875a37582738753)) = box11982_15_gram4_run0 := by decide +kernel

private def box11982_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram4_run0.bind (run row11982Orientation.signs 32 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a1))).map Grid.toRows)
private def box11982_15_gram4_run32 : Option (Grid 12) := box11982_15_gram4_run32Rows.map Grid.ofRows
private theorem box11982_15_gram4_run32_eq : (box11982_15_gram4_run0.bind (run row11982Orientation.signs 32 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a1)) = box11982_15_gram4_run32 := by decide +kernel

private def box11982_15_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram4_run32.bind (run row11982Orientation.signs 10 0x92319321213093a6928632762195a37591a4a183))).map Grid.toRows)
private def box11982_15_gram4_run64 : Option (Grid 12) := box11982_15_gram4_run64Rows.map Grid.ofRows
private theorem box11982_15_gram4_run64_eq : (box11982_15_gram4_run32.bind (run row11982Orientation.signs 10 0x92319321213093a6928632762195a37591a4a183)) = box11982_15_gram4_run64 := by decide +kernel

private theorem box11982_15_gram4_run : box11982_15_gram3_left.bind (run row11982Orientation.signs 74 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a121309286327692b57285a875a375a2758275a15487a3a18351838273b26372638753a2536572b37293726372536276325132817032767285a875a37582738753) = box11982_15_gram4_run64 :=
  run_from_eq row11982Orientation.signs 32 42 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a121309286327692b57285a875a375a2758275a15487a3a18351838273b26372638753a2536572b37293726372536276325132817032767285a875a37582738753 box11982_15_gram4_run0_eq (run_from_eq row11982Orientation.signs 32 10 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a1 box11982_15_gram4_run32_eq (box11982_15_gram4_run64_eq))

def box11982_15_gram4 : Tree 12 := .close 74 0x92319321213093a6928632762195a37591a4a18382735362a952a652965276326532a94192312130928632767285a875a375a275827591a4a15487a3a183827372638753a253657263725362a9529132513254a121309286327692b57285a875a375a2758275a15487a3a18351838273b26372638753a2536572b37293726372536276325132817032767285a875a37582738753
private theorem box11982_15_gram4_checked : box11982_15_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11982_15_gram4_run (by decide +kernel)

private def box11982_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram3_right.bind (run row11982Orientation.signs 8 0xa18391329031a375936551836573a053))).map Grid.toRows)
private def box11982_15_gram5_run0 : Option (Grid 12) := box11982_15_gram5_run0Rows.map Grid.ofRows
private theorem box11982_15_gram5_run0_eq : (box11982_15_gram3_right.bind (run row11982Orientation.signs 8 0xa18391329031a375936551836573a053)) = box11982_15_gram5_run0 := by decide +kernel

private theorem box11982_15_gram5_run : box11982_15_gram3_right.bind (run row11982Orientation.signs 8 0xa18391329031a375936551836573a053) = box11982_15_gram5_run0 :=
  box11982_15_gram5_run0_eq

private def box11982_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram5_run0 0 0 0 5 (44393083809664) false).map Grid.toRows)
private def box11982_15_gram5_left : Option (Grid 12) := box11982_15_gram5_leftRows.map Grid.ofRows
private theorem box11982_15_gram5_left_eq : splitChild? row11982Orientation.signs box11982_15_gram5_run0 0 0 0 5 (44393083809664) false = box11982_15_gram5_left := by decide +kernel

private def box11982_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram5_run0 0 0 0 5 (44393083809664) true).map Grid.toRows)
private def box11982_15_gram5_right : Option (Grid 12) := box11982_15_gram5_rightRows.map Grid.ofRows
private theorem box11982_15_gram5_right_eq : splitChild? row11982Orientation.signs box11982_15_gram5_run0 0 0 0 5 (44393083809664) true = box11982_15_gram5_right := by decide +kernel

private def box11982_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram5_left.bind (run row11982Orientation.signs 11 0xa194a941a9509150a0759065a183a052905181505120))).map Grid.toRows)
private def box11982_15_gram6_run0 : Option (Grid 12) := box11982_15_gram6_run0Rows.map Grid.ofRows
private theorem box11982_15_gram6_run0_eq : (box11982_15_gram5_left.bind (run row11982Orientation.signs 11 0xa194a941a9509150a0759065a183a052905181505120)) = box11982_15_gram6_run0 := by decide +kernel

private theorem box11982_15_gram6_run : box11982_15_gram5_left.bind (run row11982Orientation.signs 11 0xa194a941a9509150a0759065a183a052905181505120) = box11982_15_gram6_run0 :=
  box11982_15_gram6_run0_eq

def box11982_15_gram6 : Tree 12 := .close 11 0xa194a941a9509150a0759065a183a052905181505120
private theorem box11982_15_gram6_checked : box11982_15_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_15_gram6_run (by decide +kernel)

private theorem box11982_15_gram7_run : box11982_15_gram5_right.bind (run row11982Orientation.signs 0 0x0) = box11982_15_gram5_right :=
  run_from_zero row11982Orientation.signs 0 box11982_15_gram5_right

private def box11982_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram5_right 0 0 3 5 (-138711604810498) false).map Grid.toRows)
private def box11982_15_gram7_left : Option (Grid 12) := box11982_15_gram7_leftRows.map Grid.ofRows
private theorem box11982_15_gram7_left_eq : splitChild? row11982Orientation.signs box11982_15_gram5_right 0 0 3 5 (-138711604810498) false = box11982_15_gram7_left := by decide +kernel

private def box11982_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram5_right 0 0 3 5 (-138711604810498) true).map Grid.toRows)
private def box11982_15_gram7_right : Option (Grid 12) := box11982_15_gram7_rightRows.map Grid.ofRows
private theorem box11982_15_gram7_right_eq : splitChild? row11982Orientation.signs box11982_15_gram5_right 0 0 3 5 (-138711604810498) true = box11982_15_gram7_right := by decide +kernel

private def box11982_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram7_left.bind (run row11982Orientation.signs 12 0xa194a183a9729172978692868276a875a3758273a9538753))).map Grid.toRows)
private def box11982_15_gram8_run0 : Option (Grid 12) := box11982_15_gram8_run0Rows.map Grid.ofRows
private theorem box11982_15_gram8_run0_eq : (box11982_15_gram7_left.bind (run row11982Orientation.signs 12 0xa194a183a9729172978692868276a875a3758273a9538753)) = box11982_15_gram8_run0 := by decide +kernel

private theorem box11982_15_gram8_run : box11982_15_gram7_left.bind (run row11982Orientation.signs 12 0xa194a183a9729172978692868276a875a3758273a9538753) = box11982_15_gram8_run0 :=
  box11982_15_gram8_run0_eq

def box11982_15_gram8 : Tree 12 := .close 12 0xa194a183a9729172978692868276a875a3758273a9538753
private theorem box11982_15_gram8_checked : box11982_15_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11982_15_gram8_run (by decide +kernel)

private def box11982_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram7_right.bind (run row11982Orientation.signs 7 0x61979687978691a47183a9538753))).map Grid.toRows)
private def box11982_15_gram9_run0 : Option (Grid 12) := box11982_15_gram9_run0Rows.map Grid.ofRows
private theorem box11982_15_gram9_run0_eq : (box11982_15_gram7_right.bind (run row11982Orientation.signs 7 0x61979687978691a47183a9538753)) = box11982_15_gram9_run0 := by decide +kernel

private theorem box11982_15_gram9_run : box11982_15_gram7_right.bind (run row11982Orientation.signs 7 0x61979687978691a47183a9538753) = box11982_15_gram9_run0 :=
  box11982_15_gram9_run0_eq

def box11982_15_gram9 : Tree 12 := .close 7 0x61979687978691a47183a9538753
private theorem box11982_15_gram9_checked : box11982_15_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11982_15_gram9_run (by decide +kernel)

def box11982_15_gram7 : Tree 12 := .split 0 0x0 3 5 (-138711604810498) box11982_15_gram8 box11982_15_gram9
private theorem box11982_15_gram7_checked : box11982_15_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11982_15_gram7_run box11982_15_gram7_left_eq box11982_15_gram7_right_eq box11982_15_gram8_checked box11982_15_gram9_checked

def box11982_15_gram5 : Tree 12 := .split 8 0xa18391329031a375936551836573a053 0 5 (44393083809664) box11982_15_gram6 box11982_15_gram7
private theorem box11982_15_gram5_checked : box11982_15_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_15_gram5_run box11982_15_gram5_left_eq box11982_15_gram5_right_eq box11982_15_gram6_checked box11982_15_gram7_checked

def box11982_15_gram3 : Tree 12 := .split 0 0x0 3 5 (-151498984868751) box11982_15_gram4 box11982_15_gram5
private theorem box11982_15_gram3_checked : box11982_15_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_15_gram3_run box11982_15_gram3_left_eq box11982_15_gram3_right_eq box11982_15_gram4_checked box11982_15_gram5_checked

private def box11982_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram2_right.bind (run row11982Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11982_15_gram10_run0 : Option (Grid 12) := box11982_15_gram10_run0Rows.map Grid.ofRows
private theorem box11982_15_gram10_run0_eq : (box11982_15_gram2_right.bind (run row11982Orientation.signs 1 0x6052)) = box11982_15_gram10_run0 := by decide +kernel

private theorem box11982_15_gram10_run : box11982_15_gram2_right.bind (run row11982Orientation.signs 1 0x6052) = box11982_15_gram10_run0 :=
  box11982_15_gram10_run0_eq

private def box11982_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram10_run0 0 0 3 5 (-151498984868751) false).map Grid.toRows)
private def box11982_15_gram10_left : Option (Grid 12) := box11982_15_gram10_leftRows.map Grid.ofRows
private theorem box11982_15_gram10_left_eq : splitChild? row11982Orientation.signs box11982_15_gram10_run0 0 0 3 5 (-151498984868751) false = box11982_15_gram10_left := by decide +kernel

private def box11982_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_15_gram10_run0 0 0 3 5 (-151498984868751) true).map Grid.toRows)
private def box11982_15_gram10_right : Option (Grid 12) := box11982_15_gram10_rightRows.map Grid.ofRows
private theorem box11982_15_gram10_right_eq : splitChild? row11982Orientation.signs box11982_15_gram10_run0 0 0 3 5 (-151498984868751) true = box11982_15_gram10_right := by decide +kernel

private def box11982_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram10_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_15_gram11_run0 : Option (Grid 12) := box11982_15_gram11_run0Rows.map Grid.ofRows
private theorem box11982_15_gram11_run0_eq : (box11982_15_gram10_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_15_gram11_run0 := by decide +kernel

private theorem box11982_15_gram11_run : box11982_15_gram10_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_15_gram11_run0 :=
  box11982_15_gram11_run0_eq

def box11982_15_gram11 : Tree 12 := .close 1 0x5130
private theorem box11982_15_gram11_checked : box11982_15_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box11982_15_gram11_run (by decide +kernel)

private def box11982_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram10_right.bind (run row11982Orientation.signs 23 0x6198619791a4a972923191a4a980903193809750a183a083a0539172905290319786a875a3759365906565738753))).map Grid.toRows)
private def box11982_15_gram12_run0 : Option (Grid 12) := box11982_15_gram12_run0Rows.map Grid.ofRows
private theorem box11982_15_gram12_run0_eq : (box11982_15_gram10_right.bind (run row11982Orientation.signs 23 0x6198619791a4a972923191a4a980903193809750a183a083a0539172905290319786a875a3759365906565738753)) = box11982_15_gram12_run0 := by decide +kernel

private theorem box11982_15_gram12_run : box11982_15_gram10_right.bind (run row11982Orientation.signs 23 0x6198619791a4a972923191a4a980903193809750a183a083a0539172905290319786a875a3759365906565738753) = box11982_15_gram12_run0 :=
  box11982_15_gram12_run0_eq

def box11982_15_gram12 : Tree 12 := .close 23 0x6198619791a4a972923191a4a980903193809750a183a083a0539172905290319786a875a3759365906565738753
private theorem box11982_15_gram12_checked : box11982_15_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_15_gram12_run (by decide +kernel)

def box11982_15_gram10 : Tree 12 := .split 1 0x6052 3 5 (-151498984868751) box11982_15_gram11 box11982_15_gram12
private theorem box11982_15_gram10_checked : box11982_15_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_15_gram10_run box11982_15_gram10_left_eq box11982_15_gram10_right_eq box11982_15_gram11_checked box11982_15_gram12_checked

def box11982_15_gram2 : Tree 12 := .split 1 0x6532 0 5 (58909795665727) box11982_15_gram3 box11982_15_gram10
private theorem box11982_15_gram2_checked : box11982_15_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_15_gram2_run box11982_15_gram2_left_eq box11982_15_gram2_right_eq box11982_15_gram3_checked box11982_15_gram10_checked

private def box11982_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram1_right.bind (run row11982Orientation.signs 10 0x91a4a983a1839132a87593759365658365738753))).map Grid.toRows)
private def box11982_15_gram13_run0 : Option (Grid 12) := box11982_15_gram13_run0Rows.map Grid.ofRows
private theorem box11982_15_gram13_run0_eq : (box11982_15_gram1_right.bind (run row11982Orientation.signs 10 0x91a4a983a1839132a87593759365658365738753)) = box11982_15_gram13_run0 := by decide +kernel

private theorem box11982_15_gram13_run : box11982_15_gram1_right.bind (run row11982Orientation.signs 10 0x91a4a983a1839132a87593759365658365738753) = box11982_15_gram13_run0 :=
  box11982_15_gram13_run0_eq

def box11982_15_gram13 : Tree 12 := .close 10 0x91a4a983a1839132a87593759365658365738753
private theorem box11982_15_gram13_checked : box11982_15_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11982_15_gram13_run (by decide +kernel)

def box11982_15_gram1 : Tree 12 := .split 11 0x913292b6907692b59085b2639672b372937260729752 3 5 (-125924224752244) box11982_15_gram2 box11982_15_gram13
private theorem box11982_15_gram1_checked : box11982_15_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_15_gram1_run box11982_15_gram1_left_eq box11982_15_gram1_right_eq box11982_15_gram2_checked box11982_15_gram13_checked

private def box11982_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_15_gram0_right.bind (run row11982Orientation.signs 13 0x6197968791a4a18371838163a972917261309786605265808750))).map Grid.toRows)
private def box11982_15_gram14_run0 : Option (Grid 12) := box11982_15_gram14_run0Rows.map Grid.ofRows
private theorem box11982_15_gram14_run0_eq : (box11982_15_gram0_right.bind (run row11982Orientation.signs 13 0x6197968791a4a18371838163a972917261309786605265808750)) = box11982_15_gram14_run0 := by decide +kernel

private theorem box11982_15_gram14_run : box11982_15_gram0_right.bind (run row11982Orientation.signs 13 0x6197968791a4a18371838163a972917261309786605265808750) = box11982_15_gram14_run0 :=
  box11982_15_gram14_run0_eq

def box11982_15_gram14 : Tree 12 := .close 13 0x6197968791a4a18371838163a972917261309786605265808750
private theorem box11982_15_gram14_checked : box11982_15_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_15_gram14_run (by decide +kernel)

def box11982_15_gram0 : Tree 12 := .split 52 0x92b5a2758763b263726381637063b37263726072536276327132613270326032213053b792b6b376b2763276b263706396726572b37260727632b26372637063b372637291726172607297326130213092b6b276327692b596b3b26372637063b372637276323270 0 5 (87943219377852) box11982_15_gram1 box11982_15_gram14
private theorem box11982_15_gram0_checked : box11982_15_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_15_start = true :=
  Tree.checkToFrom_split_eq box11982_15_gram0_run box11982_15_gram0_left_eq box11982_15_gram0_right_eq box11982_15_gram1_checked box11982_15_gram14_checked

def box11982_15 : CoherenceTree 12 := .box box11982_15_gram0

theorem box11982_15_checked : box11982_15.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11982_15_gram0)
    box11982_15_start_eq box11982_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
