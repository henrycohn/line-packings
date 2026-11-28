module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12157_14_start : Option (Grid 12) := box12157_14_startRows.map Grid.ofRows
private theorem box12157_14_start_eq : (some (angleStart row12157Pattern row12157Cuts (208959985835573, 209329421742506))) = box12157_14_start := by decide +kernel

private def box12157_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_start.bind (run row12157Orientation.signs 32 0xb2764276a26560523210a7b986b9b5a9b4a964a9a9b6a7b697a695a6b4a674a693a6b59672969576a375506260522130a7b9a6b964b9b6a9a9b697b6b9a697a695a6b4a63210a7b9a6b964b9b6a9b9a697a6b4a6b296a9647453))).map Grid.toRows)
private def box12157_14_gram0_run0 : Option (Grid 12) := box12157_14_gram0_run0Rows.map Grid.ofRows
private theorem box12157_14_gram0_run0_eq : (box12157_14_start.bind (run row12157Orientation.signs 32 0xb2764276a26560523210a7b986b9b5a9b4a964a9a9b6a7b697a695a6b4a674a693a6b59672969576a375506260522130a7b9a6b964b9b6a9a9b697b6b9a697a695a6b4a63210a7b9a6b964b9b6a9b9a697a6b4a6b296a9647453)) = box12157_14_gram0_run0 := by decide +kernel

private def box12157_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_gram0_run0.bind (run row12157Orientation.signs 13 0xb2764276a26560523210a7b986b9b5a9b4a964a9a9b6a7b697a6))).map Grid.toRows)
private def box12157_14_gram0_run32 : Option (Grid 12) := box12157_14_gram0_run32Rows.map Grid.ofRows
private theorem box12157_14_gram0_run32_eq : (box12157_14_gram0_run0.bind (run row12157Orientation.signs 13 0xb2764276a26560523210a7b986b9b5a9b4a964a9a9b6a7b697a6)) = box12157_14_gram0_run32 := by decide +kernel

private theorem box12157_14_gram0_run : box12157_14_start.bind (run row12157Orientation.signs 45 0xb2764276a26560523210a7b986b9b5a9b4a964a9a9b6a7b697a695a6b4a674a693a6b59672969576a375506260522130a7b9a6b964b9b6a9a9b697b6b9a697a695a6b4a63210a7b9a6b964b9b6a9b9a697a6b4a6b296a9647453) = box12157_14_gram0_run32 :=
  run_from_eq row12157Orientation.signs 32 13 0xb2764276a26560523210a7b986b9b5a9b4a964a9a9b6a7b697a695a6b4a674a693a6b59672969576a375506260522130a7b9a6b964b9b6a9a9b697b6b9a697a695a6b4a63210a7b9a6b964b9b6a9b9a697a6b4a6b296a9647453 box12157_14_gram0_run0_eq (box12157_14_gram0_run32_eq)

private def box12157_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_14_gram0_run32 0 0 5 11 (-128125063802706) false).map Grid.toRows)
private def box12157_14_gram0_left : Option (Grid 12) := box12157_14_gram0_leftRows.map Grid.ofRows
private theorem box12157_14_gram0_left_eq : splitChild? row12157Orientation.signs box12157_14_gram0_run32 0 0 5 11 (-128125063802706) false = box12157_14_gram0_left := by decide +kernel

private def box12157_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_14_gram0_run32 0 0 5 11 (-128125063802706) true).map Grid.toRows)
private def box12157_14_gram0_right : Option (Grid 12) := box12157_14_gram0_rightRows.map Grid.ofRows
private theorem box12157_14_gram0_right_eq : splitChild? row12157Orientation.signs box12157_14_gram0_run32 0 0 5 11 (-128125063802706) true = box12157_14_gram0_right := by decide +kernel

private def box12157_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_gram0_left.bind (run row12157Orientation.signs 5 0xa3b795b6b375a3754375))).map Grid.toRows)
private def box12157_14_gram1_run0 : Option (Grid 12) := box12157_14_gram1_run0Rows.map Grid.ofRows
private theorem box12157_14_gram1_run0_eq : (box12157_14_gram0_left.bind (run row12157Orientation.signs 5 0xa3b795b6b375a3754375)) = box12157_14_gram1_run0 := by decide +kernel

private theorem box12157_14_gram1_run : box12157_14_gram0_left.bind (run row12157Orientation.signs 5 0xa3b795b6b375a3754375) = box12157_14_gram1_run0 :=
  box12157_14_gram1_run0_eq

private def box12157_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_14_gram1_run0 0 0 5 11 (-157496273870401) false).map Grid.toRows)
private def box12157_14_gram1_left : Option (Grid 12) := box12157_14_gram1_leftRows.map Grid.ofRows
private theorem box12157_14_gram1_left_eq : splitChild? row12157Orientation.signs box12157_14_gram1_run0 0 0 5 11 (-157496273870401) false = box12157_14_gram1_left := by decide +kernel

private def box12157_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_14_gram1_run0 0 0 5 11 (-157496273870401) true).map Grid.toRows)
private def box12157_14_gram1_right : Option (Grid 12) := box12157_14_gram1_rightRows.map Grid.ofRows
private theorem box12157_14_gram1_right_eq : splitChild? row12157Orientation.signs box12157_14_gram1_run0 0 0 5 11 (-157496273870401) true = box12157_14_gram1_right := by decide +kernel

private def box12157_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_gram1_left.bind (run row12157Orientation.signs 23 0x304143214021213042b6b6a5b2a532a5a295a68592653241213053b832b895b642b6b596a8b586b5b6a5b375b265))).map Grid.toRows)
private def box12157_14_gram2_run0 : Option (Grid 12) := box12157_14_gram2_run0Rows.map Grid.ofRows
private theorem box12157_14_gram2_run0_eq : (box12157_14_gram1_left.bind (run row12157Orientation.signs 23 0x304143214021213042b6b6a5b2a532a5a295a68592653241213053b832b895b642b6b596a8b586b5b6a5b375b265)) = box12157_14_gram2_run0 := by decide +kernel

private theorem box12157_14_gram2_run : box12157_14_gram1_left.bind (run row12157Orientation.signs 23 0x304143214021213042b6b6a5b2a532a5a295a68592653241213053b832b895b642b6b596a8b586b5b6a5b375b265) = box12157_14_gram2_run0 :=
  box12157_14_gram2_run0_eq

def box12157_14_gram2 : Tree 12 := .close 23 0x304143214021213042b6b6a5b2a532a5a295a68592653241213053b832b895b642b6b596a8b586b5b6a5b375b265
private theorem box12157_14_gram2_checked : box12157_14_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_14_gram2_run (by decide +kernel)

private def box12157_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_gram1_right.bind (run row12157Orientation.signs 29 0xb3a5b183b1732130321053b8b3a532952130321053b893a6b3a58173213053b893b587a5b3a5b2953295926595ba86a9a3b853b8a8b586b5b265))).map Grid.toRows)
private def box12157_14_gram3_run0 : Option (Grid 12) := box12157_14_gram3_run0Rows.map Grid.ofRows
private theorem box12157_14_gram3_run0_eq : (box12157_14_gram1_right.bind (run row12157Orientation.signs 29 0xb3a5b183b1732130321053b8b3a532952130321053b893a6b3a58173213053b893b587a5b3a5b2953295926595ba86a9a3b853b8a8b586b5b265)) = box12157_14_gram3_run0 := by decide +kernel

private theorem box12157_14_gram3_run : box12157_14_gram1_right.bind (run row12157Orientation.signs 29 0xb3a5b183b1732130321053b8b3a532952130321053b893a6b3a58173213053b893b587a5b3a5b2953295926595ba86a9a3b853b8a8b586b5b265) = box12157_14_gram3_run0 :=
  box12157_14_gram3_run0_eq

private def box12157_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_14_gram3_run0 0 0 6 11 (44798524665082) false).map Grid.toRows)
private def box12157_14_gram3_left : Option (Grid 12) := box12157_14_gram3_leftRows.map Grid.ofRows
private theorem box12157_14_gram3_left_eq : splitChild? row12157Orientation.signs box12157_14_gram3_run0 0 0 6 11 (44798524665082) false = box12157_14_gram3_left := by decide +kernel

private def box12157_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_14_gram3_run0 0 0 6 11 (44798524665082) true).map Grid.toRows)
private def box12157_14_gram3_right : Option (Grid 12) := box12157_14_gram3_rightRows.map Grid.ofRows
private theorem box12157_14_gram3_right_eq : splitChild? row12157Orientation.signs box12157_14_gram3_run0 0 0 6 11 (44798524665082) true = box12157_14_gram3_right := by decide +kernel

private def box12157_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_gram3_left.bind (run row12157Orientation.signs 27 0x312021b991b6b2953295936592656194b164b183817361b221303210b4a964a963b7a9b687b695b63295b265619491b2213061203210))).map Grid.toRows)
private def box12157_14_gram4_run0 : Option (Grid 12) := box12157_14_gram4_run0Rows.map Grid.ofRows
private theorem box12157_14_gram4_run0_eq : (box12157_14_gram3_left.bind (run row12157Orientation.signs 27 0x312021b991b6b2953295936592656194b164b183817361b221303210b4a964a963b7a9b687b695b63295b265619491b2213061203210)) = box12157_14_gram4_run0 := by decide +kernel

private theorem box12157_14_gram4_run : box12157_14_gram3_left.bind (run row12157Orientation.signs 27 0x312021b991b6b2953295936592656194b164b183817361b221303210b4a964a963b7a9b687b695b63295b265619491b2213061203210) = box12157_14_gram4_run0 :=
  box12157_14_gram4_run0_eq

def box12157_14_gram4 : Tree 12 := .close 27 0x312021b991b6b2953295936592656194b164b183817361b221303210b4a964a963b7a9b687b695b63295b265619491b2213061203210
private theorem box12157_14_gram4_checked : box12157_14_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12157_14_gram4_run (by decide +kernel)

private def box12157_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_gram3_right.bind (run row12157Orientation.signs 29 0x21b991b6b9a6b1a6b29592656194b16461b221306120321095baa6b964b9b6a9b4a9b1a7b197a197a9b6a7b697b695b6b9a6b596b265619491b2))).map Grid.toRows)
private def box12157_14_gram5_run0 : Option (Grid 12) := box12157_14_gram5_run0Rows.map Grid.ofRows
private theorem box12157_14_gram5_run0_eq : (box12157_14_gram3_right.bind (run row12157Orientation.signs 29 0x21b991b6b9a6b1a6b29592656194b16461b221306120321095baa6b964b9b6a9b4a9b1a7b197a197a9b6a7b697b695b6b9a6b596b265619491b2)) = box12157_14_gram5_run0 := by decide +kernel

private theorem box12157_14_gram5_run : box12157_14_gram3_right.bind (run row12157Orientation.signs 29 0x21b991b6b9a6b1a6b29592656194b16461b221306120321095baa6b964b9b6a9b4a9b1a7b197a197a9b6a7b697b695b6b9a6b596b265619491b2) = box12157_14_gram5_run0 :=
  box12157_14_gram5_run0_eq

def box12157_14_gram5 : Tree 12 := .close 29 0x21b991b6b9a6b1a6b29592656194b16461b221306120321095baa6b964b9b6a9b4a9b1a7b197a197a9b6a7b697b695b6b9a6b596b265619491b2
private theorem box12157_14_gram5_checked : box12157_14_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_14_gram5_run (by decide +kernel)

def box12157_14_gram3 : Tree 12 := .split 29 0xb3a5b183b1732130321053b8b3a532952130321053b893a6b3a58173213053b893b587a5b3a5b2953295926595ba86a9a3b853b8a8b586b5b265 6 11 (44798524665082) box12157_14_gram4 box12157_14_gram5
private theorem box12157_14_gram3_checked : box12157_14_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_14_gram3_run box12157_14_gram3_left_eq box12157_14_gram3_right_eq box12157_14_gram4_checked box12157_14_gram5_checked

def box12157_14_gram1 : Tree 12 := .split 5 0xa3b795b6b375a3754375 5 11 (-157496273870401) box12157_14_gram2 box12157_14_gram3
private theorem box12157_14_gram1_checked : box12157_14_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_14_gram1_run box12157_14_gram1_left_eq box12157_14_gram1_right_eq box12157_14_gram2_checked box12157_14_gram3_checked

private def box12157_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_14_gram0_right.bind (run row12157Orientation.signs 17 0x324121303210329842b693b58265213095ba86a9b5a995b83298a8b593b5b2954375))).map Grid.toRows)
private def box12157_14_gram6_run0 : Option (Grid 12) := box12157_14_gram6_run0Rows.map Grid.ofRows
private theorem box12157_14_gram6_run0_eq : (box12157_14_gram0_right.bind (run row12157Orientation.signs 17 0x324121303210329842b693b58265213095ba86a9b5a995b83298a8b593b5b2954375)) = box12157_14_gram6_run0 := by decide +kernel

private theorem box12157_14_gram6_run : box12157_14_gram0_right.bind (run row12157Orientation.signs 17 0x324121303210329842b693b58265213095ba86a9b5a995b83298a8b593b5b2954375) = box12157_14_gram6_run0 :=
  box12157_14_gram6_run0_eq

def box12157_14_gram6 : Tree 12 := .close 17 0x324121303210329842b693b58265213095ba86a9b5a995b83298a8b593b5b2954375
private theorem box12157_14_gram6_checked : box12157_14_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_14_gram6_run (by decide +kernel)

def box12157_14_gram0 : Tree 12 := .split 45 0xb2764276a26560523210a7b986b9b5a9b4a964a9a9b6a7b697a695a6b4a674a693a6b59672969576a375506260522130a7b9a6b964b9b6a9a9b697b6b9a697a695a6b4a63210a7b9a6b964b9b6a9b9a697a6b4a6b296a9647453 5 11 (-128125063802706) box12157_14_gram1 box12157_14_gram6
private theorem box12157_14_gram0_checked : box12157_14_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_14_start = true :=
  Tree.checkToFrom_split_eq box12157_14_gram0_run box12157_14_gram0_left_eq box12157_14_gram0_right_eq box12157_14_gram1_checked box12157_14_gram6_checked

def box12157_14 : CoherenceTree 12 := .box box12157_14_gram0

theorem box12157_14_checked : box12157_14.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12157_14_gram0)
    box12157_14_start_eq box12157_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
