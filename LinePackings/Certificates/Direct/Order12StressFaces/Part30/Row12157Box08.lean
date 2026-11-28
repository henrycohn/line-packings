module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12157_8_start : Option (Grid 12) := box12157_8_startRows.map Grid.ofRows
private theorem box12157_8_start_eq : (some (angleStart row12157Pattern row12157Cuts (206743370393976, 207112806300908))) = box12157_8_start := by decide +kernel

private def box12157_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_start.bind (run row12157Orientation.signs 31 0x605221303210b6a9a9b697a67296a3755062605221303210a7b9b6a9a9b697b697a621303210a7b9b6a9a9b697a621303210a7b9b6a9b296a96464538692))).map Grid.toRows)
private def box12157_8_gram0_run0 : Option (Grid 12) := box12157_8_gram0_run0Rows.map Grid.ofRows
private theorem box12157_8_gram0_run0_eq : (box12157_8_start.bind (run row12157Orientation.signs 31 0x605221303210b6a9a9b697a67296a3755062605221303210a7b9b6a9a9b697b697a621303210a7b9b6a9a9b697a621303210a7b9b6a9b296a96464538692)) = box12157_8_gram0_run0 := by decide +kernel

private theorem box12157_8_gram0_run : box12157_8_start.bind (run row12157Orientation.signs 31 0x605221303210b6a9a9b697a67296a3755062605221303210a7b9b6a9a9b697b697a621303210a7b9b6a9a9b697a621303210a7b9b6a9b296a96464538692) = box12157_8_gram0_run0 :=
  box12157_8_gram0_run0_eq

private def box12157_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram0_run0 0 0 5 11 (-127535921154812) false).map Grid.toRows)
private def box12157_8_gram0_left : Option (Grid 12) := box12157_8_gram0_leftRows.map Grid.ofRows
private theorem box12157_8_gram0_left_eq : splitChild? row12157Orientation.signs box12157_8_gram0_run0 0 0 5 11 (-127535921154812) false = box12157_8_gram0_left := by decide +kernel

private def box12157_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram0_run0 0 0 5 11 (-127535921154812) true).map Grid.toRows)
private def box12157_8_gram0_right : Option (Grid 12) := box12157_8_gram0_rightRows.map Grid.ofRows
private theorem box12157_8_gram0_right_eq : splitChild? row12157Orientation.signs box12157_8_gram0_run0 0 0 5 11 (-127535921154812) true = box12157_8_gram0_right := by decide +kernel

private def box12157_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_8_gram1_run0 : Option (Grid 12) := box12157_8_gram1_run0Rows.map Grid.ofRows
private theorem box12157_8_gram1_run0_eq : (box12157_8_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_8_gram1_run0 := by decide +kernel

private theorem box12157_8_gram1_run : box12157_8_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_8_gram1_run0 :=
  box12157_8_gram1_run0_eq

private def box12157_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram1_run0 0 0 5 11 (-167324363727860) false).map Grid.toRows)
private def box12157_8_gram1_left : Option (Grid 12) := box12157_8_gram1_leftRows.map Grid.ofRows
private theorem box12157_8_gram1_left_eq : splitChild? row12157Orientation.signs box12157_8_gram1_run0 0 0 5 11 (-167324363727860) false = box12157_8_gram1_left := by decide +kernel

private def box12157_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram1_run0 0 0 5 11 (-167324363727860) true).map Grid.toRows)
private def box12157_8_gram1_right : Option (Grid 12) := box12157_8_gram1_rightRows.map Grid.ofRows
private theorem box12157_8_gram1_right_eq : splitChild? row12157Orientation.signs box12157_8_gram1_run0 0 0 5 11 (-167324363727860) true = box12157_8_gram1_right := by decide +kernel

private def box12157_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram1_left.bind (run row12157Orientation.signs 32 0x908290414031431090b640b6b4a6b06391b29062635240312130632043103210b4a9b0a6a0864086a8658465b265b183b0836082a021213064a932b8a286a8b586b5b6a5b375b265))).map Grid.toRows)
private def box12157_8_gram2_run0 : Option (Grid 12) := box12157_8_gram2_run0Rows.map Grid.ofRows
private theorem box12157_8_gram2_run0_eq : (box12157_8_gram1_left.bind (run row12157Orientation.signs 32 0x908290414031431090b640b6b4a6b06391b29062635240312130632043103210b4a9b0a6a0864086a8658465b265b183b0836082a021213064a932b8a286a8b586b5b6a5b375b265)) = box12157_8_gram2_run0 := by decide +kernel

private def box12157_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram2_run0.bind (run row12157Orientation.signs 4 0x9082904140314310))).map Grid.toRows)
private def box12157_8_gram2_run32 : Option (Grid 12) := box12157_8_gram2_run32Rows.map Grid.ofRows
private theorem box12157_8_gram2_run32_eq : (box12157_8_gram2_run0.bind (run row12157Orientation.signs 4 0x9082904140314310)) = box12157_8_gram2_run32 := by decide +kernel

private theorem box12157_8_gram2_run : box12157_8_gram1_left.bind (run row12157Orientation.signs 36 0x908290414031431090b640b6b4a6b06391b29062635240312130632043103210b4a9b0a6a0864086a8658465b265b183b0836082a021213064a932b8a286a8b586b5b6a5b375b265) = box12157_8_gram2_run32 :=
  run_from_eq row12157Orientation.signs 32 4 0x908290414031431090b640b6b4a6b06391b29062635240312130632043103210b4a9b0a6a0864086a8658465b265b183b0836082a021213064a932b8a286a8b586b5b6a5b375b265 box12157_8_gram2_run0_eq (box12157_8_gram2_run32_eq)

def box12157_8_gram2 : Tree 12 := .close 36 0x908290414031431090b640b6b4a6b06391b29062635240312130632043103210b4a9b0a6a0864086a8658465b265b183b0836082a021213064a932b8a286a8b586b5b6a5b375b265
private theorem box12157_8_gram2_checked : box12157_8_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_8_gram2_run (by decide +kernel)

private def box12157_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram1_right.bind (run row12157Orientation.signs 3 0xa3b853b8a8b5))).map Grid.toRows)
private def box12157_8_gram3_run0 : Option (Grid 12) := box12157_8_gram3_run0Rows.map Grid.ofRows
private theorem box12157_8_gram3_run0_eq : (box12157_8_gram1_right.bind (run row12157Orientation.signs 3 0xa3b853b8a8b5)) = box12157_8_gram3_run0 := by decide +kernel

private theorem box12157_8_gram3_run : box12157_8_gram1_right.bind (run row12157Orientation.signs 3 0xa3b853b8a8b5) = box12157_8_gram3_run0 :=
  box12157_8_gram3_run0_eq

private def box12157_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram3_run0 0 0 6 11 (55743935085000) false).map Grid.toRows)
private def box12157_8_gram3_left : Option (Grid 12) := box12157_8_gram3_leftRows.map Grid.ofRows
private theorem box12157_8_gram3_left_eq : splitChild? row12157Orientation.signs box12157_8_gram3_run0 0 0 6 11 (55743935085000) false = box12157_8_gram3_left := by decide +kernel

private def box12157_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram3_run0 0 0 6 11 (55743935085000) true).map Grid.toRows)
private def box12157_8_gram3_right : Option (Grid 12) := box12157_8_gram3_rightRows.map Grid.ofRows
private theorem box12157_8_gram3_right_eq : splitChild? row12157Orientation.signs box12157_8_gram3_run0 0 0 6 11 (55743935085000) true = box12157_8_gram3_right := by decide +kernel

private def box12157_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram3_left.bind (run row12157Orientation.signs 1 0x95b6))).map Grid.toRows)
private def box12157_8_gram4_run0 : Option (Grid 12) := box12157_8_gram4_run0Rows.map Grid.ofRows
private theorem box12157_8_gram4_run0_eq : (box12157_8_gram3_left.bind (run row12157Orientation.signs 1 0x95b6)) = box12157_8_gram4_run0 := by decide +kernel

private theorem box12157_8_gram4_run : box12157_8_gram3_left.bind (run row12157Orientation.signs 1 0x95b6) = box12157_8_gram4_run0 :=
  box12157_8_gram4_run0_eq

private def box12157_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram4_run0 0 0 5 11 (-147430142441336) false).map Grid.toRows)
private def box12157_8_gram4_left : Option (Grid 12) := box12157_8_gram4_leftRows.map Grid.ofRows
private theorem box12157_8_gram4_left_eq : splitChild? row12157Orientation.signs box12157_8_gram4_run0 0 0 5 11 (-147430142441336) false = box12157_8_gram4_left := by decide +kernel

private def box12157_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_8_gram4_run0 0 0 5 11 (-147430142441336) true).map Grid.toRows)
private def box12157_8_gram4_right : Option (Grid 12) := box12157_8_gram4_rightRows.map Grid.ofRows
private theorem box12157_8_gram4_right_eq : splitChild? row12157Orientation.signs box12157_8_gram4_run0 0 0 5 11 (-147430142441336) true = box12157_8_gram4_right := by decide +kernel

private def box12157_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram4_left.bind (run row12157Orientation.signs 32 0xb932b9219321213032b8b2a5a2858265b293b173865391b2b3929382936263523210b18381732130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265))).map Grid.toRows)
private def box12157_8_gram5_run0 : Option (Grid 12) := box12157_8_gram5_run0Rows.map Grid.ofRows
private theorem box12157_8_gram5_run0_eq : (box12157_8_gram4_left.bind (run row12157Orientation.signs 32 0xb932b9219321213032b8b2a5a2858265b293b173865391b2b3929382936263523210b18381732130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265)) = box12157_8_gram5_run0 := by decide +kernel

private def box12157_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram5_run0.bind (run row12157Orientation.signs 2 0xb932b921))).map Grid.toRows)
private def box12157_8_gram5_run32 : Option (Grid 12) := box12157_8_gram5_run32Rows.map Grid.ofRows
private theorem box12157_8_gram5_run32_eq : (box12157_8_gram5_run0.bind (run row12157Orientation.signs 2 0xb932b921)) = box12157_8_gram5_run32 := by decide +kernel

private theorem box12157_8_gram5_run : box12157_8_gram4_left.bind (run row12157Orientation.signs 34 0xb932b9219321213032b8b2a5a2858265b293b173865391b2b3929382936263523210b18381732130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265) = box12157_8_gram5_run32 :=
  run_from_eq row12157Orientation.signs 32 2 0xb932b9219321213032b8b2a5a2858265b293b173865391b2b3929382936263523210b18381732130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265 box12157_8_gram5_run0_eq (box12157_8_gram5_run32_eq)

def box12157_8_gram5 : Tree 12 := .close 34 0xb932b9219321213032b8b2a5a2858265b293b173865391b2b3929382936263523210b18381732130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265
private theorem box12157_8_gram5_checked : box12157_8_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_8_gram5_run (by decide +kernel)

private def box12157_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram4_right.bind (run row12157Orientation.signs 30 0x321021b932b8b293b183b1739253b39293829532321053b89365b36263522130321063922130321081732130329893b587a5b295936595baa8b5b265))).map Grid.toRows)
private def box12157_8_gram6_run0 : Option (Grid 12) := box12157_8_gram6_run0Rows.map Grid.ofRows
private theorem box12157_8_gram6_run0_eq : (box12157_8_gram4_right.bind (run row12157Orientation.signs 30 0x321021b932b8b293b183b1739253b39293829532321053b89365b36263522130321063922130321081732130329893b587a5b295936595baa8b5b265)) = box12157_8_gram6_run0 := by decide +kernel

private theorem box12157_8_gram6_run : box12157_8_gram4_right.bind (run row12157Orientation.signs 30 0x321021b932b8b293b183b1739253b39293829532321053b89365b36263522130321063922130321081732130329893b587a5b295936595baa8b5b265) = box12157_8_gram6_run0 :=
  box12157_8_gram6_run0_eq

def box12157_8_gram6 : Tree 12 := .close 30 0x321021b932b8b293b183b1739253b39293829532321053b89365b36263522130321063922130321081732130329893b587a5b295936595baa8b5b265
private theorem box12157_8_gram6_checked : box12157_8_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_8_gram6_run (by decide +kernel)

def box12157_8_gram4 : Tree 12 := .split 1 0x95b6 5 11 (-147430142441336) box12157_8_gram5 box12157_8_gram6
private theorem box12157_8_gram4_checked : box12157_8_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_8_gram4_run box12157_8_gram4_left_eq box12157_8_gram4_right_eq box12157_8_gram5_checked box12157_8_gram6_checked

private def box12157_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram3_right.bind (run row12157Orientation.signs 32 0x3210329893a72197a7b697b6a3b692b672b6b9a697a693a67296b376b2a5a365a2659265b263a263b36263522130321095baa6b9b6a963b72197a9b697b695b6b9a6b296b265))).map Grid.toRows)
private def box12157_8_gram7_run0 : Option (Grid 12) := box12157_8_gram7_run0Rows.map Grid.ofRows
private theorem box12157_8_gram7_run0_eq : (box12157_8_gram3_right.bind (run row12157Orientation.signs 32 0x3210329893a72197a7b697b6a3b692b672b6b9a697a693a67296b376b2a5a365a2659265b263a263b36263522130321095baa6b9b6a963b72197a9b697b695b6b9a6b296b265)) = box12157_8_gram7_run0 := by decide +kernel

private def box12157_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram7_run0.bind (run row12157Orientation.signs 3 0x3210329893a7))).map Grid.toRows)
private def box12157_8_gram7_run32 : Option (Grid 12) := box12157_8_gram7_run32Rows.map Grid.ofRows
private theorem box12157_8_gram7_run32_eq : (box12157_8_gram7_run0.bind (run row12157Orientation.signs 3 0x3210329893a7)) = box12157_8_gram7_run32 := by decide +kernel

private theorem box12157_8_gram7_run : box12157_8_gram3_right.bind (run row12157Orientation.signs 35 0x3210329893a72197a7b697b6a3b692b672b6b9a697a693a67296b376b2a5a365a2659265b263a263b36263522130321095baa6b9b6a963b72197a9b697b695b6b9a6b296b265) = box12157_8_gram7_run32 :=
  run_from_eq row12157Orientation.signs 32 3 0x3210329893a72197a7b697b6a3b692b672b6b9a697a693a67296b376b2a5a365a2659265b263a263b36263522130321095baa6b9b6a963b72197a9b697b695b6b9a6b296b265 box12157_8_gram7_run0_eq (box12157_8_gram7_run32_eq)

def box12157_8_gram7 : Tree 12 := .close 35 0x3210329893a72197a7b697b6a3b692b672b6b9a697a693a67296b376b2a5a365a2659265b263a263b36263522130321095baa6b9b6a963b72197a9b697b695b6b9a6b296b265
private theorem box12157_8_gram7_checked : box12157_8_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_8_gram7_run (by decide +kernel)

def box12157_8_gram3 : Tree 12 := .split 3 0xa3b853b8a8b5 6 11 (55743935085000) box12157_8_gram4 box12157_8_gram7
private theorem box12157_8_gram3_checked : box12157_8_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_8_gram3_run box12157_8_gram3_left_eq box12157_8_gram3_right_eq box12157_8_gram4_checked box12157_8_gram7_checked

def box12157_8_gram1 : Tree 12 := .split 1 0xb375 5 11 (-167324363727860) box12157_8_gram2 box12157_8_gram3
private theorem box12157_8_gram1_checked : box12157_8_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_8_gram1_run box12157_8_gram1_left_eq box12157_8_gram1_right_eq box12157_8_gram2_checked box12157_8_gram3_checked

private def box12157_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_8_gram0_right.bind (run row12157Orientation.signs 21 0x913293212130321032989365926595639172635293212130321091722130329893b5936595bab5a995b8))).map Grid.toRows)
private def box12157_8_gram8_run0 : Option (Grid 12) := box12157_8_gram8_run0Rows.map Grid.ofRows
private theorem box12157_8_gram8_run0_eq : (box12157_8_gram0_right.bind (run row12157Orientation.signs 21 0x913293212130321032989365926595639172635293212130321091722130329893b5936595bab5a995b8)) = box12157_8_gram8_run0 := by decide +kernel

private theorem box12157_8_gram8_run : box12157_8_gram0_right.bind (run row12157Orientation.signs 21 0x913293212130321032989365926595639172635293212130321091722130329893b5936595bab5a995b8) = box12157_8_gram8_run0 :=
  box12157_8_gram8_run0_eq

def box12157_8_gram8 : Tree 12 := .close 21 0x913293212130321032989365926595639172635293212130321091722130329893b5936595bab5a995b8
private theorem box12157_8_gram8_checked : box12157_8_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_8_gram8_run (by decide +kernel)

def box12157_8_gram0 : Tree 12 := .split 31 0x605221303210b6a9a9b697a67296a3755062605221303210a7b9b6a9a9b697b697a621303210a7b9b6a9a9b697a621303210a7b9b6a9b296a96464538692 5 11 (-127535921154812) box12157_8_gram1 box12157_8_gram8
private theorem box12157_8_gram0_checked : box12157_8_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_8_start = true :=
  Tree.checkToFrom_split_eq box12157_8_gram0_run box12157_8_gram0_left_eq box12157_8_gram0_right_eq box12157_8_gram1_checked box12157_8_gram8_checked

def box12157_8 : CoherenceTree 12 := .box box12157_8_gram0

theorem box12157_8_checked : box12157_8.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12157_8_gram0)
    box12157_8_start_eq box12157_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
