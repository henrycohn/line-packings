module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12107_3_start : Option (Grid 12) := box12107_3_startRows.map Grid.ofRows
private theorem box12107_3_start_eq : (some (angleStart row12107Pattern row12107Cuts (204896190859312, 205265626766245))) = box12107_3_start := by decide +kernel

private def box12107_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_start.bind (run row12107Orientation.signs 29 0xb3a792b6b2964031213043103210a3b7b3a792b6b29621303210a3b7b3a792b6b296403121303210a3b792b6b29643912130321092b661949174))).map Grid.toRows)
private def box12107_3_gram0_run0 : Option (Grid 12) := box12107_3_gram0_run0Rows.map Grid.ofRows
private theorem box12107_3_gram0_run0_eq : (box12107_3_start.bind (run row12107Orientation.signs 29 0xb3a792b6b2964031213043103210a3b7b3a792b6b29621303210a3b7b3a792b6b296403121303210a3b792b6b29643912130321092b661949174)) = box12107_3_gram0_run0 := by decide +kernel

private theorem box12107_3_gram0_run : box12107_3_start.bind (run row12107Orientation.signs 29 0xb3a792b6b2964031213043103210a3b7b3a792b6b29621303210a3b7b3a792b6b296403121303210a3b792b6b29643912130321092b661949174) = box12107_3_gram0_run0 :=
  box12107_3_gram0_run0_eq

private def box12107_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram0_run0 0 0 4 8 (120574949890767) false).map Grid.toRows)
private def box12107_3_gram0_left : Option (Grid 12) := box12107_3_gram0_leftRows.map Grid.ofRows
private theorem box12107_3_gram0_left_eq : splitChild? row12107Orientation.signs box12107_3_gram0_run0 0 0 4 8 (120574949890767) false = box12107_3_gram0_left := by decide +kernel

private def box12107_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram0_run0 0 0 4 8 (120574949890767) true).map Grid.toRows)
private def box12107_3_gram0_right : Option (Grid 12) := box12107_3_gram0_rightRows.map Grid.ofRows
private theorem box12107_3_gram0_right_eq : splitChild? row12107Orientation.signs box12107_3_gram0_run0 0 0 4 8 (120574949890767) true = box12107_3_gram0_right := by decide +kernel

private def box12107_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram0_left.bind (run row12107Orientation.signs 22 0x9132329192619231213061203210219792b6b296927193417230431061747081619881946084403186404310))).map Grid.toRows)
private def box12107_3_gram1_run0 : Option (Grid 12) := box12107_3_gram1_run0Rows.map Grid.ofRows
private theorem box12107_3_gram1_run0_eq : (box12107_3_gram0_left.bind (run row12107Orientation.signs 22 0x9132329192619231213061203210219792b6b296927193417230431061747081619881946084403186404310)) = box12107_3_gram1_run0 := by decide +kernel

private theorem box12107_3_gram1_run : box12107_3_gram0_left.bind (run row12107Orientation.signs 22 0x9132329192619231213061203210219792b6b296927193417230431061747081619881946084403186404310) = box12107_3_gram1_run0 :=
  box12107_3_gram1_run0_eq

def box12107_3_gram1 : Tree 12 := .close 22 0x9132329192619231213061203210219792b6b296927193417230431061747081619881946084403186404310
private theorem box12107_3_gram1_checked : box12107_3_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box12107_3_gram1_run (by decide +kernel)

private def box12107_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram0_right.bind (run row12107Orientation.signs 11 0x40314310b09840314310904140314310b4a840314310))).map Grid.toRows)
private def box12107_3_gram2_run0 : Option (Grid 12) := box12107_3_gram2_run0Rows.map Grid.ofRows
private theorem box12107_3_gram2_run0_eq : (box12107_3_gram0_right.bind (run row12107Orientation.signs 11 0x40314310b09840314310904140314310b4a840314310)) = box12107_3_gram2_run0 := by decide +kernel

private theorem box12107_3_gram2_run : box12107_3_gram0_right.bind (run row12107Orientation.signs 11 0x40314310b09840314310904140314310b4a840314310) = box12107_3_gram2_run0 :=
  box12107_3_gram2_run0_eq

private def box12107_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram2_run0 0 0 4 11 (-136721616051186) false).map Grid.toRows)
private def box12107_3_gram2_left : Option (Grid 12) := box12107_3_gram2_leftRows.map Grid.ofRows
private theorem box12107_3_gram2_left_eq : splitChild? row12107Orientation.signs box12107_3_gram2_run0 0 0 4 11 (-136721616051186) false = box12107_3_gram2_left := by decide +kernel

private def box12107_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram2_run0 0 0 4 11 (-136721616051186) true).map Grid.toRows)
private def box12107_3_gram2_right : Option (Grid 12) := box12107_3_gram2_rightRows.map Grid.ofRows
private theorem box12107_3_gram2_right_eq : splitChild? row12107Orientation.signs box12107_3_gram2_run0 0 0 4 11 (-136721616051186) true = box12107_3_gram2_right := by decide +kernel

private def box12107_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram2_left.bind (run row12107Orientation.signs 7 0x4031439142969174a96474ba64b9))).map Grid.toRows)
private def box12107_3_gram3_run0 : Option (Grid 12) := box12107_3_gram3_run0Rows.map Grid.ofRows
private theorem box12107_3_gram3_run0_eq : (box12107_3_gram2_left.bind (run row12107Orientation.signs 7 0x4031439142969174a96474ba64b9)) = box12107_3_gram3_run0 := by decide +kernel

private theorem box12107_3_gram3_run : box12107_3_gram2_left.bind (run row12107Orientation.signs 7 0x4031439142969174a96474ba64b9) = box12107_3_gram3_run0 :=
  box12107_3_gram3_run0_eq

private def box12107_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram3_run0 0 0 4 8 (162920288328506) false).map Grid.toRows)
private def box12107_3_gram3_left : Option (Grid 12) := box12107_3_gram3_leftRows.map Grid.ofRows
private theorem box12107_3_gram3_left_eq : splitChild? row12107Orientation.signs box12107_3_gram3_run0 0 0 4 8 (162920288328506) false = box12107_3_gram3_left := by decide +kernel

private def box12107_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram3_run0 0 0 4 8 (162920288328506) true).map Grid.toRows)
private def box12107_3_gram3_right : Option (Grid 12) := box12107_3_gram3_rightRows.map Grid.ofRows
private theorem box12107_3_gram3_right_eq : splitChild? row12107Orientation.signs box12107_3_gram3_run0 0 0 4 8 (162920288328506) true = box12107_3_gram3_right := by decide +kernel

private theorem box12107_3_gram4_run : box12107_3_gram3_left.bind (run row12107Orientation.signs 0 0x0) = box12107_3_gram3_left :=
  run_from_zero row12107Orientation.signs 0 box12107_3_gram3_left

private def box12107_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram3_left 0 0 4 11 (-170993621408716) false).map Grid.toRows)
private def box12107_3_gram4_left : Option (Grid 12) := box12107_3_gram4_leftRows.map Grid.ofRows
private theorem box12107_3_gram4_left_eq : splitChild? row12107Orientation.signs box12107_3_gram3_left 0 0 4 11 (-170993621408716) false = box12107_3_gram4_left := by decide +kernel

private def box12107_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram3_left 0 0 4 11 (-170993621408716) true).map Grid.toRows)
private def box12107_3_gram4_right : Option (Grid 12) := box12107_3_gram4_rightRows.map Grid.ofRows
private theorem box12107_3_gram4_right_eq : splitChild? row12107Orientation.signs box12107_3_gram3_left 0 0 4 11 (-170993621408716) true = box12107_3_gram4_right := by decide +kernel

private def box12107_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram4_left.bind (run row12107Orientation.signs 19 0x92b1b2919271926121606120219772b6b1a461a460a476949174a074a04174ba64b9a197a9b4))).map Grid.toRows)
private def box12107_3_gram5_run0 : Option (Grid 12) := box12107_3_gram5_run0Rows.map Grid.ofRows
private theorem box12107_3_gram5_run0_eq : (box12107_3_gram4_left.bind (run row12107Orientation.signs 19 0x92b1b2919271926121606120219772b6b1a461a460a476949174a074a04174ba64b9a197a9b4)) = box12107_3_gram5_run0 := by decide +kernel

private theorem box12107_3_gram5_run : box12107_3_gram4_left.bind (run row12107Orientation.signs 19 0x92b1b2919271926121606120219772b6b1a461a460a476949174a074a04174ba64b9a197a9b4) = box12107_3_gram5_run0 :=
  box12107_3_gram5_run0_eq

def box12107_3_gram5 : Tree 12 := .close 19 0x92b1b2919271926121606120219772b6b1a461a460a476949174a074a04174ba64b9a197a9b4
private theorem box12107_3_gram5_checked : box12107_3_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box12107_3_gram5_run (by decide +kernel)

private def box12107_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram4_right.bind (run row12107Orientation.signs 14 0x76416120219772b676b460a49174a04174ba64b9a0b8a197a9b4b084))).map Grid.toRows)
private def box12107_3_gram6_run0 : Option (Grid 12) := box12107_3_gram6_run0Rows.map Grid.ofRows
private theorem box12107_3_gram6_run0_eq : (box12107_3_gram4_right.bind (run row12107Orientation.signs 14 0x76416120219772b676b460a49174a04174ba64b9a0b8a197a9b4b084)) = box12107_3_gram6_run0 := by decide +kernel

private theorem box12107_3_gram6_run : box12107_3_gram4_right.bind (run row12107Orientation.signs 14 0x76416120219772b676b460a49174a04174ba64b9a0b8a197a9b4b084) = box12107_3_gram6_run0 :=
  box12107_3_gram6_run0_eq

def box12107_3_gram6 : Tree 12 := .close 14 0x76416120219772b676b460a49174a04174ba64b9a0b8a197a9b4b084
private theorem box12107_3_gram6_checked : box12107_3_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_3_gram6_run (by decide +kernel)

def box12107_3_gram4 : Tree 12 := .split 0 0x0 4 11 (-170993621408716) box12107_3_gram5 box12107_3_gram6
private theorem box12107_3_gram4_checked : box12107_3_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box12107_3_gram4_run box12107_3_gram4_left_eq box12107_3_gram4_right_eq box12107_3_gram5_checked box12107_3_gram6_checked

private def box12107_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram3_right.bind (run row12107Orientation.signs 20 0x725475a887baa86486404210549860a4403195804310904140314310a0858794a074a86440314310))).map Grid.toRows)
private def box12107_3_gram7_run0 : Option (Grid 12) := box12107_3_gram7_run0Rows.map Grid.ofRows
private theorem box12107_3_gram7_run0_eq : (box12107_3_gram3_right.bind (run row12107Orientation.signs 20 0x725475a887baa86486404210549860a4403195804310904140314310a0858794a074a86440314310)) = box12107_3_gram7_run0 := by decide +kernel

private theorem box12107_3_gram7_run : box12107_3_gram3_right.bind (run row12107Orientation.signs 20 0x725475a887baa86486404210549860a4403195804310904140314310a0858794a074a86440314310) = box12107_3_gram7_run0 :=
  box12107_3_gram7_run0_eq

private def box12107_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram7_run0 0 0 4 11 (-170993621408716) false).map Grid.toRows)
private def box12107_3_gram7_left : Option (Grid 12) := box12107_3_gram7_leftRows.map Grid.ofRows
private theorem box12107_3_gram7_left_eq : splitChild? row12107Orientation.signs box12107_3_gram7_run0 0 0 4 11 (-170993621408716) false = box12107_3_gram7_left := by decide +kernel

private def box12107_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_3_gram7_run0 0 0 4 11 (-170993621408716) true).map Grid.toRows)
private def box12107_3_gram7_right : Option (Grid 12) := box12107_3_gram7_rightRows.map Grid.ofRows
private theorem box12107_3_gram7_right_eq : splitChild? row12107Orientation.signs box12107_3_gram7_run0 0 0 4 11 (-170993621408716) true = box12107_3_gram7_right := by decide +kernel

private def box12107_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram7_left.bind (run row12107Orientation.signs 17 0xa6416120a197219772b661a460a47694a1749174a074a964a04174ba64b9a197a9b4))).map Grid.toRows)
private def box12107_3_gram8_run0 : Option (Grid 12) := box12107_3_gram8_run0Rows.map Grid.ofRows
private theorem box12107_3_gram8_run0_eq : (box12107_3_gram7_left.bind (run row12107Orientation.signs 17 0xa6416120a197219772b661a460a47694a1749174a074a964a04174ba64b9a197a9b4)) = box12107_3_gram8_run0 := by decide +kernel

private theorem box12107_3_gram8_run : box12107_3_gram7_left.bind (run row12107Orientation.signs 17 0xa6416120a197219772b661a460a47694a1749174a074a964a04174ba64b9a197a9b4) = box12107_3_gram8_run0 :=
  box12107_3_gram8_run0_eq

def box12107_3_gram8 : Tree 12 := .close 17 0xa6416120a197219772b661a460a47694a1749174a074a964a04174ba64b9a197a9b4
private theorem box12107_3_gram8_checked : box12107_3_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12107_3_gram8_run (by decide +kernel)

private def box12107_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram7_right.bind (run row12107Orientation.signs 17 0x6120219772b672a576b475a461a460545062654074ba64b950b8a197a9b465b4b054))).map Grid.toRows)
private def box12107_3_gram9_run0 : Option (Grid 12) := box12107_3_gram9_run0Rows.map Grid.ofRows
private theorem box12107_3_gram9_run0_eq : (box12107_3_gram7_right.bind (run row12107Orientation.signs 17 0x6120219772b672a576b475a461a460545062654074ba64b950b8a197a9b465b4b054)) = box12107_3_gram9_run0 := by decide +kernel

private theorem box12107_3_gram9_run : box12107_3_gram7_right.bind (run row12107Orientation.signs 17 0x6120219772b672a576b475a461a460545062654074ba64b950b8a197a9b465b4b054) = box12107_3_gram9_run0 :=
  box12107_3_gram9_run0_eq

def box12107_3_gram9 : Tree 12 := .close 17 0x6120219772b672a576b475a461a460545062654074ba64b950b8a197a9b465b4b054
private theorem box12107_3_gram9_checked : box12107_3_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box12107_3_gram9_run (by decide +kernel)

def box12107_3_gram7 : Tree 12 := .split 20 0x725475a887baa86486404210549860a4403195804310904140314310a0858794a074a86440314310 4 11 (-170993621408716) box12107_3_gram8 box12107_3_gram9
private theorem box12107_3_gram7_checked : box12107_3_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12107_3_gram7_run box12107_3_gram7_left_eq box12107_3_gram7_right_eq box12107_3_gram8_checked box12107_3_gram9_checked

def box12107_3_gram3 : Tree 12 := .split 7 0x4031439142969174a96474ba64b9 4 8 (162920288328506) box12107_3_gram4 box12107_3_gram7
private theorem box12107_3_gram3_checked : box12107_3_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12107_3_gram3_run box12107_3_gram3_left_eq box12107_3_gram3_right_eq box12107_3_gram4_checked box12107_3_gram7_checked

private def box12107_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_3_gram2_right.bind (run row12107Orientation.signs 12 0x932121303210219792b672b69341b230b084917484ba74ba))).map Grid.toRows)
private def box12107_3_gram10_run0 : Option (Grid 12) := box12107_3_gram10_run0Rows.map Grid.ofRows
private theorem box12107_3_gram10_run0_eq : (box12107_3_gram2_right.bind (run row12107Orientation.signs 12 0x932121303210219792b672b69341b230b084917484ba74ba)) = box12107_3_gram10_run0 := by decide +kernel

private theorem box12107_3_gram10_run : box12107_3_gram2_right.bind (run row12107Orientation.signs 12 0x932121303210219792b672b69341b230b084917484ba74ba) = box12107_3_gram10_run0 :=
  box12107_3_gram10_run0_eq

def box12107_3_gram10 : Tree 12 := .close 12 0x932121303210219792b672b69341b230b084917484ba74ba
private theorem box12107_3_gram10_checked : box12107_3_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12107_3_gram10_run (by decide +kernel)

def box12107_3_gram2 : Tree 12 := .split 11 0x40314310b09840314310904140314310b4a840314310 4 11 (-136721616051186) box12107_3_gram3 box12107_3_gram10
private theorem box12107_3_gram2_checked : box12107_3_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_3_gram2_run box12107_3_gram2_left_eq box12107_3_gram2_right_eq box12107_3_gram3_checked box12107_3_gram10_checked

def box12107_3_gram0 : Tree 12 := .split 29 0xb3a792b6b2964031213043103210a3b7b3a792b6b29621303210a3b7b3a792b6b296403121303210a3b792b6b29643912130321092b661949174 4 8 (120574949890767) box12107_3_gram1 box12107_3_gram2
private theorem box12107_3_gram0_checked : box12107_3_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_3_start = true :=
  Tree.checkToFrom_split_eq box12107_3_gram0_run box12107_3_gram0_left_eq box12107_3_gram0_right_eq box12107_3_gram1_checked box12107_3_gram2_checked

def box12107_3 : CoherenceTree 12 := .box box12107_3_gram0

theorem box12107_3_checked : box12107_3.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12107_3_gram0)
    box12107_3_start_eq box12107_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
