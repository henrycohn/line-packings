module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26070_9_start : Option (Grid 12) := box26070_9_startRows.map Grid.ofRows
private theorem box26070_9_start_eq : (some (angleStart row26070Pattern row26070Cuts (207482242207841, 207851678114774))) = box26070_9_start := by decide +kernel

private def box26070_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_start.bind (run row26070Orientation.signs 8 0x9173a194a98481939783984082303210))).map Grid.toRows)
private def box26070_9_gram0_run0 : Option (Grid 12) := box26070_9_gram0_run0Rows.map Grid.ofRows
private theorem box26070_9_gram0_run0_eq : (box26070_9_start.bind (run row26070Orientation.signs 8 0x9173a194a98481939783984082303210)) = box26070_9_gram0_run0 := by decide +kernel

private theorem box26070_9_gram0_run : box26070_9_start.bind (run row26070Orientation.signs 8 0x9173a194a98481939783984082303210) = box26070_9_gram0_run0 :=
  box26070_9_gram0_run0_eq

private def box26070_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram0_run0 0 0 1 10 (98269884585468) false).map Grid.toRows)
private def box26070_9_gram0_left : Option (Grid 12) := box26070_9_gram0_leftRows.map Grid.ofRows
private theorem box26070_9_gram0_left_eq : splitChild? row26070Orientation.signs box26070_9_gram0_run0 0 0 1 10 (98269884585468) false = box26070_9_gram0_left := by decide +kernel

private def box26070_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram0_run0 0 0 1 10 (98269884585468) true).map Grid.toRows)
private def box26070_9_gram0_right : Option (Grid 12) := box26070_9_gram0_rightRows.map Grid.ofRows
private theorem box26070_9_gram0_right_eq : splitChild? row26070Orientation.signs box26070_9_gram0_run0 0 0 1 10 (98269884585468) true = box26070_9_gram0_right := by decide +kernel

private def box26070_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram0_left.bind (run row26070Orientation.signs 1 0xa041))).map Grid.toRows)
private def box26070_9_gram1_run0 : Option (Grid 12) := box26070_9_gram1_run0Rows.map Grid.ofRows
private theorem box26070_9_gram1_run0_eq : (box26070_9_gram0_left.bind (run row26070Orientation.signs 1 0xa041)) = box26070_9_gram1_run0 := by decide +kernel

private theorem box26070_9_gram1_run : box26070_9_gram0_left.bind (run row26070Orientation.signs 1 0xa041) = box26070_9_gram1_run0 :=
  box26070_9_gram1_run0_eq

private def box26070_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram1_run0 0 0 3 10 (-87152460701819) false).map Grid.toRows)
private def box26070_9_gram1_left : Option (Grid 12) := box26070_9_gram1_leftRows.map Grid.ofRows
private theorem box26070_9_gram1_left_eq : splitChild? row26070Orientation.signs box26070_9_gram1_run0 0 0 3 10 (-87152460701819) false = box26070_9_gram1_left := by decide +kernel

private def box26070_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram1_run0 0 0 3 10 (-87152460701819) true).map Grid.toRows)
private def box26070_9_gram1_right : Option (Grid 12) := box26070_9_gram1_rightRows.map Grid.ofRows
private theorem box26070_9_gram1_right_eq : splitChild? row26070Orientation.signs box26070_9_gram1_run0 0 0 3 10 (-87152460701819) true = box26070_9_gram1_right := by decide +kernel

private def box26070_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram1_left.bind (run row26070Orientation.signs 14 0x9084987397a1a197a98397839173983098a79783807387a1a197a983))).map Grid.toRows)
private def box26070_9_gram2_run0 : Option (Grid 12) := box26070_9_gram2_run0Rows.map Grid.ofRows
private theorem box26070_9_gram2_run0_eq : (box26070_9_gram1_left.bind (run row26070Orientation.signs 14 0x9084987397a1a197a98397839173983098a79783807387a1a197a983)) = box26070_9_gram2_run0 := by decide +kernel

private theorem box26070_9_gram2_run : box26070_9_gram1_left.bind (run row26070Orientation.signs 14 0x9084987397a1a197a98397839173983098a79783807387a1a197a983) = box26070_9_gram2_run0 :=
  box26070_9_gram2_run0_eq

def box26070_9_gram2 : Tree 12 := .close 14 0x9084987397a1a197a98397839173983098a79783807387a1a197a983
private theorem box26070_9_gram2_checked : box26070_9_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box26070_9_gram2_run (by decide +kernel)

private def box26070_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram1_right.bind (run row26070Orientation.signs 3 0xa197a940a083))).map Grid.toRows)
private def box26070_9_gram3_run0 : Option (Grid 12) := box26070_9_gram3_run0Rows.map Grid.ofRows
private theorem box26070_9_gram3_run0_eq : (box26070_9_gram1_right.bind (run row26070Orientation.signs 3 0xa197a940a083)) = box26070_9_gram3_run0 := by decide +kernel

private theorem box26070_9_gram3_run : box26070_9_gram1_right.bind (run row26070Orientation.signs 3 0xa197a940a083) = box26070_9_gram3_run0 :=
  box26070_9_gram3_run0_eq

private def box26070_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram3_run0 0 0 3 10 (-55779089783035) false).map Grid.toRows)
private def box26070_9_gram3_left : Option (Grid 12) := box26070_9_gram3_leftRows.map Grid.ofRows
private theorem box26070_9_gram3_left_eq : splitChild? row26070Orientation.signs box26070_9_gram3_run0 0 0 3 10 (-55779089783035) false = box26070_9_gram3_left := by decide +kernel

private def box26070_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram3_run0 0 0 3 10 (-55779089783035) true).map Grid.toRows)
private def box26070_9_gram3_right : Option (Grid 12) := box26070_9_gram3_rightRows.map Grid.ofRows
private theorem box26070_9_gram3_right_eq : splitChild? row26070Orientation.signs box26070_9_gram3_run0 0 0 3 10 (-55779089783035) true = box26070_9_gram3_right := by decide +kernel

private def box26070_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram3_left.bind (run row26070Orientation.signs 5 0x30a1a031a130a081a093))).map Grid.toRows)
private def box26070_9_gram4_run0 : Option (Grid 12) := box26070_9_gram4_run0Rows.map Grid.ofRows
private theorem box26070_9_gram4_run0_eq : (box26070_9_gram3_left.bind (run row26070Orientation.signs 5 0x30a1a031a130a081a093)) = box26070_9_gram4_run0 := by decide +kernel

private theorem box26070_9_gram4_run : box26070_9_gram3_left.bind (run row26070Orientation.signs 5 0x30a1a031a130a081a093) = box26070_9_gram4_run0 :=
  box26070_9_gram4_run0_eq

def box26070_9_gram4 : Tree 12 := .close 5 0x30a1a031a130a081a093
private theorem box26070_9_gram4_checked : box26070_9_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box26070_9_gram4_run (by decide +kernel)

private def box26070_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram3_right.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_9_gram5_run0 : Option (Grid 12) := box26070_9_gram5_run0Rows.map Grid.ofRows
private theorem box26070_9_gram5_run0_eq : (box26070_9_gram3_right.bind (run row26070Orientation.signs 1 0xa031)) = box26070_9_gram5_run0 := by decide +kernel

private theorem box26070_9_gram5_run : box26070_9_gram3_right.bind (run row26070Orientation.signs 1 0xa031) = box26070_9_gram5_run0 :=
  box26070_9_gram5_run0_eq

def box26070_9_gram5 : Tree 12 := .close 1 0xa031
private theorem box26070_9_gram5_checked : box26070_9_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box26070_9_gram5_run (by decide +kernel)

def box26070_9_gram3 : Tree 12 := .split 3 0xa197a940a083 3 10 (-55779089783035) box26070_9_gram4 box26070_9_gram5
private theorem box26070_9_gram3_checked : box26070_9_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box26070_9_gram3_run box26070_9_gram3_left_eq box26070_9_gram3_right_eq box26070_9_gram4_checked box26070_9_gram5_checked

def box26070_9_gram1 : Tree 12 := .split 1 0xa041 3 10 (-87152460701819) box26070_9_gram2 box26070_9_gram3
private theorem box26070_9_gram1_checked : box26070_9_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_9_gram1_run box26070_9_gram1_left_eq box26070_9_gram1_right_eq box26070_9_gram2_checked box26070_9_gram3_checked

private def box26070_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram0_right.bind (run row26070Orientation.signs 17 0x2130321032712130321032712130321032712130321032712130b1a5ba8132712130))).map Grid.toRows)
private def box26070_9_gram6_run0 : Option (Grid 12) := box26070_9_gram6_run0Rows.map Grid.ofRows
private theorem box26070_9_gram6_run0_eq : (box26070_9_gram0_right.bind (run row26070Orientation.signs 17 0x2130321032712130321032712130321032712130321032712130b1a5ba8132712130)) = box26070_9_gram6_run0 := by decide +kernel

private theorem box26070_9_gram6_run : box26070_9_gram0_right.bind (run row26070Orientation.signs 17 0x2130321032712130321032712130321032712130321032712130b1a5ba8132712130) = box26070_9_gram6_run0 :=
  box26070_9_gram6_run0_eq

private def box26070_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram6_run0 0 0 3 10 (-90161586767027) false).map Grid.toRows)
private def box26070_9_gram6_left : Option (Grid 12) := box26070_9_gram6_leftRows.map Grid.ofRows
private theorem box26070_9_gram6_left_eq : splitChild? row26070Orientation.signs box26070_9_gram6_run0 0 0 3 10 (-90161586767027) false = box26070_9_gram6_left := by decide +kernel

private def box26070_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram6_run0 0 0 3 10 (-90161586767027) true).map Grid.toRows)
private def box26070_9_gram6_right : Option (Grid 12) := box26070_9_gram6_rightRows.map Grid.ofRows
private theorem box26070_9_gram6_right_eq : splitChild? row26070Orientation.signs box26070_9_gram6_run0 0 0 3 10 (-90161586767027) true = box26070_9_gram6_right := by decide +kernel

private def box26070_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram6_left.bind (run row26070Orientation.signs 2 0x91a3a093))).map Grid.toRows)
private def box26070_9_gram7_run0 : Option (Grid 12) := box26070_9_gram7_run0Rows.map Grid.ofRows
private theorem box26070_9_gram7_run0_eq : (box26070_9_gram6_left.bind (run row26070Orientation.signs 2 0x91a3a093)) = box26070_9_gram7_run0 := by decide +kernel

private theorem box26070_9_gram7_run : box26070_9_gram6_left.bind (run row26070Orientation.signs 2 0x91a3a093) = box26070_9_gram7_run0 :=
  box26070_9_gram7_run0_eq

private def box26070_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram7_run0 0 0 3 10 (-119387557351947) false).map Grid.toRows)
private def box26070_9_gram7_left : Option (Grid 12) := box26070_9_gram7_leftRows.map Grid.ofRows
private theorem box26070_9_gram7_left_eq : splitChild? row26070Orientation.signs box26070_9_gram7_run0 0 0 3 10 (-119387557351947) false = box26070_9_gram7_left := by decide +kernel

private def box26070_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram7_run0 0 0 3 10 (-119387557351947) true).map Grid.toRows)
private def box26070_9_gram7_right : Option (Grid 12) := box26070_9_gram7_rightRows.map Grid.ofRows
private theorem box26070_9_gram7_right_eq : splitChild? row26070Orientation.signs box26070_9_gram7_run0 0 0 3 10 (-119387557351947) true = box26070_9_gram7_right := by decide +kernel

private def box26070_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram7_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_9_gram8_run0 : Option (Grid 12) := box26070_9_gram8_run0Rows.map Grid.ofRows
private theorem box26070_9_gram8_run0_eq : (box26070_9_gram7_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_9_gram8_run0 := by decide +kernel

private theorem box26070_9_gram8_run : box26070_9_gram7_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_9_gram8_run0 :=
  box26070_9_gram8_run0_eq

def box26070_9_gram8 : Tree 12 := .close 1 0xa031
private theorem box26070_9_gram8_checked : box26070_9_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box26070_9_gram8_run (by decide +kernel)

private def box26070_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram7_right.bind (run row26070Orientation.signs 22 0x50a9408184a0a940408184a0b28140819271827184a081939783954198a08073b7a887a395a354a390a3a073))).map Grid.toRows)
private def box26070_9_gram9_run0 : Option (Grid 12) := box26070_9_gram9_run0Rows.map Grid.ofRows
private theorem box26070_9_gram9_run0_eq : (box26070_9_gram7_right.bind (run row26070Orientation.signs 22 0x50a9408184a0a940408184a0b28140819271827184a081939783954198a08073b7a887a395a354a390a3a073)) = box26070_9_gram9_run0 := by decide +kernel

private theorem box26070_9_gram9_run : box26070_9_gram7_right.bind (run row26070Orientation.signs 22 0x50a9408184a0a940408184a0b28140819271827184a081939783954198a08073b7a887a395a354a390a3a073) = box26070_9_gram9_run0 :=
  box26070_9_gram9_run0_eq

private def box26070_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram9_run0 0 0 1 10 (118237947882492) false).map Grid.toRows)
private def box26070_9_gram9_left : Option (Grid 12) := box26070_9_gram9_leftRows.map Grid.ofRows
private theorem box26070_9_gram9_left_eq : splitChild? row26070Orientation.signs box26070_9_gram9_run0 0 0 1 10 (118237947882492) false = box26070_9_gram9_left := by decide +kernel

private def box26070_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram9_run0 0 0 1 10 (118237947882492) true).map Grid.toRows)
private def box26070_9_gram9_right : Option (Grid 12) := box26070_9_gram9_rightRows.map Grid.ofRows
private theorem box26070_9_gram9_right_eq : splitChild? row26070Orientation.signs box26070_9_gram9_run0 0 0 1 10 (118237947882492) true = box26070_9_gram9_right := by decide +kernel

private def box26070_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram9_left.bind (run row26070Orientation.signs 32 0x21b7b796b296b975b1757692b962b72192a0a29092b6b296b975b781a271b72192a0a29075a9a29792b6b296b9a58193978392a0a290a9409840a29792b6b9a540519541a94054a150a1ba81408184a0))).map Grid.toRows)
private def box26070_9_gram10_run0 : Option (Grid 12) := box26070_9_gram10_run0Rows.map Grid.ofRows
private theorem box26070_9_gram10_run0_eq : (box26070_9_gram9_left.bind (run row26070Orientation.signs 32 0x21b7b796b296b975b1757692b962b72192a0a29092b6b296b975b781a271b72192a0a29075a9a29792b6b296b9a58193978392a0a290a9409840a29792b6b9a540519541a94054a150a1ba81408184a0)) = box26070_9_gram10_run0 := by decide +kernel

private def box26070_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram10_run0.bind (run row26070Orientation.signs 8 0x21b7b796b296b975b1757692b962b721))).map Grid.toRows)
private def box26070_9_gram10_run32 : Option (Grid 12) := box26070_9_gram10_run32Rows.map Grid.ofRows
private theorem box26070_9_gram10_run32_eq : (box26070_9_gram10_run0.bind (run row26070Orientation.signs 8 0x21b7b796b296b975b1757692b962b721)) = box26070_9_gram10_run32 := by decide +kernel

private theorem box26070_9_gram10_run : box26070_9_gram9_left.bind (run row26070Orientation.signs 40 0x21b7b796b296b975b1757692b962b72192a0a29092b6b296b975b781a271b72192a0a29075a9a29792b6b296b9a58193978392a0a290a9409840a29792b6b9a540519541a94054a150a1ba81408184a0) = box26070_9_gram10_run32 :=
  run_from_eq row26070Orientation.signs 32 8 0x21b7b796b296b975b1757692b962b72192a0a29092b6b296b975b781a271b72192a0a29075a9a29792b6b296b9a58193978392a0a290a9409840a29792b6b9a540519541a94054a150a1ba81408184a0 box26070_9_gram10_run0_eq (box26070_9_gram10_run32_eq)

def box26070_9_gram10 : Tree 12 := .close 40 0x21b7b796b296b975b1757692b962b72192a0a29092b6b296b975b781a271b72192a0a29075a9a29792b6b296b9a58193978392a0a290a9409840a29792b6b9a540519541a94054a150a1ba81408184a0
private theorem box26070_9_gram10_checked : box26070_9_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box26070_9_gram10_run (by decide +kernel)

private def box26070_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram9_right.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_9_gram11_run0 : Option (Grid 12) := box26070_9_gram11_run0Rows.map Grid.ofRows
private theorem box26070_9_gram11_run0_eq : (box26070_9_gram9_right.bind (run row26070Orientation.signs 1 0xa031)) = box26070_9_gram11_run0 := by decide +kernel

private theorem box26070_9_gram11_run : box26070_9_gram9_right.bind (run row26070Orientation.signs 1 0xa031) = box26070_9_gram11_run0 :=
  box26070_9_gram11_run0_eq

def box26070_9_gram11 : Tree 12 := .close 1 0xa031
private theorem box26070_9_gram11_checked : box26070_9_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box26070_9_gram11_run (by decide +kernel)

def box26070_9_gram9 : Tree 12 := .split 22 0x50a9408184a0a940408184a0b28140819271827184a081939783954198a08073b7a887a395a354a390a3a073 1 10 (118237947882492) box26070_9_gram10 box26070_9_gram11
private theorem box26070_9_gram9_checked : box26070_9_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box26070_9_gram9_run box26070_9_gram9_left_eq box26070_9_gram9_right_eq box26070_9_gram10_checked box26070_9_gram11_checked

def box26070_9_gram7 : Tree 12 := .split 2 0x91a3a093 3 10 (-119387557351947) box26070_9_gram8 box26070_9_gram9
private theorem box26070_9_gram7_checked : box26070_9_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box26070_9_gram7_run box26070_9_gram7_left_eq box26070_9_gram7_right_eq box26070_9_gram8_checked box26070_9_gram9_checked

private theorem box26070_9_gram12_run : box26070_9_gram6_right.bind (run row26070Orientation.signs 0 0x0) = box26070_9_gram6_right :=
  run_from_zero row26070Orientation.signs 0 box26070_9_gram6_right

private def box26070_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram6_right 0 0 1 10 (135201967446077) false).map Grid.toRows)
private def box26070_9_gram12_left : Option (Grid 12) := box26070_9_gram12_leftRows.map Grid.ofRows
private theorem box26070_9_gram12_left_eq : splitChild? row26070Orientation.signs box26070_9_gram6_right 0 0 1 10 (135201967446077) false = box26070_9_gram12_left := by decide +kernel

private def box26070_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram6_right 0 0 1 10 (135201967446077) true).map Grid.toRows)
private def box26070_9_gram12_right : Option (Grid 12) := box26070_9_gram12_rightRows.map Grid.ofRows
private theorem box26070_9_gram12_right_eq : splitChild? row26070Orientation.signs box26070_9_gram6_right 0 0 1 10 (135201967446077) true = box26070_9_gram12_right := by decide +kernel

private def box26070_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram12_left.bind (run row26070Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box26070_9_gram13_run0 : Option (Grid 12) := box26070_9_gram13_run0Rows.map Grid.ofRows
private theorem box26070_9_gram13_run0_eq : (box26070_9_gram12_left.bind (run row26070Orientation.signs 1 0x54a1)) = box26070_9_gram13_run0 := by decide +kernel

private theorem box26070_9_gram13_run : box26070_9_gram12_left.bind (run row26070Orientation.signs 1 0x54a1) = box26070_9_gram13_run0 :=
  box26070_9_gram13_run0_eq

private def box26070_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram13_run0 0 0 3 10 (-57283652815639) false).map Grid.toRows)
private def box26070_9_gram13_left : Option (Grid 12) := box26070_9_gram13_leftRows.map Grid.ofRows
private theorem box26070_9_gram13_left_eq : splitChild? row26070Orientation.signs box26070_9_gram13_run0 0 0 3 10 (-57283652815639) false = box26070_9_gram13_left := by decide +kernel

private def box26070_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram13_run0 0 0 3 10 (-57283652815639) true).map Grid.toRows)
private def box26070_9_gram13_right : Option (Grid 12) := box26070_9_gram13_rightRows.map Grid.ofRows
private theorem box26070_9_gram13_right_eq : splitChild? row26070Orientation.signs box26070_9_gram13_run0 0 0 3 10 (-57283652815639) true = box26070_9_gram13_right := by decide +kernel

private def box26070_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram13_left.bind (run row26070Orientation.signs 4 0x5097827187a39541))).map Grid.toRows)
private def box26070_9_gram14_run0 : Option (Grid 12) := box26070_9_gram14_run0Rows.map Grid.ofRows
private theorem box26070_9_gram14_run0_eq : (box26070_9_gram13_left.bind (run row26070Orientation.signs 4 0x5097827187a39541)) = box26070_9_gram14_run0 := by decide +kernel

private theorem box26070_9_gram14_run : box26070_9_gram13_left.bind (run row26070Orientation.signs 4 0x5097827187a39541) = box26070_9_gram14_run0 :=
  box26070_9_gram14_run0_eq

private def box26070_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram14_run0 0 0 1 10 (116735926015772) false).map Grid.toRows)
private def box26070_9_gram14_left : Option (Grid 12) := box26070_9_gram14_leftRows.map Grid.ofRows
private theorem box26070_9_gram14_left_eq : splitChild? row26070Orientation.signs box26070_9_gram14_run0 0 0 1 10 (116735926015772) false = box26070_9_gram14_left := by decide +kernel

private def box26070_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram14_run0 0 0 1 10 (116735926015772) true).map Grid.toRows)
private def box26070_9_gram14_right : Option (Grid 12) := box26070_9_gram14_rightRows.map Grid.ofRows
private theorem box26070_9_gram14_right_eq : splitChild? row26070Orientation.signs box26070_9_gram14_run0 0 0 1 10 (116735926015772) true = box26070_9_gram14_right := by decide +kernel

private def box26070_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram14_left.bind (run row26070Orientation.signs 4 0x4051954154a1a051))).map Grid.toRows)
private def box26070_9_gram15_run0 : Option (Grid 12) := box26070_9_gram15_run0Rows.map Grid.ofRows
private theorem box26070_9_gram15_run0_eq : (box26070_9_gram14_left.bind (run row26070Orientation.signs 4 0x4051954154a1a051)) = box26070_9_gram15_run0 := by decide +kernel

private theorem box26070_9_gram15_run : box26070_9_gram14_left.bind (run row26070Orientation.signs 4 0x4051954154a1a051) = box26070_9_gram15_run0 :=
  box26070_9_gram15_run0_eq

private def box26070_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram15_run0 0 0 3 10 (-73722619791333) false).map Grid.toRows)
private def box26070_9_gram15_left : Option (Grid 12) := box26070_9_gram15_leftRows.map Grid.ofRows
private theorem box26070_9_gram15_left_eq : splitChild? row26070Orientation.signs box26070_9_gram15_run0 0 0 3 10 (-73722619791333) false = box26070_9_gram15_left := by decide +kernel

private def box26070_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_9_gram15_run0 0 0 3 10 (-73722619791333) true).map Grid.toRows)
private def box26070_9_gram15_right : Option (Grid 12) := box26070_9_gram15_rightRows.map Grid.ofRows
private theorem box26070_9_gram15_right_eq : splitChild? row26070Orientation.signs box26070_9_gram15_run0 0 0 3 10 (-73722619791333) true = box26070_9_gram15_right := by decide +kernel

private def box26070_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram15_left.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b1a5b975ba21b72192a0a29092b6b296b975b962b2818271b72192a0b296b975a27392a1a271954121803210b7a8a29792b69173ba81b28182712180b975819397838271a940b7a898a387a390a3a093a073))).map Grid.toRows)
private def box26070_9_gram16_run0 : Option (Grid 12) := box26070_9_gram16_run0Rows.map Grid.ofRows
private theorem box26070_9_gram16_run0_eq : (box26070_9_gram15_left.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b1a5b975ba21b72192a0a29092b6b296b975b962b2818271b72192a0b296b975a27392a1a271954121803210b7a8a29792b69173ba81b28182712180b975819397838271a940b7a898a387a390a3a093a073)) = box26070_9_gram16_run0 := by decide +kernel

private def box26070_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram16_run0.bind (run row26070Orientation.signs 14 0x21b882a7a29792b6b296b1a5b975ba21b72192a0a29092b6b296b975))).map Grid.toRows)
private def box26070_9_gram16_run32 : Option (Grid 12) := box26070_9_gram16_run32Rows.map Grid.ofRows
private theorem box26070_9_gram16_run32_eq : (box26070_9_gram16_run0.bind (run row26070Orientation.signs 14 0x21b882a7a29792b6b296b1a5b975ba21b72192a0a29092b6b296b975)) = box26070_9_gram16_run32 := by decide +kernel

private theorem box26070_9_gram16_run : box26070_9_gram15_left.bind (run row26070Orientation.signs 46 0x21b882a7a29792b6b296b1a5b975ba21b72192a0a29092b6b296b975b962b2818271b72192a0b296b975a27392a1a271954121803210b7a8a29792b69173ba81b28182712180b975819397838271a940b7a898a387a390a3a093a073) = box26070_9_gram16_run32 :=
  run_from_eq row26070Orientation.signs 32 14 0x21b882a7a29792b6b296b1a5b975ba21b72192a0a29092b6b296b975b962b2818271b72192a0b296b975a27392a1a271954121803210b7a8a29792b69173ba81b28182712180b975819397838271a940b7a898a387a390a3a093a073 box26070_9_gram16_run0_eq (box26070_9_gram16_run32_eq)

def box26070_9_gram16 : Tree 12 := .close 46 0x21b882a7a29792b6b296b1a5b975ba21b72192a0a29092b6b296b975b962b2818271b72192a0b296b975a27392a1a271954121803210b7a8a29792b69173ba81b28182712180b975819397838271a940b7a898a387a390a3a093a073
private theorem box26070_9_gram16_checked : box26070_9_gram16.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box26070_9_gram16_run (by decide +kernel)

private def box26070_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram15_right.bind (run row26070Orientation.signs 5 0xa031a130a310a083a031))).map Grid.toRows)
private def box26070_9_gram17_run0 : Option (Grid 12) := box26070_9_gram17_run0Rows.map Grid.ofRows
private theorem box26070_9_gram17_run0_eq : (box26070_9_gram15_right.bind (run row26070Orientation.signs 5 0xa031a130a310a083a031)) = box26070_9_gram17_run0 := by decide +kernel

private theorem box26070_9_gram17_run : box26070_9_gram15_right.bind (run row26070Orientation.signs 5 0xa031a130a310a083a031) = box26070_9_gram17_run0 :=
  box26070_9_gram17_run0_eq

def box26070_9_gram17 : Tree 12 := .close 5 0xa031a130a310a083a031
private theorem box26070_9_gram17_checked : box26070_9_gram17.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box26070_9_gram17_run (by decide +kernel)

def box26070_9_gram15 : Tree 12 := .split 4 0x4051954154a1a051 3 10 (-73722619791333) box26070_9_gram16 box26070_9_gram17
private theorem box26070_9_gram15_checked : box26070_9_gram15.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box26070_9_gram15_run box26070_9_gram15_left_eq box26070_9_gram15_right_eq box26070_9_gram16_checked box26070_9_gram17_checked

private def box26070_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram14_right.bind (run row26070Orientation.signs 19 0x21b8219792b6b29681939783b281b9719271827121809840b7a8b1a591a4ba81827140512180))).map Grid.toRows)
private def box26070_9_gram18_run0 : Option (Grid 12) := box26070_9_gram18_run0Rows.map Grid.ofRows
private theorem box26070_9_gram18_run0_eq : (box26070_9_gram14_right.bind (run row26070Orientation.signs 19 0x21b8219792b6b29681939783b281b9719271827121809840b7a8b1a591a4ba81827140512180)) = box26070_9_gram18_run0 := by decide +kernel

private theorem box26070_9_gram18_run : box26070_9_gram14_right.bind (run row26070Orientation.signs 19 0x21b8219792b6b29681939783b281b9719271827121809840b7a8b1a591a4ba81827140512180) = box26070_9_gram18_run0 :=
  box26070_9_gram18_run0_eq

def box26070_9_gram18 : Tree 12 := .close 19 0x21b8219792b6b29681939783b281b9719271827121809840b7a8b1a591a4ba81827140512180
private theorem box26070_9_gram18_checked : box26070_9_gram18.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box26070_9_gram18_run (by decide +kernel)

def box26070_9_gram14 : Tree 12 := .split 4 0x5097827187a39541 1 10 (116735926015772) box26070_9_gram15 box26070_9_gram18
private theorem box26070_9_gram14_checked : box26070_9_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box26070_9_gram14_run box26070_9_gram14_left_eq box26070_9_gram14_right_eq box26070_9_gram15_checked box26070_9_gram18_checked

private def box26070_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram13_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_9_gram19_run0 : Option (Grid 12) := box26070_9_gram19_run0Rows.map Grid.ofRows
private theorem box26070_9_gram19_run0_eq : (box26070_9_gram13_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_9_gram19_run0 := by decide +kernel

private theorem box26070_9_gram19_run : box26070_9_gram13_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_9_gram19_run0 :=
  box26070_9_gram19_run0_eq

def box26070_9_gram19 : Tree 12 := .close 1 0x87a3
private theorem box26070_9_gram19_checked : box26070_9_gram19.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box26070_9_gram19_run (by decide +kernel)

def box26070_9_gram13 : Tree 12 := .split 1 0x54a1 3 10 (-57283652815639) box26070_9_gram14 box26070_9_gram19
private theorem box26070_9_gram13_checked : box26070_9_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box26070_9_gram13_run box26070_9_gram13_left_eq box26070_9_gram13_right_eq box26070_9_gram14_checked box26070_9_gram19_checked

private def box26070_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_9_gram12_right.bind (run row26070Orientation.signs 10 0xb296b281b97192718271b7a8b1a591a487a1ba81))).map Grid.toRows)
private def box26070_9_gram20_run0 : Option (Grid 12) := box26070_9_gram20_run0Rows.map Grid.ofRows
private theorem box26070_9_gram20_run0_eq : (box26070_9_gram12_right.bind (run row26070Orientation.signs 10 0xb296b281b97192718271b7a8b1a591a487a1ba81)) = box26070_9_gram20_run0 := by decide +kernel

private theorem box26070_9_gram20_run : box26070_9_gram12_right.bind (run row26070Orientation.signs 10 0xb296b281b97192718271b7a8b1a591a487a1ba81) = box26070_9_gram20_run0 :=
  box26070_9_gram20_run0_eq

def box26070_9_gram20 : Tree 12 := .close 10 0xb296b281b97192718271b7a8b1a591a487a1ba81
private theorem box26070_9_gram20_checked : box26070_9_gram20.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box26070_9_gram20_run (by decide +kernel)

def box26070_9_gram12 : Tree 12 := .split 0 0x0 1 10 (135201967446077) box26070_9_gram13 box26070_9_gram20
private theorem box26070_9_gram12_checked : box26070_9_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box26070_9_gram12_run box26070_9_gram12_left_eq box26070_9_gram12_right_eq box26070_9_gram13_checked box26070_9_gram20_checked

def box26070_9_gram6 : Tree 12 := .split 17 0x2130321032712130321032712130321032712130321032712130b1a5ba8132712130 3 10 (-90161586767027) box26070_9_gram7 box26070_9_gram12
private theorem box26070_9_gram6_checked : box26070_9_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_9_gram6_run box26070_9_gram6_left_eq box26070_9_gram6_right_eq box26070_9_gram7_checked box26070_9_gram12_checked

def box26070_9_gram0 : Tree 12 := .split 8 0x9173a194a98481939783984082303210 1 10 (98269884585468) box26070_9_gram1 box26070_9_gram6
private theorem box26070_9_gram0_checked : box26070_9_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_9_start = true :=
  Tree.checkToFrom_split_eq box26070_9_gram0_run box26070_9_gram0_left_eq box26070_9_gram0_right_eq box26070_9_gram1_checked box26070_9_gram6_checked

def box26070_9 : CoherenceTree 12 := .box box26070_9_gram0

theorem box26070_9_checked : box26070_9.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26070_9_gram0)
    box26070_9_start_eq box26070_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
