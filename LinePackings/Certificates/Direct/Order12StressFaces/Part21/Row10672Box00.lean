module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10672_0_start : Option (Grid 12) := box10672_0_startRows.map Grid.ofRows
private theorem box10672_0_start_eq : (some (angleStart row10672Pattern row10672Cuts (203787883138514, 204157319045446))) = box10672_0_start := by decide +kernel

private def box10672_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_start.bind (run row10672Orientation.signs 17 0x403121304310321064a88694403121304310321064a8869464a84391904140312130))).map Grid.toRows)
private def box10672_0_gram0_run0 : Option (Grid 12) := box10672_0_gram0_run0Rows.map Grid.ofRows
private theorem box10672_0_gram0_run0_eq : (box10672_0_start.bind (run row10672Orientation.signs 17 0x403121304310321064a88694403121304310321064a8869464a84391904140312130)) = box10672_0_gram0_run0 := by decide +kernel

private theorem box10672_0_gram0_run : box10672_0_start.bind (run row10672Orientation.signs 17 0x403121304310321064a88694403121304310321064a8869464a84391904140312130) = box10672_0_gram0_run0 :=
  box10672_0_gram0_run0_eq

private def box10672_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram0_run0 0 0 1 10 (111320701832466) false).map Grid.toRows)
private def box10672_0_gram0_left : Option (Grid 12) := box10672_0_gram0_leftRows.map Grid.ofRows
private theorem box10672_0_gram0_left_eq : splitChild? row10672Orientation.signs box10672_0_gram0_run0 0 0 1 10 (111320701832466) false = box10672_0_gram0_left := by decide +kernel

private def box10672_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram0_run0 0 0 1 10 (111320701832466) true).map Grid.toRows)
private def box10672_0_gram0_right : Option (Grid 12) := box10672_0_gram0_rightRows.map Grid.ofRows
private theorem box10672_0_gram0_right_eq : splitChild? row10672Orientation.signs box10672_0_gram0_run0 0 0 1 10 (111320701832466) true = box10672_0_gram0_right := by decide +kernel

private def box10672_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram0_left.bind (run row10672Orientation.signs 10 0x814343108694a0414031431064a8869440314310))).map Grid.toRows)
private def box10672_0_gram1_run0 : Option (Grid 12) := box10672_0_gram1_run0Rows.map Grid.ofRows
private theorem box10672_0_gram1_run0_eq : (box10672_0_gram0_left.bind (run row10672Orientation.signs 10 0x814343108694a0414031431064a8869440314310)) = box10672_0_gram1_run0 := by decide +kernel

private theorem box10672_0_gram1_run : box10672_0_gram0_left.bind (run row10672Orientation.signs 10 0x814343108694a0414031431064a8869440314310) = box10672_0_gram1_run0 :=
  box10672_0_gram1_run0_eq

private def box10672_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram1_run0 0 0 1 8 (147430247818488) false).map Grid.toRows)
private def box10672_0_gram1_left : Option (Grid 12) := box10672_0_gram1_leftRows.map Grid.ofRows
private theorem box10672_0_gram1_left_eq : splitChild? row10672Orientation.signs box10672_0_gram1_run0 0 0 1 8 (147430247818488) false = box10672_0_gram1_left := by decide +kernel

private def box10672_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram1_run0 0 0 1 8 (147430247818488) true).map Grid.toRows)
private def box10672_0_gram1_right : Option (Grid 12) := box10672_0_gram1_rightRows.map Grid.ofRows
private theorem box10672_0_gram1_right_eq : splitChild? row10672Orientation.signs box10672_0_gram1_run0 0 0 1 8 (147430247818488) true = box10672_0_gram1_right := by decide +kernel

private def box10672_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram1_left.bind (run row10672Orientation.signs 9 0x90849062927180414031918460a24381a081))).map Grid.toRows)
private def box10672_0_gram2_run0 : Option (Grid 12) := box10672_0_gram2_run0Rows.map Grid.ofRows
private theorem box10672_0_gram2_run0_eq : (box10672_0_gram1_left.bind (run row10672Orientation.signs 9 0x90849062927180414031918460a24381a081)) = box10672_0_gram2_run0 := by decide +kernel

private theorem box10672_0_gram2_run : box10672_0_gram1_left.bind (run row10672Orientation.signs 9 0x90849062927180414031918460a24381a081) = box10672_0_gram2_run0 :=
  box10672_0_gram2_run0_eq

def box10672_0_gram2 : Tree 12 := .close 9 0x90849062927180414031918460a24381a081
private theorem box10672_0_gram2_checked : box10672_0_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_0_gram2_run (by decide +kernel)

private def box10672_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram1_right.bind (run row10672Orientation.signs 3 0xa79171939184))).map Grid.toRows)
private def box10672_0_gram3_run0 : Option (Grid 12) := box10672_0_gram3_run0Rows.map Grid.ofRows
private theorem box10672_0_gram3_run0_eq : (box10672_0_gram1_right.bind (run row10672Orientation.signs 3 0xa79171939184)) = box10672_0_gram3_run0 := by decide +kernel

private theorem box10672_0_gram3_run : box10672_0_gram1_right.bind (run row10672Orientation.signs 3 0xa79171939184) = box10672_0_gram3_run0 :=
  box10672_0_gram3_run0_eq

private def box10672_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram3_run0 0 0 1 10 (64902393225976) false).map Grid.toRows)
private def box10672_0_gram3_left : Option (Grid 12) := box10672_0_gram3_leftRows.map Grid.ofRows
private theorem box10672_0_gram3_left_eq : splitChild? row10672Orientation.signs box10672_0_gram3_run0 0 0 1 10 (64902393225976) false = box10672_0_gram3_left := by decide +kernel

private def box10672_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram3_run0 0 0 1 10 (64902393225976) true).map Grid.toRows)
private def box10672_0_gram3_right : Option (Grid 12) := box10672_0_gram3_rightRows.map Grid.ofRows
private theorem box10672_0_gram3_right_eq : splitChild? row10672Orientation.signs box10672_0_gram3_run0 0 0 1 10 (64902393225976) true = box10672_0_gram3_right := by decide +kernel

private def box10672_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram3_left.bind (run row10672Orientation.signs 14 0x723121303210217661a4719397a172a1a79164a96197719397a1a971))).map Grid.toRows)
private def box10672_0_gram4_run0 : Option (Grid 12) := box10672_0_gram4_run0Rows.map Grid.ofRows
private theorem box10672_0_gram4_run0_eq : (box10672_0_gram3_left.bind (run row10672Orientation.signs 14 0x723121303210217661a4719397a172a1a79164a96197719397a1a971)) = box10672_0_gram4_run0 := by decide +kernel

private theorem box10672_0_gram4_run : box10672_0_gram3_left.bind (run row10672Orientation.signs 14 0x723121303210217661a4719397a172a1a79164a96197719397a1a971) = box10672_0_gram4_run0 :=
  box10672_0_gram4_run0_eq

def box10672_0_gram4 : Tree 12 := .close 14 0x723121303210217661a4719397a172a1a79164a96197719397a1a971
private theorem box10672_0_gram4_checked : box10672_0_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box10672_0_gram4_run (by decide +kernel)

private def box10672_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram3_right.bind (run row10672Orientation.signs 3 0xa791a971a041))).map Grid.toRows)
private def box10672_0_gram5_run0 : Option (Grid 12) := box10672_0_gram5_run0Rows.map Grid.ofRows
private theorem box10672_0_gram5_run0_eq : (box10672_0_gram3_right.bind (run row10672Orientation.signs 3 0xa791a971a041)) = box10672_0_gram5_run0 := by decide +kernel

private theorem box10672_0_gram5_run : box10672_0_gram3_right.bind (run row10672Orientation.signs 3 0xa791a971a041) = box10672_0_gram5_run0 :=
  box10672_0_gram5_run0_eq

private def box10672_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram5_run0 0 0 1 8 (175793783431967) false).map Grid.toRows)
private def box10672_0_gram5_left : Option (Grid 12) := box10672_0_gram5_leftRows.map Grid.ofRows
private theorem box10672_0_gram5_left_eq : splitChild? row10672Orientation.signs box10672_0_gram5_run0 0 0 1 8 (175793783431967) false = box10672_0_gram5_left := by decide +kernel

private def box10672_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram5_run0 0 0 1 8 (175793783431967) true).map Grid.toRows)
private def box10672_0_gram5_right : Option (Grid 12) := box10672_0_gram5_rightRows.map Grid.ofRows
private theorem box10672_0_gram5_right_eq : splitChild? row10672Orientation.signs box10672_0_gram5_run0 0 0 1 8 (175793783431967) true = box10672_0_gram5_right := by decide +kernel

private def box10672_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram5_left.bind (run row10672Orientation.signs 20 0x9062903192a0931060a8a296a096a8949384906292a14391a971a941903160a891844381a0818031))).map Grid.toRows)
private def box10672_0_gram6_run0 : Option (Grid 12) := box10672_0_gram6_run0Rows.map Grid.ofRows
private theorem box10672_0_gram6_run0_eq : (box10672_0_gram5_left.bind (run row10672Orientation.signs 20 0x9062903192a0931060a8a296a096a8949384906292a14391a971a941903160a891844381a0818031)) = box10672_0_gram6_run0 := by decide +kernel

private theorem box10672_0_gram6_run : box10672_0_gram5_left.bind (run row10672Orientation.signs 20 0x9062903192a0931060a8a296a096a8949384906292a14391a971a941903160a891844381a0818031) = box10672_0_gram6_run0 :=
  box10672_0_gram6_run0_eq

def box10672_0_gram6 : Tree 12 := .close 20 0x9062903192a0931060a8a296a096a8949384906292a14391a971a941903160a891844381a0818031
private theorem box10672_0_gram6_checked : box10672_0_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box10672_0_gram6_run (by decide +kernel)

private def box10672_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram5_right.bind (run row10672Orientation.signs 8 0xa197a194719397a1a971a941a1949184))).map Grid.toRows)
private def box10672_0_gram7_run0 : Option (Grid 12) := box10672_0_gram7_run0Rows.map Grid.ofRows
private theorem box10672_0_gram7_run0_eq : (box10672_0_gram5_right.bind (run row10672Orientation.signs 8 0xa197a194719397a1a971a941a1949184)) = box10672_0_gram7_run0 := by decide +kernel

private theorem box10672_0_gram7_run : box10672_0_gram5_right.bind (run row10672Orientation.signs 8 0xa197a194719397a1a971a941a1949184) = box10672_0_gram7_run0 :=
  box10672_0_gram7_run0_eq

def box10672_0_gram7 : Tree 12 := .close 8 0xa197a194719397a1a971a941a1949184
private theorem box10672_0_gram7_checked : box10672_0_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box10672_0_gram7_run (by decide +kernel)

def box10672_0_gram5 : Tree 12 := .split 3 0xa791a971a041 1 8 (175793783431967) box10672_0_gram6 box10672_0_gram7
private theorem box10672_0_gram5_checked : box10672_0_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_0_gram5_run box10672_0_gram5_left_eq box10672_0_gram5_right_eq box10672_0_gram6_checked box10672_0_gram7_checked

def box10672_0_gram3 : Tree 12 := .split 3 0xa79171939184 1 10 (64902393225976) box10672_0_gram4 box10672_0_gram5
private theorem box10672_0_gram3_checked : box10672_0_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_0_gram3_run box10672_0_gram3_left_eq box10672_0_gram3_right_eq box10672_0_gram4_checked box10672_0_gram5_checked

def box10672_0_gram1 : Tree 12 := .split 10 0x814343108694a0414031431064a8869440314310 1 8 (147430247818488) box10672_0_gram2 box10672_0_gram3
private theorem box10672_0_gram1_checked : box10672_0_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_0_gram1_run box10672_0_gram1_left_eq box10672_0_gram1_right_eq box10672_0_gram2_checked box10672_0_gram3_checked

private def box10672_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram0_right.bind (run row10672Orientation.signs 7 0x81434310403143104031431051a4))).map Grid.toRows)
private def box10672_0_gram8_run0 : Option (Grid 12) := box10672_0_gram8_run0Rows.map Grid.ofRows
private theorem box10672_0_gram8_run0_eq : (box10672_0_gram0_right.bind (run row10672Orientation.signs 7 0x81434310403143104031431051a4)) = box10672_0_gram8_run0 := by decide +kernel

private theorem box10672_0_gram8_run : box10672_0_gram0_right.bind (run row10672Orientation.signs 7 0x81434310403143104031431051a4) = box10672_0_gram8_run0 :=
  box10672_0_gram8_run0_eq

private def box10672_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram8_run0 0 0 1 8 (147430247818488) false).map Grid.toRows)
private def box10672_0_gram8_left : Option (Grid 12) := box10672_0_gram8_leftRows.map Grid.ofRows
private theorem box10672_0_gram8_left_eq : splitChild? row10672Orientation.signs box10672_0_gram8_run0 0 0 1 8 (147430247818488) false = box10672_0_gram8_left := by decide +kernel

private def box10672_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram8_run0 0 0 1 8 (147430247818488) true).map Grid.toRows)
private def box10672_0_gram8_right : Option (Grid 12) := box10672_0_gram8_rightRows.map Grid.ofRows
private theorem box10672_0_gram8_right_eq : splitChild? row10672Orientation.signs box10672_0_gram8_run0 0 0 1 8 (147430247818488) true = box10672_0_gram8_right := by decide +kernel

private def box10672_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_0_gram9_run0 : Option (Grid 12) := box10672_0_gram9_run0Rows.map Grid.ofRows
private theorem box10672_0_gram9_run0_eq : (box10672_0_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_0_gram9_run0 := by decide +kernel

private theorem box10672_0_gram9_run : box10672_0_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_0_gram9_run0 :=
  box10672_0_gram9_run0_eq

def box10672_0_gram9 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_0_gram9_checked : box10672_0_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_0_gram9_run (by decide +kernel)

private def box10672_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram8_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_0_gram10_run0 : Option (Grid 12) := box10672_0_gram10_run0Rows.map Grid.ofRows
private theorem box10672_0_gram10_run0_eq : (box10672_0_gram8_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_0_gram10_run0 := by decide +kernel

private theorem box10672_0_gram10_run : box10672_0_gram8_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_0_gram10_run0 :=
  box10672_0_gram10_run0_eq

private def box10672_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram10_run0 0 0 1 10 (157739010438956) false).map Grid.toRows)
private def box10672_0_gram10_left : Option (Grid 12) := box10672_0_gram10_leftRows.map Grid.ofRows
private theorem box10672_0_gram10_left_eq : splitChild? row10672Orientation.signs box10672_0_gram10_run0 0 0 1 10 (157739010438956) false = box10672_0_gram10_left := by decide +kernel

private def box10672_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram10_run0 0 0 1 10 (157739010438956) true).map Grid.toRows)
private def box10672_0_gram10_right : Option (Grid 12) := box10672_0_gram10_rightRows.map Grid.ofRows
private theorem box10672_0_gram10_right_eq : splitChild? row10672Orientation.signs box10672_0_gram10_run0 0 0 1 10 (157739010438956) true = box10672_0_gram10_right := by decide +kernel

private theorem box10672_0_gram11_run : box10672_0_gram10_left.bind (run row10672Orientation.signs 0 0x0) = box10672_0_gram10_left :=
  run_from_zero row10672Orientation.signs 0 box10672_0_gram10_left

private def box10672_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram10_left 0 0 1 8 (175793783431967) false).map Grid.toRows)
private def box10672_0_gram11_left : Option (Grid 12) := box10672_0_gram11_leftRows.map Grid.ofRows
private theorem box10672_0_gram11_left_eq : splitChild? row10672Orientation.signs box10672_0_gram10_left 0 0 1 8 (175793783431967) false = box10672_0_gram11_left := by decide +kernel

private def box10672_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram10_left 0 0 1 8 (175793783431967) true).map Grid.toRows)
private def box10672_0_gram11_right : Option (Grid 12) := box10672_0_gram11_rightRows.map Grid.ofRows
private theorem box10672_0_gram11_right_eq : splitChild? row10672Orientation.signs box10672_0_gram10_left 0 0 1 8 (175793783431967) true = box10672_0_gram11_right := by decide +kernel

private def box10672_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram11_left.bind (run row10672Orientation.signs 30 0x321032762176728561a463949384719364a2879175917291927182a042a0a8402140431061a85198403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_0_gram12_run0 : Option (Grid 12) := box10672_0_gram12_run0Rows.map Grid.ofRows
private theorem box10672_0_gram12_run0_eq : (box10672_0_gram11_left.bind (run row10672Orientation.signs 30 0x321032762176728561a463949384719364a2879175917291927182a042a0a8402140431061a85198403142a043104391a081a0414031918443818031)) = box10672_0_gram12_run0 := by decide +kernel

private theorem box10672_0_gram12_run : box10672_0_gram11_left.bind (run row10672Orientation.signs 30 0x321032762176728561a463949384719364a2879175917291927182a042a0a8402140431061a85198403142a043104391a081a0414031918443818031) = box10672_0_gram12_run0 :=
  box10672_0_gram12_run0_eq

def box10672_0_gram12 : Tree 12 := .close 30 0x321032762176728561a463949384719364a2879175917291927182a042a0a8402140431061a85198403142a043104391a081a0414031918443818031
private theorem box10672_0_gram12_checked : box10672_0_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_0_gram12_run (by decide +kernel)

private def box10672_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram11_right.bind (run row10672Orientation.signs 32 0x93213240214093104210409821a4906242a042966084a0426498649774a6429686949271725164986497869475917491649751a47493748142a0a5b7a79187917591a04140317430719370937491439195719031519891847483879143818031))).map Grid.toRows)
private def box10672_0_gram13_run0 : Option (Grid 12) := box10672_0_gram13_run0Rows.map Grid.ofRows
private theorem box10672_0_gram13_run0_eq : (box10672_0_gram11_right.bind (run row10672Orientation.signs 32 0x93213240214093104210409821a4906242a042966084a0426498649774a6429686949271725164986497869475917491649751a47493748142a0a5b7a79187917591a04140317430719370937491439195719031519891847483879143818031)) = box10672_0_gram13_run0 := by decide +kernel

private def box10672_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram13_run0.bind (run row10672Orientation.signs 16 0x93213240214093104210409821a4906242a042966084a0426498649774a64296))).map Grid.toRows)
private def box10672_0_gram13_run32 : Option (Grid 12) := box10672_0_gram13_run32Rows.map Grid.ofRows
private theorem box10672_0_gram13_run32_eq : (box10672_0_gram13_run0.bind (run row10672Orientation.signs 16 0x93213240214093104210409821a4906242a042966084a0426498649774a64296)) = box10672_0_gram13_run32 := by decide +kernel

private theorem box10672_0_gram13_run : box10672_0_gram11_right.bind (run row10672Orientation.signs 48 0x93213240214093104210409821a4906242a042966084a0426498649774a6429686949271725164986497869475917491649751a47493748142a0a5b7a79187917591a04140317430719370937491439195719031519891847483879143818031) = box10672_0_gram13_run32 :=
  run_from_eq row10672Orientation.signs 32 16 0x93213240214093104210409821a4906242a042966084a0426498649774a6429686949271725164986497869475917491649751a47493748142a0a5b7a79187917591a04140317430719370937491439195719031519891847483879143818031 box10672_0_gram13_run0_eq (box10672_0_gram13_run32_eq)

def box10672_0_gram13 : Tree 12 := .close 48 0x93213240214093104210409821a4906242a042966084a0426498649774a6429686949271725164986497869475917491649751a47493748142a0a5b7a79187917591a04140317430719370937491439195719031519891847483879143818031
private theorem box10672_0_gram13_checked : box10672_0_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box10672_0_gram13_run (by decide +kernel)

def box10672_0_gram11 : Tree 12 := .split 0 0x0 1 8 (175793783431967) box10672_0_gram12 box10672_0_gram13
private theorem box10672_0_gram11_checked : box10672_0_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box10672_0_gram11_run box10672_0_gram11_left_eq box10672_0_gram11_right_eq box10672_0_gram12_checked box10672_0_gram13_checked

private def box10672_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box10672_0_gram14_run0 : Option (Grid 12) := box10672_0_gram14_run0Rows.map Grid.ofRows
private theorem box10672_0_gram14_run0_eq : (box10672_0_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041)) = box10672_0_gram14_run0 := by decide +kernel

private theorem box10672_0_gram14_run : box10672_0_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041) = box10672_0_gram14_run0 :=
  box10672_0_gram14_run0_eq

private def box10672_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram14_run0 0 0 1 8 (175793783431967) false).map Grid.toRows)
private def box10672_0_gram14_left : Option (Grid 12) := box10672_0_gram14_leftRows.map Grid.ofRows
private theorem box10672_0_gram14_left_eq : splitChild? row10672Orientation.signs box10672_0_gram14_run0 0 0 1 8 (175793783431967) false = box10672_0_gram14_left := by decide +kernel

private def box10672_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_0_gram14_run0 0 0 1 8 (175793783431967) true).map Grid.toRows)
private def box10672_0_gram14_right : Option (Grid 12) := box10672_0_gram14_rightRows.map Grid.ofRows
private theorem box10672_0_gram14_right_eq : splitChild? row10672Orientation.signs box10672_0_gram14_run0 0 0 1 8 (175793783431967) true = box10672_0_gram14_right := by decide +kernel

private def box10672_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram14_left.bind (run row10672Orientation.signs 12 0x312032a921a992a3a943a391a341431040314391a9819184))).map Grid.toRows)
private def box10672_0_gram15_run0 : Option (Grid 12) := box10672_0_gram15_run0Rows.map Grid.ofRows
private theorem box10672_0_gram15_run0_eq : (box10672_0_gram14_left.bind (run row10672Orientation.signs 12 0x312032a921a992a3a943a391a341431040314391a9819184)) = box10672_0_gram15_run0 := by decide +kernel

private theorem box10672_0_gram15_run : box10672_0_gram14_left.bind (run row10672Orientation.signs 12 0x312032a921a992a3a943a391a341431040314391a9819184) = box10672_0_gram15_run0 :=
  box10672_0_gram15_run0_eq

def box10672_0_gram15 : Tree 12 := .close 12 0x312032a921a992a3a943a391a341431040314391a9819184
private theorem box10672_0_gram15_checked : box10672_0_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box10672_0_gram15_run (by decide +kernel)

private def box10672_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_0_gram14_right.bind (run row10672Orientation.signs 24 0x6054659260925092923121303210219792717251403121a051a47193a093759143919571a541a3419031519891844381))).map Grid.toRows)
private def box10672_0_gram16_run0 : Option (Grid 12) := box10672_0_gram16_run0Rows.map Grid.ofRows
private theorem box10672_0_gram16_run0_eq : (box10672_0_gram14_right.bind (run row10672Orientation.signs 24 0x6054659260925092923121303210219792717251403121a051a47193a093759143919571a541a3419031519891844381)) = box10672_0_gram16_run0 := by decide +kernel

private theorem box10672_0_gram16_run : box10672_0_gram14_right.bind (run row10672Orientation.signs 24 0x6054659260925092923121303210219792717251403121a051a47193a093759143919571a541a3419031519891844381) = box10672_0_gram16_run0 :=
  box10672_0_gram16_run0_eq

def box10672_0_gram16 : Tree 12 := .close 24 0x6054659260925092923121303210219792717251403121a051a47193a093759143919571a541a3419031519891844381
private theorem box10672_0_gram16_checked : box10672_0_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box10672_0_gram16_run (by decide +kernel)

def box10672_0_gram14 : Tree 12 := .split 2 0x51a4a041 1 8 (175793783431967) box10672_0_gram15 box10672_0_gram16
private theorem box10672_0_gram14_checked : box10672_0_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_0_gram14_run box10672_0_gram14_left_eq box10672_0_gram14_right_eq box10672_0_gram15_checked box10672_0_gram16_checked

def box10672_0_gram10 : Tree 12 := .split 2 0x71939184 1 10 (157739010438956) box10672_0_gram11 box10672_0_gram14
private theorem box10672_0_gram10_checked : box10672_0_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box10672_0_gram10_run box10672_0_gram10_left_eq box10672_0_gram10_right_eq box10672_0_gram11_checked box10672_0_gram14_checked

def box10672_0_gram8 : Tree 12 := .split 7 0x81434310403143104031431051a4 1 8 (147430247818488) box10672_0_gram9 box10672_0_gram10
private theorem box10672_0_gram8_checked : box10672_0_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_0_gram8_run box10672_0_gram8_left_eq box10672_0_gram8_right_eq box10672_0_gram9_checked box10672_0_gram10_checked

def box10672_0_gram0 : Tree 12 := .split 17 0x403121304310321064a88694403121304310321064a8869464a84391904140312130 1 10 (111320701832466) box10672_0_gram1 box10672_0_gram8
private theorem box10672_0_gram0_checked : box10672_0_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_0_start = true :=
  Tree.checkToFrom_split_eq box10672_0_gram0_run box10672_0_gram0_left_eq box10672_0_gram0_right_eq box10672_0_gram1_checked box10672_0_gram8_checked

def box10672_0 : CoherenceTree 12 := .box box10672_0_gram0

theorem box10672_0_checked : box10672_0.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10672_0_gram0)
    box10672_0_start_eq box10672_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
