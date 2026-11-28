module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box14695_0_start : Option (Grid 12) := box14695_0_startRows.map Grid.ofRows
private theorem box14695_0_start_eq : (some (angleStart row14695Pattern row14695Cuts (203787883138514, 204157319045446))) = box14695_0_start := by decide +kernel

private def box14695_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_start.bind (run row14695Orientation.signs 7 0xa6974253a781a041403132607230))).map Grid.toRows)
private def box14695_0_gram0_run0 : Option (Grid 12) := box14695_0_gram0_run0Rows.map Grid.ofRows
private theorem box14695_0_gram0_run0_eq : (box14695_0_start.bind (run row14695Orientation.signs 7 0xa6974253a781a041403132607230)) = box14695_0_gram0_run0 := by decide +kernel

private theorem box14695_0_gram0_run : box14695_0_start.bind (run row14695Orientation.signs 7 0xa6974253a781a041403132607230) = box14695_0_gram0_run0 :=
  box14695_0_gram0_run0_eq

private def box14695_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram0_run0 0 0 2 9 (-108883598559678) false).map Grid.toRows)
private def box14695_0_gram0_left : Option (Grid 12) := box14695_0_gram0_leftRows.map Grid.ofRows
private theorem box14695_0_gram0_left_eq : splitChild? row14695Orientation.signs box14695_0_gram0_run0 0 0 2 9 (-108883598559678) false = box14695_0_gram0_left := by decide +kernel

private def box14695_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram0_run0 0 0 2 9 (-108883598559678) true).map Grid.toRows)
private def box14695_0_gram0_right : Option (Grid 12) := box14695_0_gram0_rightRows.map Grid.ofRows
private theorem box14695_0_gram0_right_eq : splitChild? row14695Orientation.signs box14695_0_gram0_run0 0 0 2 9 (-108883598559678) true = box14695_0_gram0_right := by decide +kernel

private def box14695_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram0_left.bind (run row14695Orientation.signs 3 0xa297a2963290))).map Grid.toRows)
private def box14695_0_gram1_run0 : Option (Grid 12) := box14695_0_gram1_run0Rows.map Grid.ofRows
private theorem box14695_0_gram1_run0_eq : (box14695_0_gram0_left.bind (run row14695Orientation.signs 3 0xa297a2963290)) = box14695_0_gram1_run0 := by decide +kernel

private theorem box14695_0_gram1_run : box14695_0_gram0_left.bind (run row14695Orientation.signs 3 0xa297a2963290) = box14695_0_gram1_run0 :=
  box14695_0_gram1_run0_eq

private def box14695_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram1_run0 0 0 2 3 (75879409987248) false).map Grid.toRows)
private def box14695_0_gram1_left : Option (Grid 12) := box14695_0_gram1_leftRows.map Grid.ofRows
private theorem box14695_0_gram1_left_eq : splitChild? row14695Orientation.signs box14695_0_gram1_run0 0 0 2 3 (75879409987248) false = box14695_0_gram1_left := by decide +kernel

private def box14695_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram1_run0 0 0 2 3 (75879409987248) true).map Grid.toRows)
private def box14695_0_gram1_right : Option (Grid 12) := box14695_0_gram1_rightRows.map Grid.ofRows
private theorem box14695_0_gram1_right_eq : splitChild? row14695Orientation.signs box14695_0_gram1_run0 0 0 2 3 (75879409987248) true = box14695_0_gram1_right := by decide +kernel

private def box14695_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram1_left.bind (run row14695Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box14695_0_gram2_run0 : Option (Grid 12) := box14695_0_gram2_run0Rows.map Grid.ofRows
private theorem box14695_0_gram2_run0_eq : (box14695_0_gram1_left.bind (run row14695Orientation.signs 3 0x613065326032)) = box14695_0_gram2_run0 := by decide +kernel

private theorem box14695_0_gram2_run : box14695_0_gram1_left.bind (run row14695Orientation.signs 3 0x613065326032) = box14695_0_gram2_run0 :=
  box14695_0_gram2_run0_eq

private def box14695_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram2_run0 0 0 2 9 (-156520458802562) false).map Grid.toRows)
private def box14695_0_gram2_left : Option (Grid 12) := box14695_0_gram2_leftRows.map Grid.ofRows
private theorem box14695_0_gram2_left_eq : splitChild? row14695Orientation.signs box14695_0_gram2_run0 0 0 2 9 (-156520458802562) false = box14695_0_gram2_left := by decide +kernel

private def box14695_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram2_run0 0 0 2 9 (-156520458802562) true).map Grid.toRows)
private def box14695_0_gram2_right : Option (Grid 12) := box14695_0_gram2_rightRows.map Grid.ofRows
private theorem box14695_0_gram2_right_eq : splitChild? row14695Orientation.signs box14695_0_gram2_run0 0 0 2 9 (-156520458802562) true = box14695_0_gram2_right := by decide +kernel

private def box14695_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram2_left.bind (run row14695Orientation.signs 10 0xa296a697827376537598a29775937293a0929532))).map Grid.toRows)
private def box14695_0_gram3_run0 : Option (Grid 12) := box14695_0_gram3_run0Rows.map Grid.ofRows
private theorem box14695_0_gram3_run0_eq : (box14695_0_gram2_left.bind (run row14695Orientation.signs 10 0xa296a697827376537598a29775937293a0929532)) = box14695_0_gram3_run0 := by decide +kernel

private theorem box14695_0_gram3_run : box14695_0_gram2_left.bind (run row14695Orientation.signs 10 0xa296a697827376537598a29775937293a0929532) = box14695_0_gram3_run0 :=
  box14695_0_gram3_run0_eq

private def box14695_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram3_run0 0 0 2 3 (44744644030579) false).map Grid.toRows)
private def box14695_0_gram3_left : Option (Grid 12) := box14695_0_gram3_leftRows.map Grid.ofRows
private theorem box14695_0_gram3_left_eq : splitChild? row14695Orientation.signs box14695_0_gram3_run0 0 0 2 3 (44744644030579) false = box14695_0_gram3_left := by decide +kernel

private def box14695_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram3_run0 0 0 2 3 (44744644030579) true).map Grid.toRows)
private def box14695_0_gram3_right : Option (Grid 12) := box14695_0_gram3_rightRows.map Grid.ofRows
private theorem box14695_0_gram3_right_eq : splitChild? row14695Orientation.signs box14695_0_gram3_run0 0 0 2 3 (44744644030579) true = box14695_0_gram3_right := by decide +kernel

private def box14695_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram3_left.bind (run row14695Orientation.signs 32 0xa154a582a1825182a29682969286869286a082a0a890a290a092a632a081a03121a8a296a632a132a397a296a793a392a632a296a182a632a68161a9a6978697a397a29682967653a781a281a1807598a69782737653a18295326532613260322130))).map Grid.toRows)
private def box14695_0_gram4_run0 : Option (Grid 12) := box14695_0_gram4_run0Rows.map Grid.ofRows
private theorem box14695_0_gram4_run0_eq : (box14695_0_gram3_left.bind (run row14695Orientation.signs 32 0xa154a582a1825182a29682969286869286a082a0a890a290a092a632a081a03121a8a296a632a132a397a296a793a392a632a296a182a632a68161a9a6978697a397a29682967653a781a281a1807598a69782737653a18295326532613260322130)) = box14695_0_gram4_run0 := by decide +kernel

private def box14695_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram4_run0.bind (run row14695Orientation.signs 17 0xa154a582a1825182a29682969286869286a082a0a890a290a092a632a081a03121a8))).map Grid.toRows)
private def box14695_0_gram4_run32 : Option (Grid 12) := box14695_0_gram4_run32Rows.map Grid.ofRows
private theorem box14695_0_gram4_run32_eq : (box14695_0_gram4_run0.bind (run row14695Orientation.signs 17 0xa154a582a1825182a29682969286869286a082a0a890a290a092a632a081a03121a8)) = box14695_0_gram4_run32 := by decide +kernel

private theorem box14695_0_gram4_run : box14695_0_gram3_left.bind (run row14695Orientation.signs 49 0xa154a582a1825182a29682969286869286a082a0a890a290a092a632a081a03121a8a296a632a132a397a296a793a392a632a296a182a632a68161a9a6978697a397a29682967653a781a281a1807598a69782737653a18295326532613260322130) = box14695_0_gram4_run32 :=
  run_from_eq row14695Orientation.signs 32 17 0xa154a582a1825182a29682969286869286a082a0a890a290a092a632a081a03121a8a296a632a132a397a296a793a392a632a296a182a632a68161a9a6978697a397a29682967653a781a281a1807598a69782737653a18295326532613260322130 box14695_0_gram4_run0_eq (box14695_0_gram4_run32_eq)

def box14695_0_gram4 : Tree 12 := .close 49 0xa154a582a1825182a29682969286869286a082a0a890a290a092a632a081a03121a8a296a632a132a397a296a793a392a632a296a182a632a68161a9a6978697a397a29682967653a781a281a1807598a69782737653a18295326532613260322130
private theorem box14695_0_gram4_checked : box14695_0_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box14695_0_gram4_run (by decide +kernel)

private def box14695_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram3_right.bind (run row14695Orientation.signs 7 0x86a2a6928692a281923182312130))).map Grid.toRows)
private def box14695_0_gram5_run0 : Option (Grid 12) := box14695_0_gram5_run0Rows.map Grid.ofRows
private theorem box14695_0_gram5_run0_eq : (box14695_0_gram3_right.bind (run row14695Orientation.signs 7 0x86a2a6928692a281923182312130)) = box14695_0_gram5_run0 := by decide +kernel

private theorem box14695_0_gram5_run : box14695_0_gram3_right.bind (run row14695Orientation.signs 7 0x86a2a6928692a281923182312130) = box14695_0_gram5_run0 :=
  box14695_0_gram5_run0_eq

def box14695_0_gram5 : Tree 12 := .close 7 0x86a2a6928692a281923182312130
private theorem box14695_0_gram5_checked : box14695_0_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box14695_0_gram5_run (by decide +kernel)

def box14695_0_gram3 : Tree 12 := .split 10 0xa296a697827376537598a29775937293a0929532 2 3 (44744644030579) box14695_0_gram4 box14695_0_gram5
private theorem box14695_0_gram3_checked : box14695_0_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box14695_0_gram3_run box14695_0_gram3_left_eq box14695_0_gram3_right_eq box14695_0_gram4_checked box14695_0_gram5_checked

private def box14695_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_0_gram6_run0 : Option (Grid 12) := box14695_0_gram6_run0Rows.map Grid.ofRows
private theorem box14695_0_gram6_run0_eq : (box14695_0_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_0_gram6_run0 := by decide +kernel

private theorem box14695_0_gram6_run : box14695_0_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_0_gram6_run0 :=
  box14695_0_gram6_run0_eq

private def box14695_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram6_run0 0 0 2 3 (44744644030579) false).map Grid.toRows)
private def box14695_0_gram6_left : Option (Grid 12) := box14695_0_gram6_leftRows.map Grid.ofRows
private theorem box14695_0_gram6_left_eq : splitChild? row14695Orientation.signs box14695_0_gram6_run0 0 0 2 3 (44744644030579) false = box14695_0_gram6_left := by decide +kernel

private def box14695_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram6_run0 0 0 2 3 (44744644030579) true).map Grid.toRows)
private def box14695_0_gram6_right : Option (Grid 12) := box14695_0_gram6_rightRows.map Grid.ofRows
private theorem box14695_0_gram6_right_eq : splitChild? row14695Orientation.signs box14695_0_gram6_run0 0 0 2 3 (44744644030579) true = box14695_0_gram6_right := by decide +kernel

private def box14695_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram6_left.bind (run row14695Orientation.signs 4 0x8273653261322130))).map Grid.toRows)
private def box14695_0_gram7_run0 : Option (Grid 12) := box14695_0_gram7_run0Rows.map Grid.ofRows
private theorem box14695_0_gram7_run0_eq : (box14695_0_gram6_left.bind (run row14695Orientation.signs 4 0x8273653261322130)) = box14695_0_gram7_run0 := by decide +kernel

private theorem box14695_0_gram7_run : box14695_0_gram6_left.bind (run row14695Orientation.signs 4 0x8273653261322130) = box14695_0_gram7_run0 :=
  box14695_0_gram7_run0_eq

private def box14695_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram7_run0 0 0 2 9 (-132702028681120) false).map Grid.toRows)
private def box14695_0_gram7_left : Option (Grid 12) := box14695_0_gram7_leftRows.map Grid.ofRows
private theorem box14695_0_gram7_left_eq : splitChild? row14695Orientation.signs box14695_0_gram7_run0 0 0 2 9 (-132702028681120) false = box14695_0_gram7_left := by decide +kernel

private def box14695_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram7_run0 0 0 2 9 (-132702028681120) true).map Grid.toRows)
private def box14695_0_gram7_right : Option (Grid 12) := box14695_0_gram7_rightRows.map Grid.ofRows
private theorem box14695_0_gram7_right_eq : splitChild? row14695Orientation.signs box14695_0_gram7_run0 0 0 2 9 (-132702028681120) true = box14695_0_gram7_right := by decide +kernel

private def box14695_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram7_left.bind (run row14695Orientation.signs 22 0xa154a193918381a2a392a5325132a281a8212130321021a8a397a296a793a392a632a28121a8a29782737293))).map Grid.toRows)
private def box14695_0_gram8_run0 : Option (Grid 12) := box14695_0_gram8_run0Rows.map Grid.ofRows
private theorem box14695_0_gram8_run0_eq : (box14695_0_gram7_left.bind (run row14695Orientation.signs 22 0xa154a193918381a2a392a5325132a281a8212130321021a8a397a296a793a392a632a28121a8a29782737293)) = box14695_0_gram8_run0 := by decide +kernel

private theorem box14695_0_gram8_run : box14695_0_gram7_left.bind (run row14695Orientation.signs 22 0xa154a193918381a2a392a5325132a281a8212130321021a8a397a296a793a392a632a28121a8a29782737293) = box14695_0_gram8_run0 :=
  box14695_0_gram8_run0_eq

def box14695_0_gram8 : Tree 12 := .close 22 0xa154a193918381a2a392a5325132a281a8212130321021a8a397a296a793a392a632a28121a8a29782737293
private theorem box14695_0_gram8_checked : box14695_0_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box14695_0_gram8_run (by decide +kernel)

private def box14695_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram7_right.bind (run row14695Orientation.signs 27 0x218551a4a154a1935163a392a53261a9a397a296a792a681a72161a9a69721977293a19386927692a3927298a2968293819371939132))).map Grid.toRows)
private def box14695_0_gram9_run0 : Option (Grid 12) := box14695_0_gram9_run0Rows.map Grid.ofRows
private theorem box14695_0_gram9_run0_eq : (box14695_0_gram7_right.bind (run row14695Orientation.signs 27 0x218551a4a154a1935163a392a53261a9a397a296a792a681a72161a9a69721977293a19386927692a3927298a2968293819371939132)) = box14695_0_gram9_run0 := by decide +kernel

private theorem box14695_0_gram9_run : box14695_0_gram7_right.bind (run row14695Orientation.signs 27 0x218551a4a154a1935163a392a53261a9a397a296a792a681a72161a9a69721977293a19386927692a3927298a2968293819371939132) = box14695_0_gram9_run0 :=
  box14695_0_gram9_run0_eq

def box14695_0_gram9 : Tree 12 := .close 27 0x218551a4a154a1935163a392a53261a9a397a296a792a681a72161a9a69721977293a19386927692a3927298a2968293819371939132
private theorem box14695_0_gram9_checked : box14695_0_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box14695_0_gram9_run (by decide +kernel)

def box14695_0_gram7 : Tree 12 := .split 4 0x8273653261322130 2 9 (-132702028681120) box14695_0_gram8 box14695_0_gram9
private theorem box14695_0_gram7_checked : box14695_0_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box14695_0_gram7_run box14695_0_gram7_left_eq box14695_0_gram7_right_eq box14695_0_gram8_checked box14695_0_gram9_checked

private def box14695_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_0_gram10_run0 : Option (Grid 12) := box14695_0_gram10_run0Rows.map Grid.ofRows
private theorem box14695_0_gram10_run0_eq : (box14695_0_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_0_gram10_run0 := by decide +kernel

private theorem box14695_0_gram10_run : box14695_0_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_0_gram10_run0 :=
  box14695_0_gram10_run0_eq

def box14695_0_gram10 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_0_gram10_checked : box14695_0_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box14695_0_gram10_run (by decide +kernel)

def box14695_0_gram6 : Tree 12 := .split 1 0xa296 2 3 (44744644030579) box14695_0_gram7 box14695_0_gram10
private theorem box14695_0_gram6_checked : box14695_0_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_0_gram6_run box14695_0_gram6_left_eq box14695_0_gram6_right_eq box14695_0_gram7_checked box14695_0_gram10_checked

def box14695_0_gram2 : Tree 12 := .split 3 0x613065326032 2 9 (-156520458802562) box14695_0_gram3 box14695_0_gram6
private theorem box14695_0_gram2_checked : box14695_0_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_0_gram2_run box14695_0_gram2_left_eq box14695_0_gram2_right_eq box14695_0_gram3_checked box14695_0_gram6_checked

private def box14695_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram1_right.bind (run row14695Orientation.signs 10 0xa263a653a352a5326532a2813241823121304320))).map Grid.toRows)
private def box14695_0_gram11_run0 : Option (Grid 12) := box14695_0_gram11_run0Rows.map Grid.ofRows
private theorem box14695_0_gram11_run0_eq : (box14695_0_gram1_right.bind (run row14695Orientation.signs 10 0xa263a653a352a5326532a2813241823121304320)) = box14695_0_gram11_run0 := by decide +kernel

private theorem box14695_0_gram11_run : box14695_0_gram1_right.bind (run row14695Orientation.signs 10 0xa263a653a352a5326532a2813241823121304320) = box14695_0_gram11_run0 :=
  box14695_0_gram11_run0_eq

def box14695_0_gram11 : Tree 12 := .close 10 0xa263a653a352a5326532a2813241823121304320
private theorem box14695_0_gram11_checked : box14695_0_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_0_gram11_run (by decide +kernel)

def box14695_0_gram1 : Tree 12 := .split 3 0xa297a2963290 2 3 (75879409987248) box14695_0_gram2 box14695_0_gram11
private theorem box14695_0_gram1_checked : box14695_0_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_0_gram1_run box14695_0_gram1_left_eq box14695_0_gram1_right_eq box14695_0_gram2_checked box14695_0_gram11_checked

private theorem box14695_0_gram12_run : box14695_0_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_0_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_0_gram0_right

private def box14695_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram0_right 0 0 2 3 (76557402536023) false).map Grid.toRows)
private def box14695_0_gram12_left : Option (Grid 12) := box14695_0_gram12_leftRows.map Grid.ofRows
private theorem box14695_0_gram12_left_eq : splitChild? row14695Orientation.signs box14695_0_gram0_right 0 0 2 3 (76557402536023) false = box14695_0_gram12_left := by decide +kernel

private def box14695_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram0_right 0 0 2 3 (76557402536023) true).map Grid.toRows)
private def box14695_0_gram12_right : Option (Grid 12) := box14695_0_gram12_rightRows.map Grid.ofRows
private theorem box14695_0_gram12_right_eq : splitChild? row14695Orientation.signs box14695_0_gram0_right 0 0 2 3 (76557402536023) true = box14695_0_gram12_right := by decide +kernel

private def box14695_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram12_left.bind (run row14695Orientation.signs 4 0x7298829082932130))).map Grid.toRows)
private def box14695_0_gram13_run0 : Option (Grid 12) := box14695_0_gram13_run0Rows.map Grid.ofRows
private theorem box14695_0_gram13_run0_eq : (box14695_0_gram12_left.bind (run row14695Orientation.signs 4 0x7298829082932130)) = box14695_0_gram13_run0 := by decide +kernel

private theorem box14695_0_gram13_run : box14695_0_gram12_left.bind (run row14695Orientation.signs 4 0x7298829082932130) = box14695_0_gram13_run0 :=
  box14695_0_gram13_run0_eq

private def box14695_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram13_run0 0 0 2 9 (-61246738316794) false).map Grid.toRows)
private def box14695_0_gram13_left : Option (Grid 12) := box14695_0_gram13_leftRows.map Grid.ofRows
private theorem box14695_0_gram13_left_eq : splitChild? row14695Orientation.signs box14695_0_gram13_run0 0 0 2 9 (-61246738316794) false = box14695_0_gram13_left := by decide +kernel

private def box14695_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_0_gram13_run0 0 0 2 9 (-61246738316794) true).map Grid.toRows)
private def box14695_0_gram13_right : Option (Grid 12) := box14695_0_gram13_rightRows.map Grid.ofRows
private theorem box14695_0_gram13_right_eq : splitChild? row14695Orientation.signs box14695_0_gram13_run0 0 0 2 9 (-61246738316794) true = box14695_0_gram13_right := by decide +kernel

private def box14695_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram13_left.bind (run row14695Orientation.signs 15 0x319291329231213032102197729371939132213032102197729072988290))).map Grid.toRows)
private def box14695_0_gram14_run0 : Option (Grid 12) := box14695_0_gram14_run0Rows.map Grid.ofRows
private theorem box14695_0_gram14_run0_eq : (box14695_0_gram13_left.bind (run row14695Orientation.signs 15 0x319291329231213032102197729371939132213032102197729072988290)) = box14695_0_gram14_run0 := by decide +kernel

private theorem box14695_0_gram14_run : box14695_0_gram13_left.bind (run row14695Orientation.signs 15 0x319291329231213032102197729371939132213032102197729072988290) = box14695_0_gram14_run0 :=
  box14695_0_gram14_run0_eq

def box14695_0_gram14 : Tree 12 := .close 15 0x319291329231213032102197729371939132213032102197729072988290
private theorem box14695_0_gram14_checked : box14695_0_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box14695_0_gram14_run (by decide +kernel)

private def box14695_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram13_right.bind (run row14695Orientation.signs 2 0x97217290))).map Grid.toRows)
private def box14695_0_gram15_run0 : Option (Grid 12) := box14695_0_gram15_run0Rows.map Grid.ofRows
private theorem box14695_0_gram15_run0_eq : (box14695_0_gram13_right.bind (run row14695Orientation.signs 2 0x97217290)) = box14695_0_gram15_run0 := by decide +kernel

private theorem box14695_0_gram15_run : box14695_0_gram13_right.bind (run row14695Orientation.signs 2 0x97217290) = box14695_0_gram15_run0 :=
  box14695_0_gram15_run0_eq

def box14695_0_gram15 : Tree 12 := .close 2 0x97217290
private theorem box14695_0_gram15_checked : box14695_0_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_0_gram15_run (by decide +kernel)

def box14695_0_gram13 : Tree 12 := .split 4 0x7298829082932130 2 9 (-61246738316794) box14695_0_gram14 box14695_0_gram15
private theorem box14695_0_gram13_checked : box14695_0_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_0_gram13_run box14695_0_gram13_left_eq box14695_0_gram13_right_eq box14695_0_gram14_checked box14695_0_gram15_checked

private def box14695_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_0_gram12_right.bind (run row14695Orientation.signs 6 0x219391823241823121304320))).map Grid.toRows)
private def box14695_0_gram16_run0 : Option (Grid 12) := box14695_0_gram16_run0Rows.map Grid.ofRows
private theorem box14695_0_gram16_run0_eq : (box14695_0_gram12_right.bind (run row14695Orientation.signs 6 0x219391823241823121304320)) = box14695_0_gram16_run0 := by decide +kernel

private theorem box14695_0_gram16_run : box14695_0_gram12_right.bind (run row14695Orientation.signs 6 0x219391823241823121304320) = box14695_0_gram16_run0 :=
  box14695_0_gram16_run0_eq

def box14695_0_gram16 : Tree 12 := .close 6 0x219391823241823121304320
private theorem box14695_0_gram16_checked : box14695_0_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_0_gram16_run (by decide +kernel)

def box14695_0_gram12 : Tree 12 := .split 0 0x0 2 3 (76557402536023) box14695_0_gram13 box14695_0_gram16
private theorem box14695_0_gram12_checked : box14695_0_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_0_gram12_run box14695_0_gram12_left_eq box14695_0_gram12_right_eq box14695_0_gram13_checked box14695_0_gram16_checked

def box14695_0_gram0 : Tree 12 := .split 7 0xa6974253a781a041403132607230 2 9 (-108883598559678) box14695_0_gram1 box14695_0_gram12
private theorem box14695_0_gram0_checked : box14695_0_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_0_start = true :=
  Tree.checkToFrom_split_eq box14695_0_gram0_run box14695_0_gram0_left_eq box14695_0_gram0_right_eq box14695_0_gram1_checked box14695_0_gram12_checked

def box14695_0 : CoherenceTree 12 := .box box14695_0_gram0

theorem box14695_0_checked : box14695_0.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box14695_0_gram0)
    box14695_0_start_eq box14695_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
