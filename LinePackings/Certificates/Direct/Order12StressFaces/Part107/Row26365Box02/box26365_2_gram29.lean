module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.Bounds

/-! # Gram checks for row 26365 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_2_gram29_run0 : Option (Grid 12) := box26365_2_gram29_run0Rows.map Grid.ofRows
private theorem box26365_2_gram29_run0_eq : (box26365_2_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_2_gram29_run0 := by decide +kernel

private theorem box26365_2_gram29_run : box26365_2_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_2_gram29_run0 :=
  box26365_2_gram29_run0_eq

private def box26365_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram29_run0 0 0 2 9 (-157610525625456) false).map Grid.toRows)
private def box26365_2_gram29_left : Option (Grid 12) := box26365_2_gram29_leftRows.map Grid.ofRows
private theorem box26365_2_gram29_left_eq : splitChild? row26365Orientation.signs box26365_2_gram29_run0 0 0 2 9 (-157610525625456) false = box26365_2_gram29_left := by decide +kernel

private def box26365_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram29_run0 0 0 2 9 (-157610525625456) true).map Grid.toRows)
private def box26365_2_gram29_right : Option (Grid 12) := box26365_2_gram29_rightRows.map Grid.ofRows
private theorem box26365_2_gram29_right_eq : splitChild? row26365Orientation.signs box26365_2_gram29_run0 0 0 2 9 (-157610525625456) true = box26365_2_gram29_right := by decide +kernel

private theorem box26365_2_gram30_run : box26365_2_gram29_left.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram29_left :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram29_left

private def box26365_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram29_left 0 0 2 4 (-65701857739637) false).map Grid.toRows)
private def box26365_2_gram30_left : Option (Grid 12) := box26365_2_gram30_leftRows.map Grid.ofRows
private theorem box26365_2_gram30_left_eq : splitChild? row26365Orientation.signs box26365_2_gram29_left 0 0 2 4 (-65701857739637) false = box26365_2_gram30_left := by decide +kernel

private def box26365_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram29_left 0 0 2 4 (-65701857739637) true).map Grid.toRows)
private def box26365_2_gram30_right : Option (Grid 12) := box26365_2_gram30_rightRows.map Grid.ofRows
private theorem box26365_2_gram30_right_eq : splitChild? row26365Orientation.signs box26365_2_gram29_left 0 0 2 4 (-65701857739637) true = box26365_2_gram30_right := by decide +kernel

private theorem box26365_2_gram31_run : box26365_2_gram30_left.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram30_left :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram30_left

private def box26365_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram30_left 0 0 2 9 (-181253358242384) false).map Grid.toRows)
private def box26365_2_gram31_left : Option (Grid 12) := box26365_2_gram31_leftRows.map Grid.ofRows
private theorem box26365_2_gram31_left_eq : splitChild? row26365Orientation.signs box26365_2_gram30_left 0 0 2 9 (-181253358242384) false = box26365_2_gram31_left := by decide +kernel

private def box26365_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram30_left 0 0 2 9 (-181253358242384) true).map Grid.toRows)
private def box26365_2_gram31_right : Option (Grid 12) := box26365_2_gram31_rightRows.map Grid.ofRows
private theorem box26365_2_gram31_right_eq : splitChild? row26365Orientation.signs box26365_2_gram30_left 0 0 2 9 (-181253358242384) true = box26365_2_gram31_right := by decide +kernel

private theorem box26365_2_gram32_run : box26365_2_gram31_left.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram31_left :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram31_left

private def box26365_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram31_left 0 0 2 4 (-88309927930986) false).map Grid.toRows)
private def box26365_2_gram32_left : Option (Grid 12) := box26365_2_gram32_leftRows.map Grid.ofRows
private theorem box26365_2_gram32_left_eq : splitChild? row26365Orientation.signs box26365_2_gram31_left 0 0 2 4 (-88309927930986) false = box26365_2_gram32_left := by decide +kernel

private def box26365_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram31_left 0 0 2 4 (-88309927930986) true).map Grid.toRows)
private def box26365_2_gram32_right : Option (Grid 12) := box26365_2_gram32_rightRows.map Grid.ofRows
private theorem box26365_2_gram32_right_eq : splitChild? row26365Orientation.signs box26365_2_gram31_left 0 0 2 4 (-88309927930986) true = box26365_2_gram32_right := by decide +kernel

private def box26365_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram32_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b5a252a1a261b980218098408240b1a6a186a16552938143b082804265a18061a8218460a26021606120b287a186a165a0649042604290726072a842874276427042a2647492))).map Grid.toRows)
private def box26365_2_gram33_run0 : Option (Grid 12) := box26365_2_gram33_run0Rows.map Grid.ofRows
private theorem box26365_2_gram33_run0_eq : (box26365_2_gram32_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b5a252a1a261b980218098408240b1a6a186a16552938143b082804265a18061a8218460a26021606120b287a186a165a0649042604290726072a842874276427042a2647492)) = box26365_2_gram33_run0 := by decide +kernel

private def box26365_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram33_run0.bind (run row26365Orientation.signs 6 0x21b8b297b1a5b5a252a1a261))).map Grid.toRows)
private def box26365_2_gram33_run32 : Option (Grid 12) := box26365_2_gram33_run32Rows.map Grid.ofRows
private theorem box26365_2_gram33_run32_eq : (box26365_2_gram33_run0.bind (run row26365Orientation.signs 6 0x21b8b297b1a5b5a252a1a261)) = box26365_2_gram33_run32 := by decide +kernel

private theorem box26365_2_gram33_run : box26365_2_gram32_left.bind (run row26365Orientation.signs 38 0x21b8b297b1a5b5a252a1a261b980218098408240b1a6a186a16552938143b082804265a18061a8218460a26021606120b287a186a165a0649042604290726072a842874276427042a2647492) = box26365_2_gram33_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0x21b8b297b1a5b5a252a1a261b980218098408240b1a6a186a16552938143b082804265a18061a8218460a26021606120b287a186a165a0649042604290726072a842874276427042a2647492 box26365_2_gram33_run0_eq (box26365_2_gram33_run32_eq)

def box26365_2_gram33 : Tree 12 := .close 38 0x21b8b297b1a5b5a252a1a261b980218098408240b1a6a186a16552938143b082804265a18061a8218460a26021606120b287a186a165a0649042604290726072a842874276427042a2647492
private theorem box26365_2_gram33_checked : box26365_2_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram33_run (by decide +kernel)

private def box26365_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram32_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_2_gram34_run0 : Option (Grid 12) := box26365_2_gram34_run0Rows.map Grid.ofRows
private theorem box26365_2_gram34_run0_eq : (box26365_2_gram32_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_2_gram34_run0 := by decide +kernel

private theorem box26365_2_gram34_run : box26365_2_gram32_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_2_gram34_run0 :=
  box26365_2_gram34_run0_eq

def box26365_2_gram34 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_2_gram34_checked : box26365_2_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram34_run (by decide +kernel)

def box26365_2_gram32 : Tree 12 := .split 0 0x0 2 4 (-88309927930986) box26365_2_gram33 box26365_2_gram34
private theorem box26365_2_gram32_checked : box26365_2_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram32_run box26365_2_gram32_left_eq box26365_2_gram32_right_eq box26365_2_gram33_checked box26365_2_gram34_checked

private def box26365_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram31_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_2_gram35_run0 : Option (Grid 12) := box26365_2_gram35_run0Rows.map Grid.ofRows
private theorem box26365_2_gram35_run0_eq : (box26365_2_gram31_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_2_gram35_run0 := by decide +kernel

private theorem box26365_2_gram35_run : box26365_2_gram31_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_2_gram35_run0 :=
  box26365_2_gram35_run0_eq

private def box26365_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram35_run0 0 0 2 4 (-88309927930986) false).map Grid.toRows)
private def box26365_2_gram35_left : Option (Grid 12) := box26365_2_gram35_leftRows.map Grid.ofRows
private theorem box26365_2_gram35_left_eq : splitChild? row26365Orientation.signs box26365_2_gram35_run0 0 0 2 4 (-88309927930986) false = box26365_2_gram35_left := by decide +kernel

private def box26365_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram35_run0 0 0 2 4 (-88309927930986) true).map Grid.toRows)
private def box26365_2_gram35_right : Option (Grid 12) := box26365_2_gram35_rightRows.map Grid.ofRows
private theorem box26365_2_gram35_right_eq : splitChild? row26365Orientation.signs box26365_2_gram35_run0 0 0 2 4 (-88309927930986) true = box26365_2_gram35_right := by decide +kernel

private def box26365_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram35_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a1957195b5a2b1827542813252a1a261a951a251542187902180984082403240714087208420b287b1a6a18632945293814380427042549132618061a821879074908460a2602160984093406340914091308420712061209864a0648064904260428460a1656074a2646593907296427642704232402140))).map Grid.toRows)
private def box26365_2_gram36_run0 : Option (Grid 12) := box26365_2_gram36_run0Rows.map Grid.ofRows
private theorem box26365_2_gram36_run0_eq : (box26365_2_gram35_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a1957195b5a2b1827542813252a1a261a951a251542187902180984082403240714087208420b287b1a6a18632945293814380427042549132618061a821879074908460a2602160984093406340914091308420712061209864a0648064904260428460a1656074a2646593907296427642704232402140)) = box26365_2_gram36_run0 := by decide +kernel

private def box26365_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram36_run0.bind (run row26365Orientation.signs 30 0x81b7b1a5a1957195b5a2b1827542813252a1a261a951a251542187902180984082403240714087208420b287b1a6a186329452938143804270425491))).map Grid.toRows)
private def box26365_2_gram36_run32 : Option (Grid 12) := box26365_2_gram36_run32Rows.map Grid.ofRows
private theorem box26365_2_gram36_run32_eq : (box26365_2_gram36_run0.bind (run row26365Orientation.signs 30 0x81b7b1a5a1957195b5a2b1827542813252a1a261a951a251542187902180984082403240714087208420b287b1a6a186329452938143804270425491)) = box26365_2_gram36_run32 := by decide +kernel

private theorem box26365_2_gram36_run : box26365_2_gram35_left.bind (run row26365Orientation.signs 62 0x81b7b1a5a1957195b5a2b1827542813252a1a261a951a251542187902180984082403240714087208420b287b1a6a18632945293814380427042549132618061a821879074908460a2602160984093406340914091308420712061209864a0648064904260428460a1656074a2646593907296427642704232402140) = box26365_2_gram36_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0x81b7b1a5a1957195b5a2b1827542813252a1a261a951a251542187902180984082403240714087208420b287b1a6a18632945293814380427042549132618061a821879074908460a2602160984093406340914091308420712061209864a0648064904260428460a1656074a2646593907296427642704232402140 box26365_2_gram36_run0_eq (box26365_2_gram36_run32_eq)

def box26365_2_gram36 : Tree 12 := .close 62 0x81b7b1a5a1957195b5a2b1827542813252a1a261a951a251542187902180984082403240714087208420b287b1a6a18632945293814380427042549132618061a821879074908460a2602160984093406340914091308420712061209864a0648064904260428460a1656074a2646593907296427642704232402140
private theorem box26365_2_gram36_checked : box26365_2_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram36_run (by decide +kernel)

private def box26365_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram35_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_2_gram37_run0 : Option (Grid 12) := box26365_2_gram37_run0Rows.map Grid.ofRows
private theorem box26365_2_gram37_run0_eq : (box26365_2_gram35_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_2_gram37_run0 := by decide +kernel

private theorem box26365_2_gram37_run : box26365_2_gram35_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_2_gram37_run0 :=
  box26365_2_gram37_run0_eq

def box26365_2_gram37 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_2_gram37_checked : box26365_2_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram37_run (by decide +kernel)

def box26365_2_gram35 : Tree 12 := .split 1 0x7492 2 4 (-88309927930986) box26365_2_gram36 box26365_2_gram37
private theorem box26365_2_gram35_checked : box26365_2_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram35_run box26365_2_gram35_left_eq box26365_2_gram35_right_eq box26365_2_gram36_checked box26365_2_gram37_checked

def box26365_2_gram31 : Tree 12 := .split 0 0x0 2 9 (-181253358242384) box26365_2_gram32 box26365_2_gram35
private theorem box26365_2_gram31_checked : box26365_2_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram31_run box26365_2_gram31_left_eq box26365_2_gram31_right_eq box26365_2_gram32_checked box26365_2_gram35_checked

private def box26365_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram30_right.bind (run row26365Orientation.signs 5 0x84208410804384628042))).map Grid.toRows)
private def box26365_2_gram38_run0 : Option (Grid 12) := box26365_2_gram38_run0Rows.map Grid.ofRows
private theorem box26365_2_gram38_run0_eq : (box26365_2_gram30_right.bind (run row26365Orientation.signs 5 0x84208410804384628042)) = box26365_2_gram38_run0 := by decide +kernel

private theorem box26365_2_gram38_run : box26365_2_gram30_right.bind (run row26365Orientation.signs 5 0x84208410804384628042) = box26365_2_gram38_run0 :=
  box26365_2_gram38_run0_eq

def box26365_2_gram38 : Tree 12 := .close 5 0x84208410804384628042
private theorem box26365_2_gram38_checked : box26365_2_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram38_run (by decide +kernel)

def box26365_2_gram30 : Tree 12 := .split 0 0x0 2 4 (-65701857739637) box26365_2_gram31 box26365_2_gram38
private theorem box26365_2_gram30_checked : box26365_2_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram30_run box26365_2_gram30_left_eq box26365_2_gram30_right_eq box26365_2_gram31_checked box26365_2_gram38_checked

private theorem box26365_2_gram39_run : box26365_2_gram29_right.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram29_right :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram29_right

private def box26365_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram29_right 0 0 2 4 (-65701857739637) false).map Grid.toRows)
private def box26365_2_gram39_left : Option (Grid 12) := box26365_2_gram39_leftRows.map Grid.ofRows
private theorem box26365_2_gram39_left_eq : splitChild? row26365Orientation.signs box26365_2_gram29_right 0 0 2 4 (-65701857739637) false = box26365_2_gram39_left := by decide +kernel

private def box26365_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram29_right 0 0 2 4 (-65701857739637) true).map Grid.toRows)
private def box26365_2_gram39_right : Option (Grid 12) := box26365_2_gram39_rightRows.map Grid.ofRows
private theorem box26365_2_gram39_right_eq : splitChild? row26365Orientation.signs box26365_2_gram29_right 0 0 2 4 (-65701857739637) true = box26365_2_gram39_right := by decide +kernel

private theorem box26365_2_gram40_run : box26365_2_gram39_left.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram39_left :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram39_left

private def box26365_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram39_left 0 0 2 9 (-133967693008528) false).map Grid.toRows)
private def box26365_2_gram40_left : Option (Grid 12) := box26365_2_gram40_leftRows.map Grid.ofRows
private theorem box26365_2_gram40_left_eq : splitChild? row26365Orientation.signs box26365_2_gram39_left 0 0 2 9 (-133967693008528) false = box26365_2_gram40_left := by decide +kernel

private def box26365_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram39_left 0 0 2 9 (-133967693008528) true).map Grid.toRows)
private def box26365_2_gram40_right : Option (Grid 12) := box26365_2_gram40_rightRows.map Grid.ofRows
private theorem box26365_2_gram40_right_eq : splitChild? row26365Orientation.signs box26365_2_gram39_left 0 0 2 9 (-133967693008528) true = box26365_2_gram40_right := by decide +kernel

private def box26365_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram40_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_2_gram41_run0 : Option (Grid 12) := box26365_2_gram41_run0Rows.map Grid.ofRows
private theorem box26365_2_gram41_run0_eq : (box26365_2_gram40_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_2_gram41_run0 := by decide +kernel

private theorem box26365_2_gram41_run : box26365_2_gram40_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_2_gram41_run0 :=
  box26365_2_gram41_run0_eq

private def box26365_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram41_run0 0 0 2 4 (-88309927930986) false).map Grid.toRows)
private def box26365_2_gram41_left : Option (Grid 12) := box26365_2_gram41_leftRows.map Grid.ofRows
private theorem box26365_2_gram41_left_eq : splitChild? row26365Orientation.signs box26365_2_gram41_run0 0 0 2 4 (-88309927930986) false = box26365_2_gram41_left := by decide +kernel

private def box26365_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram41_run0 0 0 2 4 (-88309927930986) true).map Grid.toRows)
private def box26365_2_gram41_right : Option (Grid 12) := box26365_2_gram41_rightRows.map Grid.ofRows
private theorem box26365_2_gram41_right_eq : splitChild? row26365Orientation.signs box26365_2_gram41_run0 0 0 2 4 (-88309927930986) true = box26365_2_gram41_right := by decide +kernel

private def box26365_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram41_left.bind (run row26365Orientation.signs 9 0x624060977092907276427042749260929642))).map Grid.toRows)
private def box26365_2_gram42_run0 : Option (Grid 12) := box26365_2_gram42_run0Rows.map Grid.ofRows
private theorem box26365_2_gram42_run0_eq : (box26365_2_gram41_left.bind (run row26365Orientation.signs 9 0x624060977092907276427042749260929642)) = box26365_2_gram42_run0 := by decide +kernel

private theorem box26365_2_gram42_run : box26365_2_gram41_left.bind (run row26365Orientation.signs 9 0x624060977092907276427042749260929642) = box26365_2_gram42_run0 :=
  box26365_2_gram42_run0_eq

def box26365_2_gram42 : Tree 12 := .close 9 0x624060977092907276427042749260929642
private theorem box26365_2_gram42_checked : box26365_2_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram42_run (by decide +kernel)

private def box26365_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram41_right.bind (run row26365Orientation.signs 7 0x7064749260929072964276427042))).map Grid.toRows)
private def box26365_2_gram43_run0 : Option (Grid 12) := box26365_2_gram43_run0Rows.map Grid.ofRows
private theorem box26365_2_gram43_run0_eq : (box26365_2_gram41_right.bind (run row26365Orientation.signs 7 0x7064749260929072964276427042)) = box26365_2_gram43_run0 := by decide +kernel

private theorem box26365_2_gram43_run : box26365_2_gram41_right.bind (run row26365Orientation.signs 7 0x7064749260929072964276427042) = box26365_2_gram43_run0 :=
  box26365_2_gram43_run0_eq

def box26365_2_gram43 : Tree 12 := .close 7 0x7064749260929072964276427042
private theorem box26365_2_gram43_checked : box26365_2_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram43_run (by decide +kernel)

def box26365_2_gram41 : Tree 12 := .split 1 0x7492 2 4 (-88309927930986) box26365_2_gram42 box26365_2_gram43
private theorem box26365_2_gram41_checked : box26365_2_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram41_run box26365_2_gram41_left_eq box26365_2_gram41_right_eq box26365_2_gram42_checked box26365_2_gram43_checked

private def box26365_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram40_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042))).map Grid.toRows)
private def box26365_2_gram44_run0 : Option (Grid 12) := box26365_2_gram44_run0Rows.map Grid.ofRows
private theorem box26365_2_gram44_run0_eq : (box26365_2_gram40_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042)) = box26365_2_gram44_run0 := by decide +kernel

private theorem box26365_2_gram44_run : box26365_2_gram40_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042) = box26365_2_gram44_run0 :=
  box26365_2_gram44_run0_eq

def box26365_2_gram44 : Tree 12 := .close 7 0x9072706476927492609296429042
private theorem box26365_2_gram44_checked : box26365_2_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram44_run (by decide +kernel)

def box26365_2_gram40 : Tree 12 := .split 0 0x0 2 9 (-133967693008528) box26365_2_gram41 box26365_2_gram44
private theorem box26365_2_gram40_checked : box26365_2_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram40_run box26365_2_gram40_left_eq box26365_2_gram40_right_eq box26365_2_gram41_checked box26365_2_gram44_checked

private def box26365_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram39_right.bind (run row26365Orientation.signs 5 0x84208410804384628042))).map Grid.toRows)
private def box26365_2_gram45_run0 : Option (Grid 12) := box26365_2_gram45_run0Rows.map Grid.ofRows
private theorem box26365_2_gram45_run0_eq : (box26365_2_gram39_right.bind (run row26365Orientation.signs 5 0x84208410804384628042)) = box26365_2_gram45_run0 := by decide +kernel

private theorem box26365_2_gram45_run : box26365_2_gram39_right.bind (run row26365Orientation.signs 5 0x84208410804384628042) = box26365_2_gram45_run0 :=
  box26365_2_gram45_run0_eq

def box26365_2_gram45 : Tree 12 := .close 5 0x84208410804384628042
private theorem box26365_2_gram45_checked : box26365_2_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram45_run (by decide +kernel)

def box26365_2_gram39 : Tree 12 := .split 0 0x0 2 4 (-65701857739637) box26365_2_gram40 box26365_2_gram45
private theorem box26365_2_gram39_checked : box26365_2_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram39_run box26365_2_gram39_left_eq box26365_2_gram39_right_eq box26365_2_gram40_checked box26365_2_gram45_checked

def box26365_2_gram29 : Tree 12 := .split 1 0x8462 2 9 (-157610525625456) box26365_2_gram30 box26365_2_gram39
theorem box26365_2_gram29_checked : box26365_2_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram29_run box26365_2_gram29_left_eq box26365_2_gram29_right_eq box26365_2_gram30_checked box26365_2_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
