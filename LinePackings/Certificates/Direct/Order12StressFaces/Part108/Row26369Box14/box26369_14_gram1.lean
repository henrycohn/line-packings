module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box14.Bounds

/-! # Gram checks for row 26369 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26369_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram0_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_14_gram1_run0 : Option (Grid 12) := box26369_14_gram1_run0Rows.map Grid.ofRows
private theorem box26369_14_gram1_run0_eq : (box26369_14_gram0_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_14_gram1_run0 := by decide +kernel

private theorem box26369_14_gram1_run : box26369_14_gram0_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_14_gram1_run0 :=
  box26369_14_gram1_run0_eq

private def box26369_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram1_run0 0 0 4 7 (-119053892000608) false).map Grid.toRows)
private def box26369_14_gram1_left : Option (Grid 12) := box26369_14_gram1_leftRows.map Grid.ofRows
private theorem box26369_14_gram1_left_eq : splitChild? row26369Orientation.signs box26369_14_gram1_run0 0 0 4 7 (-119053892000608) false = box26369_14_gram1_left := by decide +kernel

private def box26369_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram1_run0 0 0 4 7 (-119053892000608) true).map Grid.toRows)
private def box26369_14_gram1_right : Option (Grid 12) := box26369_14_gram1_rightRows.map Grid.ofRows
private theorem box26369_14_gram1_right_eq : splitChild? row26369Orientation.signs box26369_14_gram1_run0 0 0 4 7 (-119053892000608) true = box26369_14_gram1_right := by decide +kernel

private def box26369_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_14_gram2_run0 : Option (Grid 12) := box26369_14_gram2_run0Rows.map Grid.ofRows
private theorem box26369_14_gram2_run0_eq : (box26369_14_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_14_gram2_run0 := by decide +kernel

private theorem box26369_14_gram2_run : box26369_14_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_14_gram2_run0 :=
  box26369_14_gram2_run0_eq

private def box26369_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram2_run0 0 0 0 7 (73916127129659) false).map Grid.toRows)
private def box26369_14_gram2_left : Option (Grid 12) := box26369_14_gram2_leftRows.map Grid.ofRows
private theorem box26369_14_gram2_left_eq : splitChild? row26369Orientation.signs box26369_14_gram2_run0 0 0 0 7 (73916127129659) false = box26369_14_gram2_left := by decide +kernel

private def box26369_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram2_run0 0 0 0 7 (73916127129659) true).map Grid.toRows)
private def box26369_14_gram2_right : Option (Grid 12) := box26369_14_gram2_rightRows.map Grid.ofRows
private theorem box26369_14_gram2_right_eq : splitChild? row26369Orientation.signs box26369_14_gram2_run0 0 0 0 7 (73916127129659) true = box26369_14_gram2_right := by decide +kernel

private def box26369_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130))).map Grid.toRows)
private def box26369_14_gram3_run0 : Option (Grid 12) := box26369_14_gram3_run0Rows.map Grid.ofRows
private theorem box26369_14_gram3_run0_eq : (box26369_14_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130)) = box26369_14_gram3_run0 := by decide +kernel

private theorem box26369_14_gram3_run : box26369_14_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130) = box26369_14_gram3_run0 :=
  box26369_14_gram3_run0_eq

def box26369_14_gram3 : Tree 12 := .close 8 0x70949072704192707194907474307130
private theorem box26369_14_gram3_checked : box26369_14_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram3_run (by decide +kernel)

private def box26369_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram2_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_14_gram4_run0 : Option (Grid 12) := box26369_14_gram4_run0Rows.map Grid.ofRows
private theorem box26369_14_gram4_run0_eq : (box26369_14_gram2_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_14_gram4_run0 := by decide +kernel

private theorem box26369_14_gram4_run : box26369_14_gram2_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_14_gram4_run0 :=
  box26369_14_gram4_run0_eq

private def box26369_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram4_run0 0 0 4 7 (-157315252326865) false).map Grid.toRows)
private def box26369_14_gram4_left : Option (Grid 12) := box26369_14_gram4_leftRows.map Grid.ofRows
private theorem box26369_14_gram4_left_eq : splitChild? row26369Orientation.signs box26369_14_gram4_run0 0 0 4 7 (-157315252326865) false = box26369_14_gram4_left := by decide +kernel

private def box26369_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram4_run0 0 0 4 7 (-157315252326865) true).map Grid.toRows)
private def box26369_14_gram4_right : Option (Grid 12) := box26369_14_gram4_rightRows.map Grid.ofRows
private theorem box26369_14_gram4_right_eq : splitChild? row26369Orientation.signs box26369_14_gram4_run0 0 0 4 7 (-157315252326865) true = box26369_14_gram4_right := by decide +kernel

private def box26369_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_14_gram5_run0 : Option (Grid 12) := box26369_14_gram5_run0Rows.map Grid.ofRows
private theorem box26369_14_gram5_run0_eq : (box26369_14_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_14_gram5_run0 := by decide +kernel

private theorem box26369_14_gram5_run : box26369_14_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_14_gram5_run0 :=
  box26369_14_gram5_run0_eq

def box26369_14_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_14_gram5_checked : box26369_14_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram5_run (by decide +kernel)

private def box26369_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160))).map Grid.toRows)
private def box26369_14_gram6_run0 : Option (Grid 12) := box26369_14_gram6_run0Rows.map Grid.ofRows
private theorem box26369_14_gram6_run0_eq : (box26369_14_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160)) = box26369_14_gram6_run0 := by decide +kernel

private theorem box26369_14_gram6_run : box26369_14_gram4_right.bind (run row26369Orientation.signs 3 0x927442312160) = box26369_14_gram6_run0 :=
  box26369_14_gram6_run0_eq

private def box26369_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram6_run0 0 0 0 7 (96485009565133) false).map Grid.toRows)
private def box26369_14_gram6_left : Option (Grid 12) := box26369_14_gram6_leftRows.map Grid.ofRows
private theorem box26369_14_gram6_left_eq : splitChild? row26369Orientation.signs box26369_14_gram6_run0 0 0 0 7 (96485009565133) false = box26369_14_gram6_left := by decide +kernel

private def box26369_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram6_run0 0 0 0 7 (96485009565133) true).map Grid.toRows)
private def box26369_14_gram6_right : Option (Grid 12) := box26369_14_gram6_rightRows.map Grid.ofRows
private theorem box26369_14_gram6_right_eq : splitChild? row26369Orientation.signs box26369_14_gram6_run0 0 0 0 7 (96485009565133) true = box26369_14_gram6_right := by decide +kernel

private def box26369_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box26369_14_gram7_run0 : Option (Grid 12) := box26369_14_gram7_run0Rows.map Grid.ofRows
private theorem box26369_14_gram7_run0_eq : (box26369_14_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072)) = box26369_14_gram7_run0 := by decide +kernel

private theorem box26369_14_gram7_run : box26369_14_gram6_left.bind (run row26369Orientation.signs 3 0x709490749072) = box26369_14_gram7_run0 :=
  box26369_14_gram7_run0_eq

def box26369_14_gram7 : Tree 12 := .close 3 0x709490749072
private theorem box26369_14_gram7_checked : box26369_14_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram7_run (by decide +kernel)

private def box26369_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340))).map Grid.toRows)
private def box26369_14_gram8_run0 : Option (Grid 12) := box26369_14_gram8_run0Rows.map Grid.ofRows
private theorem box26369_14_gram8_run0_eq : (box26369_14_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340)) = box26369_14_gram8_run0 := by decide +kernel

private theorem box26369_14_gram8_run : box26369_14_gram6_right.bind (run row26369Orientation.signs 6 0x709490749083807390727340) = box26369_14_gram8_run0 :=
  box26369_14_gram8_run0_eq

def box26369_14_gram8 : Tree 12 := .close 6 0x709490749083807390727340
private theorem box26369_14_gram8_checked : box26369_14_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram8_run (by decide +kernel)

def box26369_14_gram6 : Tree 12 := .split 3 0x927442312160 0 7 (96485009565133) box26369_14_gram7 box26369_14_gram8
private theorem box26369_14_gram6_checked : box26369_14_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram6_run box26369_14_gram6_left_eq box26369_14_gram6_right_eq box26369_14_gram7_checked box26369_14_gram8_checked

def box26369_14_gram4 : Tree 12 := .split 1 0x7130 4 7 (-157315252326865) box26369_14_gram5 box26369_14_gram6
private theorem box26369_14_gram4_checked : box26369_14_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram4_run box26369_14_gram4_left_eq box26369_14_gram4_right_eq box26369_14_gram5_checked box26369_14_gram6_checked

def box26369_14_gram2 : Tree 12 := .split 1 0x7340 0 7 (73916127129659) box26369_14_gram3 box26369_14_gram4
private theorem box26369_14_gram2_checked : box26369_14_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram2_run box26369_14_gram2_left_eq box26369_14_gram2_right_eq box26369_14_gram3_checked box26369_14_gram4_checked

private theorem box26369_14_gram9_run : box26369_14_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram1_right

private def box26369_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram1_right 0 0 0 7 (73916127129659) false).map Grid.toRows)
private def box26369_14_gram9_left : Option (Grid 12) := box26369_14_gram9_leftRows.map Grid.ofRows
private theorem box26369_14_gram9_left_eq : splitChild? row26369Orientation.signs box26369_14_gram1_right 0 0 0 7 (73916127129659) false = box26369_14_gram9_left := by decide +kernel

private def box26369_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram1_right 0 0 0 7 (73916127129659) true).map Grid.toRows)
private def box26369_14_gram9_right : Option (Grid 12) := box26369_14_gram9_rightRows.map Grid.ofRows
private theorem box26369_14_gram9_right_eq : splitChild? row26369Orientation.signs box26369_14_gram1_right 0 0 0 7 (73916127129659) true = box26369_14_gram9_right := by decide +kernel

private def box26369_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram9_left.bind (run row26369Orientation.signs 8 0x21303210713021303210213042703270))).map Grid.toRows)
private def box26369_14_gram10_run0 : Option (Grid 12) := box26369_14_gram10_run0Rows.map Grid.ofRows
private theorem box26369_14_gram10_run0_eq : (box26369_14_gram9_left.bind (run row26369Orientation.signs 8 0x21303210713021303210213042703270)) = box26369_14_gram10_run0 := by decide +kernel

private theorem box26369_14_gram10_run : box26369_14_gram9_left.bind (run row26369Orientation.signs 8 0x21303210713021303210213042703270) = box26369_14_gram10_run0 :=
  box26369_14_gram10_run0_eq

private def box26369_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram10_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box26369_14_gram10_left : Option (Grid 12) := box26369_14_gram10_leftRows.map Grid.ofRows
private theorem box26369_14_gram10_left_eq : splitChild? row26369Orientation.signs box26369_14_gram10_run0 0 0 4 7 (-73916127129659) false = box26369_14_gram10_left := by decide +kernel

private def box26369_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram10_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box26369_14_gram10_right : Option (Grid 12) := box26369_14_gram10_rightRows.map Grid.ofRows
private theorem box26369_14_gram10_right_eq : splitChild? row26369Orientation.signs box26369_14_gram10_run0 0 0 4 7 (-73916127129659) true = box26369_14_gram10_right := by decide +kernel

private def box26369_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram10_left.bind (run row26369Orientation.signs 11 0x70949072928182717041914074107194927490747140))).map Grid.toRows)
private def box26369_14_gram11_run0 : Option (Grid 12) := box26369_14_gram11_run0Rows.map Grid.ofRows
private theorem box26369_14_gram11_run0_eq : (box26369_14_gram10_left.bind (run row26369Orientation.signs 11 0x70949072928182717041914074107194927490747140)) = box26369_14_gram11_run0 := by decide +kernel

private theorem box26369_14_gram11_run : box26369_14_gram10_left.bind (run row26369Orientation.signs 11 0x70949072928182717041914074107194927490747140) = box26369_14_gram11_run0 :=
  box26369_14_gram11_run0_eq

def box26369_14_gram11 : Tree 12 := .close 11 0x70949072928182717041914074107194927490747140
private theorem box26369_14_gram11_checked : box26369_14_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram11_run (by decide +kernel)

private def box26369_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram10_right.bind (run row26369Orientation.signs 32 0x71a5a175a165719475936593967391439372754176216521967032707340753074307320a120712052103210a08763749174509392838273907380735073a8b26372907276427142703282714231a621427032707340213073207120321070627642423160212130427032707340))).map Grid.toRows)
private def box26369_14_gram12_run0 : Option (Grid 12) := box26369_14_gram12_run0Rows.map Grid.ofRows
private theorem box26369_14_gram12_run0_eq : (box26369_14_gram10_right.bind (run row26369Orientation.signs 32 0x71a5a175a165719475936593967391439372754176216521967032707340753074307320a120712052103210a08763749174509392838273907380735073a8b26372907276427142703282714231a621427032707340213073207120321070627642423160212130427032707340)) = box26369_14_gram12_run0 := by decide +kernel

private def box26369_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram12_run0.bind (run row26369Orientation.signs 23 0x71a5a175a165719475936593967391439372754176216521967032707340753074307320a120712052103210a087))).map Grid.toRows)
private def box26369_14_gram12_run32 : Option (Grid 12) := box26369_14_gram12_run32Rows.map Grid.ofRows
private theorem box26369_14_gram12_run32_eq : (box26369_14_gram12_run0.bind (run row26369Orientation.signs 23 0x71a5a175a165719475936593967391439372754176216521967032707340753074307320a120712052103210a087)) = box26369_14_gram12_run32 := by decide +kernel

private theorem box26369_14_gram12_run : box26369_14_gram10_right.bind (run row26369Orientation.signs 55 0x71a5a175a165719475936593967391439372754176216521967032707340753074307320a120712052103210a08763749174509392838273907380735073a8b26372907276427142703282714231a621427032707340213073207120321070627642423160212130427032707340) = box26369_14_gram12_run32 :=
  run_from_eq row26369Orientation.signs 32 23 0x71a5a175a165719475936593967391439372754176216521967032707340753074307320a120712052103210a08763749174509392838273907380735073a8b26372907276427142703282714231a621427032707340213073207120321070627642423160212130427032707340 box26369_14_gram12_run0_eq (box26369_14_gram12_run32_eq)

def box26369_14_gram12 : Tree 12 := .close 55 0x71a5a175a165719475936593967391439372754176216521967032707340753074307320a120712052103210a08763749174509392838273907380735073a8b26372907276427142703282714231a621427032707340213073207120321070627642423160212130427032707340
private theorem box26369_14_gram12_checked : box26369_14_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram12_run (by decide +kernel)

def box26369_14_gram10 : Tree 12 := .split 8 0x21303210713021303210213042703270 4 7 (-73916127129659) box26369_14_gram11 box26369_14_gram12
private theorem box26369_14_gram10_checked : box26369_14_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram10_run box26369_14_gram10_left_eq box26369_14_gram10_right_eq box26369_14_gram11_checked box26369_14_gram12_checked

private def box26369_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram9_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_14_gram13_run0 : Option (Grid 12) := box26369_14_gram13_run0Rows.map Grid.ofRows
private theorem box26369_14_gram13_run0_eq : (box26369_14_gram9_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_14_gram13_run0 := by decide +kernel

private theorem box26369_14_gram13_run : box26369_14_gram9_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_14_gram13_run0 :=
  box26369_14_gram13_run0_eq

private def box26369_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram13_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box26369_14_gram13_left : Option (Grid 12) := box26369_14_gram13_leftRows.map Grid.ofRows
private theorem box26369_14_gram13_left_eq : splitChild? row26369Orientation.signs box26369_14_gram13_run0 0 0 4 7 (-73916127129659) false = box26369_14_gram13_left := by decide +kernel

private def box26369_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram13_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box26369_14_gram13_right : Option (Grid 12) := box26369_14_gram13_rightRows.map Grid.ofRows
private theorem box26369_14_gram13_right_eq : splitChild? row26369Orientation.signs box26369_14_gram13_run0 0 0 4 7 (-73916127129659) true = box26369_14_gram13_right := by decide +kernel

private theorem box26369_14_gram14_run : box26369_14_gram13_left.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram13_left :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram13_left

private def box26369_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram13_left 0 0 0 7 (96485009565133) false).map Grid.toRows)
private def box26369_14_gram14_left : Option (Grid 12) := box26369_14_gram14_leftRows.map Grid.ofRows
private theorem box26369_14_gram14_left_eq : splitChild? row26369Orientation.signs box26369_14_gram13_left 0 0 0 7 (96485009565133) false = box26369_14_gram14_left := by decide +kernel

private def box26369_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram13_left 0 0 0 7 (96485009565133) true).map Grid.toRows)
private def box26369_14_gram14_right : Option (Grid 12) := box26369_14_gram14_rightRows.map Grid.ofRows
private theorem box26369_14_gram14_right_eq : splitChild? row26369Orientation.signs box26369_14_gram13_left 0 0 0 7 (96485009565133) true = box26369_14_gram14_right := by decide +kernel

private def box26369_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram14_left.bind (run row26369Orientation.signs 13 0x9072927442312130321021303210213032102130427032707340))).map Grid.toRows)
private def box26369_14_gram15_run0 : Option (Grid 12) := box26369_14_gram15_run0Rows.map Grid.ofRows
private theorem box26369_14_gram15_run0_eq : (box26369_14_gram14_left.bind (run row26369Orientation.signs 13 0x9072927442312130321021303210213032102130427032707340)) = box26369_14_gram15_run0 := by decide +kernel

private theorem box26369_14_gram15_run : box26369_14_gram14_left.bind (run row26369Orientation.signs 13 0x9072927442312130321021303210213032102130427032707340) = box26369_14_gram15_run0 :=
  box26369_14_gram15_run0_eq

private def box26369_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram15_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26369_14_gram15_left : Option (Grid 12) := box26369_14_gram15_leftRows.map Grid.ofRows
private theorem box26369_14_gram15_left_eq : splitChild? row26369Orientation.signs box26369_14_gram15_run0 0 0 4 7 (-96485009565134) false = box26369_14_gram15_left := by decide +kernel

private def box26369_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram15_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26369_14_gram15_right : Option (Grid 12) := box26369_14_gram15_rightRows.map Grid.ofRows
private theorem box26369_14_gram15_right_eq : splitChild? row26369Orientation.signs box26369_14_gram15_run0 0 0 4 7 (-96485009565134) true = box26369_14_gram15_right := by decide +kernel

private def box26369_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram15_left.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_14_gram16_run0 : Option (Grid 12) := box26369_14_gram16_run0Rows.map Grid.ofRows
private theorem box26369_14_gram16_run0_eq : (box26369_14_gram15_left.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_14_gram16_run0 := by decide +kernel

private theorem box26369_14_gram16_run : box26369_14_gram15_left.bind (run row26369Orientation.signs 2 0x70949074) = box26369_14_gram16_run0 :=
  box26369_14_gram16_run0_eq

def box26369_14_gram16 : Tree 12 := .close 2 0x70949074
private theorem box26369_14_gram16_checked : box26369_14_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram16_run (by decide +kernel)

private def box26369_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram15_right.bind (run row26369Orientation.signs 14 0x76407620741060977194709460949674917490747642762142707140))).map Grid.toRows)
private def box26369_14_gram17_run0 : Option (Grid 12) := box26369_14_gram17_run0Rows.map Grid.ofRows
private theorem box26369_14_gram17_run0_eq : (box26369_14_gram15_right.bind (run row26369Orientation.signs 14 0x76407620741060977194709460949674917490747642762142707140)) = box26369_14_gram17_run0 := by decide +kernel

private theorem box26369_14_gram17_run : box26369_14_gram15_right.bind (run row26369Orientation.signs 14 0x76407620741060977194709460949674917490747642762142707140) = box26369_14_gram17_run0 :=
  box26369_14_gram17_run0_eq

def box26369_14_gram17 : Tree 12 := .close 14 0x76407620741060977194709460949674917490747642762142707140
private theorem box26369_14_gram17_checked : box26369_14_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram17_run (by decide +kernel)

def box26369_14_gram15 : Tree 12 := .split 13 0x9072927442312130321021303210213032102130427032707340 4 7 (-96485009565134) box26369_14_gram16 box26369_14_gram17
private theorem box26369_14_gram15_checked : box26369_14_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram15_run box26369_14_gram15_left_eq box26369_14_gram15_right_eq box26369_14_gram16_checked box26369_14_gram17_checked

private def box26369_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram14_right.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_14_gram18_run0 : Option (Grid 12) := box26369_14_gram18_run0Rows.map Grid.ofRows
private theorem box26369_14_gram18_run0_eq : (box26369_14_gram14_right.bind (run row26369Orientation.signs 1 0x9072)) = box26369_14_gram18_run0 := by decide +kernel

private theorem box26369_14_gram18_run : box26369_14_gram14_right.bind (run row26369Orientation.signs 1 0x9072) = box26369_14_gram18_run0 :=
  box26369_14_gram18_run0_eq

private def box26369_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram18_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26369_14_gram18_left : Option (Grid 12) := box26369_14_gram18_leftRows.map Grid.ofRows
private theorem box26369_14_gram18_left_eq : splitChild? row26369Orientation.signs box26369_14_gram18_run0 0 0 4 7 (-96485009565134) false = box26369_14_gram18_left := by decide +kernel

private def box26369_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram18_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26369_14_gram18_right : Option (Grid 12) := box26369_14_gram18_rightRows.map Grid.ofRows
private theorem box26369_14_gram18_right_eq : splitChild? row26369Orientation.signs box26369_14_gram18_run0 0 0 4 7 (-96485009565134) true = box26369_14_gram18_right := by decide +kernel

private def box26369_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram18_left.bind (run row26369Orientation.signs 7 0x6097709460949674907476424270))).map Grid.toRows)
private def box26369_14_gram19_run0 : Option (Grid 12) := box26369_14_gram19_run0Rows.map Grid.ofRows
private theorem box26369_14_gram19_run0_eq : (box26369_14_gram18_left.bind (run row26369Orientation.signs 7 0x6097709460949674907476424270)) = box26369_14_gram19_run0 := by decide +kernel

private theorem box26369_14_gram19_run : box26369_14_gram18_left.bind (run row26369Orientation.signs 7 0x6097709460949674907476424270) = box26369_14_gram19_run0 :=
  box26369_14_gram19_run0_eq

def box26369_14_gram19 : Tree 12 := .close 7 0x6097709460949674907476424270
private theorem box26369_14_gram19_checked : box26369_14_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram19_run (by decide +kernel)

private def box26369_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram18_right.bind (run row26369Orientation.signs 6 0x609760949674907476424270))).map Grid.toRows)
private def box26369_14_gram20_run0 : Option (Grid 12) := box26369_14_gram20_run0Rows.map Grid.ofRows
private theorem box26369_14_gram20_run0_eq : (box26369_14_gram18_right.bind (run row26369Orientation.signs 6 0x609760949674907476424270)) = box26369_14_gram20_run0 := by decide +kernel

private theorem box26369_14_gram20_run : box26369_14_gram18_right.bind (run row26369Orientation.signs 6 0x609760949674907476424270) = box26369_14_gram20_run0 :=
  box26369_14_gram20_run0_eq

def box26369_14_gram20 : Tree 12 := .close 6 0x609760949674907476424270
private theorem box26369_14_gram20_checked : box26369_14_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram20_run (by decide +kernel)

def box26369_14_gram18 : Tree 12 := .split 1 0x9072 4 7 (-96485009565134) box26369_14_gram19 box26369_14_gram20
private theorem box26369_14_gram18_checked : box26369_14_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram18_run box26369_14_gram18_left_eq box26369_14_gram18_right_eq box26369_14_gram19_checked box26369_14_gram20_checked

def box26369_14_gram14 : Tree 12 := .split 0 0x0 0 7 (96485009565133) box26369_14_gram15 box26369_14_gram18
private theorem box26369_14_gram14_checked : box26369_14_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram14_run box26369_14_gram14_left_eq box26369_14_gram14_right_eq box26369_14_gram15_checked box26369_14_gram18_checked

private theorem box26369_14_gram21_run : box26369_14_gram13_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram13_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram13_right

private def box26369_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram13_right 0 0 0 7 (96485009565133) false).map Grid.toRows)
private def box26369_14_gram21_left : Option (Grid 12) := box26369_14_gram21_leftRows.map Grid.ofRows
private theorem box26369_14_gram21_left_eq : splitChild? row26369Orientation.signs box26369_14_gram13_right 0 0 0 7 (96485009565133) false = box26369_14_gram21_left := by decide +kernel

private def box26369_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram13_right 0 0 0 7 (96485009565133) true).map Grid.toRows)
private def box26369_14_gram21_right : Option (Grid 12) := box26369_14_gram21_rightRows.map Grid.ofRows
private theorem box26369_14_gram21_right_eq : splitChild? row26369Orientation.signs box26369_14_gram13_right 0 0 0 7 (96485009565133) true = box26369_14_gram21_right := by decide +kernel

private def box26369_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram21_left.bind (run row26369Orientation.signs 29 0xa1954231913073203210827390729230213073203210907292302130321090729230213032109072923021309072927482714270327073407140))).map Grid.toRows)
private def box26369_14_gram22_run0 : Option (Grid 12) := box26369_14_gram22_run0Rows.map Grid.ofRows
private theorem box26369_14_gram22_run0_eq : (box26369_14_gram21_left.bind (run row26369Orientation.signs 29 0xa1954231913073203210827390729230213073203210907292302130321090729230213032109072923021309072927482714270327073407140)) = box26369_14_gram22_run0 := by decide +kernel

private theorem box26369_14_gram22_run : box26369_14_gram21_left.bind (run row26369Orientation.signs 29 0xa1954231913073203210827390729230213073203210907292302130321090729230213032109072923021309072927482714270327073407140) = box26369_14_gram22_run0 :=
  box26369_14_gram22_run0_eq

private def box26369_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram22_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26369_14_gram22_left : Option (Grid 12) := box26369_14_gram22_leftRows.map Grid.ofRows
private theorem box26369_14_gram22_left_eq : splitChild? row26369Orientation.signs box26369_14_gram22_run0 0 0 4 7 (-51347244694185) false = box26369_14_gram22_left := by decide +kernel

private def box26369_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram22_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26369_14_gram22_right : Option (Grid 12) := box26369_14_gram22_rightRows.map Grid.ofRows
private theorem box26369_14_gram22_right_eq : splitChild? row26369Orientation.signs box26369_14_gram22_run0 0 0 4 7 (-51347244694185) true = box26369_14_gram22_right := by decide +kernel

private def box26369_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram22_left.bind (run row26369Orientation.signs 15 0xa2512170714074105297a1877194709492749283827382717541a8217140))).map Grid.toRows)
private def box26369_14_gram23_run0 : Option (Grid 12) := box26369_14_gram23_run0Rows.map Grid.ofRows
private theorem box26369_14_gram23_run0_eq : (box26369_14_gram22_left.bind (run row26369Orientation.signs 15 0xa2512170714074105297a1877194709492749283827382717541a8217140)) = box26369_14_gram23_run0 := by decide +kernel

private theorem box26369_14_gram23_run : box26369_14_gram22_left.bind (run row26369Orientation.signs 15 0xa2512170714074105297a1877194709492749283827382717541a8217140) = box26369_14_gram23_run0 :=
  box26369_14_gram23_run0_eq

def box26369_14_gram23 : Tree 12 := .close 15 0xa2512170714074105297a1877194709492749283827382717541a8217140
private theorem box26369_14_gram23_checked : box26369_14_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram23_run (by decide +kernel)

private def box26369_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram22_right.bind (run row26369Orientation.signs 25 0x71a5a195a982a132a251a3212130a1205297a387a087a376a195927491748273807382717541a82176214270327073407140))).map Grid.toRows)
private def box26369_14_gram24_run0 : Option (Grid 12) := box26369_14_gram24_run0Rows.map Grid.ofRows
private theorem box26369_14_gram24_run0_eq : (box26369_14_gram22_right.bind (run row26369Orientation.signs 25 0x71a5a195a982a132a251a3212130a1205297a387a087a376a195927491748273807382717541a82176214270327073407140)) = box26369_14_gram24_run0 := by decide +kernel

private theorem box26369_14_gram24_run : box26369_14_gram22_right.bind (run row26369Orientation.signs 25 0x71a5a195a982a132a251a3212130a1205297a387a087a376a195927491748273807382717541a82176214270327073407140) = box26369_14_gram24_run0 :=
  box26369_14_gram24_run0_eq

def box26369_14_gram24 : Tree 12 := .close 25 0x71a5a195a982a132a251a3212130a1205297a387a087a376a195927491748273807382717541a82176214270327073407140
private theorem box26369_14_gram24_checked : box26369_14_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram24_run (by decide +kernel)

def box26369_14_gram22 : Tree 12 := .split 29 0xa1954231913073203210827390729230213073203210907292302130321090729230213032109072923021309072927482714270327073407140 4 7 (-51347244694185) box26369_14_gram23 box26369_14_gram24
private theorem box26369_14_gram22_checked : box26369_14_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram22_run box26369_14_gram22_left_eq box26369_14_gram22_right_eq box26369_14_gram23_checked box26369_14_gram24_checked

private def box26369_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram21_right.bind (run row26369Orientation.signs 4 0x3210213032707340))).map Grid.toRows)
private def box26369_14_gram25_run0 : Option (Grid 12) := box26369_14_gram25_run0Rows.map Grid.ofRows
private theorem box26369_14_gram25_run0_eq : (box26369_14_gram21_right.bind (run row26369Orientation.signs 4 0x3210213032707340)) = box26369_14_gram25_run0 := by decide +kernel

private theorem box26369_14_gram25_run : box26369_14_gram21_right.bind (run row26369Orientation.signs 4 0x3210213032707340) = box26369_14_gram25_run0 :=
  box26369_14_gram25_run0_eq

private def box26369_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram25_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26369_14_gram25_left : Option (Grid 12) := box26369_14_gram25_leftRows.map Grid.ofRows
private theorem box26369_14_gram25_left_eq : splitChild? row26369Orientation.signs box26369_14_gram25_run0 0 0 4 7 (-51347244694185) false = box26369_14_gram25_left := by decide +kernel

private def box26369_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram25_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26369_14_gram25_right : Option (Grid 12) := box26369_14_gram25_rightRows.map Grid.ofRows
private theorem box26369_14_gram25_right_eq : splitChild? row26369Orientation.signs box26369_14_gram25_run0 0 0 4 7 (-51347244694185) true = box26369_14_gram25_right := by decide +kernel

private def box26369_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram25_left.bind (run row26369Orientation.signs 18 0x91a5a1828271a970827091409130a087709490749072a876927480737621427073407140))).map Grid.toRows)
private def box26369_14_gram26_run0 : Option (Grid 12) := box26369_14_gram26_run0Rows.map Grid.ofRows
private theorem box26369_14_gram26_run0_eq : (box26369_14_gram25_left.bind (run row26369Orientation.signs 18 0x91a5a1828271a970827091409130a087709490749072a876927480737621427073407140)) = box26369_14_gram26_run0 := by decide +kernel

private theorem box26369_14_gram26_run : box26369_14_gram25_left.bind (run row26369Orientation.signs 18 0x91a5a1828271a970827091409130a087709490749072a876927480737621427073407140) = box26369_14_gram26_run0 :=
  box26369_14_gram26_run0_eq

def box26369_14_gram26 : Tree 12 := .close 18 0x91a5a1828271a970827091409130a087709490749072a876927480737621427073407140
private theorem box26369_14_gram26_checked : box26369_14_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram26_run (by decide +kernel)

private def box26369_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram25_right.bind (run row26369Orientation.signs 32 0x813080a981a790a7a097a08771a5a195a9538043a982a132a951a821a32184708270914091302130a3103210a387a187a087a1958043a98291729072a821847082702130a19592749174807375414270327073407140))).map Grid.toRows)
private def box26369_14_gram27_run0 : Option (Grid 12) := box26369_14_gram27_run0Rows.map Grid.ofRows
private theorem box26369_14_gram27_run0_eq : (box26369_14_gram25_right.bind (run row26369Orientation.signs 32 0x813080a981a790a7a097a08771a5a195a9538043a982a132a951a821a32184708270914091302130a3103210a387a187a087a1958043a98291729072a821847082702130a19592749174807375414270327073407140)) = box26369_14_gram27_run0 := by decide +kernel

private def box26369_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram27_run0.bind (run row26369Orientation.signs 11 0x813080a981a790a7a097a08771a5a195a9538043a982))).map Grid.toRows)
private def box26369_14_gram27_run32 : Option (Grid 12) := box26369_14_gram27_run32Rows.map Grid.ofRows
private theorem box26369_14_gram27_run32_eq : (box26369_14_gram27_run0.bind (run row26369Orientation.signs 11 0x813080a981a790a7a097a08771a5a195a9538043a982)) = box26369_14_gram27_run32 := by decide +kernel

private theorem box26369_14_gram27_run : box26369_14_gram25_right.bind (run row26369Orientation.signs 43 0x813080a981a790a7a097a08771a5a195a9538043a982a132a951a821a32184708270914091302130a3103210a387a187a087a1958043a98291729072a821847082702130a19592749174807375414270327073407140) = box26369_14_gram27_run32 :=
  run_from_eq row26369Orientation.signs 32 11 0x813080a981a790a7a097a08771a5a195a9538043a982a132a951a821a32184708270914091302130a3103210a387a187a087a1958043a98291729072a821847082702130a19592749174807375414270327073407140 box26369_14_gram27_run0_eq (box26369_14_gram27_run32_eq)

def box26369_14_gram27 : Tree 12 := .close 43 0x813080a981a790a7a097a08771a5a195a9538043a982a132a951a821a32184708270914091302130a3103210a387a187a087a1958043a98291729072a821847082702130a19592749174807375414270327073407140
private theorem box26369_14_gram27_checked : box26369_14_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram27_run (by decide +kernel)

def box26369_14_gram25 : Tree 12 := .split 4 0x3210213032707340 4 7 (-51347244694185) box26369_14_gram26 box26369_14_gram27
private theorem box26369_14_gram25_checked : box26369_14_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram25_run box26369_14_gram25_left_eq box26369_14_gram25_right_eq box26369_14_gram26_checked box26369_14_gram27_checked

def box26369_14_gram21 : Tree 12 := .split 0 0x0 0 7 (96485009565133) box26369_14_gram22 box26369_14_gram25
private theorem box26369_14_gram21_checked : box26369_14_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram21_run box26369_14_gram21_left_eq box26369_14_gram21_right_eq box26369_14_gram22_checked box26369_14_gram25_checked

def box26369_14_gram13 : Tree 12 := .split 1 0x7130 4 7 (-73916127129659) box26369_14_gram14 box26369_14_gram21
private theorem box26369_14_gram13_checked : box26369_14_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram13_run box26369_14_gram13_left_eq box26369_14_gram13_right_eq box26369_14_gram14_checked box26369_14_gram21_checked

def box26369_14_gram9 : Tree 12 := .split 0 0x0 0 7 (73916127129659) box26369_14_gram10 box26369_14_gram13
private theorem box26369_14_gram9_checked : box26369_14_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram9_run box26369_14_gram9_left_eq box26369_14_gram9_right_eq box26369_14_gram10_checked box26369_14_gram13_checked

def box26369_14_gram1 : Tree 12 := .split 1 0x7340 4 7 (-119053892000608) box26369_14_gram2 box26369_14_gram9
theorem box26369_14_gram1_checked : box26369_14_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram1_run box26369_14_gram1_left_eq box26369_14_gram1_right_eq box26369_14_gram2_checked box26369_14_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
