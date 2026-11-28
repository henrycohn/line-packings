module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box5091_8_start : Option (Grid 12) := box5091_8_startRows.map Grid.ofRows
private theorem box5091_8_start_eq : (some (angleStart row5091Pattern row5091Cuts (206743370393976, 207112806300908))) = box5091_8_start := by decide +kernel

private def box5091_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_start.bind (run row5091Orientation.signs 8 0x32612130321065b23261403121303210b5a9516343812130))).map Grid.toRows)
private def box5091_8_gram0_run0 : Option (Grid 12) := box5091_8_gram0_run0Rows.map Grid.ofRows
private theorem box5091_8_gram0_run0_eq : (box5091_8_start.bind (run row5091Orientation.signs 8 0x32612130321065b23261403121303210b5a9516343812130)) = box5091_8_gram0_run0 := by decide +kernel

private def box5091_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram0_run0.bind (run row5091Orientation.signs 4 0x32612130321065b2))).map Grid.toRows)
private def box5091_8_gram0_run8 : Option (Grid 12) := box5091_8_gram0_run8Rows.map Grid.ofRows
private theorem box5091_8_gram0_run8_eq : (box5091_8_gram0_run0.bind (run row5091Orientation.signs 4 0x32612130321065b2)) = box5091_8_gram0_run8 := by decide +kernel

private theorem box5091_8_gram0_run : box5091_8_start.bind (run row5091Orientation.signs 12 0x32612130321065b23261403121303210b5a9516343812130) = box5091_8_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x32612130321065b23261403121303210b5a9516343812130 box5091_8_gram0_run0_eq (box5091_8_gram0_run8_eq)

private def box5091_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram0_run8 0 0 6 7 (116519509232003) false).map Grid.toRows)
private def box5091_8_gram0_left : Option (Grid 12) := box5091_8_gram0_leftRows.map Grid.ofRows
private theorem box5091_8_gram0_left_eq : splitChild? row5091Orientation.signs box5091_8_gram0_run8 0 0 6 7 (116519509232003) false = box5091_8_gram0_left := by decide +kernel

private def box5091_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram0_run8 0 0 6 7 (116519509232003) true).map Grid.toRows)
private def box5091_8_gram0_right : Option (Grid 12) := box5091_8_gram0_rightRows.map Grid.ofRows
private theorem box5091_8_gram0_right_eq : splitChild? row5091Orientation.signs box5091_8_gram0_run8 0 0 6 7 (116519509232003) true = box5091_8_gram0_right := by decide +kernel

private def box5091_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram0_left.bind (run row5091Orientation.signs 4 0x6032321021303210))).map Grid.toRows)
private def box5091_8_gram1_run0 : Option (Grid 12) := box5091_8_gram1_run0Rows.map Grid.ofRows
private theorem box5091_8_gram1_run0_eq : (box5091_8_gram0_left.bind (run row5091Orientation.signs 4 0x6032321021303210)) = box5091_8_gram1_run0 := by decide +kernel

private theorem box5091_8_gram1_run : box5091_8_gram0_left.bind (run row5091Orientation.signs 4 0x6032321021303210) = box5091_8_gram1_run0 :=
  box5091_8_gram1_run0_eq

private def box5091_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram1_run0 0 0 5 6 (104340977294766) false).map Grid.toRows)
private def box5091_8_gram1_left : Option (Grid 12) := box5091_8_gram1_leftRows.map Grid.ofRows
private theorem box5091_8_gram1_left_eq : splitChild? row5091Orientation.signs box5091_8_gram1_run0 0 0 5 6 (104340977294766) false = box5091_8_gram1_left := by decide +kernel

private def box5091_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram1_run0 0 0 5 6 (104340977294766) true).map Grid.toRows)
private def box5091_8_gram1_right : Option (Grid 12) := box5091_8_gram1_rightRows.map Grid.ofRows
private theorem box5091_8_gram1_right_eq : splitChild? row5091Orientation.signs box5091_8_gram1_run0 0 0 5 6 (104340977294766) true = box5091_8_gram1_right := by decide +kernel

private theorem box5091_8_gram2_run : box5091_8_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_8_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_8_gram1_left

private def box5091_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram1_left 0 0 6 7 (71536874414962) false).map Grid.toRows)
private def box5091_8_gram2_left : Option (Grid 12) := box5091_8_gram2_leftRows.map Grid.ofRows
private theorem box5091_8_gram2_left_eq : splitChild? row5091Orientation.signs box5091_8_gram1_left 0 0 6 7 (71536874414962) false = box5091_8_gram2_left := by decide +kernel

private def box5091_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram1_left 0 0 6 7 (71536874414962) true).map Grid.toRows)
private def box5091_8_gram2_right : Option (Grid 12) := box5091_8_gram2_rightRows.map Grid.ofRows
private theorem box5091_8_gram2_right_eq : splitChild? row5091Orientation.signs box5091_8_gram1_left 0 0 6 7 (71536874414962) true = box5091_8_gram2_right := by decide +kernel

private def box5091_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram2_left.bind (run row5091Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5091_8_gram3_run0 : Option (Grid 12) := box5091_8_gram3_run0Rows.map Grid.ofRows
private theorem box5091_8_gram3_run0_eq : (box5091_8_gram2_left.bind (run row5091Orientation.signs 2 0x20636072)) = box5091_8_gram3_run0 := by decide +kernel

private theorem box5091_8_gram3_run : box5091_8_gram2_left.bind (run row5091Orientation.signs 2 0x20636072) = box5091_8_gram3_run0 :=
  box5091_8_gram3_run0_eq

def box5091_8_gram3 : Tree 12 := .close 2 0x20636072
private theorem box5091_8_gram3_checked : box5091_8_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_8_gram3_run (by decide +kernel)

private def box5091_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram2_right.bind (run row5091Orientation.signs 8 0x2130321021303210213032b7a387b376))).map Grid.toRows)
private def box5091_8_gram4_run0 : Option (Grid 12) := box5091_8_gram4_run0Rows.map Grid.ofRows
private theorem box5091_8_gram4_run0_eq : (box5091_8_gram2_right.bind (run row5091Orientation.signs 8 0x2130321021303210213032b7a387b376)) = box5091_8_gram4_run0 := by decide +kernel

private theorem box5091_8_gram4_run : box5091_8_gram2_right.bind (run row5091Orientation.signs 8 0x2130321021303210213032b7a387b376) = box5091_8_gram4_run0 :=
  box5091_8_gram4_run0_eq

private def box5091_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram4_run0 0 0 5 6 (63286005846429) false).map Grid.toRows)
private def box5091_8_gram4_left : Option (Grid 12) := box5091_8_gram4_leftRows.map Grid.ofRows
private theorem box5091_8_gram4_left_eq : splitChild? row5091Orientation.signs box5091_8_gram4_run0 0 0 5 6 (63286005846429) false = box5091_8_gram4_left := by decide +kernel

private def box5091_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram4_run0 0 0 5 6 (63286005846429) true).map Grid.toRows)
private def box5091_8_gram4_right : Option (Grid 12) := box5091_8_gram4_rightRows.map Grid.ofRows
private theorem box5091_8_gram4_right_eq : splitChild? row5091Orientation.signs box5091_8_gram4_run0 0 0 5 6 (63286005846429) true = box5091_8_gram4_right := by decide +kernel

private theorem box5091_8_gram5_run : box5091_8_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_8_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_8_gram4_left

private def box5091_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram4_left 0 0 6 7 (94028191823482) false).map Grid.toRows)
private def box5091_8_gram5_left : Option (Grid 12) := box5091_8_gram5_leftRows.map Grid.ofRows
private theorem box5091_8_gram5_left_eq : splitChild? row5091Orientation.signs box5091_8_gram4_left 0 0 6 7 (94028191823482) false = box5091_8_gram5_left := by decide +kernel

private def box5091_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram4_left 0 0 6 7 (94028191823482) true).map Grid.toRows)
private def box5091_8_gram5_right : Option (Grid 12) := box5091_8_gram5_rightRows.map Grid.ofRows
private theorem box5091_8_gram5_right_eq : splitChild? row5091Orientation.signs box5091_8_gram4_left 0 0 6 7 (94028191823482) true = box5091_8_gram5_right := by decide +kernel

private def box5091_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram5_left.bind (run row5091Orientation.signs 7 0x217371622130612032b7b3766072))).map Grid.toRows)
private def box5091_8_gram6_run0 : Option (Grid 12) := box5091_8_gram6_run0Rows.map Grid.ofRows
private theorem box5091_8_gram6_run0_eq : (box5091_8_gram5_left.bind (run row5091Orientation.signs 7 0x217371622130612032b7b3766072)) = box5091_8_gram6_run0 := by decide +kernel

private theorem box5091_8_gram6_run : box5091_8_gram5_left.bind (run row5091Orientation.signs 7 0x217371622130612032b7b3766072) = box5091_8_gram6_run0 :=
  box5091_8_gram6_run0_eq

def box5091_8_gram6 : Tree 12 := .close 7 0x217371622130612032b7b3766072
private theorem box5091_8_gram6_checked : box5091_8_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_8_gram6_run (by decide +kernel)

private def box5091_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram5_right.bind (run row5091Orientation.signs 8 0x3210217661736172763271322130321032767263213032b7b376))).map Grid.toRows)
private def box5091_8_gram7_run0 : Option (Grid 12) := box5091_8_gram7_run0Rows.map Grid.ofRows
private theorem box5091_8_gram7_run0_eq : (box5091_8_gram5_right.bind (run row5091Orientation.signs 8 0x3210217661736172763271322130321032767263213032b7b376)) = box5091_8_gram7_run0 := by decide +kernel

private def box5091_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram7_run0.bind (run row5091Orientation.signs 5 0x32102176617361727632))).map Grid.toRows)
private def box5091_8_gram7_run8 : Option (Grid 12) := box5091_8_gram7_run8Rows.map Grid.ofRows
private theorem box5091_8_gram7_run8_eq : (box5091_8_gram7_run0.bind (run row5091Orientation.signs 5 0x32102176617361727632)) = box5091_8_gram7_run8 := by decide +kernel

private theorem box5091_8_gram7_run : box5091_8_gram5_right.bind (run row5091Orientation.signs 13 0x3210217661736172763271322130321032767263213032b7b376) = box5091_8_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 5 0x3210217661736172763271322130321032767263213032b7b376 box5091_8_gram7_run0_eq (box5091_8_gram7_run8_eq)

def box5091_8_gram7 : Tree 12 := .close 13 0x3210217661736172763271322130321032767263213032b7b376
private theorem box5091_8_gram7_checked : box5091_8_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box5091_8_gram7_run (by decide +kernel)

def box5091_8_gram5 : Tree 12 := .split 0 0x0 6 7 (94028191823482) box5091_8_gram6 box5091_8_gram7
private theorem box5091_8_gram5_checked : box5091_8_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_8_gram5_run box5091_8_gram5_left_eq box5091_8_gram5_right_eq box5091_8_gram6_checked box5091_8_gram7_checked

private def box5091_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram4_right.bind (run row5091Orientation.signs 6 0xb3a5a375b573b56353415162))).map Grid.toRows)
private def box5091_8_gram8_run0 : Option (Grid 12) := box5091_8_gram8_run0Rows.map Grid.ofRows
private theorem box5091_8_gram8_run0_eq : (box5091_8_gram4_right.bind (run row5091Orientation.signs 6 0xb3a5a375b573b56353415162)) = box5091_8_gram8_run0 := by decide +kernel

private theorem box5091_8_gram8_run : box5091_8_gram4_right.bind (run row5091Orientation.signs 6 0xb3a5a375b573b56353415162) = box5091_8_gram8_run0 :=
  box5091_8_gram8_run0_eq

def box5091_8_gram8 : Tree 12 := .close 6 0xb3a5a375b573b56353415162
private theorem box5091_8_gram8_checked : box5091_8_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_8_gram8_run (by decide +kernel)

def box5091_8_gram4 : Tree 12 := .split 8 0x2130321021303210213032b7a387b376 5 6 (63286005846429) box5091_8_gram5 box5091_8_gram8
private theorem box5091_8_gram4_checked : box5091_8_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_8_gram4_run box5091_8_gram4_left_eq box5091_8_gram4_right_eq box5091_8_gram5_checked box5091_8_gram8_checked

def box5091_8_gram2 : Tree 12 := .split 0 0x0 6 7 (71536874414962) box5091_8_gram3 box5091_8_gram4
private theorem box5091_8_gram2_checked : box5091_8_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_8_gram2_run box5091_8_gram2_left_eq box5091_8_gram2_right_eq box5091_8_gram3_checked box5091_8_gram4_checked

private def box5091_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052))).map Grid.toRows)
private def box5091_8_gram9_run0 : Option (Grid 12) := box5091_8_gram9_run0Rows.map Grid.ofRows
private theorem box5091_8_gram9_run0_eq : (box5091_8_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052)) = box5091_8_gram9_run0 := by decide +kernel

private def box5091_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram9_run0.bind (run row5091Orientation.signs 4 0x2041423140314350))).map Grid.toRows)
private def box5091_8_gram9_run8 : Option (Grid 12) := box5091_8_gram9_run8Rows.map Grid.ofRows
private theorem box5091_8_gram9_run8_eq : (box5091_8_gram9_run0.bind (run row5091Orientation.signs 4 0x2041423140314350)) = box5091_8_gram9_run8 := by decide +kernel

private theorem box5091_8_gram9_run : box5091_8_gram1_right.bind (run row5091Orientation.signs 12 0x204142314031435042502130541032b7b365516250626052) = box5091_8_gram9_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x204142314031435042502130541032b7b365516250626052 box5091_8_gram9_run0_eq (box5091_8_gram9_run8_eq)

def box5091_8_gram9 : Tree 12 := .close 12 0x204142314031435042502130541032b7b365516250626052
private theorem box5091_8_gram9_checked : box5091_8_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_8_gram9_run (by decide +kernel)

def box5091_8_gram1 : Tree 12 := .split 4 0x6032321021303210 5 6 (104340977294766) box5091_8_gram2 box5091_8_gram9
private theorem box5091_8_gram1_checked : box5091_8_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_8_gram1_run box5091_8_gram1_left_eq box5091_8_gram1_right_eq box5091_8_gram2_checked box5091_8_gram9_checked

private def box5091_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram0_right.bind (run row5091Orientation.signs 8 0x321021303210603232612130321032612130321032612130321085a78576827676a565728762326121303210))).map Grid.toRows)
private def box5091_8_gram10_run0 : Option (Grid 12) := box5091_8_gram10_run0Rows.map Grid.ofRows
private theorem box5091_8_gram10_run0_eq : (box5091_8_gram0_right.bind (run row5091Orientation.signs 8 0x321021303210603232612130321032612130321032612130321085a78576827676a565728762326121303210)) = box5091_8_gram10_run0 := by decide +kernel

private def box5091_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram10_run0.bind (run row5091Orientation.signs 8 0x321021303210603232612130321032612130321032612130321085a7))).map Grid.toRows)
private def box5091_8_gram10_run8 : Option (Grid 12) := box5091_8_gram10_run8Rows.map Grid.ofRows
private theorem box5091_8_gram10_run8_eq : (box5091_8_gram10_run0.bind (run row5091Orientation.signs 8 0x321021303210603232612130321032612130321032612130321085a7)) = box5091_8_gram10_run8 := by decide +kernel

private def box5091_8_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram10_run8.bind (run row5091Orientation.signs 6 0x321021303210603232612130))).map Grid.toRows)
private def box5091_8_gram10_run16 : Option (Grid 12) := box5091_8_gram10_run16Rows.map Grid.ofRows
private theorem box5091_8_gram10_run16_eq : (box5091_8_gram10_run8.bind (run row5091Orientation.signs 6 0x321021303210603232612130)) = box5091_8_gram10_run16 := by decide +kernel

private theorem box5091_8_gram10_run : box5091_8_gram0_right.bind (run row5091Orientation.signs 22 0x321021303210603232612130321032612130321032612130321085a78576827676a565728762326121303210) = box5091_8_gram10_run16 :=
  run_from_eq row5091Orientation.signs 8 14 0x321021303210603232612130321032612130321032612130321085a78576827676a565728762326121303210 box5091_8_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 6 0x321021303210603232612130321032612130321032612130321085a7 box5091_8_gram10_run8_eq (box5091_8_gram10_run16_eq))

private def box5091_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram10_run16 0 0 5 6 (77212848933826) false).map Grid.toRows)
private def box5091_8_gram10_left : Option (Grid 12) := box5091_8_gram10_leftRows.map Grid.ofRows
private theorem box5091_8_gram10_left_eq : splitChild? row5091Orientation.signs box5091_8_gram10_run16 0 0 5 6 (77212848933826) false = box5091_8_gram10_left := by decide +kernel

private def box5091_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram10_run16 0 0 5 6 (77212848933826) true).map Grid.toRows)
private def box5091_8_gram10_right : Option (Grid 12) := box5091_8_gram10_rightRows.map Grid.ofRows
private theorem box5091_8_gram10_right_eq : splitChild? row5091Orientation.signs box5091_8_gram10_run16 0 0 5 6 (77212848933826) true = box5091_8_gram10_right := by decide +kernel

private def box5091_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram10_left.bind (run row5091Orientation.signs 3 0x76a5a6755063))).map Grid.toRows)
private def box5091_8_gram11_run0 : Option (Grid 12) := box5091_8_gram11_run0Rows.map Grid.ofRows
private theorem box5091_8_gram11_run0_eq : (box5091_8_gram10_left.bind (run row5091Orientation.signs 3 0x76a5a6755063)) = box5091_8_gram11_run0 := by decide +kernel

private theorem box5091_8_gram11_run : box5091_8_gram10_left.bind (run row5091Orientation.signs 3 0x76a5a6755063) = box5091_8_gram11_run0 :=
  box5091_8_gram11_run0_eq

private def box5091_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram11_run0 0 0 6 7 (144296709919343) false).map Grid.toRows)
private def box5091_8_gram11_left : Option (Grid 12) := box5091_8_gram11_leftRows.map Grid.ofRows
private theorem box5091_8_gram11_left_eq : splitChild? row5091Orientation.signs box5091_8_gram11_run0 0 0 6 7 (144296709919343) false = box5091_8_gram11_left := by decide +kernel

private def box5091_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram11_run0 0 0 6 7 (144296709919343) true).map Grid.toRows)
private def box5091_8_gram11_right : Option (Grid 12) := box5091_8_gram11_rightRows.map Grid.ofRows
private theorem box5091_8_gram11_right_eq : splitChild? row5091Orientation.signs box5091_8_gram11_run0 0 0 6 7 (144296709919343) true = box5091_8_gram11_right := by decide +kernel

private def box5091_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram11_left.bind (run row5091Orientation.signs 6 0xa2b3b83293b7a387b3768276))).map Grid.toRows)
private def box5091_8_gram12_run0 : Option (Grid 12) := box5091_8_gram12_run0Rows.map Grid.ofRows
private theorem box5091_8_gram12_run0_eq : (box5091_8_gram11_left.bind (run row5091Orientation.signs 6 0xa2b3b83293b7a387b3768276)) = box5091_8_gram12_run0 := by decide +kernel

private theorem box5091_8_gram12_run : box5091_8_gram11_left.bind (run row5091Orientation.signs 6 0xa2b3b83293b7a387b3768276) = box5091_8_gram12_run0 :=
  box5091_8_gram12_run0_eq

private def box5091_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram12_run0 0 0 5 6 (49721941665959) false).map Grid.toRows)
private def box5091_8_gram12_left : Option (Grid 12) := box5091_8_gram12_leftRows.map Grid.ofRows
private theorem box5091_8_gram12_left_eq : splitChild? row5091Orientation.signs box5091_8_gram12_run0 0 0 5 6 (49721941665959) false = box5091_8_gram12_left := by decide +kernel

private def box5091_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram12_run0 0 0 5 6 (49721941665959) true).map Grid.toRows)
private def box5091_8_gram12_right : Option (Grid 12) := box5091_8_gram12_rightRows.map Grid.ofRows
private theorem box5091_8_gram12_right_eq : splitChild? row5091Orientation.signs box5091_8_gram12_run0 0 0 5 6 (49721941665959) true = box5091_8_gram12_right := by decide +kernel

private def box5091_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram12_left.bind (run row5091Orientation.signs 4 0xb5a3a365a6759365))).map Grid.toRows)
private def box5091_8_gram13_run0 : Option (Grid 12) := box5091_8_gram13_run0Rows.map Grid.ofRows
private theorem box5091_8_gram13_run0_eq : (box5091_8_gram12_left.bind (run row5091Orientation.signs 4 0xb5a3a365a6759365)) = box5091_8_gram13_run0 := by decide +kernel

private theorem box5091_8_gram13_run : box5091_8_gram12_left.bind (run row5091Orientation.signs 4 0xb5a3a365a6759365) = box5091_8_gram13_run0 :=
  box5091_8_gram13_run0_eq

private def box5091_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram13_run0 0 0 6 7 (130408109575673) false).map Grid.toRows)
private def box5091_8_gram13_left : Option (Grid 12) := box5091_8_gram13_leftRows.map Grid.ofRows
private theorem box5091_8_gram13_left_eq : splitChild? row5091Orientation.signs box5091_8_gram13_run0 0 0 6 7 (130408109575673) false = box5091_8_gram13_left := by decide +kernel

private def box5091_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_8_gram13_run0 0 0 6 7 (130408109575673) true).map Grid.toRows)
private def box5091_8_gram13_right : Option (Grid 12) := box5091_8_gram13_rightRows.map Grid.ofRows
private theorem box5091_8_gram13_right_eq : splitChild? row5091Orientation.signs box5091_8_gram13_run0 0 0 6 7 (130408109575673) true = box5091_8_gram13_right := by decide +kernel

private def box5091_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram13_left.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b785a787b683b6b286b876b576b3768276))).map Grid.toRows)
private def box5091_8_gram14_run0 : Option (Grid 12) := box5091_8_gram14_run0Rows.map Grid.ofRows
private theorem box5091_8_gram14_run0_eq : (box5091_8_gram13_left.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b785a787b683b6b286b876b576b3768276)) = box5091_8_gram14_run0 := by decide +kernel

private def box5091_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run0.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b7))).map Grid.toRows)
private def box5091_8_gram14_run8 : Option (Grid 12) := box5091_8_gram14_run8Rows.map Grid.ofRows
private theorem box5091_8_gram14_run8_eq : (box5091_8_gram14_run0.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b7)) = box5091_8_gram14_run8 := by decide +kernel

private def box5091_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run8.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063))).map Grid.toRows)
private def box5091_8_gram14_run16 : Option (Grid 12) := box5091_8_gram14_run16Rows.map Grid.ofRows
private theorem box5091_8_gram14_run16_eq : (box5091_8_gram14_run8.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063)) = box5091_8_gram14_run16 := by decide +kernel

private def box5091_8_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run16.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba))).map Grid.toRows)
private def box5091_8_gram14_run24 : Option (Grid 12) := box5091_8_gram14_run24Rows.map Grid.ofRows
private theorem box5091_8_gram14_run24_eq : (box5091_8_gram14_run16.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba)) = box5091_8_gram14_run24 := by decide +kernel

private def box5091_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run24.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352))).map Grid.toRows)
private def box5091_8_gram14_run32 : Option (Grid 12) := box5091_8_gram14_run32Rows.map Grid.ofRows
private theorem box5091_8_gram14_run32_eq : (box5091_8_gram14_run24.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352)) = box5091_8_gram14_run32 := by decide +kernel

private def box5091_8_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run32.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7))).map Grid.toRows)
private def box5091_8_gram14_run40 : Option (Grid 12) := box5091_8_gram14_run40Rows.map Grid.ofRows
private theorem box5091_8_gram14_run40_eq : (box5091_8_gram14_run32.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7)) = box5091_8_gram14_run40 := by decide +kernel

private def box5091_8_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run40.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b832))).map Grid.toRows)
private def box5091_8_gram14_run48 : Option (Grid 12) := box5091_8_gram14_run48Rows.map Grid.ofRows
private theorem box5091_8_gram14_run48_eq : (box5091_8_gram14_run40.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b832)) = box5091_8_gram14_run48 := by decide +kernel

private def box5091_8_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run48.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286))).map Grid.toRows)
private def box5091_8_gram14_run56 : Option (Grid 12) := box5091_8_gram14_run56Rows.map Grid.ofRows
private theorem box5091_8_gram14_run56_eq : (box5091_8_gram14_run48.bind (run row5091Orientation.signs 8 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286)) = box5091_8_gram14_run56 := by decide +kernel

private def box5091_8_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram14_run56.bind (run row5091Orientation.signs 7 0xb052b0325032b591b29192513251))).map Grid.toRows)
private def box5091_8_gram14_run64 : Option (Grid 12) := box5091_8_gram14_run64Rows.map Grid.ofRows
private theorem box5091_8_gram14_run64_eq : (box5091_8_gram14_run56.bind (run row5091Orientation.signs 7 0xb052b0325032b591b29192513251)) = box5091_8_gram14_run64 := by decide +kernel

private theorem box5091_8_gram14_run : box5091_8_gram13_left.bind (run row5091Orientation.signs 71 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b785a787b683b6b286b876b576b3768276) = box5091_8_gram14_run64 :=
  run_from_eq row5091Orientation.signs 8 63 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b785a787b683b6b286b876b576b3768276 box5091_8_gram14_run0_eq (run_from_eq row5091Orientation.signs 8 55 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b7 box5091_8_gram14_run8_eq (run_from_eq row5091Orientation.signs 8 47 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063 box5091_8_gram14_run16_eq (run_from_eq row5091Orientation.signs 8 39 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba box5091_8_gram14_run24_eq (run_from_eq row5091Orientation.signs 8 31 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352 box5091_8_gram14_run32_eq (run_from_eq row5091Orientation.signs 8 23 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7 box5091_8_gram14_run40_eq (run_from_eq row5091Orientation.signs 8 15 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b832 box5091_8_gram14_run48_eq (run_from_eq row5091Orientation.signs 8 7 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286 box5091_8_gram14_run56_eq (box5091_8_gram14_run64_eq))))))))

def box5091_8_gram14 : Tree 12 := .close 71 0xb052b0325032b591b29192513251923150212130321093ba51b932b7b286b1959184516398538162a3526152b8328532b132913251322130321093ba32b7a38783b6b2868765617392538253a352b83285327132713021305120321093ba32b785a7a38787b683b6b286b563b063706350638253b8322130a3b753b732b785a787b683b6b286b876b576b3768276
private theorem box5091_8_gram14_checked : box5091_8_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box5091_8_gram14_run (by decide +kernel)

private def box5091_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram13_right.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6b286b8768576b3768276a67574657063))).map Grid.toRows)
private def box5091_8_gram15_run0 : Option (Grid 12) := box5091_8_gram15_run0Rows.map Grid.ofRows
private theorem box5091_8_gram15_run0_eq : (box5091_8_gram13_right.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6b286b8768576b3768276a67574657063)) = box5091_8_gram15_run0 := by decide +kernel

private def box5091_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram15_run0.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6))).map Grid.toRows)
private def box5091_8_gram15_run8 : Option (Grid 12) := box5091_8_gram15_run8Rows.map Grid.ofRows
private theorem box5091_8_gram15_run8_eq : (box5091_8_gram15_run0.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6)) = box5091_8_gram15_run8 := by decide +kernel

private def box5091_8_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram15_run8.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365))).map Grid.toRows)
private def box5091_8_gram15_run16 : Option (Grid 12) := box5091_8_gram15_run16Rows.map Grid.ofRows
private theorem box5091_8_gram15_run16_eq : (box5091_8_gram15_run8.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365)) = box5091_8_gram15_run16 := by decide +kernel

private def box5091_8_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram15_run16.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a8))).map Grid.toRows)
private def box5091_8_gram15_run24 : Option (Grid 12) := box5091_8_gram15_run24Rows.map Grid.ofRows
private theorem box5091_8_gram15_run24_eq : (box5091_8_gram15_run16.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a8)) = box5091_8_gram15_run24 := by decide +kernel

private def box5091_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram15_run24.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b6))).map Grid.toRows)
private def box5091_8_gram15_run32 : Option (Grid 12) := box5091_8_gram15_run32Rows.map Grid.ofRows
private theorem box5091_8_gram15_run32_eq : (box5091_8_gram15_run24.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b6)) = box5091_8_gram15_run32 := by decide +kernel

private def box5091_8_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram15_run32.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031))).map Grid.toRows)
private def box5091_8_gram15_run40 : Option (Grid 12) := box5091_8_gram15_run40Rows.map Grid.ofRows
private theorem box5091_8_gram15_run40_eq : (box5091_8_gram15_run32.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483984383728072873285324031)) = box5091_8_gram15_run40 := by decide +kernel

private def box5091_8_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram15_run40.bind (run row5091Orientation.signs 5 0x40877495978554939783))).map Grid.toRows)
private def box5091_8_gram15_run48 : Option (Grid 12) := box5091_8_gram15_run48Rows.map Grid.ofRows
private theorem box5091_8_gram15_run48_eq : (box5091_8_gram15_run40.bind (run row5091Orientation.signs 5 0x40877495978554939783)) = box5091_8_gram15_run48 := by decide +kernel

private theorem box5091_8_gram15_run : box5091_8_gram13_right.bind (run row5091Orientation.signs 53 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6b286b8768576b3768276a67574657063) = box5091_8_gram15_run48 :=
  run_from_eq row5091Orientation.signs 8 45 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6b286b8768576b3768276a67574657063 box5091_8_gram15_run0_eq (run_from_eq row5091Orientation.signs 8 37 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6 box5091_8_gram15_run8_eq (run_from_eq row5091Orientation.signs 8 29 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365 box5091_8_gram15_run16_eq (run_from_eq row5091Orientation.signs 8 21 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a8 box5091_8_gram15_run24_eq (run_from_eq row5091Orientation.signs 8 13 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b6 box5091_8_gram15_run32_eq (run_from_eq row5091Orientation.signs 8 5 0x4087749597855493978374835483984383728072873285324031 box5091_8_gram15_run40_eq (box5091_8_gram15_run48_eq))))))

def box5091_8_gram15 : Tree 12 := .close 53 0x4087749597855493978374835483984383728072873285324031432142702130321053a7428787b683b632b6b286a365b8322130321093ba42a885a753a7a38787b632b6b28672a5a365a265a2b3a4837483b832213083b632b6b286b8768576b3768276a67574657063
private theorem box5091_8_gram15_checked : box5091_8_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box5091_8_gram15_run (by decide +kernel)

def box5091_8_gram13 : Tree 12 := .split 4 0xb5a3a365a6759365 6 7 (130408109575673) box5091_8_gram14 box5091_8_gram15
private theorem box5091_8_gram13_checked : box5091_8_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box5091_8_gram13_run box5091_8_gram13_left_eq box5091_8_gram13_right_eq box5091_8_gram14_checked box5091_8_gram15_checked

private def box5091_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram12_right.bind (run row5091Orientation.signs 8 0xa075a0737063506360535062a0526032a38732a58765a26560535062))).map Grid.toRows)
private def box5091_8_gram16_run0 : Option (Grid 12) := box5091_8_gram16_run0Rows.map Grid.ofRows
private theorem box5091_8_gram16_run0_eq : (box5091_8_gram12_right.bind (run row5091Orientation.signs 8 0xa075a0737063506360535062a0526032a38732a58765a26560535062)) = box5091_8_gram16_run0 := by decide +kernel

private def box5091_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram16_run0.bind (run row5091Orientation.signs 6 0xa075a0737063506360535062))).map Grid.toRows)
private def box5091_8_gram16_run8 : Option (Grid 12) := box5091_8_gram16_run8Rows.map Grid.ofRows
private theorem box5091_8_gram16_run8_eq : (box5091_8_gram16_run0.bind (run row5091Orientation.signs 6 0xa075a0737063506360535062)) = box5091_8_gram16_run8 := by decide +kernel

private theorem box5091_8_gram16_run : box5091_8_gram12_right.bind (run row5091Orientation.signs 14 0xa075a0737063506360535062a0526032a38732a58765a26560535062) = box5091_8_gram16_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0xa075a0737063506360535062a0526032a38732a58765a26560535062 box5091_8_gram16_run0_eq (box5091_8_gram16_run8_eq)

def box5091_8_gram16 : Tree 12 := .close 14 0xa075a0737063506360535062a0526032a38732a58765a26560535062
private theorem box5091_8_gram16_checked : box5091_8_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box5091_8_gram16_run (by decide +kernel)

def box5091_8_gram12 : Tree 12 := .split 6 0xa2b3b83293b7a387b3768276 5 6 (49721941665959) box5091_8_gram13 box5091_8_gram16
private theorem box5091_8_gram12_checked : box5091_8_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box5091_8_gram12_run box5091_8_gram12_left_eq box5091_8_gram12_right_eq box5091_8_gram13_checked box5091_8_gram16_checked

private def box5091_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram11_right.bind (run row5091Orientation.signs 8 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b785a7a38732b68576b376a27682768762))).map Grid.toRows)
private def box5091_8_gram17_run0 : Option (Grid 12) := box5091_8_gram17_run0Rows.map Grid.ofRows
private theorem box5091_8_gram17_run0_eq : (box5091_8_gram11_right.bind (run row5091Orientation.signs 8 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b785a7a38732b68576b376a27682768762)) = box5091_8_gram17_run0 := by decide +kernel

private def box5091_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram17_run0.bind (run row5091Orientation.signs 8 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b7))).map Grid.toRows)
private def box5091_8_gram17_run8 : Option (Grid 12) := box5091_8_gram17_run8Rows.map Grid.ofRows
private theorem box5091_8_gram17_run8_eq : (box5091_8_gram17_run0.bind (run row5091Orientation.signs 8 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b7)) = box5091_8_gram17_run8 := by decide +kernel

private def box5091_8_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram17_run8.bind (run row5091Orientation.signs 8 0x3120328787a572a5a285a275728383728352))).map Grid.toRows)
private def box5091_8_gram17_run16 : Option (Grid 12) := box5091_8_gram17_run16Rows.map Grid.ofRows
private theorem box5091_8_gram17_run16_eq : (box5091_8_gram17_run8.bind (run row5091Orientation.signs 8 0x3120328787a572a5a285a275728383728352)) = box5091_8_gram17_run16 := by decide +kernel

private def box5091_8_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram17_run16.bind (run row5091Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5091_8_gram17_run24 : Option (Grid 12) := box5091_8_gram17_run24Rows.map Grid.ofRows
private theorem box5091_8_gram17_run24_eq : (box5091_8_gram17_run16.bind (run row5091Orientation.signs 1 0x3120)) = box5091_8_gram17_run24 := by decide +kernel

private theorem box5091_8_gram17_run : box5091_8_gram11_right.bind (run row5091Orientation.signs 25 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b785a7a38732b68576b376a27682768762) = box5091_8_gram17_run24 :=
  run_from_eq row5091Orientation.signs 8 17 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b785a7a38732b68576b376a27682768762 box5091_8_gram17_run0_eq (run_from_eq row5091Orientation.signs 8 9 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b7 box5091_8_gram17_run8_eq (run_from_eq row5091Orientation.signs 8 1 0x3120328787a572a5a285a275728383728352 box5091_8_gram17_run16_eq (box5091_8_gram17_run24_eq)))

def box5091_8_gram17 : Tree 12 := .close 25 0x3120328787a572a5a285a275728383728352321085a753a787a572a5a2852130a3b785a7a38732b68576b376a27682768762
private theorem box5091_8_gram17_checked : box5091_8_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box5091_8_gram17_run (by decide +kernel)

def box5091_8_gram11 : Tree 12 := .split 3 0x76a5a6755063 6 7 (144296709919343) box5091_8_gram12 box5091_8_gram17
private theorem box5091_8_gram11_checked : box5091_8_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box5091_8_gram11_run box5091_8_gram11_left_eq box5091_8_gram11_right_eq box5091_8_gram12_checked box5091_8_gram17_checked

private def box5091_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_8_gram10_right.bind (run row5091Orientation.signs 5 0x75a885a7857687a58562))).map Grid.toRows)
private def box5091_8_gram18_run0 : Option (Grid 12) := box5091_8_gram18_run0Rows.map Grid.ofRows
private theorem box5091_8_gram18_run0_eq : (box5091_8_gram10_right.bind (run row5091Orientation.signs 5 0x75a885a7857687a58562)) = box5091_8_gram18_run0 := by decide +kernel

private theorem box5091_8_gram18_run : box5091_8_gram10_right.bind (run row5091Orientation.signs 5 0x75a885a7857687a58562) = box5091_8_gram18_run0 :=
  box5091_8_gram18_run0_eq

def box5091_8_gram18 : Tree 12 := .close 5 0x75a885a7857687a58562
private theorem box5091_8_gram18_checked : box5091_8_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box5091_8_gram18_run (by decide +kernel)

def box5091_8_gram10 : Tree 12 := .split 22 0x321021303210603232612130321032612130321032612130321085a78576827676a565728762326121303210 5 6 (77212848933826) box5091_8_gram11 box5091_8_gram18
private theorem box5091_8_gram10_checked : box5091_8_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_8_gram10_run box5091_8_gram10_left_eq box5091_8_gram10_right_eq box5091_8_gram11_checked box5091_8_gram18_checked

def box5091_8_gram0 : Tree 12 := .split 12 0x32612130321065b23261403121303210b5a9516343812130 6 7 (116519509232003) box5091_8_gram1 box5091_8_gram10
private theorem box5091_8_gram0_checked : box5091_8_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_8_start = true :=
  Tree.checkToFrom_split_eq box5091_8_gram0_run box5091_8_gram0_left_eq box5091_8_gram0_right_eq box5091_8_gram1_checked box5091_8_gram10_checked

def box5091_8 : CoherenceTree 12 := .box box5091_8_gram0

theorem box5091_8_checked : box5091_8.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5091_8_gram0)
    box5091_8_start_eq box5091_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
