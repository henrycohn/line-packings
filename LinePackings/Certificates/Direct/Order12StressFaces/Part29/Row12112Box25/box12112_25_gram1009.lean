module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram901_right.bind (run row12112Orientation.signs 16 0x2130421032102130321072832130321021303210213061203210603272302130))).map Grid.toRows)
private def box12112_25_gram1009_run0 : Option (Grid 12) := box12112_25_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1009_run0_eq : (box12112_25_gram901_right.bind (run row12112Orientation.signs 16 0x2130421032102130321072832130321021303210213061203210603272302130)) = box12112_25_gram1009_run0 := by decide +kernel

private theorem box12112_25_gram1009_run : box12112_25_gram901_right.bind (run row12112Orientation.signs 16 0x2130421032102130321072832130321021303210213061203210603272302130) = box12112_25_gram1009_run0 :=
  box12112_25_gram1009_run0_eq

private def box12112_25_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1009_run0 0 0 3 6 (66910944753904) false).map Grid.toRows)
private def box12112_25_gram1009_left : Option (Grid 12) := box12112_25_gram1009_leftRows.map Grid.ofRows
private theorem box12112_25_gram1009_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1009_run0 0 0 3 6 (66910944753904) false = box12112_25_gram1009_left := by decide +kernel

private def box12112_25_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1009_run0 0 0 3 6 (66910944753904) true).map Grid.toRows)
private def box12112_25_gram1009_right : Option (Grid 12) := box12112_25_gram1009_rightRows.map Grid.ofRows
private theorem box12112_25_gram1009_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1009_run0 0 0 3 6 (66910944753904) true = box12112_25_gram1009_right := by decide +kernel

private def box12112_25_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1009_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032))).map Grid.toRows)
private def box12112_25_gram1010_run0 : Option (Grid 12) := box12112_25_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1010_run0_eq : (box12112_25_gram1009_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032)) = box12112_25_gram1010_run0 := by decide +kernel

private theorem box12112_25_gram1010_run : box12112_25_gram1009_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032) = box12112_25_gram1010_run0 :=
  box12112_25_gram1010_run0_eq

private def box12112_25_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1010_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
private def box12112_25_gram1010_left : Option (Grid 12) := box12112_25_gram1010_leftRows.map Grid.ofRows
private theorem box12112_25_gram1010_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1010_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram1010_left := by decide +kernel

private def box12112_25_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1010_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
private def box12112_25_gram1010_right : Option (Grid 12) := box12112_25_gram1010_rightRows.map Grid.ofRows
private theorem box12112_25_gram1010_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1010_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram1010_right := by decide +kernel

private def box12112_25_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1010_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_25_gram1011_run0 : Option (Grid 12) := box12112_25_gram1011_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1011_run0_eq : (box12112_25_gram1010_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_25_gram1011_run0 := by decide +kernel

private theorem box12112_25_gram1011_run : box12112_25_gram1010_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_25_gram1011_run0 :=
  box12112_25_gram1011_run0_eq

private def box12112_25_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1011_run0 0 0 3 6 (43297677224781) false).map Grid.toRows)
private def box12112_25_gram1011_left : Option (Grid 12) := box12112_25_gram1011_leftRows.map Grid.ofRows
private theorem box12112_25_gram1011_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1011_run0 0 0 3 6 (43297677224781) false = box12112_25_gram1011_left := by decide +kernel

private def box12112_25_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1011_run0 0 0 3 6 (43297677224781) true).map Grid.toRows)
private def box12112_25_gram1011_right : Option (Grid 12) := box12112_25_gram1011_rightRows.map Grid.ofRows
private theorem box12112_25_gram1011_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1011_run0 0 0 3 6 (43297677224781) true = box12112_25_gram1011_right := by decide +kernel

private theorem box12112_25_gram1012_run : box12112_25_gram1011_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1011_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1011_left

private def box12112_25_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1011_left 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram1012_left : Option (Grid 12) := box12112_25_gram1012_leftRows.map Grid.ofRows
private theorem box12112_25_gram1012_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1011_left 0 0 2 8 (-95180821442664) false = box12112_25_gram1012_left := by decide +kernel

private def box12112_25_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1011_left 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram1012_right : Option (Grid 12) := box12112_25_gram1012_rightRows.map Grid.ofRows
private theorem box12112_25_gram1012_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1011_left 0 0 2 8 (-95180821442664) true = box12112_25_gram1012_right := by decide +kernel

private def box12112_25_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1012_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_25_gram1013_run0 : Option (Grid 12) := box12112_25_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1013_run0_eq : (box12112_25_gram1012_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_25_gram1013_run0 := by decide +kernel

private theorem box12112_25_gram1013_run : box12112_25_gram1012_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_25_gram1013_run0 :=
  box12112_25_gram1013_run0_eq

private def box12112_25_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1013_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram1013_left : Option (Grid 12) := box12112_25_gram1013_leftRows.map Grid.ofRows
private theorem box12112_25_gram1013_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1013_run0 0 0 3 6 (31491043460220) false = box12112_25_gram1013_left := by decide +kernel

private def box12112_25_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1013_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram1013_right : Option (Grid 12) := box12112_25_gram1013_rightRows.map Grid.ofRows
private theorem box12112_25_gram1013_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1013_run0 0 0 3 6 (31491043460220) true = box12112_25_gram1013_right := by decide +kernel

private def box12112_25_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1013_left.bind (run row12112Orientation.signs 8 0x92719183867370639362906276326032))).map Grid.toRows)
private def box12112_25_gram1014_run0 : Option (Grid 12) := box12112_25_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1014_run0_eq : (box12112_25_gram1013_left.bind (run row12112Orientation.signs 8 0x92719183867370639362906276326032)) = box12112_25_gram1014_run0 := by decide +kernel

private theorem box12112_25_gram1014_run : box12112_25_gram1013_left.bind (run row12112Orientation.signs 8 0x92719183867370639362906276326032) = box12112_25_gram1014_run0 :=
  box12112_25_gram1014_run0_eq

private def box12112_25_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1014_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram1014_left : Option (Grid 12) := box12112_25_gram1014_leftRows.map Grid.ofRows
private theorem box12112_25_gram1014_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1014_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram1014_left := by decide +kernel

private def box12112_25_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1014_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram1014_right : Option (Grid 12) := box12112_25_gram1014_rightRows.map Grid.ofRows
private theorem box12112_25_gram1014_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1014_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram1014_right := by decide +kernel

private def box12112_25_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1014_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_25_gram1015_run0 : Option (Grid 12) := box12112_25_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1015_run0_eq : (box12112_25_gram1014_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_25_gram1015_run0 := by decide +kernel

private theorem box12112_25_gram1015_run : box12112_25_gram1014_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_25_gram1015_run0 :=
  box12112_25_gram1015_run0_eq

def box12112_25_gram1015 : Tree 12 := .close 3 0x829692868632
private theorem box12112_25_gram1015_checked : box12112_25_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1014_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1015_run (by decide +kernel)

private def box12112_25_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1014_right.bind (run row12112Orientation.signs 2 0x86909071))).map Grid.toRows)
private def box12112_25_gram1016_run0 : Option (Grid 12) := box12112_25_gram1016_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1016_run0_eq : (box12112_25_gram1014_right.bind (run row12112Orientation.signs 2 0x86909071)) = box12112_25_gram1016_run0 := by decide +kernel

private theorem box12112_25_gram1016_run : box12112_25_gram1014_right.bind (run row12112Orientation.signs 2 0x86909071) = box12112_25_gram1016_run0 :=
  box12112_25_gram1016_run0_eq

private def box12112_25_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1016_run0 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1016_left : Option (Grid 12) := box12112_25_gram1016_leftRows.map Grid.ofRows
private theorem box12112_25_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1016_run0 0 0 2 3 (97337086921050) false = box12112_25_gram1016_left := by decide +kernel

private def box12112_25_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1016_run0 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1016_right : Option (Grid 12) := box12112_25_gram1016_rightRows.map Grid.ofRows
private theorem box12112_25_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1016_run0 0 0 2 3 (97337086921050) true = box12112_25_gram1016_right := by decide +kernel

private def box12112_25_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1016_left.bind (run row12112Orientation.signs 23 0x96416430918381634063936292714031432186904210928643919071869091839362906286328132613260322130))).map Grid.toRows)
private def box12112_25_gram1017_run0 : Option (Grid 12) := box12112_25_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1017_run0_eq : (box12112_25_gram1016_left.bind (run row12112Orientation.signs 23 0x96416430918381634063936292714031432186904210928643919071869091839362906286328132613260322130)) = box12112_25_gram1017_run0 := by decide +kernel

private theorem box12112_25_gram1017_run : box12112_25_gram1016_left.bind (run row12112Orientation.signs 23 0x96416430918381634063936292714031432186904210928643919071869091839362906286328132613260322130) = box12112_25_gram1017_run0 :=
  box12112_25_gram1017_run0_eq

def box12112_25_gram1017 : Tree 12 := .close 23 0x96416430918381634063936292714031432186904210928643919071869091839362906286328132613260322130
private theorem box12112_25_gram1017_checked : box12112_25_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1016_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1017_run (by decide +kernel)

private def box12112_25_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1016_right.bind (run row12112Orientation.signs 15 0x986286329271869082969286728391837183906286328132603292712130))).map Grid.toRows)
private def box12112_25_gram1018_run0 : Option (Grid 12) := box12112_25_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1018_run0_eq : (box12112_25_gram1016_right.bind (run row12112Orientation.signs 15 0x986286329271869082969286728391837183906286328132603292712130)) = box12112_25_gram1018_run0 := by decide +kernel

private theorem box12112_25_gram1018_run : box12112_25_gram1016_right.bind (run row12112Orientation.signs 15 0x986286329271869082969286728391837183906286328132603292712130) = box12112_25_gram1018_run0 :=
  box12112_25_gram1018_run0_eq

def box12112_25_gram1018 : Tree 12 := .close 15 0x986286329271869082969286728391837183906286328132603292712130
private theorem box12112_25_gram1018_checked : box12112_25_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1016_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1018_run (by decide +kernel)

def box12112_25_gram1016 : Tree 12 := .split 2 0x86909071 2 3 (97337086921050) box12112_25_gram1017 box12112_25_gram1018
private theorem box12112_25_gram1016_checked : box12112_25_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1014_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1016_run box12112_25_gram1016_left_eq box12112_25_gram1016_right_eq box12112_25_gram1017_checked box12112_25_gram1018_checked

def box12112_25_gram1014 : Tree 12 := .split 8 0x92719183867370639362906276326032 2 8 (-106521794291262) box12112_25_gram1015 box12112_25_gram1016
private theorem box12112_25_gram1014_checked : box12112_25_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1013_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1014_run box12112_25_gram1014_left_eq box12112_25_gram1014_right_eq box12112_25_gram1015_checked box12112_25_gram1016_checked

private def box12112_25_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1013_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_25_gram1019_run0 : Option (Grid 12) := box12112_25_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1019_run0_eq : (box12112_25_gram1013_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_25_gram1019_run0 := by decide +kernel

private theorem box12112_25_gram1019_run : box12112_25_gram1013_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_25_gram1019_run0 :=
  box12112_25_gram1019_run0_eq

private def box12112_25_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1019_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram1019_left : Option (Grid 12) := box12112_25_gram1019_leftRows.map Grid.ofRows
private theorem box12112_25_gram1019_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1019_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram1019_left := by decide +kernel

private def box12112_25_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1019_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram1019_right : Option (Grid 12) := box12112_25_gram1019_rightRows.map Grid.ofRows
private theorem box12112_25_gram1019_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1019_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram1019_right := by decide +kernel

private def box12112_25_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1019_left.bind (run row12112Orientation.signs 12 0x918381638692936292718196928672839183718386328132))).map Grid.toRows)
private def box12112_25_gram1020_run0 : Option (Grid 12) := box12112_25_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1020_run0_eq : (box12112_25_gram1019_left.bind (run row12112Orientation.signs 12 0x918381638692936292718196928672839183718386328132)) = box12112_25_gram1020_run0 := by decide +kernel

private theorem box12112_25_gram1020_run : box12112_25_gram1019_left.bind (run row12112Orientation.signs 12 0x918381638692936292718196928672839183718386328132) = box12112_25_gram1020_run0 :=
  box12112_25_gram1020_run0_eq

def box12112_25_gram1020 : Tree 12 := .close 12 0x918381638692936292718196928672839183718386328132
private theorem box12112_25_gram1020_checked : box12112_25_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1019_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1020_run (by decide +kernel)

private theorem box12112_25_gram1021_run : box12112_25_gram1019_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1019_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1019_right

private def box12112_25_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1019_right 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1021_left : Option (Grid 12) := box12112_25_gram1021_leftRows.map Grid.ofRows
private theorem box12112_25_gram1021_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1019_right 0 0 2 3 (97337086921050) false = box12112_25_gram1021_left := by decide +kernel

private def box12112_25_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1019_right 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1021_right : Option (Grid 12) := box12112_25_gram1021_rightRows.map Grid.ofRows
private theorem box12112_25_gram1021_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1019_right 0 0 2 3 (97337086921050) true = box12112_25_gram1021_right := by decide +kernel

private def box12112_25_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1021_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132))).map Grid.toRows)
private def box12112_25_gram1022_run0 : Option (Grid 12) := box12112_25_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1022_run0_eq : (box12112_25_gram1021_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132)) = box12112_25_gram1022_run0 := by decide +kernel

private theorem box12112_25_gram1022_run : box12112_25_gram1021_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132) = box12112_25_gram1022_run0 :=
  box12112_25_gram1022_run0_eq

def box12112_25_gram1022 : Tree 12 := .close 8 0x61946430403143214391918393628132
private theorem box12112_25_gram1022_checked : box12112_25_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1021_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1022_run (by decide +kernel)

private def box12112_25_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1021_right.bind (run row12112Orientation.signs 31 0x9164649164818690643084938193918393829362613260324391927140319021402121304310321092867283918371834253938293628632813240212130))).map Grid.toRows)
private def box12112_25_gram1023_run0 : Option (Grid 12) := box12112_25_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1023_run0_eq : (box12112_25_gram1021_right.bind (run row12112Orientation.signs 31 0x9164649164818690643084938193918393829362613260324391927140319021402121304310321092867283918371834253938293628632813240212130)) = box12112_25_gram1023_run0 := by decide +kernel

private theorem box12112_25_gram1023_run : box12112_25_gram1021_right.bind (run row12112Orientation.signs 31 0x9164649164818690643084938193918393829362613260324391927140319021402121304310321092867283918371834253938293628632813240212130) = box12112_25_gram1023_run0 :=
  box12112_25_gram1023_run0_eq

def box12112_25_gram1023 : Tree 12 := .close 31 0x9164649164818690643084938193918393829362613260324391927140319021402121304310321092867283918371834253938293628632813240212130
private theorem box12112_25_gram1023_checked : box12112_25_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1021_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1023_run (by decide +kernel)

def box12112_25_gram1021 : Tree 12 := .split 0 0x0 2 3 (97337086921050) box12112_25_gram1022 box12112_25_gram1023
private theorem box12112_25_gram1021_checked : box12112_25_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1019_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1021_run box12112_25_gram1021_left_eq box12112_25_gram1021_right_eq box12112_25_gram1022_checked box12112_25_gram1023_checked

def box12112_25_gram1019 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-106521794291262) box12112_25_gram1020 box12112_25_gram1021
private theorem box12112_25_gram1019_checked : box12112_25_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1013_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1019_run box12112_25_gram1019_left_eq box12112_25_gram1019_right_eq box12112_25_gram1020_checked box12112_25_gram1021_checked

def box12112_25_gram1013 : Tree 12 := .split 4 0x9271728386328132 3 6 (31491043460220) box12112_25_gram1014 box12112_25_gram1019
private theorem box12112_25_gram1013_checked : box12112_25_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1012_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1013_run box12112_25_gram1013_left_eq box12112_25_gram1013_right_eq box12112_25_gram1014_checked box12112_25_gram1019_checked

private def box12112_25_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1012_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_25_gram1024_run0 : Option (Grid 12) := box12112_25_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1024_run0_eq : (box12112_25_gram1012_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_25_gram1024_run0 := by decide +kernel

private theorem box12112_25_gram1024_run : box12112_25_gram1012_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_25_gram1024_run0 :=
  box12112_25_gram1024_run0_eq

private def box12112_25_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1024_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram1024_left : Option (Grid 12) := box12112_25_gram1024_leftRows.map Grid.ofRows
private theorem box12112_25_gram1024_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1024_run0 0 0 3 6 (31491043460220) false = box12112_25_gram1024_left := by decide +kernel

private def box12112_25_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1024_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram1024_right : Option (Grid 12) := box12112_25_gram1024_rightRows.map Grid.ofRows
private theorem box12112_25_gram1024_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1024_run0 0 0 3 6 (31491043460220) true = box12112_25_gram1024_right := by decide +kernel

private def box12112_25_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1024_left.bind (run row12112Orientation.signs 3 0x927161326032))).map Grid.toRows)
private def box12112_25_gram1025_run0 : Option (Grid 12) := box12112_25_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1025_run0_eq : (box12112_25_gram1024_left.bind (run row12112Orientation.signs 3 0x927161326032)) = box12112_25_gram1025_run0 := by decide +kernel

private theorem box12112_25_gram1025_run : box12112_25_gram1024_left.bind (run row12112Orientation.signs 3 0x927161326032) = box12112_25_gram1025_run0 :=
  box12112_25_gram1025_run0_eq

private def box12112_25_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1025_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram1025_left : Option (Grid 12) := box12112_25_gram1025_leftRows.map Grid.ofRows
private theorem box12112_25_gram1025_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1025_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram1025_left := by decide +kernel

private def box12112_25_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1025_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram1025_right : Option (Grid 12) := box12112_25_gram1025_rightRows.map Grid.ofRows
private theorem box12112_25_gram1025_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1025_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram1025_right := by decide +kernel

private def box12112_25_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1025_left.bind (run row12112Orientation.signs 9 0x907191837063936290629271768372838132))).map Grid.toRows)
private def box12112_25_gram1026_run0 : Option (Grid 12) := box12112_25_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1026_run0_eq : (box12112_25_gram1025_left.bind (run row12112Orientation.signs 9 0x907191837063936290629271768372838132)) = box12112_25_gram1026_run0 := by decide +kernel

private theorem box12112_25_gram1026_run : box12112_25_gram1025_left.bind (run row12112Orientation.signs 9 0x907191837063936290629271768372838132) = box12112_25_gram1026_run0 :=
  box12112_25_gram1026_run0_eq

private def box12112_25_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1026_run0 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1026_left : Option (Grid 12) := box12112_25_gram1026_leftRows.map Grid.ofRows
private theorem box12112_25_gram1026_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1026_run0 0 0 2 3 (97337086921050) false = box12112_25_gram1026_left := by decide +kernel

private def box12112_25_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1026_run0 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1026_right : Option (Grid 12) := box12112_25_gram1026_rightRows.map Grid.ofRows
private theorem box12112_25_gram1026_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1026_run0 0 0 2 3 (97337086921050) true = box12112_25_gram1026_right := by decide +kernel

private def box12112_25_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1026_left.bind (run row12112Orientation.signs 12 0x619464838453863286214321431042108132613240212130))).map Grid.toRows)
private def box12112_25_gram1027_run0 : Option (Grid 12) := box12112_25_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1027_run0_eq : (box12112_25_gram1026_left.bind (run row12112Orientation.signs 12 0x619464838453863286214321431042108132613240212130)) = box12112_25_gram1027_run0 := by decide +kernel

private theorem box12112_25_gram1027_run : box12112_25_gram1026_left.bind (run row12112Orientation.signs 12 0x619464838453863286214321431042108132613240212130) = box12112_25_gram1027_run0 :=
  box12112_25_gram1027_run0_eq

def box12112_25_gram1027 : Tree 12 := .close 12 0x619464838453863286214321431042108132613240212130
private theorem box12112_25_gram1027_checked : box12112_25_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1026_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1027_run (by decide +kernel)

private def box12112_25_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1026_right.bind (run row12112Orientation.signs 32 0x9064648384634063904360434382408293626032846192614261924190414031842143216430423042103210928661946483816340638453863281326132803240314321869021304310421032109062603240212130))).map Grid.toRows)
private def box12112_25_gram1028_run0 : Option (Grid 12) := box12112_25_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1028_run0_eq : (box12112_25_gram1026_right.bind (run row12112Orientation.signs 32 0x9064648384634063904360434382408293626032846192614261924190414031842143216430423042103210928661946483816340638453863281326132803240314321869021304310421032109062603240212130)) = box12112_25_gram1028_run0 := by decide +kernel

private def box12112_25_gram1028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1028_run0.bind (run row12112Orientation.signs 11 0x90646483846340639043604343824082936260328461))).map Grid.toRows)
private def box12112_25_gram1028_run32 : Option (Grid 12) := box12112_25_gram1028_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1028_run32_eq : (box12112_25_gram1028_run0.bind (run row12112Orientation.signs 11 0x90646483846340639043604343824082936260328461)) = box12112_25_gram1028_run32 := by decide +kernel

private theorem box12112_25_gram1028_run : box12112_25_gram1026_right.bind (run row12112Orientation.signs 43 0x9064648384634063904360434382408293626032846192614261924190414031842143216430423042103210928661946483816340638453863281326132803240314321869021304310421032109062603240212130) = box12112_25_gram1028_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x9064648384634063904360434382408293626032846192614261924190414031842143216430423042103210928661946483816340638453863281326132803240314321869021304310421032109062603240212130 box12112_25_gram1028_run0_eq (box12112_25_gram1028_run32_eq)

def box12112_25_gram1028 : Tree 12 := .close 43 0x9064648384634063904360434382408293626032846192614261924190414031842143216430423042103210928661946483816340638453863281326132803240314321869021304310421032109062603240212130
private theorem box12112_25_gram1028_checked : box12112_25_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1026_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1028_run (by decide +kernel)

def box12112_25_gram1026 : Tree 12 := .split 9 0x907191837063936290629271768372838132 2 3 (97337086921050) box12112_25_gram1027 box12112_25_gram1028
private theorem box12112_25_gram1026_checked : box12112_25_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1025_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1026_run box12112_25_gram1026_left_eq box12112_25_gram1026_right_eq box12112_25_gram1027_checked box12112_25_gram1028_checked

private def box12112_25_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1025_right.bind (run row12112Orientation.signs 26 0x10434082846243628452643242814081425184314321431054966582863295718621752140214285728371839182518286528132))).map Grid.toRows)
private def box12112_25_gram1029_run0 : Option (Grid 12) := box12112_25_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1029_run0_eq : (box12112_25_gram1025_right.bind (run row12112Orientation.signs 26 0x10434082846243628452643242814081425184314321431054966582863295718621752140214285728371839182518286528132)) = box12112_25_gram1029_run0 := by decide +kernel

private theorem box12112_25_gram1029_run : box12112_25_gram1025_right.bind (run row12112Orientation.signs 26 0x10434082846243628452643242814081425184314321431054966582863295718621752140214285728371839182518286528132) = box12112_25_gram1029_run0 :=
  box12112_25_gram1029_run0_eq

def box12112_25_gram1029 : Tree 12 := .close 26 0x10434082846243628452643242814081425184314321431054966582863295718621752140214285728371839182518286528132
private theorem box12112_25_gram1029_checked : box12112_25_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1025_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1029_run (by decide +kernel)

def box12112_25_gram1025 : Tree 12 := .split 3 0x927161326032 2 8 (-83839848594067) box12112_25_gram1026 box12112_25_gram1029
private theorem box12112_25_gram1025_checked : box12112_25_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1024_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1025_run box12112_25_gram1025_left_eq box12112_25_gram1025_right_eq box12112_25_gram1026_checked box12112_25_gram1029_checked

private def box12112_25_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1024_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_25_gram1030_run0 : Option (Grid 12) := box12112_25_gram1030_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1030_run0_eq : (box12112_25_gram1024_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_25_gram1030_run0 := by decide +kernel

private theorem box12112_25_gram1030_run : box12112_25_gram1024_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_25_gram1030_run0 :=
  box12112_25_gram1030_run0_eq

private def box12112_25_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1030_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram1030_left : Option (Grid 12) := box12112_25_gram1030_leftRows.map Grid.ofRows
private theorem box12112_25_gram1030_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1030_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram1030_left := by decide +kernel

private def box12112_25_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1030_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram1030_right : Option (Grid 12) := box12112_25_gram1030_rightRows.map Grid.ofRows
private theorem box12112_25_gram1030_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1030_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram1030_right := by decide +kernel

private theorem box12112_25_gram1031_run : box12112_25_gram1030_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1030_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1030_left

private def box12112_25_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1030_left 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1031_left : Option (Grid 12) := box12112_25_gram1031_leftRows.map Grid.ofRows
private theorem box12112_25_gram1031_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1030_left 0 0 2 3 (97337086921050) false = box12112_25_gram1031_left := by decide +kernel

private def box12112_25_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1030_left 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1031_right : Option (Grid 12) := box12112_25_gram1031_rightRows.map Grid.ofRows
private theorem box12112_25_gram1031_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1030_left 0 0 2 3 (97337086921050) true = box12112_25_gram1031_right := by decide +kernel

private def box12112_25_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1031_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310918281326132927140212130))).map Grid.toRows)
private def box12112_25_gram1032_run0 : Option (Grid 12) := box12112_25_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1032_run0_eq : (box12112_25_gram1031_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310918281326132927140212130)) = box12112_25_gram1032_run0 := by decide +kernel

private theorem box12112_25_gram1032_run : box12112_25_gram1031_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310918281326132927140212130) = box12112_25_gram1032_run0 :=
  box12112_25_gram1032_run0_eq

def box12112_25_gram1032 : Tree 12 := .close 12 0x619464818431862143214310918281326132927140212130
private theorem box12112_25_gram1032_checked : box12112_25_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1031_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1032_run (by decide +kernel)

private def box12112_25_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1031_right.bind (run row12112Orientation.signs 15 0x916491839362813261326430603292714031432143104210321040212130))).map Grid.toRows)
private def box12112_25_gram1033_run0 : Option (Grid 12) := box12112_25_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1033_run0_eq : (box12112_25_gram1031_right.bind (run row12112Orientation.signs 15 0x916491839362813261326430603292714031432143104210321040212130)) = box12112_25_gram1033_run0 := by decide +kernel

private theorem box12112_25_gram1033_run : box12112_25_gram1031_right.bind (run row12112Orientation.signs 15 0x916491839362813261326430603292714031432143104210321040212130) = box12112_25_gram1033_run0 :=
  box12112_25_gram1033_run0_eq

def box12112_25_gram1033 : Tree 12 := .close 15 0x916491839362813261326430603292714031432143104210321040212130
private theorem box12112_25_gram1033_checked : box12112_25_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1031_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1033_run (by decide +kernel)

def box12112_25_gram1031 : Tree 12 := .split 0 0x0 2 3 (97337086921050) box12112_25_gram1032 box12112_25_gram1033
private theorem box12112_25_gram1031_checked : box12112_25_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1030_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1031_run box12112_25_gram1031_left_eq box12112_25_gram1031_right_eq box12112_25_gram1032_checked box12112_25_gram1033_checked

private def box12112_25_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1030_right.bind (run row12112Orientation.signs 25 0x1043408284624362845264324281408142518431432143105496653295717521402142857283718353825182865281328032))).map Grid.toRows)
private def box12112_25_gram1034_run0 : Option (Grid 12) := box12112_25_gram1034_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1034_run0_eq : (box12112_25_gram1030_right.bind (run row12112Orientation.signs 25 0x1043408284624362845264324281408142518431432143105496653295717521402142857283718353825182865281328032)) = box12112_25_gram1034_run0 := by decide +kernel

private theorem box12112_25_gram1034_run : box12112_25_gram1030_right.bind (run row12112Orientation.signs 25 0x1043408284624362845264324281408142518431432143105496653295717521402142857283718353825182865281328032) = box12112_25_gram1034_run0 :=
  box12112_25_gram1034_run0_eq

def box12112_25_gram1034 : Tree 12 := .close 25 0x1043408284624362845264324281408142518431432143105496653295717521402142857283718353825182865281328032
private theorem box12112_25_gram1034_checked : box12112_25_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1030_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1034_run (by decide +kernel)

def box12112_25_gram1030 : Tree 12 := .split 1 0x6532 2 8 (-83839848594067) box12112_25_gram1031 box12112_25_gram1034
private theorem box12112_25_gram1030_checked : box12112_25_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1024_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1030_run box12112_25_gram1030_left_eq box12112_25_gram1030_right_eq box12112_25_gram1031_checked box12112_25_gram1034_checked

def box12112_25_gram1024 : Tree 12 := .split 2 0x42858652 3 6 (31491043460220) box12112_25_gram1025 box12112_25_gram1030
private theorem box12112_25_gram1024_checked : box12112_25_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1012_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1024_run box12112_25_gram1024_left_eq box12112_25_gram1024_right_eq box12112_25_gram1025_checked box12112_25_gram1030_checked

def box12112_25_gram1012 : Tree 12 := .split 0 0x0 2 8 (-95180821442664) box12112_25_gram1013 box12112_25_gram1024
private theorem box12112_25_gram1012_checked : box12112_25_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1011_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1012_run box12112_25_gram1012_left_eq box12112_25_gram1012_right_eq box12112_25_gram1013_checked box12112_25_gram1024_checked

private def box12112_25_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1011_right.bind (run row12112Orientation.signs 5 0x91639362927176836132))).map Grid.toRows)
private def box12112_25_gram1035_run0 : Option (Grid 12) := box12112_25_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1035_run0_eq : (box12112_25_gram1011_right.bind (run row12112Orientation.signs 5 0x91639362927176836132)) = box12112_25_gram1035_run0 := by decide +kernel

private theorem box12112_25_gram1035_run : box12112_25_gram1011_right.bind (run row12112Orientation.signs 5 0x91639362927176836132) = box12112_25_gram1035_run0 :=
  box12112_25_gram1035_run0_eq

private def box12112_25_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1035_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram1035_left : Option (Grid 12) := box12112_25_gram1035_leftRows.map Grid.ofRows
private theorem box12112_25_gram1035_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1035_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram1035_left := by decide +kernel

private def box12112_25_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1035_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram1035_right : Option (Grid 12) := box12112_25_gram1035_rightRows.map Grid.ofRows
private theorem box12112_25_gram1035_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1035_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram1035_right := by decide +kernel

private def box12112_25_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1035_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_25_gram1036_run0 : Option (Grid 12) := box12112_25_gram1036_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1036_run0_eq : (box12112_25_gram1035_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_25_gram1036_run0 := by decide +kernel

private theorem box12112_25_gram1036_run : box12112_25_gram1035_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_25_gram1036_run0 :=
  box12112_25_gram1036_run0_eq

private def box12112_25_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1036_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram1036_left : Option (Grid 12) := box12112_25_gram1036_leftRows.map Grid.ofRows
private theorem box12112_25_gram1036_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1036_run0 0 0 3 6 (55104310989342) false = box12112_25_gram1036_left := by decide +kernel

private def box12112_25_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1036_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram1036_right : Option (Grid 12) := box12112_25_gram1036_rightRows.map Grid.ofRows
private theorem box12112_25_gram1036_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1036_run0 0 0 3 6 (55104310989342) true = box12112_25_gram1036_right := by decide +kernel

private def box12112_25_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1036_left.bind (run row12112Orientation.signs 9 0x869090718673706391629062763261326032))).map Grid.toRows)
private def box12112_25_gram1037_run0 : Option (Grid 12) := box12112_25_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1037_run0_eq : (box12112_25_gram1036_left.bind (run row12112Orientation.signs 9 0x869090718673706391629062763261326032)) = box12112_25_gram1037_run0 := by decide +kernel

private theorem box12112_25_gram1037_run : box12112_25_gram1036_left.bind (run row12112Orientation.signs 9 0x869090718673706391629062763261326032) = box12112_25_gram1037_run0 :=
  box12112_25_gram1037_run0_eq

private def box12112_25_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1037_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram1037_left : Option (Grid 12) := box12112_25_gram1037_leftRows.map Grid.ofRows
private theorem box12112_25_gram1037_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1037_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram1037_left := by decide +kernel

private def box12112_25_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1037_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram1037_right : Option (Grid 12) := box12112_25_gram1037_rightRows.map Grid.ofRows
private theorem box12112_25_gram1037_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1037_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram1037_right := by decide +kernel

private def box12112_25_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1037_left.bind (run row12112Orientation.signs 27 0x819661948193648391838692938293628491439192719286728581939783918386929382936292717521928672839183718386328132))).map Grid.toRows)
private def box12112_25_gram1038_run0 : Option (Grid 12) := box12112_25_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1038_run0_eq : (box12112_25_gram1037_left.bind (run row12112Orientation.signs 27 0x819661948193648391838692938293628491439192719286728581939783918386929382936292717521928672839183718386328132)) = box12112_25_gram1038_run0 := by decide +kernel

private theorem box12112_25_gram1038_run : box12112_25_gram1037_left.bind (run row12112Orientation.signs 27 0x819661948193648391838692938293628491439192719286728581939783918386929382936292717521928672839183718386328132) = box12112_25_gram1038_run0 :=
  box12112_25_gram1038_run0_eq

def box12112_25_gram1038 : Tree 12 := .close 27 0x819661948193648391838692938293628491439192719286728581939783918386929382936292717521928672839183718386328132
private theorem box12112_25_gram1038_checked : box12112_25_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1037_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1038_run (by decide +kernel)

private theorem box12112_25_gram1039_run : box12112_25_gram1037_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1037_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1037_right

private def box12112_25_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1037_right 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1039_left : Option (Grid 12) := box12112_25_gram1039_leftRows.map Grid.ofRows
private theorem box12112_25_gram1039_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1037_right 0 0 2 3 (97337086921050) false = box12112_25_gram1039_left := by decide +kernel

private def box12112_25_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1037_right 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1039_right : Option (Grid 12) := box12112_25_gram1039_rightRows.map Grid.ofRows
private theorem box12112_25_gram1039_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1037_right 0 0 2 3 (97337086921050) true = box12112_25_gram1039_right := by decide +kernel

private def box12112_25_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1039_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132))).map Grid.toRows)
private def box12112_25_gram1040_run0 : Option (Grid 12) := box12112_25_gram1040_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1040_run0_eq : (box12112_25_gram1039_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132)) = box12112_25_gram1040_run0 := by decide +kernel

private theorem box12112_25_gram1040_run : box12112_25_gram1039_left.bind (run row12112Orientation.signs 8 0x61946430403143214391918393628132) = box12112_25_gram1040_run0 :=
  box12112_25_gram1040_run0_eq

def box12112_25_gram1040 : Tree 12 := .close 8 0x61946430403143214391918393628132
private theorem box12112_25_gram1040_checked : box12112_25_gram1040.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1039_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1040_run (by decide +kernel)

private def box12112_25_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1039_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143214251431042103210513240212130))).map Grid.toRows)
private def box12112_25_gram1041_run0 : Option (Grid 12) := box12112_25_gram1041_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1041_run0_eq : (box12112_25_gram1039_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143214251431042103210513240212130)) = box12112_25_gram1041_run0 := by decide +kernel

private theorem box12112_25_gram1041_run : box12112_25_gram1039_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143214251431042103210513240212130) = box12112_25_gram1041_run0 :=
  box12112_25_gram1041_run0_eq

def box12112_25_gram1041 : Tree 12 := .close 15 0x916464304310406361326032403143214251431042103210513240212130
private theorem box12112_25_gram1041_checked : box12112_25_gram1041.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1039_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1041_run (by decide +kernel)

def box12112_25_gram1039 : Tree 12 := .split 0 0x0 2 3 (97337086921050) box12112_25_gram1040 box12112_25_gram1041
private theorem box12112_25_gram1039_checked : box12112_25_gram1039.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1037_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1039_run box12112_25_gram1039_left_eq box12112_25_gram1039_right_eq box12112_25_gram1040_checked box12112_25_gram1041_checked

def box12112_25_gram1037 : Tree 12 := .split 9 0x869090718673706391629062763261326032 2 8 (-106521794291262) box12112_25_gram1038 box12112_25_gram1039
private theorem box12112_25_gram1037_checked : box12112_25_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1036_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1037_run box12112_25_gram1037_left_eq box12112_25_gram1037_right_eq box12112_25_gram1038_checked box12112_25_gram1039_checked

private def box12112_25_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1036_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032))).map Grid.toRows)
private def box12112_25_gram1042_run0 : Option (Grid 12) := box12112_25_gram1042_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1042_run0_eq : (box12112_25_gram1036_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032)) = box12112_25_gram1042_run0 := by decide +kernel

private theorem box12112_25_gram1042_run : box12112_25_gram1036_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032) = box12112_25_gram1042_run0 :=
  box12112_25_gram1042_run0_eq

private def box12112_25_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1042_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram1042_left : Option (Grid 12) := box12112_25_gram1042_leftRows.map Grid.ofRows
private theorem box12112_25_gram1042_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1042_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram1042_left := by decide +kernel

private def box12112_25_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1042_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram1042_right : Option (Grid 12) := box12112_25_gram1042_rightRows.map Grid.ofRows
private theorem box12112_25_gram1042_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1042_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram1042_right := by decide +kernel

private def box12112_25_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1042_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143914251918351828132))).map Grid.toRows)
private def box12112_25_gram1043_run0 : Option (Grid 12) := box12112_25_gram1043_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1043_run0_eq : (box12112_25_gram1042_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143914251918351828132)) = box12112_25_gram1043_run0 := by decide +kernel

private theorem box12112_25_gram1043_run : box12112_25_gram1042_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143914251918351828132) = box12112_25_gram1043_run0 :=
  box12112_25_gram1043_run0_eq

def box12112_25_gram1043 : Tree 12 := .close 10 0x6194643040634031432143914251918351828132
private theorem box12112_25_gram1043_checked : box12112_25_gram1043.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1042_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1043_run (by decide +kernel)

private theorem box12112_25_gram1044_run : box12112_25_gram1042_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1042_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1042_right

private def box12112_25_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1042_right 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1044_left : Option (Grid 12) := box12112_25_gram1044_leftRows.map Grid.ofRows
private theorem box12112_25_gram1044_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1042_right 0 0 2 3 (97337086921050) false = box12112_25_gram1044_left := by decide +kernel

private def box12112_25_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1042_right 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1044_right : Option (Grid 12) := box12112_25_gram1044_rightRows.map Grid.ofRows
private theorem box12112_25_gram1044_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1042_right 0 0 2 3 (97337086921050) true = box12112_25_gram1044_right := by decide +kernel

private def box12112_25_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1044_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191626132))).map Grid.toRows)
private def box12112_25_gram1045_run0 : Option (Grid 12) := box12112_25_gram1045_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1045_run0_eq : (box12112_25_gram1044_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191626132)) = box12112_25_gram1045_run0 := by decide +kernel

private theorem box12112_25_gram1045_run : box12112_25_gram1044_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191626132) = box12112_25_gram1045_run0 :=
  box12112_25_gram1045_run0_eq

def box12112_25_gram1045 : Tree 12 := .close 8 0x61946430406340314321439191626132
private theorem box12112_25_gram1045_checked : box12112_25_gram1045.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1044_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1045_run (by decide +kernel)

private def box12112_25_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1044_right.bind (run row12112Orientation.signs 10 0x6194613264304031432121304310321040212130))).map Grid.toRows)
private def box12112_25_gram1046_run0 : Option (Grid 12) := box12112_25_gram1046_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1046_run0_eq : (box12112_25_gram1044_right.bind (run row12112Orientation.signs 10 0x6194613264304031432121304310321040212130)) = box12112_25_gram1046_run0 := by decide +kernel

private theorem box12112_25_gram1046_run : box12112_25_gram1044_right.bind (run row12112Orientation.signs 10 0x6194613264304031432121304310321040212130) = box12112_25_gram1046_run0 :=
  box12112_25_gram1046_run0_eq

def box12112_25_gram1046 : Tree 12 := .close 10 0x6194613264304031432121304310321040212130
private theorem box12112_25_gram1046_checked : box12112_25_gram1046.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1044_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1046_run (by decide +kernel)

def box12112_25_gram1044 : Tree 12 := .split 0 0x0 2 3 (97337086921050) box12112_25_gram1045 box12112_25_gram1046
private theorem box12112_25_gram1044_checked : box12112_25_gram1044.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1042_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1044_run box12112_25_gram1044_left_eq box12112_25_gram1044_right_eq box12112_25_gram1045_checked box12112_25_gram1046_checked

def box12112_25_gram1042 : Tree 12 := .split 8 0x42104031439193629271916261326032 2 8 (-106521794291262) box12112_25_gram1043 box12112_25_gram1044
private theorem box12112_25_gram1042_checked : box12112_25_gram1042.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1036_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1042_run box12112_25_gram1042_left_eq box12112_25_gram1042_right_eq box12112_25_gram1043_checked box12112_25_gram1044_checked

def box12112_25_gram1036 : Tree 12 := .split 2 0x92717283 3 6 (55104310989342) box12112_25_gram1037 box12112_25_gram1042
private theorem box12112_25_gram1036_checked : box12112_25_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1035_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1036_run box12112_25_gram1036_left_eq box12112_25_gram1036_right_eq box12112_25_gram1037_checked box12112_25_gram1042_checked

private def box12112_25_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1035_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_25_gram1047_run0 : Option (Grid 12) := box12112_25_gram1047_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1047_run0_eq : (box12112_25_gram1035_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_25_gram1047_run0 := by decide +kernel

private theorem box12112_25_gram1047_run : box12112_25_gram1035_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_25_gram1047_run0 :=
  box12112_25_gram1047_run0_eq

private def box12112_25_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1047_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram1047_left : Option (Grid 12) := box12112_25_gram1047_leftRows.map Grid.ofRows
private theorem box12112_25_gram1047_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1047_run0 0 0 3 6 (55104310989342) false = box12112_25_gram1047_left := by decide +kernel

private def box12112_25_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1047_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram1047_right : Option (Grid 12) := box12112_25_gram1047_rightRows.map Grid.ofRows
private theorem box12112_25_gram1047_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1047_run0 0 0 3 6 (55104310989342) true = box12112_25_gram1047_right := by decide +kernel

private theorem box12112_25_gram1048_run : box12112_25_gram1047_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1047_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1047_left

private def box12112_25_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1047_left 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram1048_left : Option (Grid 12) := box12112_25_gram1048_leftRows.map Grid.ofRows
private theorem box12112_25_gram1048_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1047_left 0 0 2 8 (-83839848594067) false = box12112_25_gram1048_left := by decide +kernel

private def box12112_25_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1047_left 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram1048_right : Option (Grid 12) := box12112_25_gram1048_rightRows.map Grid.ofRows
private theorem box12112_25_gram1048_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1047_left 0 0 2 8 (-83839848594067) true = box12112_25_gram1048_right := by decide +kernel

private theorem box12112_25_gram1049_run : box12112_25_gram1048_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1048_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1048_left

private def box12112_25_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1048_left 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1049_left : Option (Grid 12) := box12112_25_gram1049_leftRows.map Grid.ofRows
private theorem box12112_25_gram1049_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1048_left 0 0 2 3 (97337086921050) false = box12112_25_gram1049_left := by decide +kernel

private def box12112_25_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1048_left 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1049_right : Option (Grid 12) := box12112_25_gram1049_rightRows.map Grid.ofRows
private theorem box12112_25_gram1049_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1048_left 0 0 2 3 (97337086921050) true = box12112_25_gram1049_right := by decide +kernel

private def box12112_25_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1049_left.bind (run row12112Orientation.signs 21 0x806484638063845386326481408154618431862165214321431042105382518281326132603240212130))).map Grid.toRows)
private def box12112_25_gram1050_run0 : Option (Grid 12) := box12112_25_gram1050_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1050_run0_eq : (box12112_25_gram1049_left.bind (run row12112Orientation.signs 21 0x806484638063845386326481408154618431862165214321431042105382518281326132603240212130)) = box12112_25_gram1050_run0 := by decide +kernel

private theorem box12112_25_gram1050_run : box12112_25_gram1049_left.bind (run row12112Orientation.signs 21 0x806484638063845386326481408154618431862165214321431042105382518281326132603240212130) = box12112_25_gram1050_run0 :=
  box12112_25_gram1050_run0_eq

def box12112_25_gram1050 : Tree 12 := .close 21 0x806484638063845386326481408154618431862165214321431042105382518281326132603240212130
private theorem box12112_25_gram1050_checked : box12112_25_gram1050.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1049_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1050_run (by decide +kernel)

private def box12112_25_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1049_right.bind (run row12112Orientation.signs 25 0x6184846386328132613284214321643042308130862042103210406384538132803260324031432121304310321040212130))).map Grid.toRows)
private def box12112_25_gram1051_run0 : Option (Grid 12) := box12112_25_gram1051_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1051_run0_eq : (box12112_25_gram1049_right.bind (run row12112Orientation.signs 25 0x6184846386328132613284214321643042308130862042103210406384538132803260324031432121304310321040212130)) = box12112_25_gram1051_run0 := by decide +kernel

private theorem box12112_25_gram1051_run : box12112_25_gram1049_right.bind (run row12112Orientation.signs 25 0x6184846386328132613284214321643042308130862042103210406384538132803260324031432121304310321040212130) = box12112_25_gram1051_run0 :=
  box12112_25_gram1051_run0_eq

def box12112_25_gram1051 : Tree 12 := .close 25 0x6184846386328132613284214321643042308130862042103210406384538132803260324031432121304310321040212130
private theorem box12112_25_gram1051_checked : box12112_25_gram1051.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1049_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1051_run (by decide +kernel)

def box12112_25_gram1049 : Tree 12 := .split 0 0x0 2 3 (97337086921050) box12112_25_gram1050 box12112_25_gram1051
private theorem box12112_25_gram1049_checked : box12112_25_gram1049.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1048_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1049_run box12112_25_gram1049_left_eq box12112_25_gram1049_right_eq box12112_25_gram1050_checked box12112_25_gram1051_checked

private def box12112_25_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1048_right.bind (run row12112Orientation.signs 19 0x6432428184616451425184314321431054969586618286326532862140214285538251828132))).map Grid.toRows)
private def box12112_25_gram1052_run0 : Option (Grid 12) := box12112_25_gram1052_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1052_run0_eq : (box12112_25_gram1048_right.bind (run row12112Orientation.signs 19 0x6432428184616451425184314321431054969586618286326532862140214285538251828132)) = box12112_25_gram1052_run0 := by decide +kernel

private theorem box12112_25_gram1052_run : box12112_25_gram1048_right.bind (run row12112Orientation.signs 19 0x6432428184616451425184314321431054969586618286326532862140214285538251828132) = box12112_25_gram1052_run0 :=
  box12112_25_gram1052_run0_eq

def box12112_25_gram1052 : Tree 12 := .close 19 0x6432428184616451425184314321431054969586618286326532862140214285538251828132
private theorem box12112_25_gram1052_checked : box12112_25_gram1052.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1048_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1052_run (by decide +kernel)

def box12112_25_gram1048 : Tree 12 := .split 0 0x0 2 8 (-83839848594067) box12112_25_gram1049 box12112_25_gram1052
private theorem box12112_25_gram1048_checked : box12112_25_gram1048.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1047_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1048_run box12112_25_gram1048_left_eq box12112_25_gram1048_right_eq box12112_25_gram1049_checked box12112_25_gram1052_checked

private def box12112_25_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1047_right.bind (run row12112Orientation.signs 12 0x403143919362927172639162927176837263653261326032))).map Grid.toRows)
private def box12112_25_gram1053_run0 : Option (Grid 12) := box12112_25_gram1053_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1053_run0_eq : (box12112_25_gram1047_right.bind (run row12112Orientation.signs 12 0x403143919362927172639162927176837263653261326032)) = box12112_25_gram1053_run0 := by decide +kernel

private theorem box12112_25_gram1053_run : box12112_25_gram1047_right.bind (run row12112Orientation.signs 12 0x403143919362927172639162927176837263653261326032) = box12112_25_gram1053_run0 :=
  box12112_25_gram1053_run0_eq

private def box12112_25_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1053_run0 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram1053_left : Option (Grid 12) := box12112_25_gram1053_leftRows.map Grid.ofRows
private theorem box12112_25_gram1053_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1053_run0 0 0 2 8 (-83839848594067) false = box12112_25_gram1053_left := by decide +kernel

private def box12112_25_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1053_run0 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram1053_right : Option (Grid 12) := box12112_25_gram1053_rightRows.map Grid.ofRows
private theorem box12112_25_gram1053_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1053_run0 0 0 2 8 (-83839848594067) true = box12112_25_gram1053_right := by decide +kernel

private def box12112_25_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1053_left.bind (run row12112Orientation.signs 3 0xb387b860b063))).map Grid.toRows)
private def box12112_25_gram1054_run0 : Option (Grid 12) := box12112_25_gram1054_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1054_run0_eq : (box12112_25_gram1053_left.bind (run row12112Orientation.signs 3 0xb387b860b063)) = box12112_25_gram1054_run0 := by decide +kernel

private theorem box12112_25_gram1054_run : box12112_25_gram1053_left.bind (run row12112Orientation.signs 3 0xb387b860b063) = box12112_25_gram1054_run0 :=
  box12112_25_gram1054_run0_eq

private def box12112_25_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1054_run0 0 0 2 3 (97337086921050) false).map Grid.toRows)
private def box12112_25_gram1054_left : Option (Grid 12) := box12112_25_gram1054_leftRows.map Grid.ofRows
private theorem box12112_25_gram1054_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1054_run0 0 0 2 3 (97337086921050) false = box12112_25_gram1054_left := by decide +kernel

private def box12112_25_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1054_run0 0 0 2 3 (97337086921050) true).map Grid.toRows)
private def box12112_25_gram1054_right : Option (Grid 12) := box12112_25_gram1054_rightRows.map Grid.ofRows
private theorem box12112_25_gram1054_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1054_run0 0 0 2 3 (97337086921050) true = box12112_25_gram1054_right := by decide +kernel

private def box12112_25_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1054_left.bind (run row12112Orientation.signs 13 0x2143436264324281843143214310421081638132613240212130))).map Grid.toRows)
private def box12112_25_gram1055_run0 : Option (Grid 12) := box12112_25_gram1055_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1055_run0_eq : (box12112_25_gram1054_left.bind (run row12112Orientation.signs 13 0x2143436264324281843143214310421081638132613240212130)) = box12112_25_gram1055_run0 := by decide +kernel

private theorem box12112_25_gram1055_run : box12112_25_gram1054_left.bind (run row12112Orientation.signs 13 0x2143436264324281843143214310421081638132613240212130) = box12112_25_gram1055_run0 :=
  box12112_25_gram1055_run0_eq

def box12112_25_gram1055 : Tree 12 := .close 13 0x2143436264324281843143214310421081638132613240212130
private theorem box12112_25_gram1055_checked : box12112_25_gram1055.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1054_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1055_run (by decide +kernel)

private def box12112_25_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1054_right.bind (run row12112Orientation.signs 23 0x326442b3b2634263b372432164304230213042107283b26340634031432172804310421032107063603240212130))).map Grid.toRows)
private def box12112_25_gram1056_run0 : Option (Grid 12) := box12112_25_gram1056_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1056_run0_eq : (box12112_25_gram1054_right.bind (run row12112Orientation.signs 23 0x326442b3b2634263b372432164304230213042107283b26340634031432172804310421032107063603240212130)) = box12112_25_gram1056_run0 := by decide +kernel

private theorem box12112_25_gram1056_run : box12112_25_gram1054_right.bind (run row12112Orientation.signs 23 0x326442b3b2634263b372432164304230213042107283b26340634031432172804310421032107063603240212130) = box12112_25_gram1056_run0 :=
  box12112_25_gram1056_run0_eq

def box12112_25_gram1056 : Tree 12 := .close 23 0x326442b3b2634263b372432164304230213042107283b26340634031432172804310421032107063603240212130
private theorem box12112_25_gram1056_checked : box12112_25_gram1056.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1054_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1056_run (by decide +kernel)

def box12112_25_gram1054 : Tree 12 := .split 3 0xb387b860b063 2 3 (97337086921050) box12112_25_gram1055 box12112_25_gram1056
private theorem box12112_25_gram1054_checked : box12112_25_gram1054.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1053_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1054_run box12112_25_gram1054_left_eq box12112_25_gram1054_right_eq box12112_25_gram1055_checked box12112_25_gram1056_checked

private def box12112_25_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1053_right.bind (run row12112Orientation.signs 15 0x847184618621742174204285728371837263816370636382618286528132))).map Grid.toRows)
private def box12112_25_gram1057_run0 : Option (Grid 12) := box12112_25_gram1057_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1057_run0_eq : (box12112_25_gram1053_right.bind (run row12112Orientation.signs 15 0x847184618621742174204285728371837263816370636382618286528132)) = box12112_25_gram1057_run0 := by decide +kernel

private theorem box12112_25_gram1057_run : box12112_25_gram1053_right.bind (run row12112Orientation.signs 15 0x847184618621742174204285728371837263816370636382618286528132) = box12112_25_gram1057_run0 :=
  box12112_25_gram1057_run0_eq

def box12112_25_gram1057 : Tree 12 := .close 15 0x847184618621742174204285728371837263816370636382618286528132
private theorem box12112_25_gram1057_checked : box12112_25_gram1057.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1053_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1057_run (by decide +kernel)

def box12112_25_gram1053 : Tree 12 := .split 12 0x403143919362927172639162927176837263653261326032 2 8 (-83839848594067) box12112_25_gram1054 box12112_25_gram1057
private theorem box12112_25_gram1053_checked : box12112_25_gram1053.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1047_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1053_run box12112_25_gram1053_left_eq box12112_25_gram1053_right_eq box12112_25_gram1054_checked box12112_25_gram1057_checked

def box12112_25_gram1047 : Tree 12 := .split 2 0x42858652 3 6 (55104310989342) box12112_25_gram1048 box12112_25_gram1053
private theorem box12112_25_gram1047_checked : box12112_25_gram1047.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1035_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1047_run box12112_25_gram1047_left_eq box12112_25_gram1047_right_eq box12112_25_gram1048_checked box12112_25_gram1053_checked

def box12112_25_gram1035 : Tree 12 := .split 5 0x91639362927176836132 2 8 (-95180821442664) box12112_25_gram1036 box12112_25_gram1047
private theorem box12112_25_gram1035_checked : box12112_25_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1011_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1035_run box12112_25_gram1035_left_eq box12112_25_gram1035_right_eq box12112_25_gram1036_checked box12112_25_gram1047_checked

def box12112_25_gram1011 : Tree 12 := .split 1 0x7283 3 6 (43297677224781) box12112_25_gram1012 box12112_25_gram1035
private theorem box12112_25_gram1011_checked : box12112_25_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1010_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1011_run box12112_25_gram1011_left_eq box12112_25_gram1011_right_eq box12112_25_gram1012_checked box12112_25_gram1035_checked

private def box12112_25_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1010_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132))).map Grid.toRows)
private def box12112_25_gram1058_run0 : Option (Grid 12) := box12112_25_gram1058_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1058_run0_eq : (box12112_25_gram1010_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132)) = box12112_25_gram1058_run0 := by decide +kernel

private theorem box12112_25_gram1058_run : box12112_25_gram1010_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132) = box12112_25_gram1058_run0 :=
  box12112_25_gram1058_run0_eq

def box12112_25_gram1058 : Tree 12 := .close 8 0x84318421432142858163618286528132
private theorem box12112_25_gram1058_checked : box12112_25_gram1058.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1010_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1058_run (by decide +kernel)

def box12112_25_gram1010 : Tree 12 := .split 6 0x425151325120506365326032 2 8 (-72498875745469) box12112_25_gram1011 box12112_25_gram1058
private theorem box12112_25_gram1010_checked : box12112_25_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1009_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1010_run box12112_25_gram1010_left_eq box12112_25_gram1010_right_eq box12112_25_gram1011_checked box12112_25_gram1058_checked

private def box12112_25_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1009_right.bind (run row12112Orientation.signs 3 0x867376326132))).map Grid.toRows)
private def box12112_25_gram1059_run0 : Option (Grid 12) := box12112_25_gram1059_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1059_run0_eq : (box12112_25_gram1009_right.bind (run row12112Orientation.signs 3 0x867376326132)) = box12112_25_gram1059_run0 := by decide +kernel

private theorem box12112_25_gram1059_run : box12112_25_gram1009_right.bind (run row12112Orientation.signs 3 0x867376326132) = box12112_25_gram1059_run0 :=
  box12112_25_gram1059_run0_eq

private def box12112_25_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1059_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
private def box12112_25_gram1059_left : Option (Grid 12) := box12112_25_gram1059_leftRows.map Grid.ofRows
private theorem box12112_25_gram1059_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1059_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram1059_left := by decide +kernel

private def box12112_25_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1059_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
private def box12112_25_gram1059_right : Option (Grid 12) := box12112_25_gram1059_rightRows.map Grid.ofRows
private theorem box12112_25_gram1059_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1059_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram1059_right := by decide +kernel

private def box12112_25_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1059_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582))).map Grid.toRows)
private def box12112_25_gram1060_run0 : Option (Grid 12) := box12112_25_gram1060_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1060_run0_eq : (box12112_25_gram1059_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582)) = box12112_25_gram1060_run0 := by decide +kernel

private theorem box12112_25_gram1060_run : box12112_25_gram1059_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582) = box12112_25_gram1060_run0 :=
  box12112_25_gram1060_run0_eq

private def box12112_25_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1060_run0 0 0 3 6 (90524212283026) false).map Grid.toRows)
private def box12112_25_gram1060_left : Option (Grid 12) := box12112_25_gram1060_leftRows.map Grid.ofRows
private theorem box12112_25_gram1060_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1060_run0 0 0 3 6 (90524212283026) false = box12112_25_gram1060_left := by decide +kernel

private def box12112_25_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1060_run0 0 0 3 6 (90524212283026) true).map Grid.toRows)
private def box12112_25_gram1060_right : Option (Grid 12) := box12112_25_gram1060_rightRows.map Grid.ofRows
private theorem box12112_25_gram1060_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1060_run0 0 0 3 6 (90524212283026) true = box12112_25_gram1060_right := by decide +kernel

private def box12112_25_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1060_left.bind (run row12112Orientation.signs 20 0xb387b8604210439140319362916243919271a194726370639162b12076839163b063936261326032))).map Grid.toRows)
private def box12112_25_gram1061_run0 : Option (Grid 12) := box12112_25_gram1061_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1061_run0_eq : (box12112_25_gram1060_left.bind (run row12112Orientation.signs 20 0xb387b8604210439140319362916243919271a194726370639162b12076839163b063936261326032)) = box12112_25_gram1061_run0 := by decide +kernel

private theorem box12112_25_gram1061_run : box12112_25_gram1060_left.bind (run row12112Orientation.signs 20 0xb387b8604210439140319362916243919271a194726370639162b12076839163b063936261326032) = box12112_25_gram1061_run0 :=
  box12112_25_gram1061_run0_eq

private def box12112_25_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1061_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram1061_left : Option (Grid 12) := box12112_25_gram1061_leftRows.map Grid.ofRows
private theorem box12112_25_gram1061_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1061_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram1061_left := by decide +kernel

private def box12112_25_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1061_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram1061_right : Option (Grid 12) := box12112_25_gram1061_rightRows.map Grid.ofRows
private theorem box12112_25_gram1061_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1061_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram1061_right := by decide +kernel

private theorem box12112_25_gram1062_run : box12112_25_gram1061_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1061_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1061_left

private def box12112_25_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1061_left 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram1062_left : Option (Grid 12) := box12112_25_gram1062_leftRows.map Grid.ofRows
private theorem box12112_25_gram1062_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1061_left 0 0 3 6 (78717578518465) false = box12112_25_gram1062_left := by decide +kernel

private def box12112_25_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1061_left 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram1062_right : Option (Grid 12) := box12112_25_gram1062_rightRows.map Grid.ofRows
private theorem box12112_25_gram1062_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1061_left 0 0 3 6 (78717578518465) true = box12112_25_gram1062_right := by decide +kernel

private def box12112_25_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1062_left.bind (run row12112Orientation.signs 15 0x603163216194643040634031432142304210403143214391916261326032))).map Grid.toRows)
private def box12112_25_gram1063_run0 : Option (Grid 12) := box12112_25_gram1063_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1063_run0_eq : (box12112_25_gram1062_left.bind (run row12112Orientation.signs 15 0x603163216194643040634031432142304210403143214391916261326032)) = box12112_25_gram1063_run0 := by decide +kernel

private theorem box12112_25_gram1063_run : box12112_25_gram1062_left.bind (run row12112Orientation.signs 15 0x603163216194643040634031432142304210403143214391916261326032) = box12112_25_gram1063_run0 :=
  box12112_25_gram1063_run0_eq

def box12112_25_gram1063 : Tree 12 := .close 15 0x603163216194643040634031432142304210403143214391916261326032
private theorem box12112_25_gram1063_checked : box12112_25_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1062_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1063_run (by decide +kernel)

private def box12112_25_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1062_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261426143214230b387b1a46194b8734263b172b342a142b43240314321643042304296b26340314321643042304210b3877285b863403175214321b387b86372634391b387a1947683b863916261326032))).map Grid.toRows)
private def box12112_25_gram1064_run0 : Option (Grid 12) := box12112_25_gram1064_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1064_run0_eq : (box12112_25_gram1062_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261426143214230b387b1a46194b8734263b172b342a142b43240314321643042304296b26340314321643042304210b3877285b863403175214321b387b86372634391b387a1947683b863916261326032)) = box12112_25_gram1064_run0 := by decide +kernel

private def box12112_25_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1064_run0.bind (run row12112Orientation.signs 12 0xb172b142b432b261426143214230b387b1a46194b8734263))).map Grid.toRows)
private def box12112_25_gram1064_run32 : Option (Grid 12) := box12112_25_gram1064_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1064_run32_eq : (box12112_25_gram1064_run0.bind (run row12112Orientation.signs 12 0xb172b142b432b261426143214230b387b1a46194b8734263)) = box12112_25_gram1064_run32 := by decide +kernel

private theorem box12112_25_gram1064_run : box12112_25_gram1062_right.bind (run row12112Orientation.signs 44 0xb172b142b432b261426143214230b387b1a46194b8734263b172b342a142b43240314321643042304296b26340314321643042304210b3877285b863403175214321b387b86372634391b387a1947683b863916261326032) = box12112_25_gram1064_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb172b142b432b261426143214230b387b1a46194b8734263b172b342a142b43240314321643042304296b26340314321643042304210b3877285b863403175214321b387b86372634391b387a1947683b863916261326032 box12112_25_gram1064_run0_eq (box12112_25_gram1064_run32_eq)

def box12112_25_gram1064 : Tree 12 := .close 44 0xb172b142b432b261426143214230b387b1a46194b8734263b172b342a142b43240314321643042304296b26340314321643042304210b3877285b863403175214321b387b86372634391b387a1947683b863916261326032
private theorem box12112_25_gram1064_checked : box12112_25_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1062_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1064_run (by decide +kernel)

def box12112_25_gram1062 : Tree 12 := .split 0 0x0 3 6 (78717578518465) box12112_25_gram1063 box12112_25_gram1064
private theorem box12112_25_gram1062_checked : box12112_25_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1061_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1062_run box12112_25_gram1062_left_eq box12112_25_gram1062_right_eq box12112_25_gram1063_checked box12112_25_gram1064_checked

private def box12112_25_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1061_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b261426143214230b1a4a19461944263a982b1729162a142b4329261a24140314321643042306194b26340634031432164304230b38740314321b8604285b0637280))).map Grid.toRows)
private def box12112_25_gram1065_run0 : Option (Grid 12) := box12112_25_gram1065_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1065_run0_eq : (box12112_25_gram1061_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b261426143214230b1a4a19461944263a982b1729162a142b4329261a24140314321643042306194b26340634031432164304230b38740314321b8604285b0637280)) = box12112_25_gram1065_run0 := by decide +kernel

private def box12112_25_gram1065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1065_run0.bind (run row12112Orientation.signs 4 0x71b2b142b432b261))).map Grid.toRows)
private def box12112_25_gram1065_run32 : Option (Grid 12) := box12112_25_gram1065_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1065_run32_eq : (box12112_25_gram1065_run0.bind (run row12112Orientation.signs 4 0x71b2b142b432b261)) = box12112_25_gram1065_run32 := by decide +kernel

private theorem box12112_25_gram1065_run : box12112_25_gram1061_right.bind (run row12112Orientation.signs 36 0x71b2b142b432b261426143214230b1a4a19461944263a982b1729162a142b4329261a24140314321643042306194b26340634031432164304230b38740314321b8604285b0637280) = box12112_25_gram1065_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x71b2b142b432b261426143214230b1a4a19461944263a982b1729162a142b4329261a24140314321643042306194b26340634031432164304230b38740314321b8604285b0637280 box12112_25_gram1065_run0_eq (box12112_25_gram1065_run32_eq)

def box12112_25_gram1065 : Tree 12 := .close 36 0x71b2b142b432b261426143214230b1a4a19461944263a982b1729162a142b4329261a24140314321643042306194b26340634031432164304230b38740314321b8604285b0637280
private theorem box12112_25_gram1065_checked : box12112_25_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1061_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1065_run (by decide +kernel)

def box12112_25_gram1061 : Tree 12 := .split 20 0xb387b8604210439140319362916243919271a194726370639162b12076839163b063936261326032 2 8 (-95180821442664) box12112_25_gram1062 box12112_25_gram1065
private theorem box12112_25_gram1061_checked : box12112_25_gram1061.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1060_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1061_run box12112_25_gram1061_left_eq box12112_25_gram1061_right_eq box12112_25_gram1062_checked box12112_25_gram1065_checked

private def box12112_25_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1060_right.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230403143214210b387b86343914031936243919271a194726391629271b120b3877683b863b0639362916261326032))).map Grid.toRows)
private def box12112_25_gram1066_run0 : Option (Grid 12) := box12112_25_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1066_run0_eq : (box12112_25_gram1060_right.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230403143214210b387b86343914031936243919271a194726391629271b120b3877683b863b0639362916261326032)) = box12112_25_gram1066_run0 := by decide +kernel

private def box12112_25_gram1066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1066_run0.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321))).map Grid.toRows)
private def box12112_25_gram1066_run32 : Option (Grid 12) := box12112_25_gram1066_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1066_run32_eq : (box12112_25_gram1066_run0.bind (run row12112Orientation.signs 32 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321)) = box12112_25_gram1066_run32 := by decide +kernel

private def box12112_25_gram1066_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1066_run32.bind (run row12112Orientation.signs 2 0xb271b241))).map Grid.toRows)
private def box12112_25_gram1066_run64 : Option (Grid 12) := box12112_25_gram1066_run64Rows.map Grid.ofRows
private theorem box12112_25_gram1066_run64_eq : (box12112_25_gram1066_run32.bind (run row12112Orientation.signs 2 0xb271b241)) = box12112_25_gram1066_run64 := by decide +kernel

private theorem box12112_25_gram1066_run : box12112_25_gram1060_right.bind (run row12112Orientation.signs 66 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230403143214210b387b86343914031936243919271a194726391629271b120b3877683b863b0639362916261326032) = box12112_25_gram1066_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230403143214210b387b86343914031936243919271a194726391629271b120b3877683b863b0639362916261326032 box12112_25_gram1066_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432643240314321 box12112_25_gram1066_run32_eq (box12112_25_gram1066_run64_eq))

def box12112_25_gram1066 : Tree 12 := .close 66 0xb271b2417231429671b2b172b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230403143214210b387b86343914031936243919271a194726391629271b120b3877683b863b0639362916261326032
private theorem box12112_25_gram1066_checked : box12112_25_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1060_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1066_run (by decide +kernel)

def box12112_25_gram1060 : Tree 12 := .split 7 0x4251513251626532927172836582 3 6 (90524212283026) box12112_25_gram1061 box12112_25_gram1066
private theorem box12112_25_gram1060_checked : box12112_25_gram1060.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1059_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1060_run box12112_25_gram1060_left_eq box12112_25_gram1060_right_eq box12112_25_gram1061_checked box12112_25_gram1066_checked

private def box12112_25_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1059_right.bind (run row12112Orientation.signs 7 0x2186618321838163618286328132))).map Grid.toRows)
private def box12112_25_gram1067_run0 : Option (Grid 12) := box12112_25_gram1067_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1067_run0_eq : (box12112_25_gram1059_right.bind (run row12112Orientation.signs 7 0x2186618321838163618286328132)) = box12112_25_gram1067_run0 := by decide +kernel

private theorem box12112_25_gram1067_run : box12112_25_gram1059_right.bind (run row12112Orientation.signs 7 0x2186618321838163618286328132) = box12112_25_gram1067_run0 :=
  box12112_25_gram1067_run0_eq

def box12112_25_gram1067 : Tree 12 := .close 7 0x2186618321838163618286328132
private theorem box12112_25_gram1067_checked : box12112_25_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1059_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1067_run (by decide +kernel)

def box12112_25_gram1059 : Tree 12 := .split 3 0x867376326132 2 8 (-72498875745469) box12112_25_gram1060 box12112_25_gram1067
private theorem box12112_25_gram1059_checked : box12112_25_gram1059.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1009_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1059_run box12112_25_gram1059_left_eq box12112_25_gram1059_right_eq box12112_25_gram1060_checked box12112_25_gram1067_checked

def box12112_25_gram1009 : Tree 12 := .split 16 0x2130421032102130321072832130321021303210213061203210603272302130 3 6 (66910944753904) box12112_25_gram1010 box12112_25_gram1059
theorem box12112_25_gram1009_checked : box12112_25_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram901_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1009_run box12112_25_gram1009_left_eq box12112_25_gram1009_right_eq box12112_25_gram1010_checked box12112_25_gram1059_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
