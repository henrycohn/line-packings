module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram974_right.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_29_gram1024_run0 : Option (Grid 12) := box12112_29_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1024_run0_eq : (box12112_29_gram974_right.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_29_gram1024_run0 := by decide +kernel

private theorem box12112_29_gram1024_run : box12112_29_gram974_right.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_29_gram1024_run0 :=
  box12112_29_gram1024_run0_eq

private def box12112_29_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1024_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram1024_left : Option (Grid 12) := box12112_29_gram1024_leftRows.map Grid.ofRows
private theorem box12112_29_gram1024_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1024_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram1024_left := by decide +kernel

private def box12112_29_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1024_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram1024_right : Option (Grid 12) := box12112_29_gram1024_rightRows.map Grid.ofRows
private theorem box12112_29_gram1024_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1024_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram1024_right := by decide +kernel

private theorem box12112_29_gram1025_run : box12112_29_gram1024_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1024_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1024_left

private def box12112_29_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1024_left 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram1025_left : Option (Grid 12) := box12112_29_gram1025_leftRows.map Grid.ofRows
private theorem box12112_29_gram1025_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1024_left 0 0 2 3 (76785105136809) false = box12112_29_gram1025_left := by decide +kernel

private def box12112_29_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1024_left 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram1025_right : Option (Grid 12) := box12112_29_gram1025_rightRows.map Grid.ofRows
private theorem box12112_29_gram1025_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1024_left 0 0 2 3 (76785105136809) true = box12112_29_gram1025_right := by decide +kernel

private def box12112_29_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1025_left.bind (run row12112Orientation.signs 5 0x92717263b16261322130))).map Grid.toRows)
private def box12112_29_gram1026_run0 : Option (Grid 12) := box12112_29_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1026_run0_eq : (box12112_29_gram1025_left.bind (run row12112Orientation.signs 5 0x92717263b16261322130)) = box12112_29_gram1026_run0 := by decide +kernel

private theorem box12112_29_gram1026_run : box12112_29_gram1025_left.bind (run row12112Orientation.signs 5 0x92717263b16261322130) = box12112_29_gram1026_run0 :=
  box12112_29_gram1026_run0_eq

private def box12112_29_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1026_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram1026_left : Option (Grid 12) := box12112_29_gram1026_leftRows.map Grid.ofRows
private theorem box12112_29_gram1026_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1026_run0 0 0 3 6 (56621790610040) false = box12112_29_gram1026_left := by decide +kernel

private def box12112_29_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1026_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram1026_right : Option (Grid 12) := box12112_29_gram1026_rightRows.map Grid.ofRows
private theorem box12112_29_gram1026_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1026_run0 0 0 3 6 (56621790610040) true = box12112_29_gram1026_right := by decide +kernel

private def box12112_29_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1026_left.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_29_gram1027_run0 : Option (Grid 12) := box12112_29_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1027_run0_eq : (box12112_29_gram1026_left.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_29_gram1027_run0 := by decide +kernel

private theorem box12112_29_gram1027_run : box12112_29_gram1026_left.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_29_gram1027_run0 :=
  box12112_29_gram1027_run0_eq

private def box12112_29_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1027_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1027_left : Option (Grid 12) := box12112_29_gram1027_leftRows.map Grid.ofRows
private theorem box12112_29_gram1027_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1027_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1027_left := by decide +kernel

private def box12112_29_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1027_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1027_right : Option (Grid 12) := box12112_29_gram1027_rightRows.map Grid.ofRows
private theorem box12112_29_gram1027_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1027_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1027_right := by decide +kernel

private def box12112_29_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1027_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729286b2638163b37286328673b263763272837285756365325382))).map Grid.toRows)
private def box12112_29_gram1028_run0 : Option (Grid 12) := box12112_29_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1028_run0_eq : (box12112_29_gram1027_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729286b2638163b37286328673b263763272837285756365325382)) = box12112_29_gram1028_run0 := by decide +kernel

private theorem box12112_29_gram1028_run : box12112_29_gram1027_left.bind (run row12112Orientation.signs 17 0xb263b372b263b3729286b2638163b37286328673b263763272837285756365325382) = box12112_29_gram1028_run0 :=
  box12112_29_gram1028_run0_eq

private def box12112_29_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1028_run0 0 0 2 3 (68875441724647) false).map Grid.toRows)
private def box12112_29_gram1028_left : Option (Grid 12) := box12112_29_gram1028_leftRows.map Grid.ofRows
private theorem box12112_29_gram1028_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1028_run0 0 0 2 3 (68875441724647) false = box12112_29_gram1028_left := by decide +kernel

private def box12112_29_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1028_run0 0 0 2 3 (68875441724647) true).map Grid.toRows)
private def box12112_29_gram1028_right : Option (Grid 12) := box12112_29_gram1028_rightRows.map Grid.ofRows
private theorem box12112_29_gram1028_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1028_run0 0 0 2 3 (68875441724647) true = box12112_29_gram1028_right := by decide +kernel

private def box12112_29_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1028_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26381635382518291628132613251322130))).map Grid.toRows)
private def box12112_29_gram1029_run0 : Option (Grid 12) := box12112_29_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1029_run0_eq : (box12112_29_gram1028_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26381635382518291628132613251322130)) = box12112_29_gram1029_run0 := by decide +kernel

private theorem box12112_29_gram1029_run : box12112_29_gram1028_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b26381635382518291628132613251322130) = box12112_29_gram1029_run0 :=
  box12112_29_gram1029_run0_eq

def box12112_29_gram1029 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b26381635382518291628132613251322130
private theorem box12112_29_gram1029_checked : box12112_29_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1028_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1029_run (by decide +kernel)

private def box12112_29_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1028_right.bind (run row12112Orientation.signs 29 0x51a4a152a2b1546151bab1a5b563b263b372b172a15265327132a2b1b1a5a1947283b563b26353825182b37291626532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram1030_run0 : Option (Grid 12) := box12112_29_gram1030_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1030_run0_eq : (box12112_29_gram1028_right.bind (run row12112Orientation.signs 29 0x51a4a152a2b1546151bab1a5b563b263b372b172a15265327132a2b1b1a5a1947283b563b26353825182b37291626532b1328132613251322130)) = box12112_29_gram1030_run0 := by decide +kernel

private theorem box12112_29_gram1030_run : box12112_29_gram1028_right.bind (run row12112Orientation.signs 29 0x51a4a152a2b1546151bab1a5b563b263b372b172a15265327132a2b1b1a5a1947283b563b26353825182b37291626532b1328132613251322130) = box12112_29_gram1030_run0 :=
  box12112_29_gram1030_run0_eq

def box12112_29_gram1030 : Tree 12 := .close 29 0x51a4a152a2b1546151bab1a5b563b263b372b172a15265327132a2b1b1a5a1947283b563b26353825182b37291626532b1328132613251322130
private theorem box12112_29_gram1030_checked : box12112_29_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1028_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1030_run (by decide +kernel)

def box12112_29_gram1028 : Tree 12 := .split 17 0xb263b372b263b3729286b2638163b37286328673b263763272837285756365325382 2 3 (68875441724647) box12112_29_gram1029 box12112_29_gram1030
private theorem box12112_29_gram1028_checked : box12112_29_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1027_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1028_run box12112_29_gram1028_left_eq box12112_29_gram1028_right_eq box12112_29_gram1029_checked box12112_29_gram1030_checked

private def box12112_29_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1027_right.bind (run row12112Orientation.signs 19 0x8641843143212130431042964096928690868063906281326032648132868465816365828632))).map Grid.toRows)
private def box12112_29_gram1031_run0 : Option (Grid 12) := box12112_29_gram1031_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1031_run0_eq : (box12112_29_gram1027_right.bind (run row12112Orientation.signs 19 0x8641843143212130431042964096928690868063906281326032648132868465816365828632)) = box12112_29_gram1031_run0 := by decide +kernel

private theorem box12112_29_gram1031_run : box12112_29_gram1027_right.bind (run row12112Orientation.signs 19 0x8641843143212130431042964096928690868063906281326032648132868465816365828632) = box12112_29_gram1031_run0 :=
  box12112_29_gram1031_run0_eq

def box12112_29_gram1031 : Tree 12 := .close 19 0x8641843143212130431042964096928690868063906281326032648132868465816365828632
private theorem box12112_29_gram1031_checked : box12112_29_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1027_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1031_run (by decide +kernel)

def box12112_29_gram1027 : Tree 12 := .split 3 0x768386526532 2 8 (-108078129635757) box12112_29_gram1028 box12112_29_gram1031
private theorem box12112_29_gram1027_checked : box12112_29_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1026_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1027_run box12112_29_gram1027_left_eq box12112_29_gram1027_right_eq box12112_29_gram1028_checked box12112_29_gram1031_checked

private def box12112_29_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1026_right.bind (run row12112Orientation.signs 6 0x726376839163936286526532))).map Grid.toRows)
private def box12112_29_gram1032_run0 : Option (Grid 12) := box12112_29_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1032_run0_eq : (box12112_29_gram1026_right.bind (run row12112Orientation.signs 6 0x726376839163936286526532)) = box12112_29_gram1032_run0 := by decide +kernel

private theorem box12112_29_gram1032_run : box12112_29_gram1026_right.bind (run row12112Orientation.signs 6 0x726376839163936286526532) = box12112_29_gram1032_run0 :=
  box12112_29_gram1032_run0_eq

private def box12112_29_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1032_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1032_left : Option (Grid 12) := box12112_29_gram1032_leftRows.map Grid.ofRows
private theorem box12112_29_gram1032_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1032_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1032_left := by decide +kernel

private def box12112_29_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1032_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1032_right : Option (Grid 12) := box12112_29_gram1032_rightRows.map Grid.ofRows
private theorem box12112_29_gram1032_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1032_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1032_right := by decide +kernel

private def box12112_29_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1032_left.bind (run row12112Orientation.signs 15 0xb263b3729286863286738173b263b37276327132728372857563b2635382))).map Grid.toRows)
private def box12112_29_gram1033_run0 : Option (Grid 12) := box12112_29_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1033_run0_eq : (box12112_29_gram1032_left.bind (run row12112Orientation.signs 15 0xb263b3729286863286738173b263b37276327132728372857563b2635382)) = box12112_29_gram1033_run0 := by decide +kernel

private theorem box12112_29_gram1033_run : box12112_29_gram1032_left.bind (run row12112Orientation.signs 15 0xb263b3729286863286738173b263b37276327132728372857563b2635382) = box12112_29_gram1033_run0 :=
  box12112_29_gram1033_run0_eq

private def box12112_29_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1033_run0 0 0 2 3 (68875441724647) false).map Grid.toRows)
private def box12112_29_gram1033_left : Option (Grid 12) := box12112_29_gram1033_leftRows.map Grid.ofRows
private theorem box12112_29_gram1033_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1033_run0 0 0 2 3 (68875441724647) false = box12112_29_gram1033_left := by decide +kernel

private def box12112_29_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1033_run0 0 0 2 3 (68875441724647) true).map Grid.toRows)
private def box12112_29_gram1033_right : Option (Grid 12) := box12112_29_gram1033_rightRows.map Grid.ofRows
private theorem box12112_29_gram1033_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1033_run0 0 0 2 3 (68875441724647) true = box12112_29_gram1033_right := by decide +kernel

private def box12112_29_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1033_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram1034_run0 : Option (Grid 12) := box12112_29_gram1034_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1034_run0_eq : (box12112_29_gram1033_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130)) = box12112_29_gram1034_run0 := by decide +kernel

private theorem box12112_29_gram1034_run : box12112_29_gram1033_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130) = box12112_29_gram1034_run0 :=
  box12112_29_gram1034_run0_eq

def box12112_29_gram1034 : Tree 12 := .close 12 0xb1a5a194b5635382518291626532b1328132613251322130
private theorem box12112_29_gram1034_checked : box12112_29_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1033_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1034_run (by decide +kernel)

private def box12112_29_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1033_right.bind (run row12112Orientation.signs 23 0xb142b43242b14391425151ba54969586b1a5a194b563b26353825182b372936291626532b1328132613251322130))).map Grid.toRows)
private def box12112_29_gram1035_run0 : Option (Grid 12) := box12112_29_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1035_run0_eq : (box12112_29_gram1033_right.bind (run row12112Orientation.signs 23 0xb142b43242b14391425151ba54969586b1a5a194b563b26353825182b372936291626532b1328132613251322130)) = box12112_29_gram1035_run0 := by decide +kernel

private theorem box12112_29_gram1035_run : box12112_29_gram1033_right.bind (run row12112Orientation.signs 23 0xb142b43242b14391425151ba54969586b1a5a194b563b26353825182b372936291626532b1328132613251322130) = box12112_29_gram1035_run0 :=
  box12112_29_gram1035_run0_eq

def box12112_29_gram1035 : Tree 12 := .close 23 0xb142b43242b14391425151ba54969586b1a5a194b563b26353825182b372936291626532b1328132613251322130
private theorem box12112_29_gram1035_checked : box12112_29_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1033_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1035_run (by decide +kernel)

def box12112_29_gram1033 : Tree 12 := .split 15 0xb263b3729286863286738173b263b37276327132728372857563b2635382 2 3 (68875441724647) box12112_29_gram1034 box12112_29_gram1035
private theorem box12112_29_gram1033_checked : box12112_29_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1032_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1033_run box12112_29_gram1033_left_eq box12112_29_gram1033_right_eq box12112_29_gram1034_checked box12112_29_gram1035_checked

private def box12112_29_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1032_right.bind (run row12112Orientation.signs 32 0x51baa1b9a197b986a986978691865186b176a7b5b1a5a685a194768371836183b863b563756381637582658261825182b372b17291628632653281326132513292717283b26372638163638253828652))).map Grid.toRows)
private def box12112_29_gram1036_run0 : Option (Grid 12) := box12112_29_gram1036_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1036_run0_eq : (box12112_29_gram1032_right.bind (run row12112Orientation.signs 32 0x51baa1b9a197b986a986978691865186b176a7b5b1a5a685a194768371836183b863b563756381637582658261825182b372b17291628632653281326132513292717283b26372638163638253828652)) = box12112_29_gram1036_run0 := by decide +kernel

private def box12112_29_gram1036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1036_run0.bind (run row12112Orientation.signs 8 0x51baa1b9a197b986a986978691865186))).map Grid.toRows)
private def box12112_29_gram1036_run32 : Option (Grid 12) := box12112_29_gram1036_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1036_run32_eq : (box12112_29_gram1036_run0.bind (run row12112Orientation.signs 8 0x51baa1b9a197b986a986978691865186)) = box12112_29_gram1036_run32 := by decide +kernel

private theorem box12112_29_gram1036_run : box12112_29_gram1032_right.bind (run row12112Orientation.signs 40 0x51baa1b9a197b986a986978691865186b176a7b5b1a5a685a194768371836183b863b563756381637582658261825182b372b17291628632653281326132513292717283b26372638163638253828652) = box12112_29_gram1036_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51baa1b9a197b986a986978691865186b176a7b5b1a5a685a194768371836183b863b563756381637582658261825182b372b17291628632653281326132513292717283b26372638163638253828652 box12112_29_gram1036_run0_eq (box12112_29_gram1036_run32_eq)

def box12112_29_gram1036 : Tree 12 := .close 40 0x51baa1b9a197b986a986978691865186b176a7b5b1a5a685a194768371836183b863b563756381637582658261825182b372b17291628632653281326132513292717283b26372638163638253828652
private theorem box12112_29_gram1036_checked : box12112_29_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1032_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1036_run (by decide +kernel)

def box12112_29_gram1032 : Tree 12 := .split 6 0x726376839163936286526532 2 8 (-108078129635757) box12112_29_gram1033 box12112_29_gram1036
private theorem box12112_29_gram1032_checked : box12112_29_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1026_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1032_run box12112_29_gram1032_left_eq box12112_29_gram1032_right_eq box12112_29_gram1033_checked box12112_29_gram1036_checked

def box12112_29_gram1026 : Tree 12 := .split 5 0x92717263b16261322130 3 6 (56621790610040) box12112_29_gram1027 box12112_29_gram1032
private theorem box12112_29_gram1026_checked : box12112_29_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1025_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1026_run box12112_29_gram1026_left_eq box12112_29_gram1026_right_eq box12112_29_gram1027_checked box12112_29_gram1032_checked

private def box12112_29_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1025_right.bind (run row12112Orientation.signs 8 0x927175217283b1626132513272302130))).map Grid.toRows)
private def box12112_29_gram1037_run0 : Option (Grid 12) := box12112_29_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1037_run0_eq : (box12112_29_gram1025_right.bind (run row12112Orientation.signs 8 0x927175217283b1626132513272302130)) = box12112_29_gram1037_run0 := by decide +kernel

private theorem box12112_29_gram1037_run : box12112_29_gram1025_right.bind (run row12112Orientation.signs 8 0x927175217283b1626132513272302130) = box12112_29_gram1037_run0 :=
  box12112_29_gram1037_run0_eq

private def box12112_29_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1037_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram1037_left : Option (Grid 12) := box12112_29_gram1037_leftRows.map Grid.ofRows
private theorem box12112_29_gram1037_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1037_run0 0 0 3 6 (56621790610040) false = box12112_29_gram1037_left := by decide +kernel

private def box12112_29_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1037_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram1037_right : Option (Grid 12) := box12112_29_gram1037_rightRows.map Grid.ofRows
private theorem box12112_29_gram1037_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1037_run0 0 0 3 6 (56621790610040) true = box12112_29_gram1037_right := by decide +kernel

private def box12112_29_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1037_left.bind (run row12112Orientation.signs 2 0x91639362))).map Grid.toRows)
private def box12112_29_gram1038_run0 : Option (Grid 12) := box12112_29_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1038_run0_eq : (box12112_29_gram1037_left.bind (run row12112Orientation.signs 2 0x91639362)) = box12112_29_gram1038_run0 := by decide +kernel

private theorem box12112_29_gram1038_run : box12112_29_gram1037_left.bind (run row12112Orientation.signs 2 0x91639362) = box12112_29_gram1038_run0 :=
  box12112_29_gram1038_run0_eq

private def box12112_29_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1038_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1038_left : Option (Grid 12) := box12112_29_gram1038_leftRows.map Grid.ofRows
private theorem box12112_29_gram1038_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1038_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1038_left := by decide +kernel

private def box12112_29_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1038_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1038_right : Option (Grid 12) := box12112_29_gram1038_rightRows.map Grid.ofRows
private theorem box12112_29_gram1038_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1038_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1038_right := by decide +kernel

private def box12112_29_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1038_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram1039_run0 : Option (Grid 12) := box12112_29_gram1039_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1039_run0_eq : (box12112_29_gram1038_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram1039_run0 := by decide +kernel

private theorem box12112_29_gram1039_run : box12112_29_gram1038_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram1039_run0 :=
  box12112_29_gram1039_run0_eq

private def box12112_29_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1039_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1039_left : Option (Grid 12) := box12112_29_gram1039_leftRows.map Grid.ofRows
private theorem box12112_29_gram1039_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1039_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1039_left := by decide +kernel

private def box12112_29_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1039_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1039_right : Option (Grid 12) := box12112_29_gram1039_rightRows.map Grid.ofRows
private theorem box12112_29_gram1039_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1039_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1039_right := by decide +kernel

private def box12112_29_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1039_left.bind (run row12112Orientation.signs 20 0x61946430406340314321421040314321439142514210918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_29_gram1040_run0 : Option (Grid 12) := box12112_29_gram1040_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1040_run0_eq : (box12112_29_gram1039_left.bind (run row12112Orientation.signs 20 0x61946430406340314321421040314321439142514210918393628152813261325132603292712130)) = box12112_29_gram1040_run0 := by decide +kernel

private theorem box12112_29_gram1040_run : box12112_29_gram1039_left.bind (run row12112Orientation.signs 20 0x61946430406340314321421040314321439142514210918393628152813261325132603292712130) = box12112_29_gram1040_run0 :=
  box12112_29_gram1040_run0_eq

def box12112_29_gram1040 : Tree 12 := .close 20 0x61946430406340314321421040314321439142514210918393628152813261325132603292712130
private theorem box12112_29_gram1040_checked : box12112_29_gram1040.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1039_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1040_run (by decide +kernel)

private def box12112_29_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1039_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130))).map Grid.toRows)
private def box12112_29_gram1041_run0 : Option (Grid 12) := box12112_29_gram1041_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1041_run0_eq : (box12112_29_gram1039_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130)) = box12112_29_gram1041_run0 := by decide +kernel

private theorem box12112_29_gram1041_run : box12112_29_gram1039_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130) = box12112_29_gram1041_run0 :=
  box12112_29_gram1041_run0_eq

def box12112_29_gram1041 : Tree 12 := .close 12 0x619464304031432143914210918342538132613260322130
private theorem box12112_29_gram1041_checked : box12112_29_gram1041.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1039_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1041_run (by decide +kernel)

def box12112_29_gram1039 : Tree 12 := .split 1 0x7283 2 3 (84694768548971) box12112_29_gram1040 box12112_29_gram1041
private theorem box12112_29_gram1039_checked : box12112_29_gram1039.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1038_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1039_run box12112_29_gram1039_left_eq box12112_29_gram1039_right_eq box12112_29_gram1040_checked box12112_29_gram1041_checked

private def box12112_29_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1038_right.bind (run row12112Orientation.signs 2 0x72854285))).map Grid.toRows)
private def box12112_29_gram1042_run0 : Option (Grid 12) := box12112_29_gram1042_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1042_run0_eq : (box12112_29_gram1038_right.bind (run row12112Orientation.signs 2 0x72854285)) = box12112_29_gram1042_run0 := by decide +kernel

private theorem box12112_29_gram1042_run : box12112_29_gram1038_right.bind (run row12112Orientation.signs 2 0x72854285) = box12112_29_gram1042_run0 :=
  box12112_29_gram1042_run0_eq

private def box12112_29_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1042_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1042_left : Option (Grid 12) := box12112_29_gram1042_leftRows.map Grid.ofRows
private theorem box12112_29_gram1042_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1042_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1042_left := by decide +kernel

private def box12112_29_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1042_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1042_right : Option (Grid 12) := box12112_29_gram1042_rightRows.map Grid.ofRows
private theorem box12112_29_gram1042_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1042_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1042_right := by decide +kernel

private def box12112_29_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1042_left.bind (run row12112Orientation.signs 32 0x5041543150314031432151bab1a5b563425343b25182b372b172813243915461425154969586b263b372936281528632653271325132a1947283b2635382916286526532613292712130))).map Grid.toRows)
private def box12112_29_gram1043_run0 : Option (Grid 12) := box12112_29_gram1043_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1043_run0_eq : (box12112_29_gram1042_left.bind (run row12112Orientation.signs 32 0x5041543150314031432151bab1a5b563425343b25182b372b172813243915461425154969586b263b372936281528632653271325132a1947283b2635382916286526532613292712130)) = box12112_29_gram1043_run0 := by decide +kernel

private def box12112_29_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1043_run0.bind (run row12112Orientation.signs 5 0x50415431503140314321))).map Grid.toRows)
private def box12112_29_gram1043_run32 : Option (Grid 12) := box12112_29_gram1043_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1043_run32_eq : (box12112_29_gram1043_run0.bind (run row12112Orientation.signs 5 0x50415431503140314321)) = box12112_29_gram1043_run32 := by decide +kernel

private theorem box12112_29_gram1043_run : box12112_29_gram1042_left.bind (run row12112Orientation.signs 37 0x5041543150314031432151bab1a5b563425343b25182b372b172813243915461425154969586b263b372936281528632653271325132a1947283b2635382916286526532613292712130) = box12112_29_gram1043_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x5041543150314031432151bab1a5b563425343b25182b372b172813243915461425154969586b263b372936281528632653271325132a1947283b2635382916286526532613292712130 box12112_29_gram1043_run0_eq (box12112_29_gram1043_run32_eq)

def box12112_29_gram1043 : Tree 12 := .close 37 0x5041543150314031432151bab1a5b563425343b25182b372b172813243915461425154969586b263b372936281528632653271325132a1947283b2635382916286526532613292712130
private theorem box12112_29_gram1043_checked : box12112_29_gram1043.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1042_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1043_run (by decide +kernel)

private def box12112_29_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1042_right.bind (run row12112Orientation.signs 6 0x926142109162613292712130))).map Grid.toRows)
private def box12112_29_gram1044_run0 : Option (Grid 12) := box12112_29_gram1044_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1044_run0_eq : (box12112_29_gram1042_right.bind (run row12112Orientation.signs 6 0x926142109162613292712130)) = box12112_29_gram1044_run0 := by decide +kernel

private theorem box12112_29_gram1044_run : box12112_29_gram1042_right.bind (run row12112Orientation.signs 6 0x926142109162613292712130) = box12112_29_gram1044_run0 :=
  box12112_29_gram1044_run0_eq

private def box12112_29_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1044_run0 0 0 3 6 (50748420181868) false).map Grid.toRows)
private def box12112_29_gram1044_left : Option (Grid 12) := box12112_29_gram1044_leftRows.map Grid.ofRows
private theorem box12112_29_gram1044_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1044_run0 0 0 3 6 (50748420181868) false = box12112_29_gram1044_left := by decide +kernel

private def box12112_29_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1044_run0 0 0 3 6 (50748420181868) true).map Grid.toRows)
private def box12112_29_gram1044_right : Option (Grid 12) := box12112_29_gram1044_rightRows.map Grid.ofRows
private theorem box12112_29_gram1044_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1044_run0 0 0 3 6 (50748420181868) true = box12112_29_gram1044_right := by decide +kernel

private def box12112_29_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1044_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032))).map Grid.toRows)
private def box12112_29_gram1045_run0 : Option (Grid 12) := box12112_29_gram1045_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1045_run0_eq : (box12112_29_gram1044_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032)) = box12112_29_gram1045_run0 := by decide +kernel

private theorem box12112_29_gram1045_run : box12112_29_gram1044_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032) = box12112_29_gram1045_run0 :=
  box12112_29_gram1045_run0_eq

def box12112_29_gram1045 : Tree 12 := .close 9 0x619464304031432143919362916261326032
private theorem box12112_29_gram1045_checked : box12112_29_gram1045.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1044_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1045_run (by decide +kernel)

private def box12112_29_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1044_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032))).map Grid.toRows)
private def box12112_29_gram1046_run0 : Option (Grid 12) := box12112_29_gram1046_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1046_run0_eq : (box12112_29_gram1044_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032)) = box12112_29_gram1046_run0 := by decide +kernel

private theorem box12112_29_gram1046_run : box12112_29_gram1044_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032) = box12112_29_gram1046_run0 :=
  box12112_29_gram1046_run0_eq

def box12112_29_gram1046 : Tree 12 := .close 7 0x6194643040314321439193626032
private theorem box12112_29_gram1046_checked : box12112_29_gram1046.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1044_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1046_run (by decide +kernel)

def box12112_29_gram1044 : Tree 12 := .split 6 0x926142109162613292712130 3 6 (50748420181868) box12112_29_gram1045 box12112_29_gram1046
private theorem box12112_29_gram1044_checked : box12112_29_gram1044.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1042_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1044_run box12112_29_gram1044_left_eq box12112_29_gram1044_right_eq box12112_29_gram1045_checked box12112_29_gram1046_checked

def box12112_29_gram1042 : Tree 12 := .split 2 0x72854285 2 3 (84694768548971) box12112_29_gram1043 box12112_29_gram1044
private theorem box12112_29_gram1042_checked : box12112_29_gram1042.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1038_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1042_run box12112_29_gram1042_left_eq box12112_29_gram1042_right_eq box12112_29_gram1043_checked box12112_29_gram1044_checked

def box12112_29_gram1038 : Tree 12 := .split 2 0x91639362 2 8 (-108078129635757) box12112_29_gram1039 box12112_29_gram1042
private theorem box12112_29_gram1038_checked : box12112_29_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1037_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1038_run box12112_29_gram1038_left_eq box12112_29_gram1038_right_eq box12112_29_gram1039_checked box12112_29_gram1042_checked

private def box12112_29_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1037_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_29_gram1047_run0 : Option (Grid 12) := box12112_29_gram1047_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1047_run0_eq : (box12112_29_gram1037_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_29_gram1047_run0 := by decide +kernel

private theorem box12112_29_gram1047_run : box12112_29_gram1037_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_29_gram1047_run0 :=
  box12112_29_gram1047_run0_eq

private def box12112_29_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1047_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1047_left : Option (Grid 12) := box12112_29_gram1047_leftRows.map Grid.ofRows
private theorem box12112_29_gram1047_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1047_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1047_left := by decide +kernel

private def box12112_29_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1047_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1047_right : Option (Grid 12) := box12112_29_gram1047_rightRows.map Grid.ofRows
private theorem box12112_29_gram1047_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1047_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1047_right := by decide +kernel

private theorem box12112_29_gram1048_run : box12112_29_gram1047_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1047_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1047_left

private def box12112_29_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1047_left 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1048_left : Option (Grid 12) := box12112_29_gram1048_leftRows.map Grid.ofRows
private theorem box12112_29_gram1048_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1047_left 0 0 2 3 (84694768548971) false = box12112_29_gram1048_left := by decide +kernel

private def box12112_29_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1047_left 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1048_right : Option (Grid 12) := box12112_29_gram1048_rightRows.map Grid.ofRows
private theorem box12112_29_gram1048_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1047_left 0 0 2 3 (84694768548971) true = box12112_29_gram1048_right := by decide +kernel

private def box12112_29_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1048_left.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b4324031432142304296b263b372432164304210b263b372403143217285b26343914251752142107283936291626132513260322130))).map Grid.toRows)
private def box12112_29_gram1049_run0 : Option (Grid 12) := box12112_29_gram1049_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1049_run0_eq : (box12112_29_gram1048_left.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b4324031432142304296b263b372432164304210b263b372403143217285b26343914251752142107283936291626132513260322130)) = box12112_29_gram1049_run0 := by decide +kernel

private def box12112_29_gram1049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1049_run0.bind (run row12112Orientation.signs 2 0xb241b421))).map Grid.toRows)
private def box12112_29_gram1049_run32 : Option (Grid 12) := box12112_29_gram1049_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1049_run32_eq : (box12112_29_gram1049_run0.bind (run row12112Orientation.signs 2 0xb241b421)) = box12112_29_gram1049_run32 := by decide +kernel

private theorem box12112_29_gram1049_run : box12112_29_gram1048_left.bind (run row12112Orientation.signs 34 0xb241b4214230b2634263b372b172b4324031432142304296b263b372432164304210b263b372403143217285b26343914251752142107283936291626132513260322130) = box12112_29_gram1049_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb241b4214230b2634263b372b172b4324031432142304296b263b372432164304210b263b372403143217285b26343914251752142107283936291626132513260322130 box12112_29_gram1049_run0_eq (box12112_29_gram1049_run32_eq)

def box12112_29_gram1049 : Tree 12 := .close 34 0xb241b4214230b2634263b372b172b4324031432142304296b263b372432164304210b263b372403143217285b26343914251752142107283936291626132513260322130
private theorem box12112_29_gram1049_checked : box12112_29_gram1049.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1048_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1049_run (by decide +kernel)

private def box12112_29_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1048_right.bind (run row12112Orientation.signs 21 0x946164306194916440634321643042304210403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_29_gram1050_run0 : Option (Grid 12) := box12112_29_gram1050_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1050_run0_eq : (box12112_29_gram1048_right.bind (run row12112Orientation.signs 21 0x946164306194916440634321643042304210403143214391425142109362916261325132603292712130)) = box12112_29_gram1050_run0 := by decide +kernel

private theorem box12112_29_gram1050_run : box12112_29_gram1048_right.bind (run row12112Orientation.signs 21 0x946164306194916440634321643042304210403143214391425142109362916261325132603292712130) = box12112_29_gram1050_run0 :=
  box12112_29_gram1050_run0_eq

def box12112_29_gram1050 : Tree 12 := .close 21 0x946164306194916440634321643042304210403143214391425142109362916261325132603292712130
private theorem box12112_29_gram1050_checked : box12112_29_gram1050.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1048_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1050_run (by decide +kernel)

def box12112_29_gram1048 : Tree 12 := .split 0 0x0 2 3 (84694768548971) box12112_29_gram1049 box12112_29_gram1050
private theorem box12112_29_gram1048_checked : box12112_29_gram1048.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1047_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1048_run box12112_29_gram1048_left_eq box12112_29_gram1048_right_eq box12112_29_gram1049_checked box12112_29_gram1050_checked

private def box12112_29_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1047_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_29_gram1051_run0 : Option (Grid 12) := box12112_29_gram1051_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1051_run0_eq : (box12112_29_gram1047_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_29_gram1051_run0 := by decide +kernel

private theorem box12112_29_gram1051_run : box12112_29_gram1047_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_29_gram1051_run0 :=
  box12112_29_gram1051_run0_eq

private def box12112_29_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1051_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1051_left : Option (Grid 12) := box12112_29_gram1051_leftRows.map Grid.ofRows
private theorem box12112_29_gram1051_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1051_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1051_left := by decide +kernel

private def box12112_29_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1051_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1051_right : Option (Grid 12) := box12112_29_gram1051_rightRows.map Grid.ofRows
private theorem box12112_29_gram1051_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1051_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1051_right := by decide +kernel

private def box12112_29_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1051_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372653271325132a1947283b263726353829162613292712130))).map Grid.toRows)
private def box12112_29_gram1052_run0 : Option (Grid 12) := box12112_29_gram1052_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1052_run0_eq : (box12112_29_gram1051_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372653271325132a1947283b263726353829162613292712130)) = box12112_29_gram1052_run0 := by decide +kernel

private theorem box12112_29_gram1052_run : box12112_29_gram1051_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372653271325132a1947283b263726353829162613292712130) = box12112_29_gram1052_run0 :=
  box12112_29_gram1052_run0_eq

def box12112_29_gram1052 : Tree 12 := .close 17 0x21b7b1a5b563b263b372653271325132a1947283b263726353829162613292712130
private theorem box12112_29_gram1052_checked : box12112_29_gram1052.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1051_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1052_run (by decide +kernel)

private def box12112_29_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1051_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_29_gram1053_run0 : Option (Grid 12) := box12112_29_gram1053_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1053_run0_eq : (box12112_29_gram1051_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130)) = box12112_29_gram1053_run0 := by decide +kernel

private theorem box12112_29_gram1053_run : box12112_29_gram1051_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130) = box12112_29_gram1053_run0 :=
  box12112_29_gram1053_run0_eq

def box12112_29_gram1053 : Tree 12 := .close 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130
private theorem box12112_29_gram1053_checked : box12112_29_gram1053.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1051_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1053_run (by decide +kernel)

def box12112_29_gram1051 : Tree 12 := .split 1 0x7285 2 3 (84694768548971) box12112_29_gram1052 box12112_29_gram1053
private theorem box12112_29_gram1051_checked : box12112_29_gram1051.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1047_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1051_run box12112_29_gram1051_left_eq box12112_29_gram1051_right_eq box12112_29_gram1052_checked box12112_29_gram1053_checked

def box12112_29_gram1047 : Tree 12 := .split 1 0x7683 2 8 (-108078129635757) box12112_29_gram1048 box12112_29_gram1051
private theorem box12112_29_gram1047_checked : box12112_29_gram1047.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1037_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1047_run box12112_29_gram1047_left_eq box12112_29_gram1047_right_eq box12112_29_gram1048_checked box12112_29_gram1051_checked

def box12112_29_gram1037 : Tree 12 := .split 8 0x927175217283b1626132513272302130 3 6 (56621790610040) box12112_29_gram1038 box12112_29_gram1047
private theorem box12112_29_gram1037_checked : box12112_29_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1025_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1037_run box12112_29_gram1037_left_eq box12112_29_gram1037_right_eq box12112_29_gram1038_checked box12112_29_gram1047_checked

def box12112_29_gram1025 : Tree 12 := .split 0 0x0 2 3 (76785105136809) box12112_29_gram1026 box12112_29_gram1037
private theorem box12112_29_gram1025_checked : box12112_29_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1024_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1025_run box12112_29_gram1025_left_eq box12112_29_gram1025_right_eq box12112_29_gram1026_checked box12112_29_gram1037_checked

private def box12112_29_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1024_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_29_gram1054_run0 : Option (Grid 12) := box12112_29_gram1054_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1054_run0_eq : (box12112_29_gram1024_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram1054_run0 := by decide +kernel

private theorem box12112_29_gram1054_run : box12112_29_gram1024_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram1054_run0 :=
  box12112_29_gram1054_run0_eq

private def box12112_29_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1054_run0 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram1054_left : Option (Grid 12) := box12112_29_gram1054_leftRows.map Grid.ofRows
private theorem box12112_29_gram1054_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1054_run0 0 0 2 3 (76785105136809) false = box12112_29_gram1054_left := by decide +kernel

private def box12112_29_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1054_run0 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram1054_right : Option (Grid 12) := box12112_29_gram1054_rightRows.map Grid.ofRows
private theorem box12112_29_gram1054_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1054_run0 0 0 2 3 (76785105136809) true = box12112_29_gram1054_right := by decide +kernel

private def box12112_29_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1054_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_29_gram1055_run0 : Option (Grid 12) := box12112_29_gram1055_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1055_run0_eq : (box12112_29_gram1054_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_29_gram1055_run0 := by decide +kernel

private theorem box12112_29_gram1055_run : box12112_29_gram1054_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_29_gram1055_run0 :=
  box12112_29_gram1055_run0_eq

def box12112_29_gram1055 : Tree 12 := .close 3 0x865286326532
private theorem box12112_29_gram1055_checked : box12112_29_gram1055.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1054_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1055_run (by decide +kernel)

private def box12112_29_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1054_right.bind (run row12112Orientation.signs 2 0x86522130))).map Grid.toRows)
private def box12112_29_gram1056_run0 : Option (Grid 12) := box12112_29_gram1056_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1056_run0_eq : (box12112_29_gram1054_right.bind (run row12112Orientation.signs 2 0x86522130)) = box12112_29_gram1056_run0 := by decide +kernel

private theorem box12112_29_gram1056_run : box12112_29_gram1054_right.bind (run row12112Orientation.signs 2 0x86522130) = box12112_29_gram1056_run0 :=
  box12112_29_gram1056_run0_eq

private def box12112_29_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1056_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram1056_left : Option (Grid 12) := box12112_29_gram1056_leftRows.map Grid.ofRows
private theorem box12112_29_gram1056_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1056_run0 0 0 3 6 (56621790610040) false = box12112_29_gram1056_left := by decide +kernel

private def box12112_29_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1056_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram1056_right : Option (Grid 12) := box12112_29_gram1056_rightRows.map Grid.ofRows
private theorem box12112_29_gram1056_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1056_run0 0 0 3 6 (56621790610040) true = box12112_29_gram1056_right := by decide +kernel

private def box12112_29_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1056_left.bind (run row12112Orientation.signs 3 0x816361326032))).map Grid.toRows)
private def box12112_29_gram1057_run0 : Option (Grid 12) := box12112_29_gram1057_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1057_run0_eq : (box12112_29_gram1056_left.bind (run row12112Orientation.signs 3 0x816361326032)) = box12112_29_gram1057_run0 := by decide +kernel

private theorem box12112_29_gram1057_run : box12112_29_gram1056_left.bind (run row12112Orientation.signs 3 0x816361326032) = box12112_29_gram1057_run0 :=
  box12112_29_gram1057_run0_eq

private def box12112_29_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1057_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1057_left : Option (Grid 12) := box12112_29_gram1057_leftRows.map Grid.ofRows
private theorem box12112_29_gram1057_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1057_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1057_left := by decide +kernel

private def box12112_29_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1057_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1057_right : Option (Grid 12) := box12112_29_gram1057_rightRows.map Grid.ofRows
private theorem box12112_29_gram1057_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1057_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1057_right := by decide +kernel

private def box12112_29_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1057_left.bind (run row12112Orientation.signs 15 0x864184214280421084656481408184658063658286328132813086208032))).map Grid.toRows)
private def box12112_29_gram1058_run0 : Option (Grid 12) := box12112_29_gram1058_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1058_run0_eq : (box12112_29_gram1057_left.bind (run row12112Orientation.signs 15 0x864184214280421084656481408184658063658286328132813086208032)) = box12112_29_gram1058_run0 := by decide +kernel

private theorem box12112_29_gram1058_run : box12112_29_gram1057_left.bind (run row12112Orientation.signs 15 0x864184214280421084656481408184658063658286328132813086208032) = box12112_29_gram1058_run0 :=
  box12112_29_gram1058_run0_eq

def box12112_29_gram1058 : Tree 12 := .close 15 0x864184214280421084656481408184658063658286328132813086208032
private theorem box12112_29_gram1058_checked : box12112_29_gram1058.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1057_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1058_run (by decide +kernel)

private def box12112_29_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1057_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_29_gram1059_run0 : Option (Grid 12) := box12112_29_gram1059_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1059_run0_eq : (box12112_29_gram1057_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_29_gram1059_run0 := by decide +kernel

private theorem box12112_29_gram1059_run : box12112_29_gram1057_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_29_gram1059_run0 :=
  box12112_29_gram1059_run0_eq

def box12112_29_gram1059 : Tree 12 := .close 1 0x8632
private theorem box12112_29_gram1059_checked : box12112_29_gram1059.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1057_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1059_run (by decide +kernel)

def box12112_29_gram1057 : Tree 12 := .split 3 0x816361326032 2 8 (-85577842500924) box12112_29_gram1058 box12112_29_gram1059
private theorem box12112_29_gram1057_checked : box12112_29_gram1057.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1056_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1057_run box12112_29_gram1057_left_eq box12112_29_gram1057_right_eq box12112_29_gram1058_checked box12112_29_gram1059_checked

private def box12112_29_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1056_right.bind (run row12112Orientation.signs 2 0x76836032))).map Grid.toRows)
private def box12112_29_gram1060_run0 : Option (Grid 12) := box12112_29_gram1060_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1060_run0_eq : (box12112_29_gram1056_right.bind (run row12112Orientation.signs 2 0x76836032)) = box12112_29_gram1060_run0 := by decide +kernel

private theorem box12112_29_gram1060_run : box12112_29_gram1056_right.bind (run row12112Orientation.signs 2 0x76836032) = box12112_29_gram1060_run0 :=
  box12112_29_gram1060_run0_eq

private def box12112_29_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1060_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1060_left : Option (Grid 12) := box12112_29_gram1060_leftRows.map Grid.ofRows
private theorem box12112_29_gram1060_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1060_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1060_left := by decide +kernel

private def box12112_29_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1060_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1060_right : Option (Grid 12) := box12112_29_gram1060_rightRows.map Grid.ofRows
private theorem box12112_29_gram1060_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1060_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1060_right := by decide +kernel

private def box12112_29_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1060_left.bind (run row12112Orientation.signs 32 0x5174516461547483718374b243b2b48254826182b872b37284628452653264814381428142517521b860213074965496958653863286b276b07684657683728372638163b06365826382618251828632813251327280813086207285756370638032))).map Grid.toRows)
private def box12112_29_gram1061_run0 : Option (Grid 12) := box12112_29_gram1061_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1061_run0_eq : (box12112_29_gram1060_left.bind (run row12112Orientation.signs 32 0x5174516461547483718374b243b2b48254826182b872b37284628452653264814381428142517521b860213074965496958653863286b276b07684657683728372638163b06365826382618251828632813251327280813086207285756370638032)) = box12112_29_gram1061_run0 := by decide +kernel

private def box12112_29_gram1061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1061_run0.bind (run row12112Orientation.signs 17 0x5174516461547483718374b243b2b48254826182b872b37284628452653264814381))).map Grid.toRows)
private def box12112_29_gram1061_run32 : Option (Grid 12) := box12112_29_gram1061_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1061_run32_eq : (box12112_29_gram1061_run0.bind (run row12112Orientation.signs 17 0x5174516461547483718374b243b2b48254826182b872b37284628452653264814381)) = box12112_29_gram1061_run32 := by decide +kernel

private theorem box12112_29_gram1061_run : box12112_29_gram1060_left.bind (run row12112Orientation.signs 49 0x5174516461547483718374b243b2b48254826182b872b37284628452653264814381428142517521b860213074965496958653863286b276b07684657683728372638163b06365826382618251828632813251327280813086207285756370638032) = box12112_29_gram1061_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x5174516461547483718374b243b2b48254826182b872b37284628452653264814381428142517521b860213074965496958653863286b276b07684657683728372638163b06365826382618251828632813251327280813086207285756370638032 box12112_29_gram1061_run0_eq (box12112_29_gram1061_run32_eq)

def box12112_29_gram1061 : Tree 12 := .close 49 0x5174516461547483718374b243b2b48254826182b872b37284628452653264814381428142517521b860213074965496958653863286b276b07684657683728372638163b06365826382618251828632813251327280813086207285756370638032
private theorem box12112_29_gram1061_checked : box12112_29_gram1061.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1060_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1061_run (by decide +kernel)

private def box12112_29_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1060_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_29_gram1062_run0 : Option (Grid 12) := box12112_29_gram1062_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1062_run0_eq : (box12112_29_gram1060_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_29_gram1062_run0 := by decide +kernel

private theorem box12112_29_gram1062_run : box12112_29_gram1060_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_29_gram1062_run0 :=
  box12112_29_gram1062_run0_eq

def box12112_29_gram1062 : Tree 12 := .close 2 0x86328620
private theorem box12112_29_gram1062_checked : box12112_29_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1060_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1062_run (by decide +kernel)

def box12112_29_gram1060 : Tree 12 := .split 2 0x76836032 2 8 (-85577842500924) box12112_29_gram1061 box12112_29_gram1062
private theorem box12112_29_gram1060_checked : box12112_29_gram1060.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1056_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1060_run box12112_29_gram1060_left_eq box12112_29_gram1060_right_eq box12112_29_gram1061_checked box12112_29_gram1062_checked

def box12112_29_gram1056 : Tree 12 := .split 2 0x86522130 3 6 (56621790610040) box12112_29_gram1057 box12112_29_gram1060
private theorem box12112_29_gram1056_checked : box12112_29_gram1056.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1054_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1056_run box12112_29_gram1056_left_eq box12112_29_gram1056_right_eq box12112_29_gram1057_checked box12112_29_gram1060_checked

def box12112_29_gram1054 : Tree 12 := .split 1 0x4285 2 3 (76785105136809) box12112_29_gram1055 box12112_29_gram1056
private theorem box12112_29_gram1054_checked : box12112_29_gram1054.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1024_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1054_run box12112_29_gram1054_left_eq box12112_29_gram1054_right_eq box12112_29_gram1055_checked box12112_29_gram1056_checked

def box12112_29_gram1024 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-96827986068340) box12112_29_gram1025 box12112_29_gram1054
theorem box12112_29_gram1024_checked : box12112_29_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram974_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1024_run box12112_29_gram1024_left_eq box12112_29_gram1024_right_eq box12112_29_gram1025_checked box12112_29_gram1054_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
