module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram1054_run : box12112_31_gram1053_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1053_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1053_left

private def box12112_31_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1053_left 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1054_left : Option (Grid 12) := box12112_31_gram1054_leftRows.map Grid.ofRows
private theorem box12112_31_gram1054_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1053_left 0 0 2 3 (77678484929731) false = box12112_31_gram1054_left := by decide +kernel

private def box12112_31_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1053_left 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1054_right : Option (Grid 12) := box12112_31_gram1054_rightRows.map Grid.ofRows
private theorem box12112_31_gram1054_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1053_left 0 0 2 3 (77678484929731) true = box12112_31_gram1054_right := by decide +kernel

private def box12112_31_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1054_left.bind (run row12112Orientation.signs 4 0xb162613251322130))).map Grid.toRows)
private def box12112_31_gram1055_run0 : Option (Grid 12) := box12112_31_gram1055_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1055_run0_eq : (box12112_31_gram1054_left.bind (run row12112Orientation.signs 4 0xb162613251322130)) = box12112_31_gram1055_run0 := by decide +kernel

private theorem box12112_31_gram1055_run : box12112_31_gram1054_left.bind (run row12112Orientation.signs 4 0xb162613251322130) = box12112_31_gram1055_run0 :=
  box12112_31_gram1055_run0_eq

private def box12112_31_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1055_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram1055_left : Option (Grid 12) := box12112_31_gram1055_leftRows.map Grid.ofRows
private theorem box12112_31_gram1055_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1055_run0 0 0 3 6 (33953014083306) false = box12112_31_gram1055_left := by decide +kernel

private def box12112_31_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1055_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram1055_right : Option (Grid 12) := box12112_31_gram1055_rightRows.map Grid.ofRows
private theorem box12112_31_gram1055_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1055_run0 0 0 3 6 (33953014083306) true = box12112_31_gram1055_right := by decide +kernel

private def box12112_31_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1055_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_31_gram1056_run0 : Option (Grid 12) := box12112_31_gram1056_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1056_run0_eq : (box12112_31_gram1055_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_31_gram1056_run0 := by decide +kernel

private theorem box12112_31_gram1056_run : box12112_31_gram1055_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_31_gram1056_run0 :=
  box12112_31_gram1056_run0_eq

private def box12112_31_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1056_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1056_left : Option (Grid 12) := box12112_31_gram1056_leftRows.map Grid.ofRows
private theorem box12112_31_gram1056_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1056_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1056_left := by decide +kernel

private def box12112_31_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1056_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1056_right : Option (Grid 12) := box12112_31_gram1056_rightRows.map Grid.ofRows
private theorem box12112_31_gram1056_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1056_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1056_right := by decide +kernel

private def box12112_31_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1056_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_31_gram1057_run0 : Option (Grid 12) := box12112_31_gram1057_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1057_run0_eq : (box12112_31_gram1056_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_31_gram1057_run0 := by decide +kernel

private theorem box12112_31_gram1057_run : box12112_31_gram1056_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_31_gram1057_run0 :=
  box12112_31_gram1057_run0_eq

private def box12112_31_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1057_run0 0 0 2 3 (69803088129441) false).map Grid.toRows)
private def box12112_31_gram1057_left : Option (Grid 12) := box12112_31_gram1057_leftRows.map Grid.ofRows
private theorem box12112_31_gram1057_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1057_run0 0 0 2 3 (69803088129441) false = box12112_31_gram1057_left := by decide +kernel

private def box12112_31_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1057_run0 0 0 2 3 (69803088129441) true).map Grid.toRows)
private def box12112_31_gram1057_right : Option (Grid 12) := box12112_31_gram1057_rightRows.map Grid.ofRows
private theorem box12112_31_gram1057_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1057_run0 0 0 2 3 (69803088129441) true = box12112_31_gram1057_right := by decide +kernel

private def box12112_31_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1057_left.bind (run row12112Orientation.signs 32 0x42314321429643b2b3726481645142858465b263b37292715461425154969586b263b372863265328132713251327283b2635382865281526532613251322130))).map Grid.toRows)
private def box12112_31_gram1058_run0 : Option (Grid 12) := box12112_31_gram1058_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1058_run0_eq : (box12112_31_gram1057_left.bind (run row12112Orientation.signs 32 0x42314321429643b2b3726481645142858465b263b37292715461425154969586b263b372863265328132713251327283b2635382865281526532613251322130)) = box12112_31_gram1058_run0 := by decide +kernel

private theorem box12112_31_gram1058_run : box12112_31_gram1057_left.bind (run row12112Orientation.signs 32 0x42314321429643b2b3726481645142858465b263b37292715461425154969586b263b372863265328132713251327283b2635382865281526532613251322130) = box12112_31_gram1058_run0 :=
  box12112_31_gram1058_run0_eq

def box12112_31_gram1058 : Tree 12 := .close 32 0x42314321429643b2b3726481645142858465b263b37292715461425154969586b263b372863265328132713251327283b2635382865281526532613251322130
private theorem box12112_31_gram1058_checked : box12112_31_gram1058.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1057_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1058_run (by decide +kernel)

private def box12112_31_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1057_right.bind (run row12112Orientation.signs 9 0x728575217283718386528152813251322130))).map Grid.toRows)
private def box12112_31_gram1059_run0 : Option (Grid 12) := box12112_31_gram1059_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1059_run0_eq : (box12112_31_gram1057_right.bind (run row12112Orientation.signs 9 0x728575217283718386528152813251322130)) = box12112_31_gram1059_run0 := by decide +kernel

private theorem box12112_31_gram1059_run : box12112_31_gram1057_right.bind (run row12112Orientation.signs 9 0x728575217283718386528152813251322130) = box12112_31_gram1059_run0 :=
  box12112_31_gram1059_run0_eq

private def box12112_31_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1059_run0 0 0 3 6 (28094819297768) false).map Grid.toRows)
private def box12112_31_gram1059_left : Option (Grid 12) := box12112_31_gram1059_leftRows.map Grid.ofRows
private theorem box12112_31_gram1059_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1059_run0 0 0 3 6 (28094819297768) false = box12112_31_gram1059_left := by decide +kernel

private def box12112_31_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1059_run0 0 0 3 6 (28094819297768) true).map Grid.toRows)
private def box12112_31_gram1059_right : Option (Grid 12) := box12112_31_gram1059_rightRows.map Grid.ofRows
private theorem box12112_31_gram1059_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1059_run0 0 0 3 6 (28094819297768) true = box12112_31_gram1059_right := by decide +kernel

private def box12112_31_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1059_left.bind (run row12112Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box12112_31_gram1060_run0 : Option (Grid 12) := box12112_31_gram1060_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1060_run0_eq : (box12112_31_gram1059_left.bind (run row12112Orientation.signs 2 0x93629271)) = box12112_31_gram1060_run0 := by decide +kernel

private theorem box12112_31_gram1060_run : box12112_31_gram1059_left.bind (run row12112Orientation.signs 2 0x93629271) = box12112_31_gram1060_run0 :=
  box12112_31_gram1060_run0_eq

private def box12112_31_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1060_run0 0 0 2 8 (-114460207341170) false).map Grid.toRows)
private def box12112_31_gram1060_left : Option (Grid 12) := box12112_31_gram1060_leftRows.map Grid.ofRows
private theorem box12112_31_gram1060_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1060_run0 0 0 2 8 (-114460207341170) false = box12112_31_gram1060_left := by decide +kernel

private def box12112_31_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1060_run0 0 0 2 8 (-114460207341170) true).map Grid.toRows)
private def box12112_31_gram1060_right : Option (Grid 12) := box12112_31_gram1060_rightRows.map Grid.ofRows
private theorem box12112_31_gram1060_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1060_run0 0 0 2 8 (-114460207341170) true = box12112_31_gram1060_right := by decide +kernel

private def box12112_31_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1060_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563a98265825182b372b172863281329271a251a19486738173b263a982b37276326532713251329271a251a19472839183b26353828132))).map Grid.toRows)
private def box12112_31_gram1061_run0 : Option (Grid 12) := box12112_31_gram1061_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1061_run0_eq : (box12112_31_gram1060_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563a98265825182b372b172863281329271a251a19486738173b263a982b37276326532713251329271a251a19472839183b26353828132)) = box12112_31_gram1061_run0 := by decide +kernel

private theorem box12112_31_gram1061_run : box12112_31_gram1060_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563a98265825182b372b172863281329271a251a19486738173b263a982b37276326532713251329271a251a19472839183b26353828132) = box12112_31_gram1061_run0 :=
  box12112_31_gram1061_run0_eq

def box12112_31_gram1061 : Tree 12 := .close 31 0x51bab1a5a194b563a98265825182b372b172863281329271a251a19486738173b263a982b37276326532713251329271a251a19472839183b26353828132
private theorem box12112_31_gram1061_checked : box12112_31_gram1061.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1060_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1061_run (by decide +kernel)

private def box12112_31_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1060_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b5635182b372b172653281327132b27676837283538281528632))).map Grid.toRows)
private def box12112_31_gram1062_run0 : Option (Grid 12) := box12112_31_gram1062_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1062_run0_eq : (box12112_31_gram1060_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b5635182b372b172653281327132b27676837283538281528632)) = box12112_31_gram1062_run0 := by decide +kernel

private theorem box12112_31_gram1062_run : box12112_31_gram1060_right.bind (run row12112Orientation.signs 16 0xb1a5a1949183b5635182b372b172653281327132b27676837283538281528632) = box12112_31_gram1062_run0 :=
  box12112_31_gram1062_run0_eq

def box12112_31_gram1062 : Tree 12 := .close 16 0xb1a5a1949183b5635182b372b172653281327132b27676837283538281528632
private theorem box12112_31_gram1062_checked : box12112_31_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1060_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1062_run (by decide +kernel)

def box12112_31_gram1060 : Tree 12 := .split 2 0x93629271 2 8 (-114460207341170) box12112_31_gram1061 box12112_31_gram1062
private theorem box12112_31_gram1060_checked : box12112_31_gram1060.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1059_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1060_run box12112_31_gram1060_left_eq box12112_31_gram1060_right_eq box12112_31_gram1061_checked box12112_31_gram1062_checked

private def box12112_31_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1059_right.bind (run row12112Orientation.signs 4 0x9362927186526532))).map Grid.toRows)
private def box12112_31_gram1063_run0 : Option (Grid 12) := box12112_31_gram1063_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1063_run0_eq : (box12112_31_gram1059_right.bind (run row12112Orientation.signs 4 0x9362927186526532)) = box12112_31_gram1063_run0 := by decide +kernel

private theorem box12112_31_gram1063_run : box12112_31_gram1059_right.bind (run row12112Orientation.signs 4 0x9362927186526532) = box12112_31_gram1063_run0 :=
  box12112_31_gram1063_run0_eq

private def box12112_31_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1063_run0 0 0 2 8 (-114460207341170) false).map Grid.toRows)
private def box12112_31_gram1063_left : Option (Grid 12) := box12112_31_gram1063_leftRows.map Grid.ofRows
private theorem box12112_31_gram1063_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1063_run0 0 0 2 8 (-114460207341170) false = box12112_31_gram1063_left := by decide +kernel

private def box12112_31_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1063_run0 0 0 2 8 (-114460207341170) true).map Grid.toRows)
private def box12112_31_gram1063_right : Option (Grid 12) := box12112_31_gram1063_rightRows.map Grid.ofRows
private theorem box12112_31_gram1063_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1063_run0 0 0 2 8 (-114460207341170) true = box12112_31_gram1063_right := by decide +kernel

private def box12112_31_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1063_left.bind (run row12112Orientation.signs 24 0x21b7b1a5a1947183b563b263a9825182b37281329271a251b263b3728152653271325132a19472839183b26353828132))).map Grid.toRows)
private def box12112_31_gram1064_run0 : Option (Grid 12) := box12112_31_gram1064_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1064_run0_eq : (box12112_31_gram1063_left.bind (run row12112Orientation.signs 24 0x21b7b1a5a1947183b563b263a9825182b37281329271a251b263b3728152653271325132a19472839183b26353828132)) = box12112_31_gram1064_run0 := by decide +kernel

private theorem box12112_31_gram1064_run : box12112_31_gram1063_left.bind (run row12112Orientation.signs 24 0x21b7b1a5a1947183b563b263a9825182b37281329271a251b263b3728152653271325132a19472839183b26353828132) = box12112_31_gram1064_run0 :=
  box12112_31_gram1064_run0_eq

def box12112_31_gram1064 : Tree 12 := .close 24 0x21b7b1a5a1947183b563b263a9825182b37281329271a251b263b3728152653271325132a19472839183b26353828132
private theorem box12112_31_gram1064_checked : box12112_31_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1063_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1064_run (by decide +kernel)

private def box12112_31_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1063_right.bind (run row12112Orientation.signs 17 0xb1a5b5635182b372b172653281327132b276a1947683728391835382815286328132))).map Grid.toRows)
private def box12112_31_gram1065_run0 : Option (Grid 12) := box12112_31_gram1065_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1065_run0_eq : (box12112_31_gram1063_right.bind (run row12112Orientation.signs 17 0xb1a5b5635182b372b172653281327132b276a1947683728391835382815286328132)) = box12112_31_gram1065_run0 := by decide +kernel

private theorem box12112_31_gram1065_run : box12112_31_gram1063_right.bind (run row12112Orientation.signs 17 0xb1a5b5635182b372b172653281327132b276a1947683728391835382815286328132) = box12112_31_gram1065_run0 :=
  box12112_31_gram1065_run0_eq

def box12112_31_gram1065 : Tree 12 := .close 17 0xb1a5b5635182b372b172653281327132b276a1947683728391835382815286328132
private theorem box12112_31_gram1065_checked : box12112_31_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1063_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1065_run (by decide +kernel)

def box12112_31_gram1063 : Tree 12 := .split 4 0x9362927186526532 2 8 (-114460207341170) box12112_31_gram1064 box12112_31_gram1065
private theorem box12112_31_gram1063_checked : box12112_31_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1059_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1063_run box12112_31_gram1063_left_eq box12112_31_gram1063_right_eq box12112_31_gram1064_checked box12112_31_gram1065_checked

def box12112_31_gram1059 : Tree 12 := .split 9 0x728575217283718386528152813251322130 3 6 (28094819297768) box12112_31_gram1060 box12112_31_gram1063
private theorem box12112_31_gram1059_checked : box12112_31_gram1059.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1057_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1059_run box12112_31_gram1059_left_eq box12112_31_gram1059_right_eq box12112_31_gram1060_checked box12112_31_gram1063_checked

def box12112_31_gram1057 : Tree 12 := .split 5 0x72857521728575217283 2 3 (69803088129441) box12112_31_gram1058 box12112_31_gram1059
private theorem box12112_31_gram1057_checked : box12112_31_gram1057.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1056_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1057_run box12112_31_gram1057_left_eq box12112_31_gram1057_right_eq box12112_31_gram1058_checked box12112_31_gram1059_checked

private def box12112_31_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1056_right.bind (run row12112Orientation.signs 18 0xa285b372a8b5b873b563b263b372b263b376768372837263816386326532768353828652))).map Grid.toRows)
private def box12112_31_gram1066_run0 : Option (Grid 12) := box12112_31_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1066_run0_eq : (box12112_31_gram1056_right.bind (run row12112Orientation.signs 18 0xa285b372a8b5b873b563b263b372b263b376768372837263816386326532768353828652)) = box12112_31_gram1066_run0 := by decide +kernel

private theorem box12112_31_gram1066_run : box12112_31_gram1056_right.bind (run row12112Orientation.signs 18 0xa285b372a8b5b873b563b263b372b263b376768372837263816386326532768353828652) = box12112_31_gram1066_run0 :=
  box12112_31_gram1066_run0_eq

private def box12112_31_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1066_run0 0 0 2 3 (69803088129441) false).map Grid.toRows)
private def box12112_31_gram1066_left : Option (Grid 12) := box12112_31_gram1066_leftRows.map Grid.ofRows
private theorem box12112_31_gram1066_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1066_run0 0 0 2 3 (69803088129441) false = box12112_31_gram1066_left := by decide +kernel

private def box12112_31_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1066_run0 0 0 2 3 (69803088129441) true).map Grid.toRows)
private def box12112_31_gram1066_right : Option (Grid 12) := box12112_31_gram1066_rightRows.map Grid.ofRows
private theorem box12112_31_gram1066_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1066_run0 0 0 2 3 (69803088129441) true = box12112_31_gram1066_right := by decide +kernel

private def box12112_31_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1066_left.bind (run row12112Orientation.signs 25 0x54324381428184615461425151ba54969586b1a58465a194b5638163538291825182a15286326532b1328132613251322130))).map Grid.toRows)
private def box12112_31_gram1067_run0 : Option (Grid 12) := box12112_31_gram1067_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1067_run0_eq : (box12112_31_gram1066_left.bind (run row12112Orientation.signs 25 0x54324381428184615461425151ba54969586b1a58465a194b5638163538291825182a15286326532b1328132613251322130)) = box12112_31_gram1067_run0 := by decide +kernel

private theorem box12112_31_gram1067_run : box12112_31_gram1066_left.bind (run row12112Orientation.signs 25 0x54324381428184615461425151ba54969586b1a58465a194b5638163538291825182a15286326532b1328132613251322130) = box12112_31_gram1067_run0 :=
  box12112_31_gram1067_run0_eq

def box12112_31_gram1067 : Tree 12 := .close 25 0x54324381428184615461425151ba54969586b1a58465a194b5638163538291825182a15286326532b1328132613251322130
private theorem box12112_31_gram1067_checked : box12112_31_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1066_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1067_run (by decide +kernel)

private def box12112_31_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1066_right.bind (run row12112Orientation.signs 13 0x6194918484616451549695869182518265328132613251322130))).map Grid.toRows)
private def box12112_31_gram1068_run0 : Option (Grid 12) := box12112_31_gram1068_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1068_run0_eq : (box12112_31_gram1066_right.bind (run row12112Orientation.signs 13 0x6194918484616451549695869182518265328132613251322130)) = box12112_31_gram1068_run0 := by decide +kernel

private theorem box12112_31_gram1068_run : box12112_31_gram1066_right.bind (run row12112Orientation.signs 13 0x6194918484616451549695869182518265328132613251322130) = box12112_31_gram1068_run0 :=
  box12112_31_gram1068_run0_eq

def box12112_31_gram1068 : Tree 12 := .close 13 0x6194918484616451549695869182518265328132613251322130
private theorem box12112_31_gram1068_checked : box12112_31_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1066_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1068_run (by decide +kernel)

def box12112_31_gram1066 : Tree 12 := .split 18 0xa285b372a8b5b873b563b263b372b263b376768372837263816386326532768353828652 2 3 (69803088129441) box12112_31_gram1067 box12112_31_gram1068
private theorem box12112_31_gram1066_checked : box12112_31_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1056_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1066_run box12112_31_gram1066_left_eq box12112_31_gram1066_right_eq box12112_31_gram1067_checked box12112_31_gram1068_checked

def box12112_31_gram1056 : Tree 12 := .split 1 0x6532 2 8 (-108857933793625) box12112_31_gram1057 box12112_31_gram1066
private theorem box12112_31_gram1056_checked : box12112_31_gram1056.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1055_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1056_run box12112_31_gram1056_left_eq box12112_31_gram1056_right_eq box12112_31_gram1057_checked box12112_31_gram1066_checked

private def box12112_31_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1055_right.bind (run row12112Orientation.signs 6 0x728575637683b26365326132))).map Grid.toRows)
private def box12112_31_gram1069_run0 : Option (Grid 12) := box12112_31_gram1069_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1069_run0_eq : (box12112_31_gram1055_right.bind (run row12112Orientation.signs 6 0x728575637683b26365326132)) = box12112_31_gram1069_run0 := by decide +kernel

private theorem box12112_31_gram1069_run : box12112_31_gram1055_right.bind (run row12112Orientation.signs 6 0x728575637683b26365326132) = box12112_31_gram1069_run0 :=
  box12112_31_gram1069_run0_eq

private def box12112_31_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1069_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1069_left : Option (Grid 12) := box12112_31_gram1069_leftRows.map Grid.ofRows
private theorem box12112_31_gram1069_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1069_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1069_left := by decide +kernel

private def box12112_31_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1069_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1069_right : Option (Grid 12) := box12112_31_gram1069_rightRows.map Grid.ofRows
private theorem box12112_31_gram1069_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1069_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1069_right := by decide +kernel

private theorem box12112_31_gram1070_run : box12112_31_gram1069_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1069_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1069_left

private def box12112_31_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1069_left 0 0 2 3 (69803088129441) false).map Grid.toRows)
private def box12112_31_gram1070_left : Option (Grid 12) := box12112_31_gram1070_leftRows.map Grid.ofRows
private theorem box12112_31_gram1070_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1069_left 0 0 2 3 (69803088129441) false = box12112_31_gram1070_left := by decide +kernel

private def box12112_31_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1069_left 0 0 2 3 (69803088129441) true).map Grid.toRows)
private def box12112_31_gram1070_right : Option (Grid 12) := box12112_31_gram1070_rightRows.map Grid.ofRows
private theorem box12112_31_gram1070_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1069_left 0 0 2 3 (69803088129441) true = box12112_31_gram1070_right := by decide +kernel

private def box12112_31_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1070_left.bind (run row12112Orientation.signs 17 0x86418431432142966481928684658632653281325382865281526532613251322130))).map Grid.toRows)
private def box12112_31_gram1071_run0 : Option (Grid 12) := box12112_31_gram1071_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1071_run0_eq : (box12112_31_gram1070_left.bind (run row12112Orientation.signs 17 0x86418431432142966481928684658632653281325382865281526532613251322130)) = box12112_31_gram1071_run0 := by decide +kernel

private theorem box12112_31_gram1071_run : box12112_31_gram1070_left.bind (run row12112Orientation.signs 17 0x86418431432142966481928684658632653281325382865281526532613251322130) = box12112_31_gram1071_run0 :=
  box12112_31_gram1071_run0_eq

def box12112_31_gram1071 : Tree 12 := .close 17 0x86418431432142966481928684658632653281325382865281526532613251322130
private theorem box12112_31_gram1071_checked : box12112_31_gram1071.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1070_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1071_run (by decide +kernel)

private def box12112_31_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1070_right.bind (run row12112Orientation.signs 10 0x7285927175217285728371838152813251322130))).map Grid.toRows)
private def box12112_31_gram1072_run0 : Option (Grid 12) := box12112_31_gram1072_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1072_run0_eq : (box12112_31_gram1070_right.bind (run row12112Orientation.signs 10 0x7285927175217285728371838152813251322130)) = box12112_31_gram1072_run0 := by decide +kernel

private theorem box12112_31_gram1072_run : box12112_31_gram1070_right.bind (run row12112Orientation.signs 10 0x7285927175217285728371838152813251322130) = box12112_31_gram1072_run0 :=
  box12112_31_gram1072_run0_eq

private def box12112_31_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1072_run0 0 0 3 6 (39811208868844) false).map Grid.toRows)
private def box12112_31_gram1072_left : Option (Grid 12) := box12112_31_gram1072_leftRows.map Grid.ofRows
private theorem box12112_31_gram1072_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1072_run0 0 0 3 6 (39811208868844) false = box12112_31_gram1072_left := by decide +kernel

private def box12112_31_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1072_run0 0 0 3 6 (39811208868844) true).map Grid.toRows)
private def box12112_31_gram1072_right : Option (Grid 12) := box12112_31_gram1072_rightRows.map Grid.ofRows
private theorem box12112_31_gram1072_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1072_run0 0 0 3 6 (39811208868844) true = box12112_31_gram1072_right := by decide +kernel

private def box12112_31_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1072_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b26393626132))).map Grid.toRows)
private def box12112_31_gram1073_run0 : Option (Grid 12) := box12112_31_gram1073_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1073_run0_eq : (box12112_31_gram1072_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b26393626132)) = box12112_31_gram1073_run0 := by decide +kernel

private theorem box12112_31_gram1073_run : box12112_31_gram1072_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b26393626132) = box12112_31_gram1073_run0 :=
  box12112_31_gram1073_run0_eq

private def box12112_31_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1073_run0 0 0 2 8 (-114460207341170) false).map Grid.toRows)
private def box12112_31_gram1073_left : Option (Grid 12) := box12112_31_gram1073_leftRows.map Grid.ofRows
private theorem box12112_31_gram1073_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1073_run0 0 0 2 8 (-114460207341170) false = box12112_31_gram1073_left := by decide +kernel

private def box12112_31_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1073_run0 0 0 2 8 (-114460207341170) true).map Grid.toRows)
private def box12112_31_gram1073_right : Option (Grid 12) := box12112_31_gram1073_rightRows.map Grid.ofRows
private theorem box12112_31_gram1073_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1073_run0 0 0 2 8 (-114460207341170) true = box12112_31_gram1073_right := by decide +kernel

private def box12112_31_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1073_left.bind (run row12112Orientation.signs 32 0x905454b3b483b873b5638453b3729561546143516521b3215321432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132))).map Grid.toRows)
private def box12112_31_gram1074_run0 : Option (Grid 12) := box12112_31_gram1074_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1074_run0_eq : (box12112_31_gram1073_left.bind (run row12112Orientation.signs 32 0x905454b3b483b873b5638453b3729561546143516521b3215321432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132)) = box12112_31_gram1074_run0 := by decide +kernel

private def box12112_31_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1074_run0.bind (run row12112Orientation.signs 6 0x905454b3b483b873b5638453))).map Grid.toRows)
private def box12112_31_gram1074_run32 : Option (Grid 12) := box12112_31_gram1074_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1074_run32_eq : (box12112_31_gram1074_run0.bind (run row12112Orientation.signs 6 0x905454b3b483b873b5638453)) = box12112_31_gram1074_run32 := by decide +kernel

private theorem box12112_31_gram1074_run : box12112_31_gram1073_left.bind (run row12112Orientation.signs 38 0x905454b3b483b873b5638453b3729561546143516521b3215321432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132) = box12112_31_gram1074_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x905454b3b483b873b5638453b3729561546143516521b3215321432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132 box12112_31_gram1074_run0_eq (box12112_31_gram1074_run32_eq)

def box12112_31_gram1074 : Tree 12 := .close 38 0x905454b3b483b873b5638453b3729561546143516521b3215321432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132
private theorem box12112_31_gram1074_checked : box12112_31_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1073_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1074_run (by decide +kernel)

private def box12112_31_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1073_right.bind (run row12112Orientation.signs 14 0xb1a5b5635182b372b172653281327132a19472839183538281528132))).map Grid.toRows)
private def box12112_31_gram1075_run0 : Option (Grid 12) := box12112_31_gram1075_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1075_run0_eq : (box12112_31_gram1073_right.bind (run row12112Orientation.signs 14 0xb1a5b5635182b372b172653281327132a19472839183538281528132)) = box12112_31_gram1075_run0 := by decide +kernel

private theorem box12112_31_gram1075_run : box12112_31_gram1073_right.bind (run row12112Orientation.signs 14 0xb1a5b5635182b372b172653281327132a19472839183538281528132) = box12112_31_gram1075_run0 :=
  box12112_31_gram1075_run0_eq

def box12112_31_gram1075 : Tree 12 := .close 14 0xb1a5b5635182b372b172653281327132a19472839183538281528132
private theorem box12112_31_gram1075_checked : box12112_31_gram1075.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1073_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1075_run (by decide +kernel)

def box12112_31_gram1073 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b26393626132 2 8 (-114460207341170) box12112_31_gram1074 box12112_31_gram1075
private theorem box12112_31_gram1073_checked : box12112_31_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1072_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1073_run box12112_31_gram1073_left_eq box12112_31_gram1073_right_eq box12112_31_gram1074_checked box12112_31_gram1075_checked

private def box12112_31_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1072_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b2639362))).map Grid.toRows)
private def box12112_31_gram1076_run0 : Option (Grid 12) := box12112_31_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1076_run0_eq : (box12112_31_gram1072_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b2639362)) = box12112_31_gram1076_run0 := by decide +kernel

private theorem box12112_31_gram1076_run : box12112_31_gram1072_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b2639362) = box12112_31_gram1076_run0 :=
  box12112_31_gram1076_run0_eq

private def box12112_31_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1076_run0 0 0 2 8 (-114460207341170) false).map Grid.toRows)
private def box12112_31_gram1076_left : Option (Grid 12) := box12112_31_gram1076_leftRows.map Grid.ofRows
private theorem box12112_31_gram1076_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1076_run0 0 0 2 8 (-114460207341170) false = box12112_31_gram1076_left := by decide +kernel

private def box12112_31_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1076_run0 0 0 2 8 (-114460207341170) true).map Grid.toRows)
private def box12112_31_gram1076_right : Option (Grid 12) := box12112_31_gram1076_rightRows.map Grid.ofRows
private theorem box12112_31_gram1076_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1076_run0 0 0 2 8 (-114460207341170) true = box12112_31_gram1076_right := by decide +kernel

private def box12112_31_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1076_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432a2b1a2514251432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132))).map Grid.toRows)
private def box12112_31_gram1077_run0 : Option (Grid 12) := box12112_31_gram1077_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1077_run0_eq : (box12112_31_gram1076_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432a2b1a2514251432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132)) = box12112_31_gram1077_run0 := by decide +kernel

private theorem box12112_31_gram1077_run : box12112_31_gram1076_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432a2b1a2514251432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132) = box12112_31_gram1077_run0 :=
  box12112_31_gram1077_run0_eq

def box12112_31_gram1077 : Tree 12 := .close 32 0xb1a2a152b142b432a2b1a2514251432151ba5496b1a5a194b563b263a9829582b372b17265327132513243919271a251a194728391837183b2635382b3728132
private theorem box12112_31_gram1077_checked : box12112_31_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1076_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1077_run (by decide +kernel)

private def box12112_31_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1076_right.bind (run row12112Orientation.signs 13 0xb1a5b5635182b372b172653281327132a1947283918353828152))).map Grid.toRows)
private def box12112_31_gram1078_run0 : Option (Grid 12) := box12112_31_gram1078_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1078_run0_eq : (box12112_31_gram1076_right.bind (run row12112Orientation.signs 13 0xb1a5b5635182b372b172653281327132a1947283918353828152)) = box12112_31_gram1078_run0 := by decide +kernel

private theorem box12112_31_gram1078_run : box12112_31_gram1076_right.bind (run row12112Orientation.signs 13 0xb1a5b5635182b372b172653281327132a1947283918353828152) = box12112_31_gram1078_run0 :=
  box12112_31_gram1078_run0_eq

def box12112_31_gram1078 : Tree 12 := .close 13 0xb1a5b5635182b372b172653281327132a1947283918353828152
private theorem box12112_31_gram1078_checked : box12112_31_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1076_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1078_run (by decide +kernel)

def box12112_31_gram1076 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b3724210b263b372b2639362 2 8 (-114460207341170) box12112_31_gram1077 box12112_31_gram1078
private theorem box12112_31_gram1076_checked : box12112_31_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1072_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1076_run box12112_31_gram1076_left_eq box12112_31_gram1076_right_eq box12112_31_gram1077_checked box12112_31_gram1078_checked

def box12112_31_gram1072 : Tree 12 := .split 10 0x7285927175217285728371838152813251322130 3 6 (39811208868844) box12112_31_gram1073 box12112_31_gram1076
private theorem box12112_31_gram1072_checked : box12112_31_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1070_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1072_run box12112_31_gram1072_left_eq box12112_31_gram1072_right_eq box12112_31_gram1073_checked box12112_31_gram1076_checked

def box12112_31_gram1070 : Tree 12 := .split 0 0x0 2 3 (69803088129441) box12112_31_gram1071 box12112_31_gram1072
private theorem box12112_31_gram1070_checked : box12112_31_gram1070.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1069_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1070_run box12112_31_gram1070_left_eq box12112_31_gram1070_right_eq box12112_31_gram1071_checked box12112_31_gram1072_checked

private def box12112_31_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1069_right.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b482548291628452a152b1326481546142314296a2858465619443b2b37264816451425154969586a8b58465b863b563b26391825182b37281329286b2638163b372863265324285728353828652))).map Grid.toRows)
private def box12112_31_gram1079_run0 : Option (Grid 12) := box12112_31_gram1079_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1079_run0_eq : (box12112_31_gram1069_right.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b482548291628452a152b1326481546142314296a2858465619443b2b37264816451425154969586a8b58465b863b563b26391825182b37281329286b2638163b372863265324285728353828652)) = box12112_31_gram1079_run0 := by decide +kernel

private def box12112_31_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1079_run0.bind (run row12112Orientation.signs 11 0xb1a4a1949164a954b482548291628452a152b1326481))).map Grid.toRows)
private def box12112_31_gram1079_run32 : Option (Grid 12) := box12112_31_gram1079_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1079_run32_eq : (box12112_31_gram1079_run0.bind (run row12112Orientation.signs 11 0xb1a4a1949164a954b482548291628452a152b1326481)) = box12112_31_gram1079_run32 := by decide +kernel

private theorem box12112_31_gram1079_run : box12112_31_gram1069_right.bind (run row12112Orientation.signs 43 0xb1a4a1949164a954b482548291628452a152b1326481546142314296a2858465619443b2b37264816451425154969586a8b58465b863b563b26391825182b37281329286b2638163b372863265324285728353828652) = box12112_31_gram1079_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4a1949164a954b482548291628452a152b1326481546142314296a2858465619443b2b37264816451425154969586a8b58465b863b563b26391825182b37281329286b2638163b372863265324285728353828652 box12112_31_gram1079_run0_eq (box12112_31_gram1079_run32_eq)

def box12112_31_gram1079 : Tree 12 := .close 43 0xb1a4a1949164a954b482548291628452a152b1326481546142314296a2858465619443b2b37264816451425154969586a8b58465b863b563b26391825182b37281329286b2638163b372863265324285728353828652
private theorem box12112_31_gram1079_checked : box12112_31_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1069_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1079_run (by decide +kernel)

def box12112_31_gram1069 : Tree 12 := .split 6 0x728575637683b26365326132 2 8 (-108857933793625) box12112_31_gram1070 box12112_31_gram1079
private theorem box12112_31_gram1069_checked : box12112_31_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1055_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1069_run box12112_31_gram1069_left_eq box12112_31_gram1069_right_eq box12112_31_gram1070_checked box12112_31_gram1079_checked

def box12112_31_gram1055 : Tree 12 := .split 4 0xb162613251322130 3 6 (33953014083306) box12112_31_gram1056 box12112_31_gram1069
private theorem box12112_31_gram1055_checked : box12112_31_gram1055.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1054_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1055_run box12112_31_gram1055_left_eq box12112_31_gram1055_right_eq box12112_31_gram1056_checked box12112_31_gram1069_checked

private def box12112_31_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1054_right.bind (run row12112Orientation.signs 6 0x7283b1626132513272302130))).map Grid.toRows)
private def box12112_31_gram1080_run0 : Option (Grid 12) := box12112_31_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1080_run0_eq : (box12112_31_gram1054_right.bind (run row12112Orientation.signs 6 0x7283b1626132513272302130)) = box12112_31_gram1080_run0 := by decide +kernel

private theorem box12112_31_gram1080_run : box12112_31_gram1054_right.bind (run row12112Orientation.signs 6 0x7283b1626132513272302130) = box12112_31_gram1080_run0 :=
  box12112_31_gram1080_run0_eq

private def box12112_31_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1080_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram1080_left : Option (Grid 12) := box12112_31_gram1080_leftRows.map Grid.ofRows
private theorem box12112_31_gram1080_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1080_run0 0 0 3 6 (33953014083306) false = box12112_31_gram1080_left := by decide +kernel

private def box12112_31_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1080_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram1080_right : Option (Grid 12) := box12112_31_gram1080_rightRows.map Grid.ofRows
private theorem box12112_31_gram1080_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1080_run0 0 0 3 6 (33953014083306) true = box12112_31_gram1080_right := by decide +kernel

private def box12112_31_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1080_left.bind (run row12112Orientation.signs 3 0x936292718673))).map Grid.toRows)
private def box12112_31_gram1081_run0 : Option (Grid 12) := box12112_31_gram1081_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1081_run0_eq : (box12112_31_gram1080_left.bind (run row12112Orientation.signs 3 0x936292718673)) = box12112_31_gram1081_run0 := by decide +kernel

private theorem box12112_31_gram1081_run : box12112_31_gram1080_left.bind (run row12112Orientation.signs 3 0x936292718673) = box12112_31_gram1081_run0 :=
  box12112_31_gram1081_run0_eq

private def box12112_31_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1081_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1081_left : Option (Grid 12) := box12112_31_gram1081_leftRows.map Grid.ofRows
private theorem box12112_31_gram1081_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1081_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1081_left := by decide +kernel

private def box12112_31_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1081_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1081_right : Option (Grid 12) := box12112_31_gram1081_rightRows.map Grid.ofRows
private theorem box12112_31_gram1081_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1081_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1081_right := by decide +kernel

private def box12112_31_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1081_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_31_gram1082_run0 : Option (Grid 12) := box12112_31_gram1082_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1082_run0_eq : (box12112_31_gram1081_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_31_gram1082_run0 := by decide +kernel

private theorem box12112_31_gram1082_run : box12112_31_gram1081_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_31_gram1082_run0 :=
  box12112_31_gram1082_run0_eq

private def box12112_31_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1082_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1082_left : Option (Grid 12) := box12112_31_gram1082_leftRows.map Grid.ofRows
private theorem box12112_31_gram1082_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1082_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1082_left := by decide +kernel

private def box12112_31_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1082_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1082_right : Option (Grid 12) := box12112_31_gram1082_rightRows.map Grid.ofRows
private theorem box12112_31_gram1082_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1082_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1082_right := by decide +kernel

private def box12112_31_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1082_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362813261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1083_run0 : Option (Grid 12) := box12112_31_gram1083_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1083_run0_eq : (box12112_31_gram1082_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362813261325132603292712130)) = box12112_31_gram1083_run0 := by decide +kernel

private theorem box12112_31_gram1083_run : box12112_31_gram1082_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362813261325132603292712130) = box12112_31_gram1083_run0 :=
  box12112_31_gram1083_run0_eq

def box12112_31_gram1083 : Tree 12 := .close 15 0x619464304031432143914251421091839362813261325132603292712130
private theorem box12112_31_gram1083_checked : box12112_31_gram1083.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1082_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1083_run (by decide +kernel)

private def box12112_31_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1082_right.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672838632813261322130))).map Grid.toRows)
private def box12112_31_gram1084_run0 : Option (Grid 12) := box12112_31_gram1084_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1084_run0_eq : (box12112_31_gram1082_right.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672838632813261322130)) = box12112_31_gram1084_run0 := by decide +kernel

private theorem box12112_31_gram1084_run : box12112_31_gram1082_right.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672838632813261322130) = box12112_31_gram1084_run0 :=
  box12112_31_gram1084_run0_eq

def box12112_31_gram1084 : Tree 12 := .close 13 0x8196819391838692938293629271928672838632813261322130
private theorem box12112_31_gram1084_checked : box12112_31_gram1084.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1082_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1084_run (by decide +kernel)

def box12112_31_gram1082 : Tree 12 := .split 5 0x72857521728391838132 2 3 (85553881730021) box12112_31_gram1083 box12112_31_gram1084
private theorem box12112_31_gram1082_checked : box12112_31_gram1082.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1081_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1082_run box12112_31_gram1082_left_eq box12112_31_gram1082_right_eq box12112_31_gram1083_checked box12112_31_gram1084_checked

private theorem box12112_31_gram1085_run : box12112_31_gram1081_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1081_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1081_right

private def box12112_31_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1081_right 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1085_left : Option (Grid 12) := box12112_31_gram1085_leftRows.map Grid.ofRows
private theorem box12112_31_gram1085_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1081_right 0 0 2 3 (85553881730021) false = box12112_31_gram1085_left := by decide +kernel

private def box12112_31_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1081_right 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1085_right : Option (Grid 12) := box12112_31_gram1085_rightRows.map Grid.ofRows
private theorem box12112_31_gram1085_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1081_right 0 0 2 3 (85553881730021) true = box12112_31_gram1085_right := by decide +kernel

private def box12112_31_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1085_left.bind (run row12112Orientation.signs 26 0xa285a8b5b873b563b372b263b372b263b372b2635182b3728132713272838152653251329271728575837283b263538275212130))).map Grid.toRows)
private def box12112_31_gram1086_run0 : Option (Grid 12) := box12112_31_gram1086_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1086_run0_eq : (box12112_31_gram1085_left.bind (run row12112Orientation.signs 26 0xa285a8b5b873b563b372b263b372b263b372b2635182b3728132713272838152653251329271728575837283b263538275212130)) = box12112_31_gram1086_run0 := by decide +kernel

private theorem box12112_31_gram1086_run : box12112_31_gram1085_left.bind (run row12112Orientation.signs 26 0xa285a8b5b873b563b372b263b372b263b372b2635182b3728132713272838152653251329271728575837283b263538275212130) = box12112_31_gram1086_run0 :=
  box12112_31_gram1086_run0_eq

private def box12112_31_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1086_run0 0 0 3 6 (28094819297768) false).map Grid.toRows)
private def box12112_31_gram1086_left : Option (Grid 12) := box12112_31_gram1086_leftRows.map Grid.ofRows
private theorem box12112_31_gram1086_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1086_run0 0 0 3 6 (28094819297768) false = box12112_31_gram1086_left := by decide +kernel

private def box12112_31_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1086_run0 0 0 3 6 (28094819297768) true).map Grid.toRows)
private def box12112_31_gram1086_right : Option (Grid 12) := box12112_31_gram1086_rightRows.map Grid.ofRows
private theorem box12112_31_gram1086_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1086_run0 0 0 3 6 (28094819297768) true = box12112_31_gram1086_right := by decide +kernel

private def box12112_31_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1086_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183a98281529271a25151bab1a5a1949183b563b1729362a152))).map Grid.toRows)
private def box12112_31_gram1087_run0 : Option (Grid 12) := box12112_31_gram1087_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1087_run0_eq : (box12112_31_gram1086_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183a98281529271a25151bab1a5a1949183b563b1729362a152)) = box12112_31_gram1087_run0 := by decide +kernel

private theorem box12112_31_gram1087_run : box12112_31_gram1086_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183a98281529271a25151bab1a5a1949183b563b1729362a152) = box12112_31_gram1087_run0 :=
  box12112_31_gram1087_run0_eq

def box12112_31_gram1087 : Tree 12 := .close 15 0xb1a5a1949183a98281529271a25151bab1a5a1949183b563b1729362a152
private theorem box12112_31_gram1087_checked : box12112_31_gram1087.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1086_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1087_run (by decide +kernel)

private def box12112_31_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1086_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183815251baa1949183b563b263b1729362a1526532b132))).map Grid.toRows)
private def box12112_31_gram1088_run0 : Option (Grid 12) := box12112_31_gram1088_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1088_run0_eq : (box12112_31_gram1086_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183815251baa1949183b563b263b1729362a1526532b132)) = box12112_31_gram1088_run0 := by decide +kernel

private theorem box12112_31_gram1088_run : box12112_31_gram1086_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183815251baa1949183b563b263b1729362a1526532b132) = box12112_31_gram1088_run0 :=
  box12112_31_gram1088_run0_eq

def box12112_31_gram1088 : Tree 12 := .close 15 0x21b7b1a5a1949183815251baa1949183b563b263b1729362a1526532b132
private theorem box12112_31_gram1088_checked : box12112_31_gram1088.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1086_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1088_run (by decide +kernel)

def box12112_31_gram1086 : Tree 12 := .split 26 0xa285a8b5b873b563b372b263b372b263b372b2635182b3728132713272838152653251329271728575837283b263538275212130 3 6 (28094819297768) box12112_31_gram1087 box12112_31_gram1088
private theorem box12112_31_gram1086_checked : box12112_31_gram1086.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1085_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1086_run box12112_31_gram1086_left_eq box12112_31_gram1086_right_eq box12112_31_gram1087_checked box12112_31_gram1088_checked

private def box12112_31_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1085_right.bind (run row12112Orientation.signs 6 0x763242517283813251322130))).map Grid.toRows)
private def box12112_31_gram1089_run0 : Option (Grid 12) := box12112_31_gram1089_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1089_run0_eq : (box12112_31_gram1085_right.bind (run row12112Orientation.signs 6 0x763242517283813251322130)) = box12112_31_gram1089_run0 := by decide +kernel

private theorem box12112_31_gram1089_run : box12112_31_gram1085_right.bind (run row12112Orientation.signs 6 0x763242517283813251322130) = box12112_31_gram1089_run0 :=
  box12112_31_gram1089_run0_eq

private def box12112_31_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1089_run0 0 0 3 6 (28094819297768) false).map Grid.toRows)
private def box12112_31_gram1089_left : Option (Grid 12) := box12112_31_gram1089_leftRows.map Grid.ofRows
private theorem box12112_31_gram1089_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1089_run0 0 0 3 6 (28094819297768) false = box12112_31_gram1089_left := by decide +kernel

private def box12112_31_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1089_run0 0 0 3 6 (28094819297768) true).map Grid.toRows)
private def box12112_31_gram1089_right : Option (Grid 12) := box12112_31_gram1089_rightRows.map Grid.ofRows
private theorem box12112_31_gram1089_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1089_run0 0 0 3 6 (28094819297768) true = box12112_31_gram1089_right := by decide +kernel

private def box12112_31_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1089_left.bind (run row12112Orientation.signs 19 0x6194643040314321439142109183816386909362927190719183706393629062763261326032))).map Grid.toRows)
private def box12112_31_gram1090_run0 : Option (Grid 12) := box12112_31_gram1090_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1090_run0_eq : (box12112_31_gram1089_left.bind (run row12112Orientation.signs 19 0x6194643040314321439142109183816386909362927190719183706393629062763261326032)) = box12112_31_gram1090_run0 := by decide +kernel

private theorem box12112_31_gram1090_run : box12112_31_gram1089_left.bind (run row12112Orientation.signs 19 0x6194643040314321439142109183816386909362927190719183706393629062763261326032) = box12112_31_gram1090_run0 :=
  box12112_31_gram1090_run0_eq

def box12112_31_gram1090 : Tree 12 := .close 19 0x6194643040314321439142109183816386909362927190719183706393629062763261326032
private theorem box12112_31_gram1090_checked : box12112_31_gram1090.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1089_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1090_run (by decide +kernel)

private def box12112_31_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1089_right.bind (run row12112Orientation.signs 27 0x619464304031432143919183816393629271869042109183718372638163907186909183936292719071918370639362906261326032))).map Grid.toRows)
private def box12112_31_gram1091_run0 : Option (Grid 12) := box12112_31_gram1091_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1091_run0_eq : (box12112_31_gram1089_right.bind (run row12112Orientation.signs 27 0x619464304031432143919183816393629271869042109183718372638163907186909183936292719071918370639362906261326032)) = box12112_31_gram1091_run0 := by decide +kernel

private theorem box12112_31_gram1091_run : box12112_31_gram1089_right.bind (run row12112Orientation.signs 27 0x619464304031432143919183816393629271869042109183718372638163907186909183936292719071918370639362906261326032) = box12112_31_gram1091_run0 :=
  box12112_31_gram1091_run0_eq

def box12112_31_gram1091 : Tree 12 := .close 27 0x619464304031432143919183816393629271869042109183718372638163907186909183936292719071918370639362906261326032
private theorem box12112_31_gram1091_checked : box12112_31_gram1091.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1089_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1091_run (by decide +kernel)

def box12112_31_gram1089 : Tree 12 := .split 6 0x763242517283813251322130 3 6 (28094819297768) box12112_31_gram1090 box12112_31_gram1091
private theorem box12112_31_gram1089_checked : box12112_31_gram1089.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1085_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1089_run box12112_31_gram1089_left_eq box12112_31_gram1089_right_eq box12112_31_gram1090_checked box12112_31_gram1091_checked

def box12112_31_gram1085 : Tree 12 := .split 0 0x0 2 3 (85553881730021) box12112_31_gram1086 box12112_31_gram1089
private theorem box12112_31_gram1085_checked : box12112_31_gram1085.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1081_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1085_run box12112_31_gram1085_left_eq box12112_31_gram1085_right_eq box12112_31_gram1086_checked box12112_31_gram1089_checked

def box12112_31_gram1081 : Tree 12 := .split 3 0x936292718673 2 8 (-108857933793625) box12112_31_gram1082 box12112_31_gram1085
private theorem box12112_31_gram1081_checked : box12112_31_gram1081.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1080_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1081_run box12112_31_gram1081_left_eq box12112_31_gram1081_right_eq box12112_31_gram1082_checked box12112_31_gram1085_checked

private def box12112_31_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1080_right.bind (run row12112Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box12112_31_gram1092_run0 : Option (Grid 12) := box12112_31_gram1092_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1092_run0_eq : (box12112_31_gram1080_right.bind (run row12112Orientation.signs 2 0x93629271)) = box12112_31_gram1092_run0 := by decide +kernel

private theorem box12112_31_gram1092_run : box12112_31_gram1080_right.bind (run row12112Orientation.signs 2 0x93629271) = box12112_31_gram1092_run0 :=
  box12112_31_gram1092_run0_eq

private def box12112_31_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1092_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1092_left : Option (Grid 12) := box12112_31_gram1092_leftRows.map Grid.ofRows
private theorem box12112_31_gram1092_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1092_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1092_left := by decide +kernel

private def box12112_31_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1092_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1092_right : Option (Grid 12) := box12112_31_gram1092_rightRows.map Grid.ofRows
private theorem box12112_31_gram1092_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1092_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1092_right := by decide +kernel

private def box12112_31_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1092_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram1093_run0 : Option (Grid 12) := box12112_31_gram1093_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1093_run0_eq : (box12112_31_gram1092_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram1093_run0 := by decide +kernel

private theorem box12112_31_gram1093_run : box12112_31_gram1092_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram1093_run0 :=
  box12112_31_gram1093_run0_eq

private def box12112_31_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1093_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1093_left : Option (Grid 12) := box12112_31_gram1093_leftRows.map Grid.ofRows
private theorem box12112_31_gram1093_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1093_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1093_left := by decide +kernel

private def box12112_31_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1093_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1093_right : Option (Grid 12) := box12112_31_gram1093_rightRows.map Grid.ofRows
private theorem box12112_31_gram1093_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1093_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1093_right := by decide +kernel

private def box12112_31_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1093_left.bind (run row12112Orientation.signs 16 0x6194643040634031432143914251421091839362813261325132603292712130))).map Grid.toRows)
private def box12112_31_gram1094_run0 : Option (Grid 12) := box12112_31_gram1094_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1094_run0_eq : (box12112_31_gram1093_left.bind (run row12112Orientation.signs 16 0x6194643040634031432143914251421091839362813261325132603292712130)) = box12112_31_gram1094_run0 := by decide +kernel

private theorem box12112_31_gram1094_run : box12112_31_gram1093_left.bind (run row12112Orientation.signs 16 0x6194643040634031432143914251421091839362813261325132603292712130) = box12112_31_gram1094_run0 :=
  box12112_31_gram1094_run0_eq

def box12112_31_gram1094 : Tree 12 := .close 16 0x6194643040634031432143914251421091839362813261325132603292712130
private theorem box12112_31_gram1094_checked : box12112_31_gram1094.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1093_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1094_run (by decide +kernel)

private def box12112_31_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1093_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918381326132513260322130))).map Grid.toRows)
private def box12112_31_gram1095_run0 : Option (Grid 12) := box12112_31_gram1095_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1095_run0_eq : (box12112_31_gram1093_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918381326132513260322130)) = box12112_31_gram1095_run0 := by decide +kernel

private theorem box12112_31_gram1095_run : box12112_31_gram1093_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918381326132513260322130) = box12112_31_gram1095_run0 :=
  box12112_31_gram1095_run0_eq

def box12112_31_gram1095 : Tree 12 := .close 13 0x6194643040314321439142514210918381326132513260322130
private theorem box12112_31_gram1095_checked : box12112_31_gram1095.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1093_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1095_run (by decide +kernel)

def box12112_31_gram1093 : Tree 12 := .split 1 0x7283 2 3 (85553881730021) box12112_31_gram1094 box12112_31_gram1095
private theorem box12112_31_gram1093_checked : box12112_31_gram1093.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1092_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1093_run box12112_31_gram1093_left_eq box12112_31_gram1093_right_eq box12112_31_gram1094_checked box12112_31_gram1095_checked

private def box12112_31_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1092_right.bind (run row12112Orientation.signs 2 0x91838132))).map Grid.toRows)
private def box12112_31_gram1096_run0 : Option (Grid 12) := box12112_31_gram1096_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1096_run0_eq : (box12112_31_gram1092_right.bind (run row12112Orientation.signs 2 0x91838132)) = box12112_31_gram1096_run0 := by decide +kernel

private theorem box12112_31_gram1096_run : box12112_31_gram1092_right.bind (run row12112Orientation.signs 2 0x91838132) = box12112_31_gram1096_run0 :=
  box12112_31_gram1096_run0_eq

private def box12112_31_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1096_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1096_left : Option (Grid 12) := box12112_31_gram1096_leftRows.map Grid.ofRows
private theorem box12112_31_gram1096_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1096_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1096_left := by decide +kernel

private def box12112_31_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1096_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1096_right : Option (Grid 12) := box12112_31_gram1096_rightRows.map Grid.ofRows
private theorem box12112_31_gram1096_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1096_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1096_right := by decide +kernel

private def box12112_31_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1096_left.bind (run row12112Orientation.signs 32 0x6031632161946481645151ba5496a15495715461752151bab172a152b132a285a8b5b873b563b263b372b263b372b2635182b372863281327132549672839582865281526532513292717285a194758372839183b26353829362813261326032927175212130))).map Grid.toRows)
private def box12112_31_gram1097_run0 : Option (Grid 12) := box12112_31_gram1097_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1097_run0_eq : (box12112_31_gram1096_left.bind (run row12112Orientation.signs 32 0x6031632161946481645151ba5496a15495715461752151bab172a152b132a285a8b5b873b563b263b372b263b372b2635182b372863281327132549672839582865281526532513292717285a194758372839183b26353829362813261326032927175212130)) = box12112_31_gram1097_run0 := by decide +kernel

private def box12112_31_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1097_run0.bind (run row12112Orientation.signs 19 0x6031632161946481645151ba5496a15495715461752151bab172a152b132a285a8b5b873b563))).map Grid.toRows)
private def box12112_31_gram1097_run32 : Option (Grid 12) := box12112_31_gram1097_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1097_run32_eq : (box12112_31_gram1097_run0.bind (run row12112Orientation.signs 19 0x6031632161946481645151ba5496a15495715461752151bab172a152b132a285a8b5b873b563)) = box12112_31_gram1097_run32 := by decide +kernel

private theorem box12112_31_gram1097_run : box12112_31_gram1096_left.bind (run row12112Orientation.signs 51 0x6031632161946481645151ba5496a15495715461752151bab172a152b132a285a8b5b873b563b263b372b263b372b2635182b372863281327132549672839582865281526532513292717285a194758372839183b26353829362813261326032927175212130) = box12112_31_gram1097_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x6031632161946481645151ba5496a15495715461752151bab172a152b132a285a8b5b873b563b263b372b263b372b2635182b372863281327132549672839582865281526532513292717285a194758372839183b26353829362813261326032927175212130 box12112_31_gram1097_run0_eq (box12112_31_gram1097_run32_eq)

def box12112_31_gram1097 : Tree 12 := .close 51 0x6031632161946481645151ba5496a15495715461752151bab172a152b132a285a8b5b873b563b263b372b263b372b2635182b372863281327132549672839582865281526532513292717285a194758372839183b26353829362813261326032927175212130
private theorem box12112_31_gram1097_checked : box12112_31_gram1097.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1096_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1097_run (by decide +kernel)

private def box12112_31_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1096_right.bind (run row12112Orientation.signs 5 0x92714251813251322130))).map Grid.toRows)
private def box12112_31_gram1098_run0 : Option (Grid 12) := box12112_31_gram1098_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1098_run0_eq : (box12112_31_gram1096_right.bind (run row12112Orientation.signs 5 0x92714251813251322130)) = box12112_31_gram1098_run0 := by decide +kernel

private theorem box12112_31_gram1098_run : box12112_31_gram1096_right.bind (run row12112Orientation.signs 5 0x92714251813251322130) = box12112_31_gram1098_run0 :=
  box12112_31_gram1098_run0_eq

private def box12112_31_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1098_run0 0 0 3 6 (39811208868844) false).map Grid.toRows)
private def box12112_31_gram1098_left : Option (Grid 12) := box12112_31_gram1098_leftRows.map Grid.ofRows
private theorem box12112_31_gram1098_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1098_run0 0 0 3 6 (39811208868844) false = box12112_31_gram1098_left := by decide +kernel

private def box12112_31_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1098_run0 0 0 3 6 (39811208868844) true).map Grid.toRows)
private def box12112_31_gram1098_right : Option (Grid 12) := box12112_31_gram1098_rightRows.map Grid.ofRows
private theorem box12112_31_gram1098_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1098_run0 0 0 3 6 (39811208868844) true = box12112_31_gram1098_right := by decide +kernel

private def box12112_31_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1098_left.bind (run row12112Orientation.signs 8 0x42104391936292619183936261326032))).map Grid.toRows)
private def box12112_31_gram1099_run0 : Option (Grid 12) := box12112_31_gram1099_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1099_run0_eq : (box12112_31_gram1098_left.bind (run row12112Orientation.signs 8 0x42104391936292619183936261326032)) = box12112_31_gram1099_run0 := by decide +kernel

private theorem box12112_31_gram1099_run : box12112_31_gram1098_left.bind (run row12112Orientation.signs 8 0x42104391936292619183936261326032) = box12112_31_gram1099_run0 :=
  box12112_31_gram1099_run0_eq

private def box12112_31_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1099_run0 0 0 2 8 (-103255660246080) false).map Grid.toRows)
private def box12112_31_gram1099_left : Option (Grid 12) := box12112_31_gram1099_leftRows.map Grid.ofRows
private theorem box12112_31_gram1099_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1099_run0 0 0 2 8 (-103255660246080) false = box12112_31_gram1099_left := by decide +kernel

private def box12112_31_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1099_run0 0 0 2 8 (-103255660246080) true).map Grid.toRows)
private def box12112_31_gram1099_right : Option (Grid 12) := box12112_31_gram1099_rightRows.map Grid.ofRows
private theorem box12112_31_gram1099_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1099_run0 0 0 2 8 (-103255660246080) true = box12112_31_gram1099_right := by decide +kernel

private def box12112_31_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1099_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_31_gram1100_run0 : Option (Grid 12) := box12112_31_gram1100_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1100_run0_eq : (box12112_31_gram1099_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_31_gram1100_run0 := by decide +kernel

private theorem box12112_31_gram1100_run : box12112_31_gram1099_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_31_gram1100_run0 :=
  box12112_31_gram1100_run0_eq

def box12112_31_gram1100 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_31_gram1100_checked : box12112_31_gram1100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1099_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1100_run (by decide +kernel)

private def box12112_31_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1099_right.bind (run row12112Orientation.signs 5 0x61946430403143214285))).map Grid.toRows)
private def box12112_31_gram1101_run0 : Option (Grid 12) := box12112_31_gram1101_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1101_run0_eq : (box12112_31_gram1099_right.bind (run row12112Orientation.signs 5 0x61946430403143214285)) = box12112_31_gram1101_run0 := by decide +kernel

private theorem box12112_31_gram1101_run : box12112_31_gram1099_right.bind (run row12112Orientation.signs 5 0x61946430403143214285) = box12112_31_gram1101_run0 :=
  box12112_31_gram1101_run0_eq

def box12112_31_gram1101 : Tree 12 := .close 5 0x61946430403143214285
private theorem box12112_31_gram1101_checked : box12112_31_gram1101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1099_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1101_run (by decide +kernel)

def box12112_31_gram1099 : Tree 12 := .split 8 0x42104391936292619183936261326032 2 8 (-103255660246080) box12112_31_gram1100 box12112_31_gram1101
private theorem box12112_31_gram1099_checked : box12112_31_gram1099.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1098_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1099_run box12112_31_gram1099_left_eq box12112_31_gram1099_right_eq box12112_31_gram1100_checked box12112_31_gram1101_checked

private def box12112_31_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1098_right.bind (run row12112Orientation.signs 12 0x619464304031432142104391936292619183936261326032))).map Grid.toRows)
private def box12112_31_gram1102_run0 : Option (Grid 12) := box12112_31_gram1102_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1102_run0_eq : (box12112_31_gram1098_right.bind (run row12112Orientation.signs 12 0x619464304031432142104391936292619183936261326032)) = box12112_31_gram1102_run0 := by decide +kernel

private theorem box12112_31_gram1102_run : box12112_31_gram1098_right.bind (run row12112Orientation.signs 12 0x619464304031432142104391936292619183936261326032) = box12112_31_gram1102_run0 :=
  box12112_31_gram1102_run0_eq

def box12112_31_gram1102 : Tree 12 := .close 12 0x619464304031432142104391936292619183936261326032
private theorem box12112_31_gram1102_checked : box12112_31_gram1102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1098_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1102_run (by decide +kernel)

def box12112_31_gram1098 : Tree 12 := .split 5 0x92714251813251322130 3 6 (39811208868844) box12112_31_gram1099 box12112_31_gram1102
private theorem box12112_31_gram1098_checked : box12112_31_gram1098.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1096_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1098_run box12112_31_gram1098_left_eq box12112_31_gram1098_right_eq box12112_31_gram1099_checked box12112_31_gram1102_checked

def box12112_31_gram1096 : Tree 12 := .split 2 0x91838132 2 3 (85553881730021) box12112_31_gram1097 box12112_31_gram1098
private theorem box12112_31_gram1096_checked : box12112_31_gram1096.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1092_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1096_run box12112_31_gram1096_left_eq box12112_31_gram1096_right_eq box12112_31_gram1097_checked box12112_31_gram1098_checked

def box12112_31_gram1092 : Tree 12 := .split 2 0x93629271 2 8 (-108857933793625) box12112_31_gram1093 box12112_31_gram1096
private theorem box12112_31_gram1092_checked : box12112_31_gram1092.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1080_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1092_run box12112_31_gram1092_left_eq box12112_31_gram1092_right_eq box12112_31_gram1093_checked box12112_31_gram1096_checked

def box12112_31_gram1080 : Tree 12 := .split 6 0x7283b1626132513272302130 3 6 (33953014083306) box12112_31_gram1081 box12112_31_gram1092
private theorem box12112_31_gram1080_checked : box12112_31_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1054_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1080_run box12112_31_gram1080_left_eq box12112_31_gram1080_right_eq box12112_31_gram1081_checked box12112_31_gram1092_checked

def box12112_31_gram1054 : Tree 12 := .split 0 0x0 2 3 (77678484929731) box12112_31_gram1055 box12112_31_gram1080
theorem box12112_31_gram1054_checked : box12112_31_gram1054.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1053_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1054_run box12112_31_gram1054_left_eq box12112_31_gram1054_right_eq box12112_31_gram1055_checked box12112_31_gram1080_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
