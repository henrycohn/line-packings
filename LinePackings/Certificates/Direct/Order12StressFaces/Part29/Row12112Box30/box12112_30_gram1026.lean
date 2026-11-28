module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram976_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_30_gram1026_run0 : Option (Grid 12) := box12112_30_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1026_run0_eq : (box12112_30_gram976_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_30_gram1026_run0 := by decide +kernel

private theorem box12112_30_gram1026_run : box12112_30_gram976_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_30_gram1026_run0 :=
  box12112_30_gram1026_run0_eq

private def box12112_30_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1026_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram1026_left : Option (Grid 12) := box12112_30_gram1026_leftRows.map Grid.ofRows
private theorem box12112_30_gram1026_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1026_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram1026_left := by decide +kernel

private def box12112_30_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1026_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram1026_right : Option (Grid 12) := box12112_30_gram1026_rightRows.map Grid.ofRows
private theorem box12112_30_gram1026_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1026_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram1026_right := by decide +kernel

private theorem box12112_30_gram1027_run : box12112_30_gram1026_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1026_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1026_left

private def box12112_30_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1026_left 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram1027_left : Option (Grid 12) := box12112_30_gram1027_leftRows.map Grid.ofRows
private theorem box12112_30_gram1027_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1026_left 0 0 2 3 (77231597979824) false = box12112_30_gram1027_left := by decide +kernel

private def box12112_30_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1026_left 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram1027_right : Option (Grid 12) := box12112_30_gram1027_rightRows.map Grid.ofRows
private theorem box12112_30_gram1027_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1026_left 0 0 2 3 (77231597979824) true = box12112_30_gram1027_right := by decide +kernel

private def box12112_30_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1027_left.bind (run row12112Orientation.signs 4 0x7683b16261322130))).map Grid.toRows)
private def box12112_30_gram1028_run0 : Option (Grid 12) := box12112_30_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1028_run0_eq : (box12112_30_gram1027_left.bind (run row12112Orientation.signs 4 0x7683b16261322130)) = box12112_30_gram1028_run0 := by decide +kernel

private theorem box12112_30_gram1028_run : box12112_30_gram1027_left.bind (run row12112Orientation.signs 4 0x7683b16261322130) = box12112_30_gram1028_run0 :=
  box12112_30_gram1028_run0_eq

private def box12112_30_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1028_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram1028_left : Option (Grid 12) := box12112_30_gram1028_leftRows.map Grid.ofRows
private theorem box12112_30_gram1028_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1028_run0 0 0 3 6 (57003352704467) false = box12112_30_gram1028_left := by decide +kernel

private def box12112_30_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1028_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram1028_right : Option (Grid 12) := box12112_30_gram1028_rightRows.map Grid.ofRows
private theorem box12112_30_gram1028_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1028_run0 0 0 3 6 (57003352704467) true = box12112_30_gram1028_right := by decide +kernel

private def box12112_30_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1028_left.bind (run row12112Orientation.signs 11 0x7263916393629271728576837563b263726365326132))).map Grid.toRows)
private def box12112_30_gram1029_run0 : Option (Grid 12) := box12112_30_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1029_run0_eq : (box12112_30_gram1028_left.bind (run row12112Orientation.signs 11 0x7263916393629271728576837563b263726365326132)) = box12112_30_gram1029_run0 := by decide +kernel

private theorem box12112_30_gram1029_run : box12112_30_gram1028_left.bind (run row12112Orientation.signs 11 0x7263916393629271728576837563b263726365326132) = box12112_30_gram1029_run0 :=
  box12112_30_gram1029_run0_eq

private def box12112_30_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1029_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1029_left : Option (Grid 12) := box12112_30_gram1029_leftRows.map Grid.ofRows
private theorem box12112_30_gram1029_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1029_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1029_left := by decide +kernel

private def box12112_30_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1029_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1029_right : Option (Grid 12) := box12112_30_gram1029_rightRows.map Grid.ofRows
private theorem box12112_30_gram1029_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1029_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1029_right := by decide +kernel

private theorem box12112_30_gram1030_run : box12112_30_gram1029_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1029_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1029_left

private def box12112_30_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1029_left 0 0 2 3 (69339060308787) false).map Grid.toRows)
private def box12112_30_gram1030_left : Option (Grid 12) := box12112_30_gram1030_leftRows.map Grid.ofRows
private theorem box12112_30_gram1030_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1029_left 0 0 2 3 (69339060308787) false = box12112_30_gram1030_left := by decide +kernel

private def box12112_30_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1029_left 0 0 2 3 (69339060308787) true).map Grid.toRows)
private def box12112_30_gram1030_right : Option (Grid 12) := box12112_30_gram1030_rightRows.map Grid.ofRows
private theorem box12112_30_gram1030_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1029_left 0 0 2 3 (69339060308787) true = box12112_30_gram1030_right := by decide +kernel

private def box12112_30_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1030_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a194728353829162613292712130))).map Grid.toRows)
private def box12112_30_gram1031_run0 : Option (Grid 12) := box12112_30_gram1031_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1031_run0_eq : (box12112_30_gram1030_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a194728353829162613292712130)) = box12112_30_gram1031_run0 := by decide +kernel

private theorem box12112_30_gram1031_run : box12112_30_gram1030_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a194728353829162613292712130) = box12112_30_gram1031_run0 :=
  box12112_30_gram1031_run0_eq

def box12112_30_gram1031 : Tree 12 := .close 15 0x21b7b1a5b563b263b372653271325132a194728353829162613292712130
private theorem box12112_30_gram1031_checked : box12112_30_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1030_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1031_run (by decide +kernel)

private def box12112_30_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1030_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a982b37281526532b132a251532151bab563b263b372a152a2b1b132b263b372b263b372b263b37272837285653251327521a19472835382936291626132513292712130))).map Grid.toRows)
private def box12112_30_gram1032_run0 : Option (Grid 12) := box12112_30_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1032_run0_eq : (box12112_30_gram1030_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a982b37281526532b132a251532151bab563b263b372a152a2b1b132b263b372b263b372b263b37272837285653251327521a19472835382936291626132513292712130)) = box12112_30_gram1032_run0 := by decide +kernel

private def box12112_30_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1032_run0.bind (run row12112Orientation.signs 6 0xb1a5a1949183b563a982b372))).map Grid.toRows)
private def box12112_30_gram1032_run32 : Option (Grid 12) := box12112_30_gram1032_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1032_run32_eq : (box12112_30_gram1032_run0.bind (run row12112Orientation.signs 6 0xb1a5a1949183b563a982b372)) = box12112_30_gram1032_run32 := by decide +kernel

private theorem box12112_30_gram1032_run : box12112_30_gram1030_right.bind (run row12112Orientation.signs 38 0xb1a5a1949183b563a982b37281526532b132a251532151bab563b263b372a152a2b1b132b263b372b263b372b263b37272837285653251327521a19472835382936291626132513292712130) = box12112_30_gram1032_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a5a1949183b563a982b37281526532b132a251532151bab563b263b372a152a2b1b132b263b372b263b372b263b37272837285653251327521a19472835382936291626132513292712130 box12112_30_gram1032_run0_eq (box12112_30_gram1032_run32_eq)

def box12112_30_gram1032 : Tree 12 := .close 38 0xb1a5a1949183b563a982b37281526532b132a251532151bab563b263b372a152a2b1b132b263b372b263b372b263b37272837285653251327521a19472835382936291626132513292712130
private theorem box12112_30_gram1032_checked : box12112_30_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1030_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1032_run (by decide +kernel)

def box12112_30_gram1030 : Tree 12 := .split 0 0x0 2 3 (69339060308787) box12112_30_gram1031 box12112_30_gram1032
private theorem box12112_30_gram1030_checked : box12112_30_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1029_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1030_run box12112_30_gram1030_left_eq box12112_30_gram1030_right_eq box12112_30_gram1031_checked box12112_30_gram1032_checked

private def box12112_30_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1029_right.bind (run row12112Orientation.signs 32 0x54314321431051bab194a194b963b56343b2b4a29182b372b1729362a142653242814081425121305496b986958693865386928632868465b863b26365825182b37286328132713251324285728381638652))).map Grid.toRows)
private def box12112_30_gram1033_run0 : Option (Grid 12) := box12112_30_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1033_run0_eq : (box12112_30_gram1029_right.bind (run row12112Orientation.signs 32 0x54314321431051bab194a194b963b56343b2b4a29182b372b1729362a142653242814081425121305496b986958693865386928632868465b863b26365825182b37286328132713251324285728381638652)) = box12112_30_gram1033_run0 := by decide +kernel

private def box12112_30_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1033_run0.bind (run row12112Orientation.signs 9 0x54314321431051bab194a194b963b56343b2))).map Grid.toRows)
private def box12112_30_gram1033_run32 : Option (Grid 12) := box12112_30_gram1033_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1033_run32_eq : (box12112_30_gram1033_run0.bind (run row12112Orientation.signs 9 0x54314321431051bab194a194b963b56343b2)) = box12112_30_gram1033_run32 := by decide +kernel

private theorem box12112_30_gram1033_run : box12112_30_gram1029_right.bind (run row12112Orientation.signs 41 0x54314321431051bab194a194b963b56343b2b4a29182b372b1729362a142653242814081425121305496b986958693865386928632868465b863b26365825182b37286328132713251324285728381638652) = box12112_30_gram1033_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x54314321431051bab194a194b963b56343b2b4a29182b372b1729362a142653242814081425121305496b986958693865386928632868465b863b26365825182b37286328132713251324285728381638652 box12112_30_gram1033_run0_eq (box12112_30_gram1033_run32_eq)

def box12112_30_gram1033 : Tree 12 := .close 41 0x54314321431051bab194a194b963b56343b2b4a29182b372b1729362a142653242814081425121305496b986958693865386928632868465b863b26365825182b37286328132713251324285728381638652
private theorem box12112_30_gram1033_checked : box12112_30_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1029_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1033_run (by decide +kernel)

def box12112_30_gram1029 : Tree 12 := .split 11 0x7263916393629271728576837563b263726365326132 2 8 (-108467895340889) box12112_30_gram1030 box12112_30_gram1033
private theorem box12112_30_gram1029_checked : box12112_30_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1028_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1029_run box12112_30_gram1029_left_eq box12112_30_gram1029_right_eq box12112_30_gram1030_checked box12112_30_gram1033_checked

private def box12112_30_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1028_right.bind (run row12112Orientation.signs 5 0x72857563726376836532))).map Grid.toRows)
private def box12112_30_gram1034_run0 : Option (Grid 12) := box12112_30_gram1034_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1034_run0_eq : (box12112_30_gram1028_right.bind (run row12112Orientation.signs 5 0x72857563726376836532)) = box12112_30_gram1034_run0 := by decide +kernel

private theorem box12112_30_gram1034_run : box12112_30_gram1028_right.bind (run row12112Orientation.signs 5 0x72857563726376836532) = box12112_30_gram1034_run0 :=
  box12112_30_gram1034_run0_eq

private def box12112_30_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1034_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1034_left : Option (Grid 12) := box12112_30_gram1034_leftRows.map Grid.ofRows
private theorem box12112_30_gram1034_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1034_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1034_left := by decide +kernel

private def box12112_30_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1034_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1034_right : Option (Grid 12) := box12112_30_gram1034_rightRows.map Grid.ofRows
private theorem box12112_30_gram1034_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1034_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1034_right := by decide +kernel

private def box12112_30_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1034_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_30_gram1035_run0 : Option (Grid 12) := box12112_30_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1035_run0_eq : (box12112_30_gram1034_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_30_gram1035_run0 := by decide +kernel

private theorem box12112_30_gram1035_run : box12112_30_gram1034_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b3727285b263) = box12112_30_gram1035_run0 :=
  box12112_30_gram1035_run0_eq

private def box12112_30_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1035_run0 0 0 2 3 (69339060308787) false).map Grid.toRows)
private def box12112_30_gram1035_left : Option (Grid 12) := box12112_30_gram1035_leftRows.map Grid.ofRows
private theorem box12112_30_gram1035_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1035_run0 0 0 2 3 (69339060308787) false = box12112_30_gram1035_left := by decide +kernel

private def box12112_30_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1035_run0 0 0 2 3 (69339060308787) true).map Grid.toRows)
private def box12112_30_gram1035_right : Option (Grid 12) := box12112_30_gram1035_rightRows.map Grid.ofRows
private theorem box12112_30_gram1035_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1035_run0 0 0 2 3 (69339060308787) true = box12112_30_gram1035_right := by decide +kernel

private def box12112_30_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1035_left.bind (run row12112Orientation.signs 14 0xb1a5b563b372b172653271325132a194728353829162613292712130))).map Grid.toRows)
private def box12112_30_gram1036_run0 : Option (Grid 12) := box12112_30_gram1036_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1036_run0_eq : (box12112_30_gram1035_left.bind (run row12112Orientation.signs 14 0xb1a5b563b372b172653271325132a194728353829162613292712130)) = box12112_30_gram1036_run0 := by decide +kernel

private theorem box12112_30_gram1036_run : box12112_30_gram1035_left.bind (run row12112Orientation.signs 14 0xb1a5b563b372b172653271325132a194728353829162613292712130) = box12112_30_gram1036_run0 :=
  box12112_30_gram1036_run0_eq

def box12112_30_gram1036 : Tree 12 := .close 14 0xb1a5b563b372b172653271325132a194728353829162613292712130
private theorem box12112_30_gram1036_checked : box12112_30_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1035_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1036_run (by decide +kernel)

private def box12112_30_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1035_right.bind (run row12112Orientation.signs 26 0xb1a4b172a152b432a2b14321b1a5b563b263b372b17265327132513243914210a1947283b2635382b37293629162613292712130))).map Grid.toRows)
private def box12112_30_gram1037_run0 : Option (Grid 12) := box12112_30_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1037_run0_eq : (box12112_30_gram1035_right.bind (run row12112Orientation.signs 26 0xb1a4b172a152b432a2b14321b1a5b563b263b372b17265327132513243914210a1947283b2635382b37293629162613292712130)) = box12112_30_gram1037_run0 := by decide +kernel

private theorem box12112_30_gram1037_run : box12112_30_gram1035_right.bind (run row12112Orientation.signs 26 0xb1a4b172a152b432a2b14321b1a5b563b263b372b17265327132513243914210a1947283b2635382b37293629162613292712130) = box12112_30_gram1037_run0 :=
  box12112_30_gram1037_run0_eq

def box12112_30_gram1037 : Tree 12 := .close 26 0xb1a4b172a152b432a2b14321b1a5b563b263b372b17265327132513243914210a1947283b2635382b37293629162613292712130
private theorem box12112_30_gram1037_checked : box12112_30_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1035_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1037_run (by decide +kernel)

def box12112_30_gram1035 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b3727285b263 2 3 (69339060308787) box12112_30_gram1036 box12112_30_gram1037
private theorem box12112_30_gram1035_checked : box12112_30_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1034_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1035_run box12112_30_gram1035_left_eq box12112_30_gram1035_right_eq box12112_30_gram1036_checked box12112_30_gram1037_checked

private def box12112_30_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1034_right.bind (run row12112Orientation.signs 29 0x86418431432121304310649842974097749697869286328690867465768375637263816370636582906286326132603292717683638253828652))).map Grid.toRows)
private def box12112_30_gram1038_run0 : Option (Grid 12) := box12112_30_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1038_run0_eq : (box12112_30_gram1034_right.bind (run row12112Orientation.signs 29 0x86418431432121304310649842974097749697869286328690867465768375637263816370636582906286326132603292717683638253828652)) = box12112_30_gram1038_run0 := by decide +kernel

private theorem box12112_30_gram1038_run : box12112_30_gram1034_right.bind (run row12112Orientation.signs 29 0x86418431432121304310649842974097749697869286328690867465768375637263816370636582906286326132603292717683638253828652) = box12112_30_gram1038_run0 :=
  box12112_30_gram1038_run0_eq

def box12112_30_gram1038 : Tree 12 := .close 29 0x86418431432121304310649842974097749697869286328690867465768375637263816370636582906286326132603292717683638253828652
private theorem box12112_30_gram1038_checked : box12112_30_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1034_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1038_run (by decide +kernel)

def box12112_30_gram1034 : Tree 12 := .split 5 0x72857563726376836532 2 8 (-108467895340889) box12112_30_gram1035 box12112_30_gram1038
private theorem box12112_30_gram1034_checked : box12112_30_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1028_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1034_run box12112_30_gram1034_left_eq box12112_30_gram1034_right_eq box12112_30_gram1035_checked box12112_30_gram1038_checked

def box12112_30_gram1028 : Tree 12 := .split 4 0x7683b16261322130 3 6 (57003352704467) box12112_30_gram1029 box12112_30_gram1034
private theorem box12112_30_gram1028_checked : box12112_30_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1027_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1028_run box12112_30_gram1028_left_eq box12112_30_gram1028_right_eq box12112_30_gram1029_checked box12112_30_gram1034_checked

private def box12112_30_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1027_right.bind (run row12112Orientation.signs 7 0x92717283b1626132513272302130))).map Grid.toRows)
private def box12112_30_gram1039_run0 : Option (Grid 12) := box12112_30_gram1039_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1039_run0_eq : (box12112_30_gram1027_right.bind (run row12112Orientation.signs 7 0x92717283b1626132513272302130)) = box12112_30_gram1039_run0 := by decide +kernel

private theorem box12112_30_gram1039_run : box12112_30_gram1027_right.bind (run row12112Orientation.signs 7 0x92717283b1626132513272302130) = box12112_30_gram1039_run0 :=
  box12112_30_gram1039_run0_eq

private def box12112_30_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1039_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram1039_left : Option (Grid 12) := box12112_30_gram1039_leftRows.map Grid.ofRows
private theorem box12112_30_gram1039_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1039_run0 0 0 3 6 (57003352704467) false = box12112_30_gram1039_left := by decide +kernel

private def box12112_30_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1039_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram1039_right : Option (Grid 12) := box12112_30_gram1039_rightRows.map Grid.ofRows
private theorem box12112_30_gram1039_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1039_run0 0 0 3 6 (57003352704467) true = box12112_30_gram1039_right := by decide +kernel

private def box12112_30_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1039_left.bind (run row12112Orientation.signs 3 0x916393626132))).map Grid.toRows)
private def box12112_30_gram1040_run0 : Option (Grid 12) := box12112_30_gram1040_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1040_run0_eq : (box12112_30_gram1039_left.bind (run row12112Orientation.signs 3 0x916393626132)) = box12112_30_gram1040_run0 := by decide +kernel

private theorem box12112_30_gram1040_run : box12112_30_gram1039_left.bind (run row12112Orientation.signs 3 0x916393626132) = box12112_30_gram1040_run0 :=
  box12112_30_gram1040_run0_eq

private def box12112_30_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1040_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1040_left : Option (Grid 12) := box12112_30_gram1040_leftRows.map Grid.ofRows
private theorem box12112_30_gram1040_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1040_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1040_left := by decide +kernel

private def box12112_30_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1040_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1040_right : Option (Grid 12) := box12112_30_gram1040_rightRows.map Grid.ofRows
private theorem box12112_30_gram1040_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1040_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1040_right := by decide +kernel

private def box12112_30_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1040_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_30_gram1041_run0 : Option (Grid 12) := box12112_30_gram1041_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1041_run0_eq : (box12112_30_gram1040_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_30_gram1041_run0 := by decide +kernel

private theorem box12112_30_gram1041_run : box12112_30_gram1040_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_30_gram1041_run0 :=
  box12112_30_gram1041_run0_eq

private def box12112_30_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1041_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1041_left : Option (Grid 12) := box12112_30_gram1041_leftRows.map Grid.ofRows
private theorem box12112_30_gram1041_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1041_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1041_left := by decide +kernel

private def box12112_30_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1041_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1041_right : Option (Grid 12) := box12112_30_gram1041_rightRows.map Grid.ofRows
private theorem box12112_30_gram1041_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1041_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1041_right := by decide +kernel

private def box12112_30_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1041_left.bind (run row12112Orientation.signs 25 0x6310619460316321643061944063403143216430423042104063403143214391425142109183936281325132603292712130))).map Grid.toRows)
private def box12112_30_gram1042_run0 : Option (Grid 12) := box12112_30_gram1042_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1042_run0_eq : (box12112_30_gram1041_left.bind (run row12112Orientation.signs 25 0x6310619460316321643061944063403143216430423042104063403143214391425142109183936281325132603292712130)) = box12112_30_gram1042_run0 := by decide +kernel

private theorem box12112_30_gram1042_run : box12112_30_gram1041_left.bind (run row12112Orientation.signs 25 0x6310619460316321643061944063403143216430423042104063403143214391425142109183936281325132603292712130) = box12112_30_gram1042_run0 :=
  box12112_30_gram1042_run0_eq

def box12112_30_gram1042 : Tree 12 := .close 25 0x6310619460316321643061944063403143216430423042104063403143214391425142109183936281325132603292712130
private theorem box12112_30_gram1042_checked : box12112_30_gram1042.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1041_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1042_run (by decide +kernel)

private def box12112_30_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1041_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130))).map Grid.toRows)
private def box12112_30_gram1043_run0 : Option (Grid 12) := box12112_30_gram1043_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1043_run0_eq : (box12112_30_gram1041_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130)) = box12112_30_gram1043_run0 := by decide +kernel

private theorem box12112_30_gram1043_run : box12112_30_gram1041_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342538132613260322130) = box12112_30_gram1043_run0 :=
  box12112_30_gram1043_run0_eq

def box12112_30_gram1043 : Tree 12 := .close 12 0x619464304031432143914210918342538132613260322130
private theorem box12112_30_gram1043_checked : box12112_30_gram1043.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1041_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1043_run (by decide +kernel)

def box12112_30_gram1041 : Tree 12 := .split 1 0x7283 2 3 (85124135650861) box12112_30_gram1042 box12112_30_gram1043
private theorem box12112_30_gram1041_checked : box12112_30_gram1041.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1040_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1041_run box12112_30_gram1041_left_eq box12112_30_gram1041_right_eq box12112_30_gram1042_checked box12112_30_gram1043_checked

private theorem box12112_30_gram1044_run : box12112_30_gram1040_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1040_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1040_right

private def box12112_30_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1040_right 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1044_left : Option (Grid 12) := box12112_30_gram1044_leftRows.map Grid.ofRows
private theorem box12112_30_gram1044_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1040_right 0 0 2 3 (85124135650861) false = box12112_30_gram1044_left := by decide +kernel

private def box12112_30_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1040_right 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1044_right : Option (Grid 12) := box12112_30_gram1044_rightRows.map Grid.ofRows
private theorem box12112_30_gram1044_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1040_right 0 0 2 3 (85124135650861) true = box12112_30_gram1044_right := by decide +kernel

private def box12112_30_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1044_left.bind (run row12112Orientation.signs 32 0x42b3b4634263b45343b2b3726481428142518431432154964285b2635182b3728132439154616451425154967283958293628652815265325132926172857583b263538291626132927175212130))).map Grid.toRows)
private def box12112_30_gram1045_run0 : Option (Grid 12) := box12112_30_gram1045_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1045_run0_eq : (box12112_30_gram1044_left.bind (run row12112Orientation.signs 32 0x42b3b4634263b45343b2b3726481428142518431432154964285b2635182b3728132439154616451425154967283958293628652815265325132926172857583b263538291626132927175212130)) = box12112_30_gram1045_run0 := by decide +kernel

private def box12112_30_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1045_run0.bind (run row12112Orientation.signs 7 0x42b3b4634263b45343b2b3726481))).map Grid.toRows)
private def box12112_30_gram1045_run32 : Option (Grid 12) := box12112_30_gram1045_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1045_run32_eq : (box12112_30_gram1045_run0.bind (run row12112Orientation.signs 7 0x42b3b4634263b45343b2b3726481)) = box12112_30_gram1045_run32 := by decide +kernel

private theorem box12112_30_gram1045_run : box12112_30_gram1044_left.bind (run row12112Orientation.signs 39 0x42b3b4634263b45343b2b3726481428142518431432154964285b2635182b3728132439154616451425154967283958293628652815265325132926172857583b263538291626132927175212130) = box12112_30_gram1045_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x42b3b4634263b45343b2b3726481428142518431432154964285b2635182b3728132439154616451425154967283958293628652815265325132926172857583b263538291626132927175212130 box12112_30_gram1045_run0_eq (box12112_30_gram1045_run32_eq)

def box12112_30_gram1045 : Tree 12 := .close 39 0x42b3b4634263b45343b2b3726481428142518431432154964285b2635182b3728132439154616451425154967283958293628652815265325132926172857583b263538291626132927175212130
private theorem box12112_30_gram1045_checked : box12112_30_gram1045.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1044_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1045_run (by decide +kernel)

private def box12112_30_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1044_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130))).map Grid.toRows)
private def box12112_30_gram1046_run0 : Option (Grid 12) := box12112_30_gram1046_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1046_run0_eq : (box12112_30_gram1044_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130)) = box12112_30_gram1046_run0 := by decide +kernel

private theorem box12112_30_gram1046_run : box12112_30_gram1044_right.bind (run row12112Orientation.signs 8 0x92614251421091626132513292712130) = box12112_30_gram1046_run0 :=
  box12112_30_gram1046_run0_eq

private def box12112_30_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1046_run0 0 0 3 6 (51137553204794) false).map Grid.toRows)
private def box12112_30_gram1046_left : Option (Grid 12) := box12112_30_gram1046_leftRows.map Grid.ofRows
private theorem box12112_30_gram1046_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1046_run0 0 0 3 6 (51137553204794) false = box12112_30_gram1046_left := by decide +kernel

private def box12112_30_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1046_run0 0 0 3 6 (51137553204794) true).map Grid.toRows)
private def box12112_30_gram1046_right : Option (Grid 12) := box12112_30_gram1046_rightRows.map Grid.ofRows
private theorem box12112_30_gram1046_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1046_run0 0 0 3 6 (51137553204794) true = box12112_30_gram1046_right := by decide +kernel

private def box12112_30_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1046_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032))).map Grid.toRows)
private def box12112_30_gram1047_run0 : Option (Grid 12) := box12112_30_gram1047_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1047_run0_eq : (box12112_30_gram1046_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032)) = box12112_30_gram1047_run0 := by decide +kernel

private theorem box12112_30_gram1047_run : box12112_30_gram1046_left.bind (run row12112Orientation.signs 9 0x619464304031432143919362916261326032) = box12112_30_gram1047_run0 :=
  box12112_30_gram1047_run0_eq

def box12112_30_gram1047 : Tree 12 := .close 9 0x619464304031432143919362916261326032
private theorem box12112_30_gram1047_checked : box12112_30_gram1047.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1046_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1047_run (by decide +kernel)

private def box12112_30_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1046_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032))).map Grid.toRows)
private def box12112_30_gram1048_run0 : Option (Grid 12) := box12112_30_gram1048_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1048_run0_eq : (box12112_30_gram1046_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032)) = box12112_30_gram1048_run0 := by decide +kernel

private theorem box12112_30_gram1048_run : box12112_30_gram1046_right.bind (run row12112Orientation.signs 7 0x6194643040314321439193626032) = box12112_30_gram1048_run0 :=
  box12112_30_gram1048_run0_eq

def box12112_30_gram1048 : Tree 12 := .close 7 0x6194643040314321439193626032
private theorem box12112_30_gram1048_checked : box12112_30_gram1048.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1046_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1048_run (by decide +kernel)

def box12112_30_gram1046 : Tree 12 := .split 8 0x92614251421091626132513292712130 3 6 (51137553204794) box12112_30_gram1047 box12112_30_gram1048
private theorem box12112_30_gram1046_checked : box12112_30_gram1046.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1044_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1046_run box12112_30_gram1046_left_eq box12112_30_gram1046_right_eq box12112_30_gram1047_checked box12112_30_gram1048_checked

def box12112_30_gram1044 : Tree 12 := .split 0 0x0 2 3 (85124135650861) box12112_30_gram1045 box12112_30_gram1046
private theorem box12112_30_gram1044_checked : box12112_30_gram1044.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1040_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1044_run box12112_30_gram1044_left_eq box12112_30_gram1044_right_eq box12112_30_gram1045_checked box12112_30_gram1046_checked

def box12112_30_gram1040 : Tree 12 := .split 3 0x916393626132 2 8 (-108467895340889) box12112_30_gram1041 box12112_30_gram1044
private theorem box12112_30_gram1040_checked : box12112_30_gram1040.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1039_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1040_run box12112_30_gram1040_left_eq box12112_30_gram1040_right_eq box12112_30_gram1041_checked box12112_30_gram1044_checked

private def box12112_30_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1039_right.bind (run row12112Orientation.signs 3 0x752172637683))).map Grid.toRows)
private def box12112_30_gram1049_run0 : Option (Grid 12) := box12112_30_gram1049_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1049_run0_eq : (box12112_30_gram1039_right.bind (run row12112Orientation.signs 3 0x752172637683)) = box12112_30_gram1049_run0 := by decide +kernel

private theorem box12112_30_gram1049_run : box12112_30_gram1039_right.bind (run row12112Orientation.signs 3 0x752172637683) = box12112_30_gram1049_run0 :=
  box12112_30_gram1049_run0_eq

private def box12112_30_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1049_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1049_left : Option (Grid 12) := box12112_30_gram1049_leftRows.map Grid.ofRows
private theorem box12112_30_gram1049_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1049_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1049_left := by decide +kernel

private def box12112_30_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1049_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1049_right : Option (Grid 12) := box12112_30_gram1049_rightRows.map Grid.ofRows
private theorem box12112_30_gram1049_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1049_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1049_right := by decide +kernel

private theorem box12112_30_gram1050_run : box12112_30_gram1049_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1049_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1049_left

private def box12112_30_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1049_left 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1050_left : Option (Grid 12) := box12112_30_gram1050_leftRows.map Grid.ofRows
private theorem box12112_30_gram1050_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1049_left 0 0 2 3 (85124135650861) false = box12112_30_gram1050_left := by decide +kernel

private def box12112_30_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1049_left 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1050_right : Option (Grid 12) := box12112_30_gram1050_rightRows.map Grid.ofRows
private theorem box12112_30_gram1050_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1049_left 0 0 2 3 (85124135650861) true = box12112_30_gram1050_right := by decide +kernel

private def box12112_30_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1050_left.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b37240314321643042304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130))).map Grid.toRows)
private def box12112_30_gram1051_run0 : Option (Grid 12) := box12112_30_gram1051_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1051_run0_eq : (box12112_30_gram1050_left.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b37240314321643042304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130)) = box12112_30_gram1051_run0 := by decide +kernel

private def box12112_30_gram1051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1051_run0.bind (run row12112Orientation.signs 9 0xb241b4214230b2634263b372b172b342b432))).map Grid.toRows)
private def box12112_30_gram1051_run32 : Option (Grid 12) := box12112_30_gram1051_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1051_run32_eq : (box12112_30_gram1051_run0.bind (run row12112Orientation.signs 9 0xb241b4214230b2634263b372b172b342b432)) = box12112_30_gram1051_run32 := by decide +kernel

private theorem box12112_30_gram1051_run : box12112_30_gram1050_left.bind (run row12112Orientation.signs 41 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b37240314321643042304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130) = box12112_30_gram1051_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b37240314321643042304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130 box12112_30_gram1051_run0_eq (box12112_30_gram1051_run32_eq)

def box12112_30_gram1051 : Tree 12 := .close 41 0xb241b4214230b2634263b372b172b342b432403143214230b2634263b37240314321643042304210b263b372403143217285b263b372439142517521421072857283b2639362916261325132603275212130
private theorem box12112_30_gram1051_checked : box12112_30_gram1051.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1050_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1051_run (by decide +kernel)

private def box12112_30_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1050_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_30_gram1052_run0 : Option (Grid 12) := box12112_30_gram1052_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1052_run0_eq : (box12112_30_gram1050_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130)) = box12112_30_gram1052_run0 := by decide +kernel

private theorem box12112_30_gram1052_run : box12112_30_gram1050_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130) = box12112_30_gram1052_run0 :=
  box12112_30_gram1052_run0_eq

def box12112_30_gram1052 : Tree 12 := .close 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130
private theorem box12112_30_gram1052_checked : box12112_30_gram1052.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1050_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1052_run (by decide +kernel)

def box12112_30_gram1050 : Tree 12 := .split 0 0x0 2 3 (85124135650861) box12112_30_gram1051 box12112_30_gram1052
private theorem box12112_30_gram1050_checked : box12112_30_gram1050.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1049_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1050_run box12112_30_gram1050_left_eq box12112_30_gram1050_right_eq box12112_30_gram1051_checked box12112_30_gram1052_checked

private def box12112_30_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1049_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_30_gram1053_run0 : Option (Grid 12) := box12112_30_gram1053_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1053_run0_eq : (box12112_30_gram1049_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_30_gram1053_run0 := by decide +kernel

private theorem box12112_30_gram1053_run : box12112_30_gram1049_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_30_gram1053_run0 :=
  box12112_30_gram1053_run0_eq

private def box12112_30_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1053_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1053_left : Option (Grid 12) := box12112_30_gram1053_leftRows.map Grid.ofRows
private theorem box12112_30_gram1053_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1053_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1053_left := by decide +kernel

private def box12112_30_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1053_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1053_right : Option (Grid 12) := box12112_30_gram1053_rightRows.map Grid.ofRows
private theorem box12112_30_gram1053_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1053_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1053_right := by decide +kernel

private def box12112_30_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1053_left.bind (run row12112Orientation.signs 28 0x21b7b1a4a152b432a2b14321b376b1a5b563b263b372b172763265327132513243914210a1947283b2637263538293629162613292712130))).map Grid.toRows)
private def box12112_30_gram1054_run0 : Option (Grid 12) := box12112_30_gram1054_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1054_run0_eq : (box12112_30_gram1053_left.bind (run row12112Orientation.signs 28 0x21b7b1a4a152b432a2b14321b376b1a5b563b263b372b172763265327132513243914210a1947283b2637263538293629162613292712130)) = box12112_30_gram1054_run0 := by decide +kernel

private theorem box12112_30_gram1054_run : box12112_30_gram1053_left.bind (run row12112Orientation.signs 28 0x21b7b1a4a152b432a2b14321b376b1a5b563b263b372b172763265327132513243914210a1947283b2637263538293629162613292712130) = box12112_30_gram1054_run0 :=
  box12112_30_gram1054_run0_eq

def box12112_30_gram1054 : Tree 12 := .close 28 0x21b7b1a4a152b432a2b14321b376b1a5b563b263b372b172763265327132513243914210a1947283b2637263538293629162613292712130
private theorem box12112_30_gram1054_checked : box12112_30_gram1054.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1053_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1054_run (by decide +kernel)

private def box12112_30_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1053_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130))).map Grid.toRows)
private def box12112_30_gram1055_run0 : Option (Grid 12) := box12112_30_gram1055_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1055_run0_eq : (box12112_30_gram1053_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130)) = box12112_30_gram1055_run0 := by decide +kernel

private theorem box12112_30_gram1055_run : box12112_30_gram1053_right.bind (run row12112Orientation.signs 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130) = box12112_30_gram1055_run0 :=
  box12112_30_gram1055_run0_eq

def box12112_30_gram1055 : Tree 12 := .close 20 0x94616430619491644031432164304210403143214391425142109362916261325132603292712130
private theorem box12112_30_gram1055_checked : box12112_30_gram1055.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1053_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1055_run (by decide +kernel)

def box12112_30_gram1053 : Tree 12 := .split 1 0x7285 2 3 (85124135650861) box12112_30_gram1054 box12112_30_gram1055
private theorem box12112_30_gram1053_checked : box12112_30_gram1053.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1049_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1053_run box12112_30_gram1053_left_eq box12112_30_gram1053_right_eq box12112_30_gram1054_checked box12112_30_gram1055_checked

def box12112_30_gram1049 : Tree 12 := .split 3 0x752172637683 2 8 (-108467895340889) box12112_30_gram1050 box12112_30_gram1053
private theorem box12112_30_gram1049_checked : box12112_30_gram1049.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1039_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1049_run box12112_30_gram1049_left_eq box12112_30_gram1049_right_eq box12112_30_gram1050_checked box12112_30_gram1053_checked

def box12112_30_gram1039 : Tree 12 := .split 7 0x92717283b1626132513272302130 3 6 (57003352704467) box12112_30_gram1040 box12112_30_gram1049
private theorem box12112_30_gram1039_checked : box12112_30_gram1039.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1027_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1039_run box12112_30_gram1039_left_eq box12112_30_gram1039_right_eq box12112_30_gram1040_checked box12112_30_gram1049_checked

def box12112_30_gram1027 : Tree 12 := .split 0 0x0 2 3 (77231597979824) box12112_30_gram1028 box12112_30_gram1039
private theorem box12112_30_gram1027_checked : box12112_30_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1026_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1027_run box12112_30_gram1027_left_eq box12112_30_gram1027_right_eq box12112_30_gram1028_checked box12112_30_gram1039_checked

private theorem box12112_30_gram1056_run : box12112_30_gram1026_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1026_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1026_right

private def box12112_30_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1026_right 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram1056_left : Option (Grid 12) := box12112_30_gram1056_leftRows.map Grid.ofRows
private theorem box12112_30_gram1056_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1026_right 0 0 2 3 (77231597979824) false = box12112_30_gram1056_left := by decide +kernel

private def box12112_30_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1026_right 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram1056_right : Option (Grid 12) := box12112_30_gram1056_rightRows.map Grid.ofRows
private theorem box12112_30_gram1056_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1026_right 0 0 2 3 (77231597979824) true = box12112_30_gram1056_right := by decide +kernel

private def box12112_30_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1056_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_30_gram1057_run0 : Option (Grid 12) := box12112_30_gram1057_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1057_run0_eq : (box12112_30_gram1056_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_30_gram1057_run0 := by decide +kernel

private theorem box12112_30_gram1057_run : box12112_30_gram1056_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_30_gram1057_run0 :=
  box12112_30_gram1057_run0_eq

def box12112_30_gram1057 : Tree 12 := .close 3 0x865286326532
private theorem box12112_30_gram1057_checked : box12112_30_gram1057.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1056_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1057_run (by decide +kernel)

private def box12112_30_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1056_right.bind (run row12112Orientation.signs 4 0xb162865261322130))).map Grid.toRows)
private def box12112_30_gram1058_run0 : Option (Grid 12) := box12112_30_gram1058_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1058_run0_eq : (box12112_30_gram1056_right.bind (run row12112Orientation.signs 4 0xb162865261322130)) = box12112_30_gram1058_run0 := by decide +kernel

private theorem box12112_30_gram1058_run : box12112_30_gram1056_right.bind (run row12112Orientation.signs 4 0xb162865261322130) = box12112_30_gram1058_run0 :=
  box12112_30_gram1058_run0_eq

private def box12112_30_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1058_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram1058_left : Option (Grid 12) := box12112_30_gram1058_leftRows.map Grid.ofRows
private theorem box12112_30_gram1058_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1058_run0 0 0 3 6 (57003352704467) false = box12112_30_gram1058_left := by decide +kernel

private def box12112_30_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1058_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram1058_right : Option (Grid 12) := box12112_30_gram1058_rightRows.map Grid.ofRows
private theorem box12112_30_gram1058_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1058_run0 0 0 3 6 (57003352704467) true = box12112_30_gram1058_right := by decide +kernel

private def box12112_30_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1058_left.bind (run row12112Orientation.signs 3 0x816361326032))).map Grid.toRows)
private def box12112_30_gram1059_run0 : Option (Grid 12) := box12112_30_gram1059_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1059_run0_eq : (box12112_30_gram1058_left.bind (run row12112Orientation.signs 3 0x816361326032)) = box12112_30_gram1059_run0 := by decide +kernel

private theorem box12112_30_gram1059_run : box12112_30_gram1058_left.bind (run row12112Orientation.signs 3 0x816361326032) = box12112_30_gram1059_run0 :=
  box12112_30_gram1059_run0_eq

private def box12112_30_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1059_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1059_left : Option (Grid 12) := box12112_30_gram1059_leftRows.map Grid.ofRows
private theorem box12112_30_gram1059_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1059_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1059_left := by decide +kernel

private def box12112_30_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1059_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1059_right : Option (Grid 12) := box12112_30_gram1059_rightRows.map Grid.ofRows
private theorem box12112_30_gram1059_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1059_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1059_right := by decide +kernel

private def box12112_30_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1059_left.bind (run row12112Orientation.signs 18 0x864184314321429661949182648143819286846586328132865281526532513265825382))).map Grid.toRows)
private def box12112_30_gram1060_run0 : Option (Grid 12) := box12112_30_gram1060_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1060_run0_eq : (box12112_30_gram1059_left.bind (run row12112Orientation.signs 18 0x864184314321429661949182648143819286846586328132865281526532513265825382)) = box12112_30_gram1060_run0 := by decide +kernel

private theorem box12112_30_gram1060_run : box12112_30_gram1059_left.bind (run row12112Orientation.signs 18 0x864184314321429661949182648143819286846586328132865281526532513265825382) = box12112_30_gram1060_run0 :=
  box12112_30_gram1060_run0_eq

def box12112_30_gram1060 : Tree 12 := .close 18 0x864184314321429661949182648143819286846586328132865281526532513265825382
private theorem box12112_30_gram1060_checked : box12112_30_gram1060.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1059_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1060_run (by decide +kernel)

private def box12112_30_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1059_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_30_gram1061_run0 : Option (Grid 12) := box12112_30_gram1061_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1061_run0_eq : (box12112_30_gram1059_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_30_gram1061_run0 := by decide +kernel

private theorem box12112_30_gram1061_run : box12112_30_gram1059_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_30_gram1061_run0 :=
  box12112_30_gram1061_run0_eq

def box12112_30_gram1061 : Tree 12 := .close 2 0x86328620
private theorem box12112_30_gram1061_checked : box12112_30_gram1061.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1059_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1061_run (by decide +kernel)

def box12112_30_gram1059 : Tree 12 := .split 3 0x816361326032 2 8 (-86013174373093) box12112_30_gram1060 box12112_30_gram1061
private theorem box12112_30_gram1059_checked : box12112_30_gram1059.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1058_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1059_run box12112_30_gram1059_left_eq box12112_30_gram1059_right_eq box12112_30_gram1060_checked box12112_30_gram1061_checked

private def box12112_30_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1058_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_30_gram1062_run0 : Option (Grid 12) := box12112_30_gram1062_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1062_run0_eq : (box12112_30_gram1058_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_30_gram1062_run0 := by decide +kernel

private theorem box12112_30_gram1062_run : box12112_30_gram1058_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_30_gram1062_run0 :=
  box12112_30_gram1062_run0_eq

private def box12112_30_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1062_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1062_left : Option (Grid 12) := box12112_30_gram1062_leftRows.map Grid.ofRows
private theorem box12112_30_gram1062_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1062_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1062_left := by decide +kernel

private def box12112_30_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1062_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1062_right : Option (Grid 12) := box12112_30_gram1062_rightRows.map Grid.ofRows
private theorem box12112_30_gram1062_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1062_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1062_right := by decide +kernel

private def box12112_30_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1062_left.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b1729162a142b432543261326481438142814251549695869286b376846576837183b2637263816365826182b372863281327283865281526532513272857563b2635382))).map Grid.toRows)
private def box12112_30_gram1063_run0 : Option (Grid 12) := box12112_30_gram1063_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1063_run0_eq : (box12112_30_gram1062_left.bind (run row12112Orientation.signs 32 0xb1a4a1949164a954b1729162a142b432543261326481438142814251549695869286b376846576837183b2637263816365826182b372863281327283865281526532513272857563b2635382)) = box12112_30_gram1063_run0 := by decide +kernel

private def box12112_30_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1063_run0.bind (run row12112Orientation.signs 6 0xb1a4a1949164a954b1729162))).map Grid.toRows)
private def box12112_30_gram1063_run32 : Option (Grid 12) := box12112_30_gram1063_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1063_run32_eq : (box12112_30_gram1063_run0.bind (run row12112Orientation.signs 6 0xb1a4a1949164a954b1729162)) = box12112_30_gram1063_run32 := by decide +kernel

private theorem box12112_30_gram1063_run : box12112_30_gram1062_left.bind (run row12112Orientation.signs 38 0xb1a4a1949164a954b1729162a142b432543261326481438142814251549695869286b376846576837183b2637263816365826182b372863281327283865281526532513272857563b2635382) = box12112_30_gram1063_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a1949164a954b1729162a142b432543261326481438142814251549695869286b376846576837183b2637263816365826182b372863281327283865281526532513272857563b2635382 box12112_30_gram1063_run0_eq (box12112_30_gram1063_run32_eq)

def box12112_30_gram1063 : Tree 12 := .close 38 0xb1a4a1949164a954b1729162a142b432543261326481438142814251549695869286b376846576837183b2637263816365826182b372863281327283865281526532513272857563b2635382
private theorem box12112_30_gram1063_checked : box12112_30_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1062_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1063_run (by decide +kernel)

private def box12112_30_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1062_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_30_gram1064_run0 : Option (Grid 12) := box12112_30_gram1064_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1064_run0_eq : (box12112_30_gram1062_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_30_gram1064_run0 := by decide +kernel

private theorem box12112_30_gram1064_run : box12112_30_gram1062_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_30_gram1064_run0 :=
  box12112_30_gram1064_run0_eq

def box12112_30_gram1064 : Tree 12 := .close 1 0x8632
private theorem box12112_30_gram1064_checked : box12112_30_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1062_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1064_run (by decide +kernel)

def box12112_30_gram1062 : Tree 12 := .split 3 0x768386526532 2 8 (-86013174373093) box12112_30_gram1063 box12112_30_gram1064
private theorem box12112_30_gram1062_checked : box12112_30_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1058_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1062_run box12112_30_gram1062_left_eq box12112_30_gram1062_right_eq box12112_30_gram1063_checked box12112_30_gram1064_checked

def box12112_30_gram1058 : Tree 12 := .split 4 0xb162865261322130 3 6 (57003352704467) box12112_30_gram1059 box12112_30_gram1062
private theorem box12112_30_gram1058_checked : box12112_30_gram1058.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1056_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1058_run box12112_30_gram1058_left_eq box12112_30_gram1058_right_eq box12112_30_gram1059_checked box12112_30_gram1062_checked

def box12112_30_gram1056 : Tree 12 := .split 0 0x0 2 3 (77231597979824) box12112_30_gram1057 box12112_30_gram1058
private theorem box12112_30_gram1056_checked : box12112_30_gram1056.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1026_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1056_run box12112_30_gram1056_left_eq box12112_30_gram1056_right_eq box12112_30_gram1057_checked box12112_30_gram1058_checked

def box12112_30_gram1026 : Tree 12 := .split 4 0x5120506365326032 2 8 (-97240534856991) box12112_30_gram1027 box12112_30_gram1056
theorem box12112_30_gram1026_checked : box12112_30_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram976_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1026_run box12112_30_gram1026_left_eq box12112_30_gram1026_right_eq box12112_30_gram1027_checked box12112_30_gram1056_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
