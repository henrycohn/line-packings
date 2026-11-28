module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram40_left.bind (run row27785Orientation.signs 3 0xa19391435431))).map Grid.toRows)
private def box27785_12_gram41_run0 : Option (Grid 12) := box27785_12_gram41_run0Rows.map Grid.ofRows
private theorem box27785_12_gram41_run0_eq : (box27785_12_gram40_left.bind (run row27785Orientation.signs 3 0xa19391435431)) = box27785_12_gram41_run0 := by decide +kernel

private theorem box27785_12_gram41_run : box27785_12_gram40_left.bind (run row27785Orientation.signs 3 0xa19391435431) = box27785_12_gram41_run0 :=
  box27785_12_gram41_run0_eq

private def box27785_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram41_run0 0 0 4 8 (-78050323189905) false).map Grid.toRows)
private def box27785_12_gram41_left : Option (Grid 12) := box27785_12_gram41_leftRows.map Grid.ofRows
private theorem box27785_12_gram41_left_eq : splitChild? row27785Orientation.signs box27785_12_gram41_run0 0 0 4 8 (-78050323189905) false = box27785_12_gram41_left := by decide +kernel

private def box27785_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram41_run0 0 0 4 8 (-78050323189905) true).map Grid.toRows)
private def box27785_12_gram41_right : Option (Grid 12) := box27785_12_gram41_rightRows.map Grid.ofRows
private theorem box27785_12_gram41_right_eq : splitChild? row27785Orientation.signs box27785_12_gram41_run0 0 0 4 8 (-78050323189905) true = box27785_12_gram41_right := by decide +kernel

private def box27785_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram41_left.bind (run row27785Orientation.signs 4 0xa041a784b184a184))).map Grid.toRows)
private def box27785_12_gram42_run0 : Option (Grid 12) := box27785_12_gram42_run0Rows.map Grid.ofRows
private theorem box27785_12_gram42_run0_eq : (box27785_12_gram41_left.bind (run row27785Orientation.signs 4 0xa041a784b184a184)) = box27785_12_gram42_run0 := by decide +kernel

private theorem box27785_12_gram42_run : box27785_12_gram41_left.bind (run row27785Orientation.signs 4 0xa041a784b184a184) = box27785_12_gram42_run0 :=
  box27785_12_gram42_run0_eq

private def box27785_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram42_run0 0 0 3 4 (97032089850830) false).map Grid.toRows)
private def box27785_12_gram42_left : Option (Grid 12) := box27785_12_gram42_leftRows.map Grid.ofRows
private theorem box27785_12_gram42_left_eq : splitChild? row27785Orientation.signs box27785_12_gram42_run0 0 0 3 4 (97032089850830) false = box27785_12_gram42_left := by decide +kernel

private def box27785_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram42_run0 0 0 3 4 (97032089850830) true).map Grid.toRows)
private def box27785_12_gram42_right : Option (Grid 12) := box27785_12_gram42_rightRows.map Grid.ofRows
private theorem box27785_12_gram42_right_eq : splitChild? row27785Orientation.signs box27785_12_gram42_run0 0 0 3 4 (97032089850830) true = box27785_12_gram42_right := by decide +kernel

private def box27785_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram42_left.bind (run row27785Orientation.signs 32 0x8271825185b995b852b621b6b5766175b5938543b781b28182719541534176212180b398b198617585a475a454a3819398438271762121808270984061a571a470a4a384a184a084b19391438143a043804354314031))).map Grid.toRows)
private def box27785_12_gram43_run0 : Option (Grid 12) := box27785_12_gram43_run0Rows.map Grid.ofRows
private theorem box27785_12_gram43_run0_eq : (box27785_12_gram42_left.bind (run row27785Orientation.signs 32 0x8271825185b995b852b621b6b5766175b5938543b781b28182719541534176212180b398b198617585a475a454a3819398438271762121808270984061a571a470a4a384a184a084b19391438143a043804354314031)) = box27785_12_gram43_run0 := by decide +kernel

private def box27785_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram43_run0.bind (run row27785Orientation.signs 11 0x8271825185b995b852b621b6b5766175b5938543b781))).map Grid.toRows)
private def box27785_12_gram43_run32 : Option (Grid 12) := box27785_12_gram43_run32Rows.map Grid.ofRows
private theorem box27785_12_gram43_run32_eq : (box27785_12_gram43_run0.bind (run row27785Orientation.signs 11 0x8271825185b995b852b621b6b5766175b5938543b781)) = box27785_12_gram43_run32 := by decide +kernel

private theorem box27785_12_gram43_run : box27785_12_gram42_left.bind (run row27785Orientation.signs 43 0x8271825185b995b852b621b6b5766175b5938543b781b28182719541534176212180b398b198617585a475a454a3819398438271762121808270984061a571a470a4a384a184a084b19391438143a043804354314031) = box27785_12_gram43_run32 :=
  run_from_eq row27785Orientation.signs 32 11 0x8271825185b995b852b621b6b5766175b5938543b781b28182719541534176212180b398b198617585a475a454a3819398438271762121808270984061a571a470a4a384a184a084b19391438143a043804354314031 box27785_12_gram43_run0_eq (box27785_12_gram43_run32_eq)

def box27785_12_gram43 : Tree 12 := .close 43 0x8271825185b995b852b621b6b5766175b5938543b781b28182719541534176212180b398b198617585a475a454a3819398438271762121808270984061a571a470a4a384a184a084b19391438143a043804354314031
private theorem box27785_12_gram43_checked : box27785_12_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram43_run (by decide +kernel)

private def box27785_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram42_right.bind (run row27785Orientation.signs 20 0x64b7b7a8ba8454a3b490ba4073a4a3849840a340b084a084b493b193b0839143a043904380434031))).map Grid.toRows)
private def box27785_12_gram44_run0 : Option (Grid 12) := box27785_12_gram44_run0Rows.map Grid.ofRows
private theorem box27785_12_gram44_run0_eq : (box27785_12_gram42_right.bind (run row27785Orientation.signs 20 0x64b7b7a8ba8454a3b490ba4073a4a3849840a340b084a084b493b193b0839143a043904380434031)) = box27785_12_gram44_run0 := by decide +kernel

private theorem box27785_12_gram44_run : box27785_12_gram42_right.bind (run row27785Orientation.signs 20 0x64b7b7a8ba8454a3b490ba4073a4a3849840a340b084a084b493b193b0839143a043904380434031) = box27785_12_gram44_run0 :=
  box27785_12_gram44_run0_eq

private def box27785_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram44_run0 0 0 4 8 (-83196539360450) false).map Grid.toRows)
private def box27785_12_gram44_left : Option (Grid 12) := box27785_12_gram44_leftRows.map Grid.ofRows
private theorem box27785_12_gram44_left_eq : splitChild? row27785Orientation.signs box27785_12_gram44_run0 0 0 4 8 (-83196539360450) false = box27785_12_gram44_left := by decide +kernel

private def box27785_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram44_run0 0 0 4 8 (-83196539360450) true).map Grid.toRows)
private def box27785_12_gram44_right : Option (Grid 12) := box27785_12_gram44_rightRows.map Grid.ofRows
private theorem box27785_12_gram44_right_eq : splitChild? row27785Orientation.signs box27785_12_gram44_run0 0 0 4 8 (-83196539360450) true = box27785_12_gram44_right := by decide +kernel

private def box27785_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram44_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a375325341b4907620b7a864b752b660b4ba8454a352a3b193b083a27360726481b571b271b490218082703270b7a861a575a471a470a4ba84a784b384a3847384a184b084a08481438043))).map Grid.toRows)
private def box27785_12_gram45_run0 : Option (Grid 12) := box27785_12_gram45_run0Rows.map Grid.ofRows
private theorem box27785_12_gram45_run0_eq : (box27785_12_gram44_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a375325341b4907620b7a864b752b660b4ba8454a352a3b193b083a27360726481b571b271b490218082703270b7a861a575a471a470a4ba84a784b384a3847384a184b084a08481438043)) = box27785_12_gram45_run0 := by decide +kernel

private def box27785_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram45_run0.bind (run row27785Orientation.signs 10 0x706276b1617560b475a375325341b4907620b7a8))).map Grid.toRows)
private def box27785_12_gram45_run32 : Option (Grid 12) := box27785_12_gram45_run32Rows.map Grid.ofRows
private theorem box27785_12_gram45_run32_eq : (box27785_12_gram45_run0.bind (run row27785Orientation.signs 10 0x706276b1617560b475a375325341b4907620b7a8)) = box27785_12_gram45_run32 := by decide +kernel

private theorem box27785_12_gram45_run : box27785_12_gram44_left.bind (run row27785Orientation.signs 42 0x706276b1617560b475a375325341b4907620b7a864b752b660b4ba8454a352a3b193b083a27360726481b571b271b490218082703270b7a861a575a471a470a4ba84a784b384a3847384a184b084a08481438043) = box27785_12_gram45_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0x706276b1617560b475a375325341b4907620b7a864b752b660b4ba8454a352a3b193b083a27360726481b571b271b490218082703270b7a861a575a471a470a4ba84a784b384a3847384a184b084a08481438043 box27785_12_gram45_run0_eq (box27785_12_gram45_run32_eq)

def box27785_12_gram45 : Tree 12 := .close 42 0x706276b1617560b475a375325341b4907620b7a864b752b660b4ba8454a352a3b193b083a27360726481b571b271b490218082703270b7a861a575a471a470a4ba84a784b384a3847384a184b084a08481438043
private theorem box27785_12_gram45_checked : box27785_12_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram45_run (by decide +kernel)

private def box27785_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram44_right.bind (run row27785Orientation.signs 26 0x41a3a152a25152b652a3a273b281b5718271218082703270b7a8b19875a471a470a4ba84a784a3847384a184a084819398438043))).map Grid.toRows)
private def box27785_12_gram46_run0 : Option (Grid 12) := box27785_12_gram46_run0Rows.map Grid.ofRows
private theorem box27785_12_gram46_run0_eq : (box27785_12_gram44_right.bind (run row27785Orientation.signs 26 0x41a3a152a25152b652a3a273b281b5718271218082703270b7a8b19875a471a470a4ba84a784a3847384a184a084819398438043)) = box27785_12_gram46_run0 := by decide +kernel

private theorem box27785_12_gram46_run : box27785_12_gram44_right.bind (run row27785Orientation.signs 26 0x41a3a152a25152b652a3a273b281b5718271218082703270b7a8b19875a471a470a4ba84a784a3847384a184a084819398438043) = box27785_12_gram46_run0 :=
  box27785_12_gram46_run0_eq

def box27785_12_gram46 : Tree 12 := .close 26 0x41a3a152a25152b652a3a273b281b5718271218082703270b7a8b19875a471a470a4ba84a784a3847384a184a084819398438043
private theorem box27785_12_gram46_checked : box27785_12_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram46_run (by decide +kernel)

def box27785_12_gram44 : Tree 12 := .split 20 0x64b7b7a8ba8454a3b490ba4073a4a3849840a340b084a084b493b193b0839143a043904380434031 4 8 (-83196539360450) box27785_12_gram45 box27785_12_gram46
private theorem box27785_12_gram44_checked : box27785_12_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram44_run box27785_12_gram44_left_eq box27785_12_gram44_right_eq box27785_12_gram45_checked box27785_12_gram46_checked

def box27785_12_gram42 : Tree 12 := .split 4 0xa041a784b184a184 3 4 (97032089850830) box27785_12_gram43 box27785_12_gram44
private theorem box27785_12_gram42_checked : box27785_12_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram42_run box27785_12_gram42_left_eq box27785_12_gram42_right_eq box27785_12_gram43_checked box27785_12_gram44_checked

private def box27785_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram41_right.bind (run row27785Orientation.signs 22 0x8271218082712180827075a470a4a08454a381939843a0439840a08771a4a784a384b184a184708481438043))).map Grid.toRows)
private def box27785_12_gram47_run0 : Option (Grid 12) := box27785_12_gram47_run0Rows.map Grid.ofRows
private theorem box27785_12_gram47_run0_eq : (box27785_12_gram41_right.bind (run row27785Orientation.signs 22 0x8271218082712180827075a470a4a08454a381939843a0439840a08771a4a784a384b184a184708481438043)) = box27785_12_gram47_run0 := by decide +kernel

private theorem box27785_12_gram47_run : box27785_12_gram41_right.bind (run row27785Orientation.signs 22 0x8271218082712180827075a470a4a08454a381939843a0439840a08771a4a784a384b184a184708481438043) = box27785_12_gram47_run0 :=
  box27785_12_gram47_run0_eq

private def box27785_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram47_run0 0 0 3 4 (97032089850830) false).map Grid.toRows)
private def box27785_12_gram47_left : Option (Grid 12) := box27785_12_gram47_leftRows.map Grid.ofRows
private theorem box27785_12_gram47_left_eq : splitChild? row27785Orientation.signs box27785_12_gram47_run0 0 0 3 4 (97032089850830) false = box27785_12_gram47_left := by decide +kernel

private def box27785_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram47_run0 0 0 3 4 (97032089850830) true).map Grid.toRows)
private def box27785_12_gram47_right : Option (Grid 12) := box27785_12_gram47_rightRows.map Grid.ofRows
private theorem box27785_12_gram47_right_eq : splitChild? row27785Orientation.signs box27785_12_gram47_run0 0 0 3 4 (97032089850830) true = box27785_12_gram47_right := by decide +kernel

private def box27785_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram47_left.bind (run row27785Orientation.signs 22 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a384a184b193819398439143804354314031))).map Grid.toRows)
private def box27785_12_gram48_run0 : Option (Grid 12) := box27785_12_gram48_run0Rows.map Grid.ofRows
private theorem box27785_12_gram48_run0_eq : (box27785_12_gram47_left.bind (run row27785Orientation.signs 22 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a384a184b193819398439143804354314031)) = box27785_12_gram48_run0 := by decide +kernel

private theorem box27785_12_gram48_run : box27785_12_gram47_left.bind (run row27785Orientation.signs 22 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a384a184b193819398439143804354314031) = box27785_12_gram48_run0 :=
  box27785_12_gram48_run0_eq

def box27785_12_gram48 : Tree 12 := .close 22 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a384a184b193819398439143804354314031
private theorem box27785_12_gram48_checked : box27785_12_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram48_run (by decide +kernel)

private def box27785_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram47_right.bind (run row27785Orientation.signs 30 0x752152b62175b562b281b57152717521218052b675a454a3b193b281b571827152712180b398b19871a4b384a384a184b19381939843914380434031))).map Grid.toRows)
private def box27785_12_gram49_run0 : Option (Grid 12) := box27785_12_gram49_run0Rows.map Grid.ofRows
private theorem box27785_12_gram49_run0_eq : (box27785_12_gram47_right.bind (run row27785Orientation.signs 30 0x752152b62175b562b281b57152717521218052b675a454a3b193b281b571827152712180b398b19871a4b384a384a184b19381939843914380434031)) = box27785_12_gram49_run0 := by decide +kernel

private theorem box27785_12_gram49_run : box27785_12_gram47_right.bind (run row27785Orientation.signs 30 0x752152b62175b562b281b57152717521218052b675a454a3b193b281b571827152712180b398b19871a4b384a384a184b19381939843914380434031) = box27785_12_gram49_run0 :=
  box27785_12_gram49_run0_eq

def box27785_12_gram49 : Tree 12 := .close 30 0x752152b62175b562b281b57152717521218052b675a454a3b193b281b571827152712180b398b19871a4b384a384a184b19381939843914380434031
private theorem box27785_12_gram49_checked : box27785_12_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram49_run (by decide +kernel)

def box27785_12_gram47 : Tree 12 := .split 22 0x8271218082712180827075a470a4a08454a381939843a0439840a08771a4a784a384b184a184708481438043 3 4 (97032089850830) box27785_12_gram48 box27785_12_gram49
private theorem box27785_12_gram47_checked : box27785_12_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram47_run box27785_12_gram47_left_eq box27785_12_gram47_right_eq box27785_12_gram48_checked box27785_12_gram49_checked

def box27785_12_gram41 : Tree 12 := .split 3 0xa19391435431 4 8 (-78050323189905) box27785_12_gram42 box27785_12_gram47
theorem box27785_12_gram41_checked : box27785_12_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram41_run box27785_12_gram41_left_eq box27785_12_gram41_right_eq box27785_12_gram42_checked box27785_12_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
