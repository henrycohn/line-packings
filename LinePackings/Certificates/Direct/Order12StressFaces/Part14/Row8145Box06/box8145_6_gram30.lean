module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06.Bounds

/-! # Gram checks for row 8145 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_6_gram30_run : box8145_6_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram0_right

private def box8145_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram0_right 0 0 4 5 (113219021286510) false).map Grid.toRows)
private def box8145_6_gram30_left : Option (Grid 12) := box8145_6_gram30_leftRows.map Grid.ofRows
private theorem box8145_6_gram30_left_eq : splitChild? row8145Orientation.signs box8145_6_gram0_right 0 0 4 5 (113219021286510) false = box8145_6_gram30_left := by decide +kernel

private def box8145_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram0_right 0 0 4 5 (113219021286510) true).map Grid.toRows)
private def box8145_6_gram30_right : Option (Grid 12) := box8145_6_gram30_rightRows.map Grid.ofRows
private theorem box8145_6_gram30_right_eq : splitChild? row8145Orientation.signs box8145_6_gram0_right 0 0 4 5 (113219021286510) true = box8145_6_gram30_right := by decide +kernel

private theorem box8145_6_gram31_run : box8145_6_gram30_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram30_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram30_left

private def box8145_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram30_left 0 0 5 6 (111246367474310) false).map Grid.toRows)
private def box8145_6_gram31_left : Option (Grid 12) := box8145_6_gram31_leftRows.map Grid.ofRows
private theorem box8145_6_gram31_left_eq : splitChild? row8145Orientation.signs box8145_6_gram30_left 0 0 5 6 (111246367474310) false = box8145_6_gram31_left := by decide +kernel

private def box8145_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram30_left 0 0 5 6 (111246367474310) true).map Grid.toRows)
private def box8145_6_gram31_right : Option (Grid 12) := box8145_6_gram31_rightRows.map Grid.ofRows
private theorem box8145_6_gram31_right_eq : splitChild? row8145Orientation.signs box8145_6_gram30_left 0 0 5 6 (111246367474310) true = box8145_6_gram31_right := by decide +kernel

private theorem box8145_6_gram32_run : box8145_6_gram31_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram31_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram31_left

private def box8145_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram31_left 0 0 1 5 (131876873571902) false).map Grid.toRows)
private def box8145_6_gram32_left : Option (Grid 12) := box8145_6_gram32_leftRows.map Grid.ofRows
private theorem box8145_6_gram32_left_eq : splitChild? row8145Orientation.signs box8145_6_gram31_left 0 0 1 5 (131876873571902) false = box8145_6_gram32_left := by decide +kernel

private def box8145_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram31_left 0 0 1 5 (131876873571902) true).map Grid.toRows)
private def box8145_6_gram32_right : Option (Grid 12) := box8145_6_gram32_rightRows.map Grid.ofRows
private theorem box8145_6_gram32_right_eq : splitChild? row8145Orientation.signs box8145_6_gram31_left 0 0 1 5 (131876873571902) true = box8145_6_gram32_right := by decide +kernel

private theorem box8145_6_gram33_run : box8145_6_gram32_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram32_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram32_left

private def box8145_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram32_left 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box8145_6_gram33_left : Option (Grid 12) := box8145_6_gram33_leftRows.map Grid.ofRows
private theorem box8145_6_gram33_left_eq : splitChild? row8145Orientation.signs box8145_6_gram32_left 0 0 4 5 (66641564686244) false = box8145_6_gram33_left := by decide +kernel

private def box8145_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram32_left 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box8145_6_gram33_right : Option (Grid 12) := box8145_6_gram33_rightRows.map Grid.ofRows
private theorem box8145_6_gram33_right_eq : splitChild? row8145Orientation.signs box8145_6_gram32_left 0 0 4 5 (66641564686244) true = box8145_6_gram33_right := by decide +kernel

private theorem box8145_6_gram34_run : box8145_6_gram33_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram33_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram33_left

private def box8145_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram33_left 0 0 5 6 (65655237780144) false).map Grid.toRows)
private def box8145_6_gram34_left : Option (Grid 12) := box8145_6_gram34_leftRows.map Grid.ofRows
private theorem box8145_6_gram34_left_eq : splitChild? row8145Orientation.signs box8145_6_gram33_left 0 0 5 6 (65655237780144) false = box8145_6_gram34_left := by decide +kernel

private def box8145_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram33_left 0 0 5 6 (65655237780144) true).map Grid.toRows)
private def box8145_6_gram34_right : Option (Grid 12) := box8145_6_gram34_rightRows.map Grid.ofRows
private theorem box8145_6_gram34_right_eq : splitChild? row8145Orientation.signs box8145_6_gram33_left 0 0 5 6 (65655237780144) true = box8145_6_gram34_right := by decide +kernel

private def box8145_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram34_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265))).map Grid.toRows)
private def box8145_6_gram35_run0 : Option (Grid 12) := box8145_6_gram35_run0Rows.map Grid.ofRows
private theorem box8145_6_gram35_run0_eq : (box8145_6_gram34_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265)) = box8145_6_gram35_run0 := by decide +kernel

private theorem box8145_6_gram35_run : box8145_6_gram34_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265) = box8145_6_gram35_run0 :=
  box8145_6_gram35_run0_eq

def box8145_6_gram35 : Tree 12 := .close 6 0xa652a26565a2a26565a2a265
private theorem box8145_6_gram35_checked : box8145_6_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram35_run (by decide +kernel)

private def box8145_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram34_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_6_gram36_run0 : Option (Grid 12) := box8145_6_gram36_run0Rows.map Grid.ofRows
private theorem box8145_6_gram36_run0_eq : (box8145_6_gram34_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_6_gram36_run0 := by decide +kernel

private theorem box8145_6_gram36_run : box8145_6_gram34_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_6_gram36_run0 :=
  box8145_6_gram36_run0_eq

private def box8145_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram36_run0 0 0 1 5 (94628343114332) false).map Grid.toRows)
private def box8145_6_gram36_left : Option (Grid 12) := box8145_6_gram36_leftRows.map Grid.ofRows
private theorem box8145_6_gram36_left_eq : splitChild? row8145Orientation.signs box8145_6_gram36_run0 0 0 1 5 (94628343114332) false = box8145_6_gram36_left := by decide +kernel

private def box8145_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram36_run0 0 0 1 5 (94628343114332) true).map Grid.toRows)
private def box8145_6_gram36_right : Option (Grid 12) := box8145_6_gram36_rightRows.map Grid.ofRows
private theorem box8145_6_gram36_right_eq : splitChild? row8145Orientation.signs box8145_6_gram36_run0 0 0 1 5 (94628343114332) true = box8145_6_gram36_right := by decide +kernel

private def box8145_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram36_left.bind (run row8145Orientation.signs 15 0x213032105042405121303210504240512130321050424051213032102154))).map Grid.toRows)
private def box8145_6_gram37_run0 : Option (Grid 12) := box8145_6_gram37_run0Rows.map Grid.ofRows
private theorem box8145_6_gram37_run0_eq : (box8145_6_gram36_left.bind (run row8145Orientation.signs 15 0x213032105042405121303210504240512130321050424051213032102154)) = box8145_6_gram37_run0 := by decide +kernel

private theorem box8145_6_gram37_run : box8145_6_gram36_left.bind (run row8145Orientation.signs 15 0x213032105042405121303210504240512130321050424051213032102154) = box8145_6_gram37_run0 :=
  box8145_6_gram37_run0_eq

private def box8145_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram37_run0 0 0 4 5 (43352836386111) false).map Grid.toRows)
private def box8145_6_gram37_left : Option (Grid 12) := box8145_6_gram37_leftRows.map Grid.ofRows
private theorem box8145_6_gram37_left_eq : splitChild? row8145Orientation.signs box8145_6_gram37_run0 0 0 4 5 (43352836386111) false = box8145_6_gram37_left := by decide +kernel

private def box8145_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram37_run0 0 0 4 5 (43352836386111) true).map Grid.toRows)
private def box8145_6_gram37_right : Option (Grid 12) := box8145_6_gram37_rightRows.map Grid.ofRows
private theorem box8145_6_gram37_right_eq : splitChild? row8145Orientation.signs box8145_6_gram37_run0 0 0 4 5 (43352836386111) true = box8145_6_gram37_right := by decide +kernel

private def box8145_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram37_left.bind (run row8145Orientation.signs 32 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a362635261525042803240515341652163215340213043103210a38782a6615283425042435142514051824180412130632053104310321086b982a686949654215460546052504240515041))).map Grid.toRows)
private def box8145_6_gram38_run0 : Option (Grid 12) := box8145_6_gram38_run0Rows.map Grid.ofRows
private theorem box8145_6_gram38_run0_eq : (box8145_6_gram37_left.bind (run row8145Orientation.signs 32 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a362635261525042803240515341652163215340213043103210a38782a6615283425042435142514051824180412130632053104310321086b982a686949654215460546052504240515041)) = box8145_6_gram38_run0 := by decide +kernel

private def box8145_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram38_run0.bind (run row8145Orientation.signs 32 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a36263526152504280324051))).map Grid.toRows)
private def box8145_6_gram38_run32 : Option (Grid 12) := box8145_6_gram38_run32Rows.map Grid.ofRows
private theorem box8145_6_gram38_run32_eq : (box8145_6_gram38_run0.bind (run row8145Orientation.signs 32 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a36263526152504280324051)) = box8145_6_gram38_run32 := by decide +kernel

private def box8145_6_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram38_run32.bind (run row8145Orientation.signs 17 0x80548573754380435062834260424351425140516541534180417540534021303210))).map Grid.toRows)
private def box8145_6_gram38_run64 : Option (Grid 12) := box8145_6_gram38_run64Rows.map Grid.ofRows
private theorem box8145_6_gram38_run64_eq : (box8145_6_gram38_run32.bind (run row8145Orientation.signs 17 0x80548573754380435062834260424351425140516541534180417540534021303210)) = box8145_6_gram38_run64 := by decide +kernel

private theorem box8145_6_gram38_run : box8145_6_gram37_left.bind (run row8145Orientation.signs 81 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a362635261525042803240515341652163215340213043103210a38782a6615283425042435142514051824180412130632053104310321086b982a686949654215460546052504240515041) = box8145_6_gram38_run64 :=
  run_from_eq row8145Orientation.signs 32 49 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a362635261525042803240515341652163215340213043103210a38782a6615283425042435142514051824180412130632053104310321086b982a686949654215460546052504240515041 box8145_6_gram38_run0_eq (run_from_eq row8145Orientation.signs 32 17 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a36263526152504280324051 box8145_6_gram38_run32_eq (box8145_6_gram38_run64_eq))

def box8145_6_gram38 : Tree 12 := .close 81 0x8054857375438043506283426042435142514051654153418041754053402130321074a843a8759882a5a4655164615421546054a452a352615283425042435142514051652185405340213043103210a26551646154a362635261525042803240515341652163215340213043103210a38782a6615283425042435142514051824180412130632053104310321086b982a686949654215460546052504240515041
private theorem box8145_6_gram38_checked : box8145_6_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram38_run (by decide +kernel)

private def box8145_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram37_right.bind (run row8145Orientation.signs 32 0x328183212130321082a686a521848164865461528542854165212130321082a686a56184218486546152834281428132854182412130321082a686a52184865481928342854121304310321082a686a586548192854182412130321082a681928291405182412130321086b982a6819496548654925491542154))).map Grid.toRows)
private def box8145_6_gram39_run0 : Option (Grid 12) := box8145_6_gram39_run0Rows.map Grid.ofRows
private theorem box8145_6_gram39_run0_eq : (box8145_6_gram37_right.bind (run row8145Orientation.signs 32 0x328183212130321082a686a521848164865461528542854165212130321082a686a56184218486546152834281428132854182412130321082a686a52184865481928342854121304310321082a686a586548192854182412130321082a681928291405182412130321086b982a6819496548654925491542154)) = box8145_6_gram39_run0 := by decide +kernel

private def box8145_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram39_run0.bind (run row8145Orientation.signs 29 0x328183212130321082a686a521848164865461528542854165212130321082a686a56184218486546152834281428132854182412130321082a6))).map Grid.toRows)
private def box8145_6_gram39_run32 : Option (Grid 12) := box8145_6_gram39_run32Rows.map Grid.ofRows
private theorem box8145_6_gram39_run32_eq : (box8145_6_gram39_run0.bind (run row8145Orientation.signs 29 0x328183212130321082a686a521848164865461528542854165212130321082a686a56184218486546152834281428132854182412130321082a6)) = box8145_6_gram39_run32 := by decide +kernel

private theorem box8145_6_gram39_run : box8145_6_gram37_right.bind (run row8145Orientation.signs 61 0x328183212130321082a686a521848164865461528542854165212130321082a686a56184218486546152834281428132854182412130321082a686a52184865481928342854121304310321082a686a586548192854182412130321082a681928291405182412130321086b982a6819496548654925491542154) = box8145_6_gram39_run32 :=
  run_from_eq row8145Orientation.signs 32 29 0x328183212130321082a686a521848164865461528542854165212130321082a686a56184218486546152834281428132854182412130321082a686a52184865481928342854121304310321082a686a586548192854182412130321082a681928291405182412130321086b982a6819496548654925491542154 box8145_6_gram39_run0_eq (box8145_6_gram39_run32_eq)

def box8145_6_gram39 : Tree 12 := .close 61 0x328183212130321082a686a521848164865461528542854165212130321082a686a56184218486546152834281428132854182412130321082a686a52184865481928342854121304310321082a686a586548192854182412130321082a681928291405182412130321086b982a6819496548654925491542154
private theorem box8145_6_gram39_checked : box8145_6_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram39_run (by decide +kernel)

def box8145_6_gram37 : Tree 12 := .split 15 0x213032105042405121303210504240512130321050424051213032102154 4 5 (43352836386111) box8145_6_gram38 box8145_6_gram39
private theorem box8145_6_gram37_checked : box8145_6_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram37_run box8145_6_gram37_left_eq box8145_6_gram37_right_eq box8145_6_gram38_checked box8145_6_gram39_checked

private def box8145_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram36_right.bind (run row8145Orientation.signs 11 0x51646152652121303210215451626152213032102154))).map Grid.toRows)
private def box8145_6_gram40_run0 : Option (Grid 12) := box8145_6_gram40_run0Rows.map Grid.ofRows
private theorem box8145_6_gram40_run0_eq : (box8145_6_gram36_right.bind (run row8145Orientation.signs 11 0x51646152652121303210215451626152213032102154)) = box8145_6_gram40_run0 := by decide +kernel

private theorem box8145_6_gram40_run : box8145_6_gram36_right.bind (run row8145Orientation.signs 11 0x51646152652121303210215451626152213032102154) = box8145_6_gram40_run0 :=
  box8145_6_gram40_run0_eq

def box8145_6_gram40 : Tree 12 := .close 11 0x51646152652121303210215451626152213032102154
private theorem box8145_6_gram40_checked : box8145_6_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram40_run (by decide +kernel)

def box8145_6_gram36 : Tree 12 := .split 1 0xa265 1 5 (94628343114332) box8145_6_gram37 box8145_6_gram40
private theorem box8145_6_gram36_checked : box8145_6_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram36_run box8145_6_gram36_left_eq box8145_6_gram36_right_eq box8145_6_gram37_checked box8145_6_gram40_checked

def box8145_6_gram34 : Tree 12 := .split 0 0x0 5 6 (65655237780144) box8145_6_gram35 box8145_6_gram36
private theorem box8145_6_gram34_checked : box8145_6_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram34_run box8145_6_gram34_left_eq box8145_6_gram34_right_eq box8145_6_gram35_checked box8145_6_gram36_checked

private def box8145_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram33_right.bind (run row8145Orientation.signs 3 0x92548254a452))).map Grid.toRows)
private def box8145_6_gram41_run0 : Option (Grid 12) := box8145_6_gram41_run0Rows.map Grid.ofRows
private theorem box8145_6_gram41_run0_eq : (box8145_6_gram33_right.bind (run row8145Orientation.signs 3 0x92548254a452)) = box8145_6_gram41_run0 := by decide +kernel

private theorem box8145_6_gram41_run : box8145_6_gram33_right.bind (run row8145Orientation.signs 3 0x92548254a452) = box8145_6_gram41_run0 :=
  box8145_6_gram41_run0_eq

private def box8145_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram41_run0 0 0 5 6 (65655237780144) false).map Grid.toRows)
private def box8145_6_gram41_left : Option (Grid 12) := box8145_6_gram41_leftRows.map Grid.ofRows
private theorem box8145_6_gram41_left_eq : splitChild? row8145Orientation.signs box8145_6_gram41_run0 0 0 5 6 (65655237780144) false = box8145_6_gram41_left := by decide +kernel

private def box8145_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram41_run0 0 0 5 6 (65655237780144) true).map Grid.toRows)
private def box8145_6_gram41_right : Option (Grid 12) := box8145_6_gram41_rightRows.map Grid.ofRows
private theorem box8145_6_gram41_right_eq : splitChild? row8145Orientation.signs box8145_6_gram41_run0 0 0 5 6 (65655237780144) true = box8145_6_gram41_right := by decide +kernel

private def box8145_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram41_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265))).map Grid.toRows)
private def box8145_6_gram42_run0 : Option (Grid 12) := box8145_6_gram42_run0Rows.map Grid.ofRows
private theorem box8145_6_gram42_run0_eq : (box8145_6_gram41_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265)) = box8145_6_gram42_run0 := by decide +kernel

private theorem box8145_6_gram42_run : box8145_6_gram41_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265) = box8145_6_gram42_run0 :=
  box8145_6_gram42_run0_eq

def box8145_6_gram42 : Tree 12 := .close 6 0xa652a26565a2a26565a2a265
private theorem box8145_6_gram42_checked : box8145_6_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram42_run (by decide +kernel)

private def box8145_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram41_right.bind (run row8145Orientation.signs 5 0xa4b882a6b465a2658654))).map Grid.toRows)
private def box8145_6_gram43_run0 : Option (Grid 12) := box8145_6_gram43_run0Rows.map Grid.ofRows
private theorem box8145_6_gram43_run0_eq : (box8145_6_gram41_right.bind (run row8145Orientation.signs 5 0xa4b882a6b465a2658654)) = box8145_6_gram43_run0 := by decide +kernel

private theorem box8145_6_gram43_run : box8145_6_gram41_right.bind (run row8145Orientation.signs 5 0xa4b882a6b465a2658654) = box8145_6_gram43_run0 :=
  box8145_6_gram43_run0_eq

private def box8145_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram43_run0 0 0 1 5 (94628343114332) false).map Grid.toRows)
private def box8145_6_gram43_left : Option (Grid 12) := box8145_6_gram43_leftRows.map Grid.ofRows
private theorem box8145_6_gram43_left_eq : splitChild? row8145Orientation.signs box8145_6_gram43_run0 0 0 1 5 (94628343114332) false = box8145_6_gram43_left := by decide +kernel

private def box8145_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram43_run0 0 0 1 5 (94628343114332) true).map Grid.toRows)
private def box8145_6_gram43_right : Option (Grid 12) := box8145_6_gram43_rightRows.map Grid.ofRows
private theorem box8145_6_gram43_right_eq : splitChild? row8145Orientation.signs box8145_6_gram43_run0 0 0 1 5 (94628343114332) true = box8145_6_gram43_right := by decide +kernel

private def box8145_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram43_left.bind (run row8145Orientation.signs 32 0x2130321093878192a16261529251a15283429142432121303210a387a184218481928342934182414321213043103210218481929251824140212130321021848192914282912130321021659154))).map Grid.toRows)
private def box8145_6_gram44_run0 : Option (Grid 12) := box8145_6_gram44_run0Rows.map Grid.ofRows
private theorem box8145_6_gram44_run0_eq : (box8145_6_gram43_left.bind (run row8145Orientation.signs 32 0x2130321093878192a16261529251a15283429142432121303210a387a184218481928342934182414321213043103210218481929251824140212130321021848192914282912130321021659154)) = box8145_6_gram44_run0 := by decide +kernel

private def box8145_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram44_run0.bind (run row8145Orientation.signs 7 0x2130321093878192a16261529251))).map Grid.toRows)
private def box8145_6_gram44_run32 : Option (Grid 12) := box8145_6_gram44_run32Rows.map Grid.ofRows
private theorem box8145_6_gram44_run32_eq : (box8145_6_gram44_run0.bind (run row8145Orientation.signs 7 0x2130321093878192a16261529251)) = box8145_6_gram44_run32 := by decide +kernel

private theorem box8145_6_gram44_run : box8145_6_gram43_left.bind (run row8145Orientation.signs 39 0x2130321093878192a16261529251a15283429142432121303210a387a184218481928342934182414321213043103210218481929251824140212130321021848192914282912130321021659154) = box8145_6_gram44_run32 :=
  run_from_eq row8145Orientation.signs 32 7 0x2130321093878192a16261529251a15283429142432121303210a387a184218481928342934182414321213043103210218481929251824140212130321021848192914282912130321021659154 box8145_6_gram44_run0_eq (box8145_6_gram44_run32_eq)

private def box8145_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram44_run32 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box8145_6_gram44_left : Option (Grid 12) := box8145_6_gram44_leftRows.map Grid.ofRows
private theorem box8145_6_gram44_left_eq : splitChild? row8145Orientation.signs box8145_6_gram44_run32 0 0 4 5 (89930292986377) false = box8145_6_gram44_left := by decide +kernel

private def box8145_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram44_run32 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box8145_6_gram44_right : Option (Grid 12) := box8145_6_gram44_rightRows.map Grid.ofRows
private theorem box8145_6_gram44_right_eq : splitChild? row8145Orientation.signs box8145_6_gram44_run32 0 0 4 5 (89930292986377) true = box8145_6_gram44_right := by decide +kernel

private def box8145_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram44_left.bind (run row8145Orientation.signs 32 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a1846184218486544382a162615285428342814282918541634121303210a4b882a6b4656184218486548192438283428291854186b9b59882a681a696548654925491548541))).map Grid.toRows)
private def box8145_6_gram45_run0 : Option (Grid 12) := box8145_6_gram45_run0Rows.map Grid.ofRows
private theorem box8145_6_gram45_run0_eq : (box8145_6_gram44_left.bind (run row8145Orientation.signs 32 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a1846184218486544382a162615285428342814282918541634121303210a4b882a6b4656184218486548192438283428291854186b9b59882a681a696548654925491548541)) = box8145_6_gram45_run0 := by decide +kernel

private def box8145_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram45_run0.bind (run row8145Orientation.signs 32 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a18461842184))).map Grid.toRows)
private def box8145_6_gram45_run32 : Option (Grid 12) := box8145_6_gram45_run32Rows.map Grid.ofRows
private theorem box8145_6_gram45_run32_eq : (box8145_6_gram45_run0.bind (run row8145Orientation.signs 32 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a18461842184)) = box8145_6_gram45_run32 := by decide +kernel

private def box8145_6_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram45_run32.bind (run row8145Orientation.signs 13 0xb382b342b832b2618231832121303210b3a9b3879387b18782a6))).map Grid.toRows)
private def box8145_6_gram45_run64 : Option (Grid 12) := box8145_6_gram45_run64Rows.map Grid.ofRows
private theorem box8145_6_gram45_run64_eq : (box8145_6_gram45_run32.bind (run row8145Orientation.signs 13 0xb382b342b832b2618231832121303210b3a9b3879387b18782a6)) = box8145_6_gram45_run64 := by decide +kernel

private theorem box8145_6_gram45_run : box8145_6_gram44_left.bind (run row8145Orientation.signs 77 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a1846184218486544382a162615285428342814282918541634121303210a4b882a6b4656184218486548192438283428291854186b9b59882a681a696548654925491548541) = box8145_6_gram45_run64 :=
  run_from_eq row8145Orientation.signs 32 45 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a1846184218486544382a162615285428342814282918541634121303210a4b882a6b4656184218486548192438283428291854186b9b59882a681a696548654925491548541 box8145_6_gram45_run0_eq (run_from_eq row8145Orientation.signs 32 13 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a18461842184 box8145_6_gram45_run32_eq (box8145_6_gram45_run64_eq))

def box8145_6_gram45 : Tree 12 := .close 77 0xb382b342b832b2618231832121303210b3a9b3879387b18782a681a686a5a18461842184865471a3b2837183a392a362a1626152854283428291a461854165219321632121303210b298b387938782a686a5b194a1846184218486544382a162615285428342814282918541634121303210a4b882a6b4656184218486548192438283428291854186b9b59882a681a696548654925491548541
private theorem box8145_6_gram45_checked : box8145_6_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram45_run (by decide +kernel)

private def box8145_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram44_right.bind (run row8145Orientation.signs 32 0x713071a970a9a9b8a7b897b8a198b864a0437043a39281924382a362a06286918291a2619251905160514051634170319321632150212130321071a996b8a4b874b8219882a681a6b465a184916496548654925491546154a45260525042))).map Grid.toRows)
private def box8145_6_gram46_run0 : Option (Grid 12) := box8145_6_gram46_run0Rows.map Grid.ofRows
private theorem box8145_6_gram46_run0_eq : (box8145_6_gram44_right.bind (run row8145Orientation.signs 32 0x713071a970a9a9b8a7b897b8a198b864a0437043a39281924382a362a06286918291a2619251905160514051634170319321632150212130321071a996b8a4b874b8219882a681a6b465a184916496548654925491546154a45260525042)) = box8145_6_gram46_run0 := by decide +kernel

private def box8145_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram46_run0.bind (run row8145Orientation.signs 15 0x713071a970a9a9b8a7b897b8a198b864a0437043a39281924382a362a062))).map Grid.toRows)
private def box8145_6_gram46_run32 : Option (Grid 12) := box8145_6_gram46_run32Rows.map Grid.ofRows
private theorem box8145_6_gram46_run32_eq : (box8145_6_gram46_run0.bind (run row8145Orientation.signs 15 0x713071a970a9a9b8a7b897b8a198b864a0437043a39281924382a362a062)) = box8145_6_gram46_run32 := by decide +kernel

private theorem box8145_6_gram46_run : box8145_6_gram44_right.bind (run row8145Orientation.signs 47 0x713071a970a9a9b8a7b897b8a198b864a0437043a39281924382a362a06286918291a2619251905160514051634170319321632150212130321071a996b8a4b874b8219882a681a6b465a184916496548654925491546154a45260525042) = box8145_6_gram46_run32 :=
  run_from_eq row8145Orientation.signs 32 15 0x713071a970a9a9b8a7b897b8a198b864a0437043a39281924382a362a06286918291a2619251905160514051634170319321632150212130321071a996b8a4b874b8219882a681a6b465a184916496548654925491546154a45260525042 box8145_6_gram46_run0_eq (box8145_6_gram46_run32_eq)

def box8145_6_gram46 : Tree 12 := .close 47 0x713071a970a9a9b8a7b897b8a198b864a0437043a39281924382a362a06286918291a2619251905160514051634170319321632150212130321071a996b8a4b874b8219882a681a6b465a184916496548654925491546154a45260525042
private theorem box8145_6_gram46_checked : box8145_6_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram46_run (by decide +kernel)

def box8145_6_gram44 : Tree 12 := .split 39 0x2130321093878192a16261529251a15283429142432121303210a387a184218481928342934182414321213043103210218481929251824140212130321021848192914282912130321021659154 4 5 (89930292986377) box8145_6_gram45 box8145_6_gram46
private theorem box8145_6_gram44_checked : box8145_6_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram44_run box8145_6_gram44_left_eq box8145_6_gram44_right_eq box8145_6_gram45_checked box8145_6_gram46_checked

private def box8145_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram43_right.bind (run row8145Orientation.signs 4 0x8192214091544051))).map Grid.toRows)
private def box8145_6_gram47_run0 : Option (Grid 12) := box8145_6_gram47_run0Rows.map Grid.ofRows
private theorem box8145_6_gram47_run0_eq : (box8145_6_gram43_right.bind (run row8145Orientation.signs 4 0x8192214091544051)) = box8145_6_gram47_run0 := by decide +kernel

private theorem box8145_6_gram47_run : box8145_6_gram43_right.bind (run row8145Orientation.signs 4 0x8192214091544051) = box8145_6_gram47_run0 :=
  box8145_6_gram47_run0_eq

private def box8145_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram47_run0 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box8145_6_gram47_left : Option (Grid 12) := box8145_6_gram47_leftRows.map Grid.ofRows
private theorem box8145_6_gram47_left_eq : splitChild? row8145Orientation.signs box8145_6_gram47_run0 0 0 4 5 (89930292986377) false = box8145_6_gram47_left := by decide +kernel

private def box8145_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram47_run0 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box8145_6_gram47_right : Option (Grid 12) := box8145_6_gram47_rightRows.map Grid.ofRows
private theorem box8145_6_gram47_right_eq : splitChild? row8145Orientation.signs box8145_6_gram47_run0 0 0 4 5 (89930292986377) true = box8145_6_gram47_right := by decide +kernel

private def box8145_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram47_left.bind (run row8145Orientation.signs 32 0x823183212130321082a686a5216581648654516261528542834285418241652143212130321082a6216586548192516261528541213032102184819282912130321086b982a6216596548654925491542154))).map Grid.toRows)
private def box8145_6_gram48_run0 : Option (Grid 12) := box8145_6_gram48_run0Rows.map Grid.ofRows
private theorem box8145_6_gram48_run0_eq : (box8145_6_gram47_left.bind (run row8145Orientation.signs 32 0x823183212130321082a686a5216581648654516261528542834285418241652143212130321082a6216586548192516261528541213032102184819282912130321086b982a6216596548654925491542154)) = box8145_6_gram48_run0 := by decide +kernel

private def box8145_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram48_run0.bind (run row8145Orientation.signs 9 0x823183212130321082a686a5216581648654))).map Grid.toRows)
private def box8145_6_gram48_run32 : Option (Grid 12) := box8145_6_gram48_run32Rows.map Grid.ofRows
private theorem box8145_6_gram48_run32_eq : (box8145_6_gram48_run0.bind (run row8145Orientation.signs 9 0x823183212130321082a686a5216581648654)) = box8145_6_gram48_run32 := by decide +kernel

private theorem box8145_6_gram48_run : box8145_6_gram47_left.bind (run row8145Orientation.signs 41 0x823183212130321082a686a5216581648654516261528542834285418241652143212130321082a6216586548192516261528541213032102184819282912130321086b982a6216596548654925491542154) = box8145_6_gram48_run32 :=
  run_from_eq row8145Orientation.signs 32 9 0x823183212130321082a686a5216581648654516261528542834285418241652143212130321082a6216586548192516261528541213032102184819282912130321086b982a6216596548654925491542154 box8145_6_gram48_run0_eq (box8145_6_gram48_run32_eq)

def box8145_6_gram48 : Tree 12 := .close 41 0x823183212130321082a686a5216581648654516261528542834285418241652143212130321082a6216586548192516261528541213032102184819282912130321086b982a6216596548654925491542154
private theorem box8145_6_gram48_checked : box8145_6_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram48_run (by decide +kernel)

private def box8145_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram47_right.bind (run row8145Orientation.signs 18 0x51622130321061842184819282912130321086b982a62165218496548654925482549154))).map Grid.toRows)
private def box8145_6_gram49_run0 : Option (Grid 12) := box8145_6_gram49_run0Rows.map Grid.ofRows
private theorem box8145_6_gram49_run0_eq : (box8145_6_gram47_right.bind (run row8145Orientation.signs 18 0x51622130321061842184819282912130321086b982a62165218496548654925482549154)) = box8145_6_gram49_run0 := by decide +kernel

private theorem box8145_6_gram49_run : box8145_6_gram47_right.bind (run row8145Orientation.signs 18 0x51622130321061842184819282912130321086b982a62165218496548654925482549154) = box8145_6_gram49_run0 :=
  box8145_6_gram49_run0_eq

def box8145_6_gram49 : Tree 12 := .close 18 0x51622130321061842184819282912130321086b982a62165218496548654925482549154
private theorem box8145_6_gram49_checked : box8145_6_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram49_run (by decide +kernel)

def box8145_6_gram47 : Tree 12 := .split 4 0x8192214091544051 4 5 (89930292986377) box8145_6_gram48 box8145_6_gram49
private theorem box8145_6_gram47_checked : box8145_6_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram47_run box8145_6_gram47_left_eq box8145_6_gram47_right_eq box8145_6_gram48_checked box8145_6_gram49_checked

def box8145_6_gram43 : Tree 12 := .split 5 0xa4b882a6b465a2658654 1 5 (94628343114332) box8145_6_gram44 box8145_6_gram47
private theorem box8145_6_gram43_checked : box8145_6_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram43_run box8145_6_gram43_left_eq box8145_6_gram43_right_eq box8145_6_gram44_checked box8145_6_gram47_checked

def box8145_6_gram41 : Tree 12 := .split 3 0x92548254a452 5 6 (65655237780144) box8145_6_gram42 box8145_6_gram43
private theorem box8145_6_gram41_checked : box8145_6_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram41_run box8145_6_gram41_left_eq box8145_6_gram41_right_eq box8145_6_gram42_checked box8145_6_gram43_checked

def box8145_6_gram33 : Tree 12 := .split 0 0x0 4 5 (66641564686244) box8145_6_gram34 box8145_6_gram41
private theorem box8145_6_gram33_checked : box8145_6_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram33_run box8145_6_gram33_left_eq box8145_6_gram33_right_eq box8145_6_gram34_checked box8145_6_gram41_checked

private def box8145_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram32_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_6_gram50_run0 : Option (Grid 12) := box8145_6_gram50_run0Rows.map Grid.ofRows
private theorem box8145_6_gram50_run0_eq : (box8145_6_gram32_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_6_gram50_run0 := by decide +kernel

private theorem box8145_6_gram50_run : box8145_6_gram32_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_6_gram50_run0 :=
  box8145_6_gram50_run0_eq

private def box8145_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram50_run0 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box8145_6_gram50_left : Option (Grid 12) := box8145_6_gram50_leftRows.map Grid.ofRows
private theorem box8145_6_gram50_left_eq : splitChild? row8145Orientation.signs box8145_6_gram50_run0 0 0 4 5 (66641564686244) false = box8145_6_gram50_left := by decide +kernel

private def box8145_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram50_run0 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box8145_6_gram50_right : Option (Grid 12) := box8145_6_gram50_rightRows.map Grid.ofRows
private theorem box8145_6_gram50_right_eq : splitChild? row8145Orientation.signs box8145_6_gram50_run0 0 0 4 5 (66641564686244) true = box8145_6_gram50_right := by decide +kernel

private def box8145_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram50_left.bind (run row8145Orientation.signs 12 0x421021544052514250412130321021545142214040525041))).map Grid.toRows)
private def box8145_6_gram51_run0 : Option (Grid 12) := box8145_6_gram51_run0Rows.map Grid.ofRows
private theorem box8145_6_gram51_run0_eq : (box8145_6_gram50_left.bind (run row8145Orientation.signs 12 0x421021544052514250412130321021545142214040525041)) = box8145_6_gram51_run0 := by decide +kernel

private theorem box8145_6_gram51_run : box8145_6_gram50_left.bind (run row8145Orientation.signs 12 0x421021544052514250412130321021545142214040525041) = box8145_6_gram51_run0 :=
  box8145_6_gram51_run0_eq

def box8145_6_gram51 : Tree 12 := .close 12 0x421021544052514250412130321021545142214040525041
private theorem box8145_6_gram51_checked : box8145_6_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram51_run (by decide +kernel)

private theorem box8145_6_gram52_run : box8145_6_gram50_right.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram50_right :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram50_right

private def box8145_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram50_right 0 0 5 6 (65655237780144) false).map Grid.toRows)
private def box8145_6_gram52_left : Option (Grid 12) := box8145_6_gram52_leftRows.map Grid.ofRows
private theorem box8145_6_gram52_left_eq : splitChild? row8145Orientation.signs box8145_6_gram50_right 0 0 5 6 (65655237780144) false = box8145_6_gram52_left := by decide +kernel

private def box8145_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram50_right 0 0 5 6 (65655237780144) true).map Grid.toRows)
private def box8145_6_gram52_right : Option (Grid 12) := box8145_6_gram52_rightRows.map Grid.ofRows
private theorem box8145_6_gram52_right_eq : splitChild? row8145Orientation.signs box8145_6_gram50_right 0 0 5 6 (65655237780144) true = box8145_6_gram52_right := by decide +kernel

private def box8145_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram52_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265))).map Grid.toRows)
private def box8145_6_gram53_run0 : Option (Grid 12) := box8145_6_gram53_run0Rows.map Grid.ofRows
private theorem box8145_6_gram53_run0_eq : (box8145_6_gram52_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265)) = box8145_6_gram53_run0 := by decide +kernel

private theorem box8145_6_gram53_run : box8145_6_gram52_left.bind (run row8145Orientation.signs 6 0xa652a26565a2a26565a2a265) = box8145_6_gram53_run0 :=
  box8145_6_gram53_run0_eq

def box8145_6_gram53 : Tree 12 := .close 6 0xa652a26565a2a26565a2a265
private theorem box8145_6_gram53_checked : box8145_6_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram52_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram53_run (by decide +kernel)

private def box8145_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram52_right.bind (run row8145Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box8145_6_gram54_run0 : Option (Grid 12) := box8145_6_gram54_run0Rows.map Grid.ofRows
private theorem box8145_6_gram54_run0_eq : (box8145_6_gram52_right.bind (run row8145Orientation.signs 2 0xa2658654)) = box8145_6_gram54_run0 := by decide +kernel

private theorem box8145_6_gram54_run : box8145_6_gram52_right.bind (run row8145Orientation.signs 2 0xa2658654) = box8145_6_gram54_run0 :=
  box8145_6_gram54_run0_eq

private def box8145_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram54_run0 0 0 1 5 (169125404029472) false).map Grid.toRows)
private def box8145_6_gram54_left : Option (Grid 12) := box8145_6_gram54_leftRows.map Grid.ofRows
private theorem box8145_6_gram54_left_eq : splitChild? row8145Orientation.signs box8145_6_gram54_run0 0 0 1 5 (169125404029472) false = box8145_6_gram54_left := by decide +kernel

private def box8145_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram54_run0 0 0 1 5 (169125404029472) true).map Grid.toRows)
private def box8145_6_gram54_right : Option (Grid 12) := box8145_6_gram54_rightRows.map Grid.ofRows
private theorem box8145_6_gram54_right_eq : splitChild? row8145Orientation.signs box8145_6_gram54_run0 0 0 1 5 (169125404029472) true = box8145_6_gram54_right := by decide +kernel

private theorem box8145_6_gram55_run : box8145_6_gram54_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram54_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram54_left

private def box8145_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram54_left 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box8145_6_gram55_left : Option (Grid 12) := box8145_6_gram55_leftRows.map Grid.ofRows
private theorem box8145_6_gram55_left_eq : splitChild? row8145Orientation.signs box8145_6_gram54_left 0 0 4 5 (89930292986377) false = box8145_6_gram55_left := by decide +kernel

private def box8145_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram54_left 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box8145_6_gram55_right : Option (Grid 12) := box8145_6_gram55_rightRows.map Grid.ofRows
private theorem box8145_6_gram55_right_eq : splitChild? row8145Orientation.signs box8145_6_gram54_left 0 0 4 5 (89930292986377) true = box8145_6_gram55_right := by decide +kernel

private def box8145_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram55_left.bind (run row8145Orientation.signs 22 0x6431632143212130631032102154516263526152605253425142504143212130632053104310321021546052))).map Grid.toRows)
private def box8145_6_gram56_run0 : Option (Grid 12) := box8145_6_gram56_run0Rows.map Grid.ofRows
private theorem box8145_6_gram56_run0_eq : (box8145_6_gram55_left.bind (run row8145Orientation.signs 22 0x6431632143212130631032102154516263526152605253425142504143212130632053104310321021546052)) = box8145_6_gram56_run0 := by decide +kernel

private theorem box8145_6_gram56_run : box8145_6_gram55_left.bind (run row8145Orientation.signs 22 0x6431632143212130631032102154516263526152605253425142504143212130632053104310321021546052) = box8145_6_gram56_run0 :=
  box8145_6_gram56_run0_eq

def box8145_6_gram56 : Tree 12 := .close 22 0x6431632143212130631032102154516263526152605253425142504143212130632053104310321021546052
private theorem box8145_6_gram56_checked : box8145_6_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram56_run (by decide +kernel)

private def box8145_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram55_right.bind (run row8145Orientation.signs 32 0x4073704343828342824143212130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a62195b4659654865492549154904250424051))).map Grid.toRows)
private def box8145_6_gram57_run0 : Option (Grid 12) := box8145_6_gram57_run0Rows.map Grid.ofRows
private theorem box8145_6_gram57_run0_eq : (box8145_6_gram55_right.bind (run row8145Orientation.signs 32 0x4073704343828342824143212130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a62195b4659654865492549154904250424051)) = box8145_6_gram57_run0 := by decide +kernel

private def box8145_6_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram57_run0.bind (run row8145Orientation.signs 4 0x4073704343828342))).map Grid.toRows)
private def box8145_6_gram57_run32 : Option (Grid 12) := box8145_6_gram57_run32Rows.map Grid.ofRows
private theorem box8145_6_gram57_run32_eq : (box8145_6_gram57_run0.bind (run row8145Orientation.signs 4 0x4073704343828342)) = box8145_6_gram57_run32 := by decide +kernel

private theorem box8145_6_gram57_run : box8145_6_gram55_right.bind (run row8145Orientation.signs 36 0x4073704343828342824143212130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a62195b4659654865492549154904250424051) = box8145_6_gram57_run32 :=
  run_from_eq row8145Orientation.signs 32 4 0x4073704343828342824143212130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a62195b4659654865492549154904250424051 box8145_6_gram57_run0_eq (box8145_6_gram57_run32_eq)

def box8145_6_gram57 : Tree 12 := .close 36 0x4073704343828342824143212130321070a9a9b8a7b897b874b882a62184b86490548192a05250428291905140512130321086b982a62195b4659654865492549154904250424051
private theorem box8145_6_gram57_checked : box8145_6_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram57_run (by decide +kernel)

def box8145_6_gram55 : Tree 12 := .split 0 0x0 4 5 (89930292986377) box8145_6_gram56 box8145_6_gram57
private theorem box8145_6_gram55_checked : box8145_6_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram55_run box8145_6_gram55_left_eq box8145_6_gram55_right_eq box8145_6_gram56_checked box8145_6_gram57_checked

private def box8145_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram54_right.bind (run row8145Orientation.signs 16 0x6384836443616341432121306310321021306320431032102154605240515041))).map Grid.toRows)
private def box8145_6_gram58_run0 : Option (Grid 12) := box8145_6_gram58_run0Rows.map Grid.ofRows
private theorem box8145_6_gram58_run0_eq : (box8145_6_gram54_right.bind (run row8145Orientation.signs 16 0x6384836443616341432121306310321021306320431032102154605240515041)) = box8145_6_gram58_run0 := by decide +kernel

private theorem box8145_6_gram58_run : box8145_6_gram54_right.bind (run row8145Orientation.signs 16 0x6384836443616341432121306310321021306320431032102154605240515041) = box8145_6_gram58_run0 :=
  box8145_6_gram58_run0_eq

def box8145_6_gram58 : Tree 12 := .close 16 0x6384836443616341432121306310321021306320431032102154605240515041
private theorem box8145_6_gram58_checked : box8145_6_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram58_run (by decide +kernel)

def box8145_6_gram54 : Tree 12 := .split 2 0xa2658654 1 5 (169125404029472) box8145_6_gram55 box8145_6_gram58
private theorem box8145_6_gram54_checked : box8145_6_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram54_run box8145_6_gram54_left_eq box8145_6_gram54_right_eq box8145_6_gram55_checked box8145_6_gram58_checked

def box8145_6_gram52 : Tree 12 := .split 0 0x0 5 6 (65655237780144) box8145_6_gram53 box8145_6_gram54
private theorem box8145_6_gram52_checked : box8145_6_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram52_run box8145_6_gram52_left_eq box8145_6_gram52_right_eq box8145_6_gram53_checked box8145_6_gram54_checked

def box8145_6_gram50 : Tree 12 := .split 1 0x5041 4 5 (66641564686244) box8145_6_gram51 box8145_6_gram52
private theorem box8145_6_gram50_checked : box8145_6_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram50_run box8145_6_gram50_left_eq box8145_6_gram50_right_eq box8145_6_gram51_checked box8145_6_gram52_checked

def box8145_6_gram32 : Tree 12 := .split 0 0x0 1 5 (131876873571902) box8145_6_gram33 box8145_6_gram50
private theorem box8145_6_gram32_checked : box8145_6_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram32_run box8145_6_gram32_left_eq box8145_6_gram32_right_eq box8145_6_gram33_checked box8145_6_gram50_checked

private def box8145_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram31_right.bind (run row8145Orientation.signs 1 0x5062))).map Grid.toRows)
private def box8145_6_gram59_run0 : Option (Grid 12) := box8145_6_gram59_run0Rows.map Grid.ofRows
private theorem box8145_6_gram59_run0_eq : (box8145_6_gram31_right.bind (run row8145Orientation.signs 1 0x5062)) = box8145_6_gram59_run0 := by decide +kernel

private theorem box8145_6_gram59_run : box8145_6_gram31_right.bind (run row8145Orientation.signs 1 0x5062) = box8145_6_gram59_run0 :=
  box8145_6_gram59_run0_eq

private def box8145_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram59_run0 0 0 1 5 (131876873571902) false).map Grid.toRows)
private def box8145_6_gram59_left : Option (Grid 12) := box8145_6_gram59_leftRows.map Grid.ofRows
private theorem box8145_6_gram59_left_eq : splitChild? row8145Orientation.signs box8145_6_gram59_run0 0 0 1 5 (131876873571902) false = box8145_6_gram59_left := by decide +kernel

private def box8145_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram59_run0 0 0 1 5 (131876873571902) true).map Grid.toRows)
private def box8145_6_gram59_right : Option (Grid 12) := box8145_6_gram59_rightRows.map Grid.ofRows
private theorem box8145_6_gram59_right_eq : splitChild? row8145Orientation.signs box8145_6_gram59_run0 0 0 1 5 (131876873571902) true = box8145_6_gram59_right := by decide +kernel

private theorem box8145_6_gram60_run : box8145_6_gram59_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram59_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram59_left

private def box8145_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram59_left 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box8145_6_gram60_left : Option (Grid 12) := box8145_6_gram60_leftRows.map Grid.ofRows
private theorem box8145_6_gram60_left_eq : splitChild? row8145Orientation.signs box8145_6_gram59_left 0 0 4 5 (66641564686244) false = box8145_6_gram60_left := by decide +kernel

private def box8145_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram59_left 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box8145_6_gram60_right : Option (Grid 12) := box8145_6_gram60_rightRows.map Grid.ofRows
private theorem box8145_6_gram60_right_eq : splitChild? row8145Orientation.signs box8145_6_gram59_left 0 0 4 5 (66641564686244) true = box8145_6_gram60_right := by decide +kernel

private def box8145_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram60_left.bind (run row8145Orientation.signs 7 0x213032102130321096b886542154))).map Grid.toRows)
private def box8145_6_gram61_run0 : Option (Grid 12) := box8145_6_gram61_run0Rows.map Grid.ofRows
private theorem box8145_6_gram61_run0_eq : (box8145_6_gram60_left.bind (run row8145Orientation.signs 7 0x213032102130321096b886542154)) = box8145_6_gram61_run0 := by decide +kernel

private theorem box8145_6_gram61_run : box8145_6_gram60_left.bind (run row8145Orientation.signs 7 0x213032102130321096b886542154) = box8145_6_gram61_run0 :=
  box8145_6_gram61_run0_eq

private def box8145_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram61_run0 0 0 5 6 (156837497168476) false).map Grid.toRows)
private def box8145_6_gram61_left : Option (Grid 12) := box8145_6_gram61_leftRows.map Grid.ofRows
private theorem box8145_6_gram61_left_eq : splitChild? row8145Orientation.signs box8145_6_gram61_run0 0 0 5 6 (156837497168476) false = box8145_6_gram61_left := by decide +kernel

private def box8145_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram61_run0 0 0 5 6 (156837497168476) true).map Grid.toRows)
private def box8145_6_gram61_right : Option (Grid 12) := box8145_6_gram61_rightRows.map Grid.ofRows
private theorem box8145_6_gram61_right_eq : splitChild? row8145Orientation.signs box8145_6_gram61_run0 0 0 5 6 (156837497168476) true = box8145_6_gram61_right := by decide +kernel

private theorem box8145_6_gram62_run : box8145_6_gram61_left.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram61_left :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram61_left

private def box8145_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram61_left 0 0 1 5 (94628343114332) false).map Grid.toRows)
private def box8145_6_gram62_left : Option (Grid 12) := box8145_6_gram62_leftRows.map Grid.ofRows
private theorem box8145_6_gram62_left_eq : splitChild? row8145Orientation.signs box8145_6_gram61_left 0 0 1 5 (94628343114332) false = box8145_6_gram62_left := by decide +kernel

private def box8145_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram61_left 0 0 1 5 (94628343114332) true).map Grid.toRows)
private def box8145_6_gram62_right : Option (Grid 12) := box8145_6_gram62_rightRows.map Grid.ofRows
private theorem box8145_6_gram62_right_eq : splitChild? row8145Orientation.signs box8145_6_gram61_left 0 0 1 5 (94628343114332) true = box8145_6_gram62_right := by decide +kernel

private def box8145_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram62_left.bind (run row8145Orientation.signs 4 0x5162213032102165))).map Grid.toRows)
private def box8145_6_gram63_run0 : Option (Grid 12) := box8145_6_gram63_run0Rows.map Grid.ofRows
private theorem box8145_6_gram63_run0_eq : (box8145_6_gram62_left.bind (run row8145Orientation.signs 4 0x5162213032102165)) = box8145_6_gram63_run0 := by decide +kernel

private theorem box8145_6_gram63_run : box8145_6_gram62_left.bind (run row8145Orientation.signs 4 0x5162213032102165) = box8145_6_gram63_run0 :=
  box8145_6_gram63_run0_eq

def box8145_6_gram63 : Tree 12 := .close 4 0x5162213032102165
private theorem box8145_6_gram63_checked : box8145_6_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram63_run (by decide +kernel)

private def box8145_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram62_right.bind (run row8145Orientation.signs 6 0x615265212130321021546152))).map Grid.toRows)
private def box8145_6_gram64_run0 : Option (Grid 12) := box8145_6_gram64_run0Rows.map Grid.ofRows
private theorem box8145_6_gram64_run0_eq : (box8145_6_gram62_right.bind (run row8145Orientation.signs 6 0x615265212130321021546152)) = box8145_6_gram64_run0 := by decide +kernel

private theorem box8145_6_gram64_run : box8145_6_gram62_right.bind (run row8145Orientation.signs 6 0x615265212130321021546152) = box8145_6_gram64_run0 :=
  box8145_6_gram64_run0_eq

def box8145_6_gram64 : Tree 12 := .close 6 0x615265212130321021546152
private theorem box8145_6_gram64_checked : box8145_6_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram64_run (by decide +kernel)

def box8145_6_gram62 : Tree 12 := .split 0 0x0 1 5 (94628343114332) box8145_6_gram63 box8145_6_gram64
private theorem box8145_6_gram62_checked : box8145_6_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram61_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram62_run box8145_6_gram62_left_eq box8145_6_gram62_right_eq box8145_6_gram63_checked box8145_6_gram64_checked

private def box8145_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram61_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_6_gram65_run0 : Option (Grid 12) := box8145_6_gram65_run0Rows.map Grid.ofRows
private theorem box8145_6_gram65_run0_eq : (box8145_6_gram61_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_6_gram65_run0 := by decide +kernel

private theorem box8145_6_gram65_run : box8145_6_gram61_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_6_gram65_run0 :=
  box8145_6_gram65_run0_eq

def box8145_6_gram65 : Tree 12 := .close 1 0x9065
private theorem box8145_6_gram65_checked : box8145_6_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram65_run (by decide +kernel)

def box8145_6_gram61 : Tree 12 := .split 7 0x213032102130321096b886542154 5 6 (156837497168476) box8145_6_gram62 box8145_6_gram65
private theorem box8145_6_gram61_checked : box8145_6_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram61_run box8145_6_gram61_left_eq box8145_6_gram61_right_eq box8145_6_gram62_checked box8145_6_gram65_checked

private def box8145_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram60_right.bind (run row8145Orientation.signs 3 0xa654a4b8b465))).map Grid.toRows)
private def box8145_6_gram66_run0 : Option (Grid 12) := box8145_6_gram66_run0Rows.map Grid.ofRows
private theorem box8145_6_gram66_run0_eq : (box8145_6_gram60_right.bind (run row8145Orientation.signs 3 0xa654a4b8b465)) = box8145_6_gram66_run0 := by decide +kernel

private theorem box8145_6_gram66_run : box8145_6_gram60_right.bind (run row8145Orientation.signs 3 0xa654a4b8b465) = box8145_6_gram66_run0 :=
  box8145_6_gram66_run0_eq

def box8145_6_gram66 : Tree 12 := .close 3 0xa654a4b8b465
private theorem box8145_6_gram66_checked : box8145_6_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram66_run (by decide +kernel)

def box8145_6_gram60 : Tree 12 := .split 0 0x0 4 5 (66641564686244) box8145_6_gram61 box8145_6_gram66
private theorem box8145_6_gram60_checked : box8145_6_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram60_run box8145_6_gram60_left_eq box8145_6_gram60_right_eq box8145_6_gram61_checked box8145_6_gram66_checked

private theorem box8145_6_gram67_run : box8145_6_gram59_right.bind (run row8145Orientation.signs 0 0x0) = box8145_6_gram59_right :=
  run_from_zero row8145Orientation.signs 0 box8145_6_gram59_right

private def box8145_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram59_right 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box8145_6_gram67_left : Option (Grid 12) := box8145_6_gram67_leftRows.map Grid.ofRows
private theorem box8145_6_gram67_left_eq : splitChild? row8145Orientation.signs box8145_6_gram59_right 0 0 4 5 (66641564686244) false = box8145_6_gram67_left := by decide +kernel

private def box8145_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_6_gram59_right 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box8145_6_gram67_right : Option (Grid 12) := box8145_6_gram67_rightRows.map Grid.ofRows
private theorem box8145_6_gram67_right_eq : splitChild? row8145Orientation.signs box8145_6_gram59_right 0 0 4 5 (66641564686244) true = box8145_6_gram67_right := by decide +kernel

private def box8145_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram67_left.bind (run row8145Orientation.signs 9 0x421021544052514250412140541040525041))).map Grid.toRows)
private def box8145_6_gram68_run0 : Option (Grid 12) := box8145_6_gram68_run0Rows.map Grid.ofRows
private theorem box8145_6_gram68_run0_eq : (box8145_6_gram67_left.bind (run row8145Orientation.signs 9 0x421021544052514250412140541040525041)) = box8145_6_gram68_run0 := by decide +kernel

private theorem box8145_6_gram68_run : box8145_6_gram67_left.bind (run row8145Orientation.signs 9 0x421021544052514250412140541040525041) = box8145_6_gram68_run0 :=
  box8145_6_gram68_run0_eq

def box8145_6_gram68 : Tree 12 := .close 9 0x421021544052514250412140541040525041
private theorem box8145_6_gram68_checked : box8145_6_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box8145_6_gram68_run (by decide +kernel)

private def box8145_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram67_right.bind (run row8145Orientation.signs 3 0xa654a4b8b465))).map Grid.toRows)
private def box8145_6_gram69_run0 : Option (Grid 12) := box8145_6_gram69_run0Rows.map Grid.ofRows
private theorem box8145_6_gram69_run0_eq : (box8145_6_gram67_right.bind (run row8145Orientation.signs 3 0xa654a4b8b465)) = box8145_6_gram69_run0 := by decide +kernel

private theorem box8145_6_gram69_run : box8145_6_gram67_right.bind (run row8145Orientation.signs 3 0xa654a4b8b465) = box8145_6_gram69_run0 :=
  box8145_6_gram69_run0_eq

def box8145_6_gram69 : Tree 12 := .close 3 0xa654a4b8b465
private theorem box8145_6_gram69_checked : box8145_6_gram69.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram69_run (by decide +kernel)

def box8145_6_gram67 : Tree 12 := .split 0 0x0 4 5 (66641564686244) box8145_6_gram68 box8145_6_gram69
private theorem box8145_6_gram67_checked : box8145_6_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram67_run box8145_6_gram67_left_eq box8145_6_gram67_right_eq box8145_6_gram68_checked box8145_6_gram69_checked

def box8145_6_gram59 : Tree 12 := .split 1 0x5062 1 5 (131876873571902) box8145_6_gram60 box8145_6_gram67
private theorem box8145_6_gram59_checked : box8145_6_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram59_run box8145_6_gram59_left_eq box8145_6_gram59_right_eq box8145_6_gram60_checked box8145_6_gram67_checked

def box8145_6_gram31 : Tree 12 := .split 0 0x0 5 6 (111246367474310) box8145_6_gram32 box8145_6_gram59
private theorem box8145_6_gram31_checked : box8145_6_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box8145_6_gram31_run box8145_6_gram31_left_eq box8145_6_gram31_right_eq box8145_6_gram32_checked box8145_6_gram59_checked

private def box8145_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram30_right.bind (run row8145Orientation.signs 32 0x72637243638243828642764283426342743263418241432172302130321072a42184819291422130321072a99285218472648192854291422130321074a874a682a6928586a421649254a452854254b9a4b882a64295b4658654a2548254))).map Grid.toRows)
private def box8145_6_gram70_run0 : Option (Grid 12) := box8145_6_gram70_run0Rows.map Grid.ofRows
private theorem box8145_6_gram70_run0_eq : (box8145_6_gram30_right.bind (run row8145Orientation.signs 32 0x72637243638243828642764283426342743263418241432172302130321072a42184819291422130321072a99285218472648192854291422130321074a874a682a6928586a421649254a452854254b9a4b882a64295b4658654a2548254)) = box8145_6_gram70_run0 := by decide +kernel

private def box8145_6_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_6_gram70_run0.bind (run row8145Orientation.signs 15 0x726372436382438286427642834263427432634182414321723021303210))).map Grid.toRows)
private def box8145_6_gram70_run32 : Option (Grid 12) := box8145_6_gram70_run32Rows.map Grid.ofRows
private theorem box8145_6_gram70_run32_eq : (box8145_6_gram70_run0.bind (run row8145Orientation.signs 15 0x726372436382438286427642834263427432634182414321723021303210)) = box8145_6_gram70_run32 := by decide +kernel

private theorem box8145_6_gram70_run : box8145_6_gram30_right.bind (run row8145Orientation.signs 47 0x72637243638243828642764283426342743263418241432172302130321072a42184819291422130321072a99285218472648192854291422130321074a874a682a6928586a421649254a452854254b9a4b882a64295b4658654a2548254) = box8145_6_gram70_run32 :=
  run_from_eq row8145Orientation.signs 32 15 0x72637243638243828642764283426342743263418241432172302130321072a42184819291422130321072a99285218472648192854291422130321074a874a682a6928586a421649254a452854254b9a4b882a64295b4658654a2548254 box8145_6_gram70_run0_eq (box8145_6_gram70_run32_eq)

def box8145_6_gram70 : Tree 12 := .close 47 0x72637243638243828642764283426342743263418241432172302130321072a42184819291422130321072a99285218472648192854291422130321074a874a682a6928586a421649254a452854254b9a4b882a64295b4658654a2548254
private theorem box8145_6_gram70_checked : box8145_6_gram70.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box8145_6_gram70_run (by decide +kernel)

def box8145_6_gram30 : Tree 12 := .split 0 0x0 4 5 (113219021286510) box8145_6_gram31 box8145_6_gram70
theorem box8145_6_gram30_checked : box8145_6_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_6_gram30_run box8145_6_gram30_left_eq box8145_6_gram30_right_eq box8145_6_gram31_checked box8145_6_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
