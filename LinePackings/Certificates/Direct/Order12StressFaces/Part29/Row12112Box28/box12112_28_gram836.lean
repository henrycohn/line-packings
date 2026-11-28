module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram835_left.bind (run row12112Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box12112_28_gram836_run0 : Option (Grid 12) := box12112_28_gram836_run0Rows.map Grid.ofRows
private theorem box12112_28_gram836_run0_eq : (box12112_28_gram835_left.bind (run row12112Orientation.signs 2 0x65828652)) = box12112_28_gram836_run0 := by decide +kernel

private theorem box12112_28_gram836_run : box12112_28_gram835_left.bind (run row12112Orientation.signs 2 0x65828652) = box12112_28_gram836_run0 :=
  box12112_28_gram836_run0_eq

private def box12112_28_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram836_run0 0 0 3 6 (91526551771896) false).map Grid.toRows)
private def box12112_28_gram836_left : Option (Grid 12) := box12112_28_gram836_leftRows.map Grid.ofRows
private theorem box12112_28_gram836_left_eq : splitChild? row12112Orientation.signs box12112_28_gram836_run0 0 0 3 6 (91526551771896) false = box12112_28_gram836_left := by decide +kernel

private def box12112_28_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram836_run0 0 0 3 6 (91526551771896) true).map Grid.toRows)
private def box12112_28_gram836_right : Option (Grid 12) := box12112_28_gram836_rightRows.map Grid.ofRows
private theorem box12112_28_gram836_right_eq : splitChild? row12112Orientation.signs box12112_28_gram836_run0 0 0 3 6 (91526551771896) true = box12112_28_gram836_right := by decide +kernel

private def box12112_28_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram836_left.bind (run row12112Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12112_28_gram837_run0 : Option (Grid 12) := box12112_28_gram837_run0Rows.map Grid.ofRows
private theorem box12112_28_gram837_run0_eq : (box12112_28_gram836_left.bind (run row12112Orientation.signs 1 0xb173)) = box12112_28_gram837_run0 := by decide +kernel

private theorem box12112_28_gram837_run : box12112_28_gram836_left.bind (run row12112Orientation.signs 1 0xb173) = box12112_28_gram837_run0 :=
  box12112_28_gram837_run0_eq

private def box12112_28_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram837_run0 0 0 2 8 (-186598911097748) false).map Grid.toRows)
private def box12112_28_gram837_left : Option (Grid 12) := box12112_28_gram837_leftRows.map Grid.ofRows
private theorem box12112_28_gram837_left_eq : splitChild? row12112Orientation.signs box12112_28_gram837_run0 0 0 2 8 (-186598911097748) false = box12112_28_gram837_left := by decide +kernel

private def box12112_28_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram837_run0 0 0 2 8 (-186598911097748) true).map Grid.toRows)
private def box12112_28_gram837_right : Option (Grid 12) := box12112_28_gram837_rightRows.map Grid.ofRows
private theorem box12112_28_gram837_right_eq : splitChild? row12112Orientation.signs box12112_28_gram837_run0 0 0 2 8 (-186598911097748) true = box12112_28_gram837_right := by decide +kernel

private def box12112_28_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram837_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram838_run0 : Option (Grid 12) := box12112_28_gram838_run0Rows.map Grid.ofRows
private theorem box12112_28_gram838_run0_eq : (box12112_28_gram837_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram838_run0 := by decide +kernel

private theorem box12112_28_gram838_run : box12112_28_gram837_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram838_run0 :=
  box12112_28_gram838_run0_eq

def box12112_28_gram838 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram838_checked : box12112_28_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram837_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram838_run (by decide +kernel)

private def box12112_28_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram837_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_28_gram839_run0 : Option (Grid 12) := box12112_28_gram839_run0Rows.map Grid.ofRows
private theorem box12112_28_gram839_run0_eq : (box12112_28_gram837_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_28_gram839_run0 := by decide +kernel

private theorem box12112_28_gram839_run : box12112_28_gram837_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_28_gram839_run0 :=
  box12112_28_gram839_run0_eq

private def box12112_28_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram839_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram839_left : Option (Grid 12) := box12112_28_gram839_leftRows.map Grid.ofRows
private theorem box12112_28_gram839_left_eq : splitChild? row12112Orientation.signs box12112_28_gram839_run0 0 0 3 6 (79764736570182) false = box12112_28_gram839_left := by decide +kernel

private def box12112_28_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram839_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram839_right : Option (Grid 12) := box12112_28_gram839_rightRows.map Grid.ofRows
private theorem box12112_28_gram839_right_eq : splitChild? row12112Orientation.signs box12112_28_gram839_run0 0 0 3 6 (79764736570182) true = box12112_28_gram839_right := by decide +kernel

private theorem box12112_28_gram840_run : box12112_28_gram839_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram839_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram839_left

private def box12112_28_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram839_left 0 0 2 3 (40212642691040) false).map Grid.toRows)
private def box12112_28_gram840_left : Option (Grid 12) := box12112_28_gram840_leftRows.map Grid.ofRows
private theorem box12112_28_gram840_left_eq : splitChild? row12112Orientation.signs box12112_28_gram839_left 0 0 2 3 (40212642691040) false = box12112_28_gram840_left := by decide +kernel

private def box12112_28_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram839_left 0 0 2 3 (40212642691040) true).map Grid.toRows)
private def box12112_28_gram840_right : Option (Grid 12) := box12112_28_gram840_rightRows.map Grid.ofRows
private theorem box12112_28_gram840_right_eq : splitChild? row12112Orientation.signs box12112_28_gram839_left 0 0 2 3 (40212642691040) true = box12112_28_gram840_right := by decide +kernel

private def box12112_28_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram840_left.bind (run row12112Orientation.signs 17 0xb263b372a3b7b263b372b36272857563b263a7b2b372763272836532613251322130))).map Grid.toRows)
private def box12112_28_gram841_run0 : Option (Grid 12) := box12112_28_gram841_run0Rows.map Grid.ofRows
private theorem box12112_28_gram841_run0_eq : (box12112_28_gram840_left.bind (run row12112Orientation.signs 17 0xb263b372a3b7b263b372b36272857563b263a7b2b372763272836532613251322130)) = box12112_28_gram841_run0 := by decide +kernel

private theorem box12112_28_gram841_run : box12112_28_gram840_left.bind (run row12112Orientation.signs 17 0xb263b372a3b7b263b372b36272857563b263a7b2b372763272836532613251322130) = box12112_28_gram841_run0 :=
  box12112_28_gram841_run0_eq

private def box12112_28_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram841_run0 0 0 2 8 (-174938185935154) false).map Grid.toRows)
private def box12112_28_gram841_left : Option (Grid 12) := box12112_28_gram841_leftRows.map Grid.ofRows
private theorem box12112_28_gram841_left_eq : splitChild? row12112Orientation.signs box12112_28_gram841_run0 0 0 2 8 (-174938185935154) false = box12112_28_gram841_left := by decide +kernel

private def box12112_28_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram841_run0 0 0 2 8 (-174938185935154) true).map Grid.toRows)
private def box12112_28_gram841_right : Option (Grid 12) := box12112_28_gram841_rightRows.map Grid.ofRows
private theorem box12112_28_gram841_right_eq : splitChild? row12112Orientation.signs box12112_28_gram841_run0 0 0 2 8 (-174938185935154) true = box12112_28_gram841_right := by decide +kernel

private def box12112_28_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram841_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram842_run0 : Option (Grid 12) := box12112_28_gram842_run0Rows.map Grid.ofRows
private theorem box12112_28_gram842_run0_eq : (box12112_28_gram841_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram842_run0 := by decide +kernel

private theorem box12112_28_gram842_run : box12112_28_gram841_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram842_run0 :=
  box12112_28_gram842_run0_eq

def box12112_28_gram842 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram842_checked : box12112_28_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram841_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram842_run (by decide +kernel)

private def box12112_28_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram841_right.bind (run row12112Orientation.signs 27 0x1053503151bab132a132a3b8a2b8a8b5a285b873b563b263b372b3626532a8b57285b873b5637563b263516376b253825082b372b362))).map Grid.toRows)
private def box12112_28_gram843_run0 : Option (Grid 12) := box12112_28_gram843_run0Rows.map Grid.ofRows
private theorem box12112_28_gram843_run0_eq : (box12112_28_gram841_right.bind (run row12112Orientation.signs 27 0x1053503151bab132a132a3b8a2b8a8b5a285b873b563b263b372b3626532a8b57285b873b5637563b263516376b253825082b372b362)) = box12112_28_gram843_run0 := by decide +kernel

private theorem box12112_28_gram843_run : box12112_28_gram841_right.bind (run row12112Orientation.signs 27 0x1053503151bab132a132a3b8a2b8a8b5a285b873b563b263b372b3626532a8b57285b873b5637563b263516376b253825082b372b362) = box12112_28_gram843_run0 :=
  box12112_28_gram843_run0_eq

def box12112_28_gram843 : Tree 12 := .close 27 0x1053503151bab132a132a3b8a2b8a8b5a285b873b563b263b372b3626532a8b57285b873b5637563b263516376b253825082b372b362
private theorem box12112_28_gram843_checked : box12112_28_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram841_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram843_run (by decide +kernel)

def box12112_28_gram841 : Tree 12 := .split 17 0xb263b372a3b7b263b372b36272857563b263a7b2b372763272836532613251322130 2 8 (-174938185935154) box12112_28_gram842 box12112_28_gram843
private theorem box12112_28_gram841_checked : box12112_28_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram840_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram841_run box12112_28_gram841_left_eq box12112_28_gram841_right_eq box12112_28_gram842_checked box12112_28_gram843_checked

private def box12112_28_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram840_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram844_run0 : Option (Grid 12) := box12112_28_gram844_run0Rows.map Grid.ofRows
private theorem box12112_28_gram844_run0_eq : (box12112_28_gram840_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram844_run0 := by decide +kernel

private theorem box12112_28_gram844_run : box12112_28_gram840_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram844_run0 :=
  box12112_28_gram844_run0_eq

def box12112_28_gram844 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram844_checked : box12112_28_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram840_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram844_run (by decide +kernel)

def box12112_28_gram840 : Tree 12 := .split 0 0x0 2 3 (40212642691040) box12112_28_gram841 box12112_28_gram844
private theorem box12112_28_gram840_checked : box12112_28_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram839_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram840_run box12112_28_gram840_left_eq box12112_28_gram840_right_eq box12112_28_gram841_checked box12112_28_gram844_checked

private def box12112_28_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram839_right.bind (run row12112Orientation.signs 32 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563b26376b2b372b36280323280728572837563b26376b2b36280323280728572837563b26365328032328080323280b387b873b372763280323280728380323280))).map Grid.toRows)
private def box12112_28_gram845_run0 : Option (Grid 12) := box12112_28_gram845_run0Rows.map Grid.ofRows
private theorem box12112_28_gram845_run0_eq : (box12112_28_gram839_right.bind (run row12112Orientation.signs 32 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563b26376b2b372b36280323280728572837563b26376b2b36280323280728572837563b26365328032328080323280b387b873b372763280323280728380323280)) = box12112_28_gram845_run0 := by decide +kernel

private def box12112_28_gram845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram845_run0.bind (run row12112Orientation.signs 32 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563))).map Grid.toRows)
private def box12112_28_gram845_run32 : Option (Grid 12) := box12112_28_gram845_run32Rows.map Grid.ofRows
private theorem box12112_28_gram845_run32_eq : (box12112_28_gram845_run0.bind (run row12112Orientation.signs 32 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563)) = box12112_28_gram845_run32 := by decide +kernel

private def box12112_28_gram845_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram845_run32.bind (run row12112Orientation.signs 23 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b3626532))).map Grid.toRows)
private def box12112_28_gram845_run64 : Option (Grid 12) := box12112_28_gram845_run64Rows.map Grid.ofRows
private theorem box12112_28_gram845_run64_eq : (box12112_28_gram845_run32.bind (run row12112Orientation.signs 23 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b3626532)) = box12112_28_gram845_run64 := by decide +kernel

private theorem box12112_28_gram845_run : box12112_28_gram839_right.bind (run row12112Orientation.signs 87 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563b26376b2b372b36280323280728572837563b26376b2b36280323280728572837563b26365328032328080323280b387b873b372763280323280728380323280) = box12112_28_gram845_run64 :=
  run_from_eq row12112Orientation.signs 32 55 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563b26376b2b372b36280323280728572837563b26376b2b36280323280728572837563b26365328032328080323280b387b873b372763280323280728380323280 box12112_28_gram845_run0_eq (run_from_eq row12112Orientation.signs 32 23 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563 box12112_28_gram845_run32_eq (box12112_28_gram845_run64_eq))

private def box12112_28_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram845_run64 0 0 2 3 (40212642691040) false).map Grid.toRows)
private def box12112_28_gram845_left : Option (Grid 12) := box12112_28_gram845_leftRows.map Grid.ofRows
private theorem box12112_28_gram845_left_eq : splitChild? row12112Orientation.signs box12112_28_gram845_run64 0 0 2 3 (40212642691040) false = box12112_28_gram845_left := by decide +kernel

private def box12112_28_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram845_run64 0 0 2 3 (40212642691040) true).map Grid.toRows)
private def box12112_28_gram845_right : Option (Grid 12) := box12112_28_gram845_rightRows.map Grid.ofRows
private theorem box12112_28_gram845_right_eq : splitChild? row12112Orientation.signs box12112_28_gram845_run64 0 0 2 3 (40212642691040) true = box12112_28_gram845_right := by decide +kernel

private def box12112_28_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram845_left.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b36265325120a3b75386a8b572857283b8738673b5637563b263506376b25382b372b3628632763265328132613260322130))).map Grid.toRows)
private def box12112_28_gram846_run0 : Option (Grid 12) := box12112_28_gram846_run0Rows.map Grid.ofRows
private theorem box12112_28_gram846_run0_eq : (box12112_28_gram845_left.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b36265325120a3b75386a8b572857283b8738673b5637563b263506376b25382b372b3628632763265328132613260322130)) = box12112_28_gram846_run0 := by decide +kernel

private def box12112_28_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram846_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3))).map Grid.toRows)
private def box12112_28_gram846_run32 : Option (Grid 12) := box12112_28_gram846_run32Rows.map Grid.ofRows
private theorem box12112_28_gram846_run32_eq : (box12112_28_gram846_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3)) = box12112_28_gram846_run32 := by decide +kernel

private def box12112_28_gram846_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram846_run32.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba))).map Grid.toRows)
private def box12112_28_gram846_run64 : Option (Grid 12) := box12112_28_gram846_run64Rows.map Grid.ofRows
private theorem box12112_28_gram846_run64_eq : (box12112_28_gram846_run32.bind (run row12112Orientation.signs 32 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba)) = box12112_28_gram846_run64 := by decide +kernel

private def box12112_28_gram846_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram846_run64.bind (run row12112Orientation.signs 7 0xb1a4a154b4a354a343b2b372a352))).map Grid.toRows)
private def box12112_28_gram846_run96 : Option (Grid 12) := box12112_28_gram846_run96Rows.map Grid.ofRows
private theorem box12112_28_gram846_run96_eq : (box12112_28_gram846_run64.bind (run row12112Orientation.signs 7 0xb1a4a154b4a354a343b2b372a352)) = box12112_28_gram846_run96 := by decide +kernel

private theorem box12112_28_gram846_run : box12112_28_gram845_left.bind (run row12112Orientation.signs 103 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b36265325120a3b75386a8b572857283b8738673b5637563b263506376b25382b372b3628632763265328132613260322130) = box12112_28_gram846_run96 :=
  run_from_eq row12112Orientation.signs 32 71 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b36265325120a3b75386a8b572857283b8738673b5637563b263506376b25382b372b3628632763265328132613260322130 box12112_28_gram846_run0_eq (run_from_eq row12112Orientation.signs 32 39 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3 box12112_28_gram846_run32_eq (run_from_eq row12112Orientation.signs 32 7 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba box12112_28_gram846_run64_eq (box12112_28_gram846_run96_eq)))

def box12112_28_gram846 : Tree 12 := .close 103 0xb1a4a154b4a354a343b2b372a352b432b13254a142a14251a321432142802130431051ba53b8a2b832b642a57285a865a165b87386738273b5637563b263a25361532153b3726532b132405154ba51baa6b8a3b853b8a2b8a8b5728576b382b372b3b583b183b873b5637563b2635163b372b362a6326532b132a1325132a3b853b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b36265325120a3b75386a8b572857283b8738673b5637563b263506376b25382b372b3628632763265328132613260322130
private theorem box12112_28_gram846_checked : box12112_28_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram845_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram846_run (by decide +kernel)

private def box12112_28_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram845_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram847_run0 : Option (Grid 12) := box12112_28_gram847_run0Rows.map Grid.ofRows
private theorem box12112_28_gram847_run0_eq : (box12112_28_gram845_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram847_run0 := by decide +kernel

private theorem box12112_28_gram847_run : box12112_28_gram845_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram847_run0 :=
  box12112_28_gram847_run0_eq

def box12112_28_gram847 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram847_checked : box12112_28_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram845_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram847_run (by decide +kernel)

def box12112_28_gram845 : Tree 12 := .split 87 0x728572837563b26376b2b372b3623280728572837563b26376b2b372b36272857563b263a7b276b2b372b362653280323280728572837563b26376b2b372b36280323280728572837563b26376b2b372b362653280323280728572837563b26376b2b372b3628032328072857563b26376b2b372b36280323280728572837563b26376b2b36280323280728572837563b26365328032328080323280b387b873b372763280323280728380323280 2 3 (40212642691040) box12112_28_gram846 box12112_28_gram847
private theorem box12112_28_gram845_checked : box12112_28_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram839_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram845_run box12112_28_gram845_left_eq box12112_28_gram845_right_eq box12112_28_gram846_checked box12112_28_gram847_checked

def box12112_28_gram839 : Tree 12 := .split 1 0x5082 3 6 (79764736570182) box12112_28_gram840 box12112_28_gram845
private theorem box12112_28_gram839_checked : box12112_28_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram837_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram839_run box12112_28_gram839_left_eq box12112_28_gram839_right_eq box12112_28_gram840_checked box12112_28_gram845_checked

def box12112_28_gram837 : Tree 12 := .split 1 0xb173 2 8 (-186598911097748) box12112_28_gram838 box12112_28_gram839
private theorem box12112_28_gram837_checked : box12112_28_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram836_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram837_run box12112_28_gram837_left_eq box12112_28_gram837_right_eq box12112_28_gram838_checked box12112_28_gram839_checked

private theorem box12112_28_gram848_run : box12112_28_gram836_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram836_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram836_right

private def box12112_28_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram836_right 0 0 2 8 (-186598911097748) false).map Grid.toRows)
private def box12112_28_gram848_left : Option (Grid 12) := box12112_28_gram848_leftRows.map Grid.ofRows
private theorem box12112_28_gram848_left_eq : splitChild? row12112Orientation.signs box12112_28_gram836_right 0 0 2 8 (-186598911097748) false = box12112_28_gram848_left := by decide +kernel

private def box12112_28_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram836_right 0 0 2 8 (-186598911097748) true).map Grid.toRows)
private def box12112_28_gram848_right : Option (Grid 12) := box12112_28_gram848_rightRows.map Grid.ofRows
private theorem box12112_28_gram848_right_eq : splitChild? row12112Orientation.signs box12112_28_gram836_right 0 0 2 8 (-186598911097748) true = box12112_28_gram848_right := by decide +kernel

private def box12112_28_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram848_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram849_run0 : Option (Grid 12) := box12112_28_gram849_run0Rows.map Grid.ofRows
private theorem box12112_28_gram849_run0_eq : (box12112_28_gram848_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram849_run0 := by decide +kernel

private theorem box12112_28_gram849_run : box12112_28_gram848_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram849_run0 :=
  box12112_28_gram849_run0_eq

def box12112_28_gram849 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram849_checked : box12112_28_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram848_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram849_run (by decide +kernel)

private def box12112_28_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram848_right.bind (run row12112Orientation.signs 32 0xb387b873b3623280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b3628032328080323280b26380323280))).map Grid.toRows)
private def box12112_28_gram850_run0 : Option (Grid 12) := box12112_28_gram850_run0Rows.map Grid.ofRows
private theorem box12112_28_gram850_run0_eq : (box12112_28_gram848_right.bind (run row12112Orientation.signs 32 0xb387b873b3623280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b3628032328080323280b26380323280)) = box12112_28_gram850_run0 := by decide +kernel

private def box12112_28_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram850_run0.bind (run row12112Orientation.signs 12 0xb387b873b3623280b387b873b263b36280323280b387b873))).map Grid.toRows)
private def box12112_28_gram850_run32 : Option (Grid 12) := box12112_28_gram850_run32Rows.map Grid.ofRows
private theorem box12112_28_gram850_run32_eq : (box12112_28_gram850_run0.bind (run row12112Orientation.signs 12 0xb387b873b3623280b387b873b263b36280323280b387b873)) = box12112_28_gram850_run32 := by decide +kernel

private theorem box12112_28_gram850_run : box12112_28_gram848_right.bind (run row12112Orientation.signs 44 0xb387b873b3623280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b3628032328080323280b26380323280) = box12112_28_gram850_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb387b873b3623280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b3628032328080323280b26380323280 box12112_28_gram850_run0_eq (box12112_28_gram850_run32_eq)

private def box12112_28_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram850_run32 0 0 3 6 (103288366973610) false).map Grid.toRows)
private def box12112_28_gram850_left : Option (Grid 12) := box12112_28_gram850_leftRows.map Grid.ofRows
private theorem box12112_28_gram850_left_eq : splitChild? row12112Orientation.signs box12112_28_gram850_run32 0 0 3 6 (103288366973610) false = box12112_28_gram850_left := by decide +kernel

private def box12112_28_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram850_run32 0 0 3 6 (103288366973610) true).map Grid.toRows)
private def box12112_28_gram850_right : Option (Grid 12) := box12112_28_gram850_rightRows.map Grid.ofRows
private theorem box12112_28_gram850_right_eq : splitChild? row12112Orientation.signs box12112_28_gram850_run32 0 0 3 6 (103288366973610) true = box12112_28_gram850_right := by decide +kernel

private def box12112_28_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram850_left.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b3628032328072857563b26376b2b362653280327283b263))).map Grid.toRows)
private def box12112_28_gram851_run0 : Option (Grid 12) := box12112_28_gram851_run0Rows.map Grid.ofRows
private theorem box12112_28_gram851_run0_eq : (box12112_28_gram850_left.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b3628032328072857563b26376b2b362653280327283b263)) = box12112_28_gram851_run0 := by decide +kernel

private def box12112_28_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram851_run0.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b8))).map Grid.toRows)
private def box12112_28_gram851_run32 : Option (Grid 12) := box12112_28_gram851_run32Rows.map Grid.ofRows
private theorem box12112_28_gram851_run32_eq : (box12112_28_gram851_run0.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b8)) = box12112_28_gram851_run32 := by decide +kernel

private def box12112_28_gram851_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram851_run32.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b263))).map Grid.toRows)
private def box12112_28_gram851_run64 : Option (Grid 12) := box12112_28_gram851_run64Rows.map Grid.ofRows
private theorem box12112_28_gram851_run64_eq : (box12112_28_gram851_run32.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b263)) = box12112_28_gram851_run64 := by decide +kernel

private def box12112_28_gram851_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram851_run64.bind (run row12112Orientation.signs 8 0x53b87285b873b5637563b26376b2b372))).map Grid.toRows)
private def box12112_28_gram851_run96 : Option (Grid 12) := box12112_28_gram851_run96Rows.map Grid.ofRows
private theorem box12112_28_gram851_run96_eq : (box12112_28_gram851_run64.bind (run row12112Orientation.signs 8 0x53b87285b873b5637563b26376b2b372)) = box12112_28_gram851_run96 := by decide +kernel

private theorem box12112_28_gram851_run : box12112_28_gram850_left.bind (run row12112Orientation.signs 104 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b3628032328072857563b26376b2b362653280327283b263) = box12112_28_gram851_run96 :=
  run_from_eq row12112Orientation.signs 32 72 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b3628032328072857563b26376b2b362653280327283b263 box12112_28_gram851_run0_eq (run_from_eq row12112Orientation.signs 32 40 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b8 box12112_28_gram851_run32_eq (run_from_eq row12112Orientation.signs 32 8 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b263 box12112_28_gram851_run64_eq (box12112_28_gram851_run96_eq)))

private def box12112_28_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram851_run96 0 0 2 3 (40212642691040) false).map Grid.toRows)
private def box12112_28_gram851_left : Option (Grid 12) := box12112_28_gram851_leftRows.map Grid.ofRows
private theorem box12112_28_gram851_left_eq : splitChild? row12112Orientation.signs box12112_28_gram851_run96 0 0 2 3 (40212642691040) false = box12112_28_gram851_left := by decide +kernel

private def box12112_28_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram851_run96 0 0 2 3 (40212642691040) true).map Grid.toRows)
private def box12112_28_gram851_right : Option (Grid 12) := box12112_28_gram851_rightRows.map Grid.ofRows
private theorem box12112_28_gram851_right_eq : splitChild? row12112Orientation.signs box12112_28_gram851_run96 0 0 2 3 (40212642691040) true = box12112_28_gram851_right := by decide +kernel

private def box12112_28_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram851_left.bind (run row12112Orientation.signs 10 0x32b6b28582b3b583b873b563b263b372b3626532))).map Grid.toRows)
private def box12112_28_gram852_run0 : Option (Grid 12) := box12112_28_gram852_run0Rows.map Grid.ofRows
private theorem box12112_28_gram852_run0_eq : (box12112_28_gram851_left.bind (run row12112Orientation.signs 10 0x32b6b28582b3b583b873b563b263b372b3626532)) = box12112_28_gram852_run0 := by decide +kernel

private theorem box12112_28_gram852_run : box12112_28_gram851_left.bind (run row12112Orientation.signs 10 0x32b6b28582b3b583b873b563b263b372b3626532) = box12112_28_gram852_run0 :=
  box12112_28_gram852_run0_eq

def box12112_28_gram852 : Tree 12 := .close 10 0x32b6b28582b3b583b873b563b263b372b3626532
private theorem box12112_28_gram852_checked : box12112_28_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram851_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram852_run (by decide +kernel)

private def box12112_28_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram851_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram853_run0 : Option (Grid 12) := box12112_28_gram853_run0Rows.map Grid.ofRows
private theorem box12112_28_gram853_run0_eq : (box12112_28_gram851_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram853_run0 := by decide +kernel

private theorem box12112_28_gram853_run : box12112_28_gram851_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram853_run0 :=
  box12112_28_gram853_run0_eq

def box12112_28_gram853 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram853_checked : box12112_28_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram851_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram853_run (by decide +kernel)

def box12112_28_gram851 : Tree 12 := .split 104 0x53b87285b873b5637563b26376b2b372b3626532328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b36265328032328053b872857283b873b5637563b26376b2b372b36265328032328053b87285b873b5637563b26376b2b372b3628032328072857563b26376b2b362653280327283b263 2 3 (40212642691040) box12112_28_gram852 box12112_28_gram853
private theorem box12112_28_gram851_checked : box12112_28_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram850_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram851_run box12112_28_gram851_left_eq box12112_28_gram851_right_eq box12112_28_gram852_checked box12112_28_gram853_checked

private def box12112_28_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram850_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_28_gram854_run0 : Option (Grid 12) := box12112_28_gram854_run0Rows.map Grid.ofRows
private theorem box12112_28_gram854_run0_eq : (box12112_28_gram850_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_28_gram854_run0 := by decide +kernel

private theorem box12112_28_gram854_run : box12112_28_gram850_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_28_gram854_run0 :=
  box12112_28_gram854_run0_eq

def box12112_28_gram854 : Tree 12 := .close 2 0x803232b6
private theorem box12112_28_gram854_checked : box12112_28_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram850_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram854_run (by decide +kernel)

def box12112_28_gram850 : Tree 12 := .split 44 0xb387b873b3623280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b263b36280323280b387b873b3628032328080323280b26380323280 3 6 (103288366973610) box12112_28_gram851 box12112_28_gram854
private theorem box12112_28_gram850_checked : box12112_28_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram848_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram850_run box12112_28_gram850_left_eq box12112_28_gram850_right_eq box12112_28_gram851_checked box12112_28_gram854_checked

def box12112_28_gram848 : Tree 12 := .split 0 0x0 2 8 (-186598911097748) box12112_28_gram849 box12112_28_gram850
private theorem box12112_28_gram848_checked : box12112_28_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram836_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram848_run box12112_28_gram848_left_eq box12112_28_gram848_right_eq box12112_28_gram849_checked box12112_28_gram850_checked

def box12112_28_gram836 : Tree 12 := .split 2 0x65828652 3 6 (91526551771896) box12112_28_gram837 box12112_28_gram848
theorem box12112_28_gram836_checked : box12112_28_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram835_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram836_run box12112_28_gram836_left_eq box12112_28_gram836_right_eq box12112_28_gram837_checked box12112_28_gram848_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
