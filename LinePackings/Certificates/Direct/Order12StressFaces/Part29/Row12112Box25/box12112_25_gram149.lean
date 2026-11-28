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
private theorem box12112_25_gram149_run : box12112_25_gram119_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram119_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram119_right

private def box12112_25_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram119_right 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram149_left : Option (Grid 12) := box12112_25_gram149_leftRows.map Grid.ofRows
private theorem box12112_25_gram149_left_eq : splitChild? row12112Orientation.signs box12112_25_gram119_right 0 0 2 3 (39795909543796) false = box12112_25_gram149_left := by decide +kernel

private def box12112_25_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram119_right 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram149_right : Option (Grid 12) := box12112_25_gram149_rightRows.map Grid.ofRows
private theorem box12112_25_gram149_right_eq : splitChild? row12112Orientation.signs box12112_25_gram119_right 0 0 2 3 (39795909543796) true = box12112_25_gram149_right := by decide +kernel

private def box12112_25_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130))).map Grid.toRows)
private def box12112_25_gram150_run0 : Option (Grid 12) := box12112_25_gram150_run0Rows.map Grid.ofRows
private theorem box12112_25_gram150_run0_eq : (box12112_25_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130)) = box12112_25_gram150_run0 := by decide +kernel

private theorem box12112_25_gram150_run : box12112_25_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130) = box12112_25_gram150_run0 :=
  box12112_25_gram150_run0_eq

private def box12112_25_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram150_run0 0 0 3 6 (-39348759127148) false).map Grid.toRows)
private def box12112_25_gram150_left : Option (Grid 12) := box12112_25_gram150_leftRows.map Grid.ofRows
private theorem box12112_25_gram150_left_eq : splitChild? row12112Orientation.signs box12112_25_gram150_run0 0 0 3 6 (-39348759127148) false = box12112_25_gram150_left := by decide +kernel

private def box12112_25_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram150_run0 0 0 3 6 (-39348759127148) true).map Grid.toRows)
private def box12112_25_gram150_right : Option (Grid 12) := box12112_25_gram150_rightRows.map Grid.ofRows
private theorem box12112_25_gram150_right_eq : splitChild? row12112Orientation.signs box12112_25_gram150_run0 0 0 3 6 (-39348759127148) true = box12112_25_gram150_right := by decide +kernel

private def box12112_25_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram150_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b276b165768386326132))).map Grid.toRows)
private def box12112_25_gram151_run0 : Option (Grid 12) := box12112_25_gram151_run0Rows.map Grid.ofRows
private theorem box12112_25_gram151_run0_eq : (box12112_25_gram150_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b276b165768386326132)) = box12112_25_gram151_run0 := by decide +kernel

private theorem box12112_25_gram151_run : box12112_25_gram150_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b276b165768386326132) = box12112_25_gram151_run0 :=
  box12112_25_gram151_run0_eq

private def box12112_25_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram151_run0 0 0 2 8 (-128733591652202) false).map Grid.toRows)
private def box12112_25_gram151_left : Option (Grid 12) := box12112_25_gram151_leftRows.map Grid.ofRows
private theorem box12112_25_gram151_left_eq : splitChild? row12112Orientation.signs box12112_25_gram151_run0 0 0 2 8 (-128733591652202) false = box12112_25_gram151_left := by decide +kernel

private def box12112_25_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram151_run0 0 0 2 8 (-128733591652202) true).map Grid.toRows)
private def box12112_25_gram151_right : Option (Grid 12) := box12112_25_gram151_rightRows.map Grid.ofRows
private theorem box12112_25_gram151_right_eq : splitChild? row12112Orientation.signs box12112_25_gram151_run0 0 0 2 8 (-128733591652202) true = box12112_25_gram151_right := by decide +kernel

private def box12112_25_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram151_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b873b863b5638163516386926582a182b972b3729172b962b532b132513253869286a8b5a28592858693b873b8639563b263816386926582b3729362b5329286928586939563b2638692b3729362928692859563b26386929582b372b2639263936592839582b372936265329286728353828632))).map Grid.toRows)
private def box12112_25_gram152_run0 : Option (Grid 12) := box12112_25_gram152_run0Rows.map Grid.ofRows
private theorem box12112_25_gram152_run0_eq : (box12112_25_gram151_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b873b863b5638163516386926582a182b972b3729172b962b532b132513253869286a8b5a28592858693b873b8639563b263816386926582b3729362b5329286928586939563b2638692b3729362928692859563b26386929582b372b2639263936592839582b372936265329286728353828632)) = box12112_25_gram152_run0 := by decide +kernel

private def box12112_25_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram152_run0.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b194a194b873b863b5638163516386926582a182b972b3729172b962b532b132513253869286a8b5a28592858693b873b8639563b2638163))).map Grid.toRows)
private def box12112_25_gram152_run32 : Option (Grid 12) := box12112_25_gram152_run32Rows.map Grid.ofRows
private theorem box12112_25_gram152_run32_eq : (box12112_25_gram152_run0.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b194a194b873b863b5638163516386926582a182b972b3729172b962b532b132513253869286a8b5a28592858693b873b8639563b2638163)) = box12112_25_gram152_run32 := by decide +kernel

private theorem box12112_25_gram152_run : box12112_25_gram151_left.bind (run row12112Orientation.signs 63 0x51baa1b8a8b5b194a194b873b863b5638163516386926582a182b972b3729172b962b532b132513253869286a8b5a28592858693b873b8639563b263816386926582b3729362b5329286928586939563b2638692b3729362928692859563b26386929582b372b2639263936592839582b372936265329286728353828632) = box12112_25_gram152_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x51baa1b8a8b5b194a194b873b863b5638163516386926582a182b972b3729172b962b532b132513253869286a8b5a28592858693b873b8639563b263816386926582b3729362b5329286928586939563b2638692b3729362928692859563b26386929582b372b2639263936592839582b372936265329286728353828632 box12112_25_gram152_run0_eq (box12112_25_gram152_run32_eq)

def box12112_25_gram152 : Tree 12 := .close 63 0x51baa1b8a8b5b194a194b873b863b5638163516386926582a182b972b3729172b962b532b132513253869286a8b5a28592858693b873b8639563b263816386926582b3729362b5329286928586939563b2638692b3729362928692859563b26386929582b372b2639263936592839582b372936265329286728353828632
private theorem box12112_25_gram152_checked : box12112_25_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram152_run (by decide +kernel)

private def box12112_25_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram151_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a285a2b3b873b263b372b532b432425140314310a3b8a3b75496a8b5a7b5b8739563b263b37295629362b832b53240319283b2635163b372936275326532438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_25_gram153_run0 : Option (Grid 12) := box12112_25_gram153_run0Rows.map Grid.ofRows
private theorem box12112_25_gram153_run0_eq : (box12112_25_gram151_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a285a2b3b873b263b372b532b432425140314310a3b8a3b75496a8b5a7b5b8739563b263b37295629362b832b53240319283b2635163b372936275326532438192867283b2635382b37286328132)) = box12112_25_gram153_run0 := by decide +kernel

private def box12112_25_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram153_run0.bind (run row12112Orientation.signs 25 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a285a2b3b873b263b372b532b432))).map Grid.toRows)
private def box12112_25_gram153_run32 : Option (Grid 12) := box12112_25_gram153_run32Rows.map Grid.ofRows
private theorem box12112_25_gram153_run32_eq : (box12112_25_gram153_run0.bind (run row12112Orientation.signs 25 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a285a2b3b873b263b372b532b432)) = box12112_25_gram153_run32 := by decide +kernel

private theorem box12112_25_gram153_run : box12112_25_gram151_right.bind (run row12112Orientation.signs 57 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a285a2b3b873b263b372b532b432425140314310a3b8a3b75496a8b5a7b5b8739563b263b37295629362b832b53240319283b2635163b372936275326532438192867283b2635382b37286328132) = box12112_25_gram153_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a285a2b3b873b263b372b532b432425140314310a3b8a3b75496a8b5a7b5b8739563b263b37295629362b832b53240319283b2635163b372936275326532438192867283b2635382b37286328132 box12112_25_gram153_run0_eq (box12112_25_gram153_run32_eq)

def box12112_25_gram153 : Tree 12 := .close 57 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a285a2b3b873b263b372b532b432425140314310a3b8a3b75496a8b5a7b5b8739563b263b37295629362b832b53240319283b2635163b372936275326532438192867283b2635382b37286328132
private theorem box12112_25_gram153_checked : box12112_25_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram153_run (by decide +kernel)

def box12112_25_gram151 : Tree 12 := .split 9 0xb263b372b263b372b276b165768386326132 2 8 (-128733591652202) box12112_25_gram152 box12112_25_gram153
private theorem box12112_25_gram151_checked : box12112_25_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram151_run box12112_25_gram151_left_eq box12112_25_gram151_right_eq box12112_25_gram152_checked box12112_25_gram153_checked

private def box12112_25_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram150_right.bind (run row12112Orientation.signs 8 0xb263b37293629286b276b16576838632))).map Grid.toRows)
private def box12112_25_gram154_run0 : Option (Grid 12) := box12112_25_gram154_run0Rows.map Grid.ofRows
private theorem box12112_25_gram154_run0_eq : (box12112_25_gram150_right.bind (run row12112Orientation.signs 8 0xb263b37293629286b276b16576838632)) = box12112_25_gram154_run0 := by decide +kernel

private theorem box12112_25_gram154_run : box12112_25_gram150_right.bind (run row12112Orientation.signs 8 0xb263b37293629286b276b16576838632) = box12112_25_gram154_run0 :=
  box12112_25_gram154_run0_eq

private def box12112_25_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram154_run0 0 0 2 8 (-128733591652202) false).map Grid.toRows)
private def box12112_25_gram154_left : Option (Grid 12) := box12112_25_gram154_leftRows.map Grid.ofRows
private theorem box12112_25_gram154_left_eq : splitChild? row12112Orientation.signs box12112_25_gram154_run0 0 0 2 8 (-128733591652202) false = box12112_25_gram154_left := by decide +kernel

private def box12112_25_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram154_run0 0 0 2 8 (-128733591652202) true).map Grid.toRows)
private def box12112_25_gram154_right : Option (Grid 12) := box12112_25_gram154_rightRows.map Grid.ofRows
private theorem box12112_25_gram154_right_eq : splitChild? row12112Orientation.signs box12112_25_gram154_run0 0 0 2 8 (-128733591652202) true = box12112_25_gram154_right := by decide +kernel

private def box12112_25_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram154_left.bind (run row12112Orientation.signs 21 0xa253a3b5b532b263b372a385b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632))).map Grid.toRows)
private def box12112_25_gram155_run0 : Option (Grid 12) := box12112_25_gram155_run0Rows.map Grid.ofRows
private theorem box12112_25_gram155_run0_eq : (box12112_25_gram154_left.bind (run row12112Orientation.signs 21 0xa253a3b5b532b263b372a385b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632)) = box12112_25_gram155_run0 := by decide +kernel

private theorem box12112_25_gram155_run : box12112_25_gram154_left.bind (run row12112Orientation.signs 21 0xa253a3b5b532b263b372a385b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632) = box12112_25_gram155_run0 :=
  box12112_25_gram155_run0_eq

private def box12112_25_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram155_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram155_left : Option (Grid 12) := box12112_25_gram155_leftRows.map Grid.ofRows
private theorem box12112_25_gram155_left_eq : splitChild? row12112Orientation.signs box12112_25_gram155_run0 0 0 2 3 (33465446947437) false = box12112_25_gram155_left := by decide +kernel

private def box12112_25_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram155_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram155_right : Option (Grid 12) := box12112_25_gram155_rightRows.map Grid.ofRows
private theorem box12112_25_gram155_right_eq : splitChild? row12112Orientation.signs box12112_25_gram155_run0 0 0 2 3 (33465446947437) true = box12112_25_gram155_right := by decide +kernel

private def box12112_25_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram155_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5a152b832b532b132813251322130))).map Grid.toRows)
private def box12112_25_gram156_run0 : Option (Grid 12) := box12112_25_gram156_run0Rows.map Grid.ofRows
private theorem box12112_25_gram156_run0_eq : (box12112_25_gram155_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5a152b832b532b132813251322130)) = box12112_25_gram156_run0 := by decide +kernel

private theorem box12112_25_gram156_run : box12112_25_gram155_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5a152b832b532b132813251322130) = box12112_25_gram156_run0 :=
  box12112_25_gram156_run0_eq

def box12112_25_gram156 : Tree 12 := .close 10 0x51baa1b8a8b5a152b832b532b132813251322130
private theorem box12112_25_gram156_checked : box12112_25_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram156_run (by decide +kernel)

private def box12112_25_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram155_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130))).map Grid.toRows)
private def box12112_25_gram157_run0 : Option (Grid 12) := box12112_25_gram157_run0Rows.map Grid.ofRows
private theorem box12112_25_gram157_run0_eq : (box12112_25_gram155_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130)) = box12112_25_gram157_run0 := by decide +kernel

private theorem box12112_25_gram157_run : box12112_25_gram155_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130) = box12112_25_gram157_run0 :=
  box12112_25_gram157_run0_eq

def box12112_25_gram157 : Tree 12 := .close 8 0xb1a5a1949182a152b132813251322130
private theorem box12112_25_gram157_checked : box12112_25_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram157_run (by decide +kernel)

def box12112_25_gram155 : Tree 12 := .split 21 0xa253a3b5b532b263b372a385b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632 2 3 (33465446947437) box12112_25_gram156 box12112_25_gram157
private theorem box12112_25_gram155_checked : box12112_25_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram155_run box12112_25_gram155_left_eq box12112_25_gram155_right_eq box12112_25_gram156_checked box12112_25_gram157_checked

private def box12112_25_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram154_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5b873b263b372b832b5324031a285b263b372513243814298a8b592837283b873b563b26365825382b372b83286328132))).map Grid.toRows)
private def box12112_25_gram158_run0 : Option (Grid 12) := box12112_25_gram158_run0Rows.map Grid.ofRows
private theorem box12112_25_gram158_run0_eq : (box12112_25_gram154_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5b873b263b372b832b5324031a285b263b372513243814298a8b592837283b873b563b26365825382b372b83286328132)) = box12112_25_gram158_run0 := by decide +kernel

private def box12112_25_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram158_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a8b5b1a4))).map Grid.toRows)
private def box12112_25_gram158_run32 : Option (Grid 12) := box12112_25_gram158_run32Rows.map Grid.ofRows
private theorem box12112_25_gram158_run32_eq : (box12112_25_gram158_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a8b5b1a4)) = box12112_25_gram158_run32 := by decide +kernel

private theorem box12112_25_gram158_run : box12112_25_gram154_right.bind (run row12112Orientation.signs 36 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5b873b263b372b832b5324031a285b263b372513243814298a8b592837283b873b563b26365825382b372b83286328132) = box12112_25_gram158_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5b873b263b372b832b5324031a285b263b372513243814298a8b592837283b873b563b26365825382b372b83286328132 box12112_25_gram158_run0_eq (box12112_25_gram158_run32_eq)

def box12112_25_gram158 : Tree 12 := .close 36 0x51baa1b8a8b5b1a4b873a182b532b432b1324310b387a8b5b873b263b372b832b5324031a285b263b372513243814298a8b592837283b873b563b26365825382b372b83286328132
private theorem box12112_25_gram158_checked : box12112_25_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram158_run (by decide +kernel)

def box12112_25_gram154 : Tree 12 := .split 8 0xb263b37293629286b276b16576838632 2 8 (-128733591652202) box12112_25_gram155 box12112_25_gram158
private theorem box12112_25_gram154_checked : box12112_25_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram150_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram154_run box12112_25_gram154_left_eq box12112_25_gram154_right_eq box12112_25_gram155_checked box12112_25_gram158_checked

def box12112_25_gram150 : Tree 12 := .split 7 0x4210728381638652653261322130 3 6 (-39348759127148) box12112_25_gram151 box12112_25_gram154
private theorem box12112_25_gram150_checked : box12112_25_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram150_run box12112_25_gram150_left_eq box12112_25_gram150_right_eq box12112_25_gram151_checked box12112_25_gram154_checked

private def box12112_25_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram149_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_25_gram159_run0 : Option (Grid 12) := box12112_25_gram159_run0Rows.map Grid.ofRows
private theorem box12112_25_gram159_run0_eq : (box12112_25_gram149_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_25_gram159_run0 := by decide +kernel

private theorem box12112_25_gram159_run : box12112_25_gram149_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_25_gram159_run0 :=
  box12112_25_gram159_run0_eq

private def box12112_25_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram159_run0 0 0 3 6 (-39348759127148) false).map Grid.toRows)
private def box12112_25_gram159_left : Option (Grid 12) := box12112_25_gram159_leftRows.map Grid.ofRows
private theorem box12112_25_gram159_left_eq : splitChild? row12112Orientation.signs box12112_25_gram159_run0 0 0 3 6 (-39348759127148) false = box12112_25_gram159_left := by decide +kernel

private def box12112_25_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram159_run0 0 0 3 6 (-39348759127148) true).map Grid.toRows)
private def box12112_25_gram159_right : Option (Grid 12) := box12112_25_gram159_rightRows.map Grid.ofRows
private theorem box12112_25_gram159_right_eq : splitChild? row12112Orientation.signs box12112_25_gram159_run0 0 0 3 6 (-39348759127148) true = box12112_25_gram159_right := by decide +kernel

private def box12112_25_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram159_left.bind (run row12112Orientation.signs 6 0x927181638632867376326132))).map Grid.toRows)
private def box12112_25_gram160_run0 : Option (Grid 12) := box12112_25_gram160_run0Rows.map Grid.ofRows
private theorem box12112_25_gram160_run0_eq : (box12112_25_gram159_left.bind (run row12112Orientation.signs 6 0x927181638632867376326132)) = box12112_25_gram160_run0 := by decide +kernel

private theorem box12112_25_gram160_run : box12112_25_gram159_left.bind (run row12112Orientation.signs 6 0x927181638632867376326132) = box12112_25_gram160_run0 :=
  box12112_25_gram160_run0_eq

private def box12112_25_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram160_run0 0 0 2 8 (-128733591652202) false).map Grid.toRows)
private def box12112_25_gram160_left : Option (Grid 12) := box12112_25_gram160_leftRows.map Grid.ofRows
private theorem box12112_25_gram160_left_eq : splitChild? row12112Orientation.signs box12112_25_gram160_run0 0 0 2 8 (-128733591652202) false = box12112_25_gram160_left := by decide +kernel

private def box12112_25_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram160_run0 0 0 2 8 (-128733591652202) true).map Grid.toRows)
private def box12112_25_gram160_right : Option (Grid 12) := box12112_25_gram160_rightRows.map Grid.ofRows
private theorem box12112_25_gram160_right_eq : splitChild? row12112Orientation.signs box12112_25_gram160_run0 0 0 2 8 (-128733591652202) true = box12112_25_gram160_right := by decide +kernel

private def box12112_25_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram160_left.bind (run row12112Orientation.signs 16 0x9286928595638692956293629263936265329271928672835382918286328132))).map Grid.toRows)
private def box12112_25_gram161_run0 : Option (Grid 12) := box12112_25_gram161_run0Rows.map Grid.ofRows
private theorem box12112_25_gram161_run0_eq : (box12112_25_gram160_left.bind (run row12112Orientation.signs 16 0x9286928595638692956293629263936265329271928672835382918286328132)) = box12112_25_gram161_run0 := by decide +kernel

private theorem box12112_25_gram161_run : box12112_25_gram160_left.bind (run row12112Orientation.signs 16 0x9286928595638692956293629263936265329271928672835382918286328132) = box12112_25_gram161_run0 :=
  box12112_25_gram161_run0_eq

def box12112_25_gram161 : Tree 12 := .close 16 0x9286928595638692956293629263936265329271928672835382918286328132
private theorem box12112_25_gram161_checked : box12112_25_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram160_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram161_run (by decide +kernel)

private def box12112_25_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram160_right.bind (run row12112Orientation.signs 32 0x61b7b1a5a1947683b5638692a9826582b3729172b132513253989286a28592859563b26386929582b3729362a821b2639263b3729271a2519365a194b26395829182b3726532713251329286b276b16576837283538286328132))).map Grid.toRows)
private def box12112_25_gram162_run0 : Option (Grid 12) := box12112_25_gram162_run0Rows.map Grid.ofRows
private theorem box12112_25_gram162_run0_eq : (box12112_25_gram160_right.bind (run row12112Orientation.signs 32 0x61b7b1a5a1947683b5638692a9826582b3729172b132513253989286a28592859563b26386929582b3729362a821b2639263b3729271a2519365a194b26395829182b3726532713251329286b276b16576837283538286328132)) = box12112_25_gram162_run0 := by decide +kernel

private def box12112_25_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram162_run0.bind (run row12112Orientation.signs 13 0x61b7b1a5a1947683b5638692a9826582b3729172b13251325398))).map Grid.toRows)
private def box12112_25_gram162_run32 : Option (Grid 12) := box12112_25_gram162_run32Rows.map Grid.ofRows
private theorem box12112_25_gram162_run32_eq : (box12112_25_gram162_run0.bind (run row12112Orientation.signs 13 0x61b7b1a5a1947683b5638692a9826582b3729172b13251325398)) = box12112_25_gram162_run32 := by decide +kernel

private theorem box12112_25_gram162_run : box12112_25_gram160_right.bind (run row12112Orientation.signs 45 0x61b7b1a5a1947683b5638692a9826582b3729172b132513253989286a28592859563b26386929582b3729362a821b2639263b3729271a2519365a194b26395829182b3726532713251329286b276b16576837283538286328132) = box12112_25_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x61b7b1a5a1947683b5638692a9826582b3729172b132513253989286a28592859563b26386929582b3729362a821b2639263b3729271a2519365a194b26395829182b3726532713251329286b276b16576837283538286328132 box12112_25_gram162_run0_eq (box12112_25_gram162_run32_eq)

def box12112_25_gram162 : Tree 12 := .close 45 0x61b7b1a5a1947683b5638692a9826582b3729172b132513253989286a28592859563b26386929582b3729362a821b2639263b3729271a2519365a194b26395829182b3726532713251329286b276b16576837283538286328132
private theorem box12112_25_gram162_checked : box12112_25_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram162_run (by decide +kernel)

def box12112_25_gram160 : Tree 12 := .split 6 0x927181638632867376326132 2 8 (-128733591652202) box12112_25_gram161 box12112_25_gram162
private theorem box12112_25_gram160_checked : box12112_25_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram159_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram160_run box12112_25_gram160_left_eq box12112_25_gram160_right_eq box12112_25_gram161_checked box12112_25_gram162_checked

private def box12112_25_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram159_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132))).map Grid.toRows)
private def box12112_25_gram163_run0 : Option (Grid 12) := box12112_25_gram163_run0Rows.map Grid.ofRows
private theorem box12112_25_gram163_run0_eq : (box12112_25_gram159_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132)) = box12112_25_gram163_run0 := by decide +kernel

private theorem box12112_25_gram163_run : box12112_25_gram159_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132) = box12112_25_gram163_run0 :=
  box12112_25_gram163_run0_eq

private def box12112_25_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram163_run0 0 0 2 8 (-128733591652202) false).map Grid.toRows)
private def box12112_25_gram163_left : Option (Grid 12) := box12112_25_gram163_leftRows.map Grid.ofRows
private theorem box12112_25_gram163_left_eq : splitChild? row12112Orientation.signs box12112_25_gram163_run0 0 0 2 8 (-128733591652202) false = box12112_25_gram163_left := by decide +kernel

private def box12112_25_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram163_run0 0 0 2 8 (-128733591652202) true).map Grid.toRows)
private def box12112_25_gram163_right : Option (Grid 12) := box12112_25_gram163_rightRows.map Grid.ofRows
private theorem box12112_25_gram163_right_eq : splitChild? row12112Orientation.signs box12112_25_gram163_run0 0 0 2 8 (-128733591652202) true = box12112_25_gram163_right := by decide +kernel

private def box12112_25_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram163_left.bind (run row12112Orientation.signs 9 0x90719031a194917271327032928672838632))).map Grid.toRows)
private def box12112_25_gram164_run0 : Option (Grid 12) := box12112_25_gram164_run0Rows.map Grid.ofRows
private theorem box12112_25_gram164_run0_eq : (box12112_25_gram163_left.bind (run row12112Orientation.signs 9 0x90719031a194917271327032928672838632)) = box12112_25_gram164_run0 := by decide +kernel

private theorem box12112_25_gram164_run : box12112_25_gram163_left.bind (run row12112Orientation.signs 9 0x90719031a194917271327032928672838632) = box12112_25_gram164_run0 :=
  box12112_25_gram164_run0_eq

private def box12112_25_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram164_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram164_left : Option (Grid 12) := box12112_25_gram164_leftRows.map Grid.ofRows
private theorem box12112_25_gram164_left_eq : splitChild? row12112Orientation.signs box12112_25_gram164_run0 0 0 2 3 (46126372140155) false = box12112_25_gram164_left := by decide +kernel

private def box12112_25_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram164_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram164_right : Option (Grid 12) := box12112_25_gram164_rightRows.map Grid.ofRows
private theorem box12112_25_gram164_right_eq : splitChild? row12112Orientation.signs box12112_25_gram164_run0 0 0 2 3 (46126372140155) true = box12112_25_gram164_right := by decide +kernel

private def box12112_25_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram164_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b37265325132b27676837283538286322130))).map Grid.toRows)
private def box12112_25_gram165_run0 : Option (Grid 12) := box12112_25_gram165_run0Rows.map Grid.ofRows
private theorem box12112_25_gram165_run0_eq : (box12112_25_gram164_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b37265325132b27676837283538286322130)) = box12112_25_gram165_run0 := by decide +kernel

private theorem box12112_25_gram165_run : box12112_25_gram164_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b37265325132b27676837283538286322130) = box12112_25_gram165_run0 :=
  box12112_25_gram165_run0_eq

def box12112_25_gram165 : Tree 12 := .close 13 0x21b7b1a5b563b263b37265325132b27676837283538286322130
private theorem box12112_25_gram165_checked : box12112_25_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram164_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram165_run (by decide +kernel)

private def box12112_25_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram164_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130))).map Grid.toRows)
private def box12112_25_gram166_run0 : Option (Grid 12) := box12112_25_gram166_run0Rows.map Grid.ofRows
private theorem box12112_25_gram166_run0_eq : (box12112_25_gram164_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130)) = box12112_25_gram166_run0 := by decide +kernel

private theorem box12112_25_gram166_run : box12112_25_gram164_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130) = box12112_25_gram166_run0 :=
  box12112_25_gram166_run0_eq

def box12112_25_gram166 : Tree 12 := .close 17 0x84918461869061988196908690659183958293628632813261326032503292712130
private theorem box12112_25_gram166_checked : box12112_25_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram166_run (by decide +kernel)

def box12112_25_gram164 : Tree 12 := .split 9 0x90719031a194917271327032928672838632 2 3 (46126372140155) box12112_25_gram165 box12112_25_gram166
private theorem box12112_25_gram164_checked : box12112_25_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram164_run box12112_25_gram164_left_eq box12112_25_gram164_right_eq box12112_25_gram165_checked box12112_25_gram166_checked

private def box12112_25_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram163_right.bind (run row12112Orientation.signs 32 0xb1a5a182b132a25151baa8b5b1a5b873b563a182b372b132a8b5b873b863b563b263b372a251a194b2639182b372653251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_25_gram167_run0 : Option (Grid 12) := box12112_25_gram167_run0Rows.map Grid.ofRows
private theorem box12112_25_gram167_run0_eq : (box12112_25_gram163_right.bind (run row12112Orientation.signs 32 0xb1a5a182b132a25151baa8b5b1a5b873b563a182b372b132a8b5b873b863b563b263b372a251a194b2639182b372653251329286b27676837283538286328132)) = box12112_25_gram167_run0 := by decide +kernel

private theorem box12112_25_gram167_run : box12112_25_gram163_right.bind (run row12112Orientation.signs 32 0xb1a5a182b132a25151baa8b5b1a5b873b563a182b372b132a8b5b873b863b563b263b372a251a194b2639182b372653251329286b27676837283538286328132) = box12112_25_gram167_run0 :=
  box12112_25_gram167_run0_eq

def box12112_25_gram167 : Tree 12 := .close 32 0xb1a5a182b132a25151baa8b5b1a5b873b563a182b372b132a8b5b873b863b563b263b372a251a194b2639182b372653251329286b27676837283538286328132
private theorem box12112_25_gram167_checked : box12112_25_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram167_run (by decide +kernel)

def box12112_25_gram163 : Tree 12 := .split 5 0x8163b165865265326132 2 8 (-128733591652202) box12112_25_gram164 box12112_25_gram167
private theorem box12112_25_gram163_checked : box12112_25_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram163_run box12112_25_gram163_left_eq box12112_25_gram163_right_eq box12112_25_gram164_checked box12112_25_gram167_checked

def box12112_25_gram159 : Tree 12 := .split 2 0x72832130 3 6 (-39348759127148) box12112_25_gram160 box12112_25_gram163
private theorem box12112_25_gram159_checked : box12112_25_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram159_run box12112_25_gram159_left_eq box12112_25_gram159_right_eq box12112_25_gram160_checked box12112_25_gram163_checked

def box12112_25_gram149 : Tree 12 := .split 0 0x0 2 3 (39795909543796) box12112_25_gram150 box12112_25_gram159
theorem box12112_25_gram149_checked : box12112_25_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram149_run box12112_25_gram149_left_eq box12112_25_gram149_right_eq box12112_25_gram150_checked box12112_25_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
