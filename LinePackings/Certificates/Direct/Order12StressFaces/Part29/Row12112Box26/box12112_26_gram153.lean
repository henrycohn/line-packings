module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_26_gram153_run : box12112_26_gram121_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram121_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram121_right

private def box12112_26_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram121_right 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram153_left : Option (Grid 12) := box12112_26_gram153_leftRows.map Grid.ofRows
private theorem box12112_26_gram153_left_eq : splitChild? row12112Orientation.signs box12112_26_gram121_right 0 0 2 3 (40203911896087) false = box12112_26_gram153_left := by decide +kernel

private def box12112_26_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram121_right 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram153_right : Option (Grid 12) := box12112_26_gram153_rightRows.map Grid.ofRows
private theorem box12112_26_gram153_right_eq : splitChild? row12112Orientation.signs box12112_26_gram121_right 0 0 2 3 (40203911896087) true = box12112_26_gram153_right := by decide +kernel

private def box12112_26_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram153_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130))).map Grid.toRows)
private def box12112_26_gram154_run0 : Option (Grid 12) := box12112_26_gram154_run0Rows.map Grid.ofRows
private theorem box12112_26_gram154_run0_eq : (box12112_26_gram153_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130)) = box12112_26_gram154_run0 := by decide +kernel

private theorem box12112_26_gram154_run : box12112_26_gram153_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130) = box12112_26_gram154_run0 :=
  box12112_26_gram154_run0_eq

private def box12112_26_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram154_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram154_left : Option (Grid 12) := box12112_26_gram154_leftRows.map Grid.ofRows
private theorem box12112_26_gram154_left_eq : splitChild? row12112Orientation.signs box12112_26_gram154_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram154_left := by decide +kernel

private def box12112_26_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram154_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram154_right : Option (Grid 12) := box12112_26_gram154_rightRows.map Grid.ofRows
private theorem box12112_26_gram154_right_eq : splitChild? row12112Orientation.signs box12112_26_gram154_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram154_right := by decide +kernel

private def box12112_26_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram154_left.bind (run row12112Orientation.signs 5 0xb276b165768386326132))).map Grid.toRows)
private def box12112_26_gram155_run0 : Option (Grid 12) := box12112_26_gram155_run0Rows.map Grid.ofRows
private theorem box12112_26_gram155_run0_eq : (box12112_26_gram154_left.bind (run row12112Orientation.signs 5 0xb276b165768386326132)) = box12112_26_gram155_run0 := by decide +kernel

private theorem box12112_26_gram155_run : box12112_26_gram154_left.bind (run row12112Orientation.signs 5 0xb276b165768386326132) = box12112_26_gram155_run0 :=
  box12112_26_gram155_run0_eq

private def box12112_26_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram155_run0 0 0 2 8 (-128921639177442) false).map Grid.toRows)
private def box12112_26_gram155_left : Option (Grid 12) := box12112_26_gram155_leftRows.map Grid.ofRows
private theorem box12112_26_gram155_left_eq : splitChild? row12112Orientation.signs box12112_26_gram155_run0 0 0 2 8 (-128921639177442) false = box12112_26_gram155_left := by decide +kernel

private def box12112_26_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram155_run0 0 0 2 8 (-128921639177442) true).map Grid.toRows)
private def box12112_26_gram155_right : Option (Grid 12) := box12112_26_gram155_rightRows.map Grid.ofRows
private theorem box12112_26_gram155_right_eq : splitChild? row12112Orientation.signs box12112_26_gram155_run0 0 0 2 8 (-128921639177442) true = box12112_26_gram155_right := by decide +kernel

private def box12112_26_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram155_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031539843989286b26386929582b372936292859563b263b37295629362b2639263b37293629283b263b3729365b2636532713251329586928672835382b3728632))).map Grid.toRows)
private def box12112_26_gram156_run0 : Option (Grid 12) := box12112_26_gram156_run0Rows.map Grid.ofRows
private theorem box12112_26_gram156_run0_eq : (box12112_26_gram155_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031539843989286b26386929582b372936292859563b263b37295629362b2639263b37293629283b263b3729365b2636532713251329586928672835382b3728632)) = box12112_26_gram156_run0 := by decide +kernel

private def box12112_26_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram156_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031))).map Grid.toRows)
private def box12112_26_gram156_run32 : Option (Grid 12) := box12112_26_gram156_run32Rows.map Grid.ofRows
private theorem box12112_26_gram156_run32_eq : (box12112_26_gram156_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031)) = box12112_26_gram156_run32 := by decide +kernel

private def box12112_26_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram156_run32.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285))).map Grid.toRows)
private def box12112_26_gram156_run64 : Option (Grid 12) := box12112_26_gram156_run64Rows.map Grid.ofRows
private theorem box12112_26_gram156_run64_eq : (box12112_26_gram156_run32.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285)) = box12112_26_gram156_run64 := by decide +kernel

private theorem box12112_26_gram156_run : box12112_26_gram155_left.bind (run row12112Orientation.signs 94 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031539843989286b26386929582b372936292859563b263b37295629362b2639263b37293629283b263b3729365b2636532713251329586928672835382b3728632) = box12112_26_gram156_run64 :=
  run_from_eq row12112Orientation.signs 32 62 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031539843989286b26386929582b372936292859563b263b37295629362b2639263b37293629283b263b3729365b2636532713251329586928672835382b3728632 box12112_26_gram156_run0_eq (run_from_eq row12112Orientation.signs 32 30 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031 box12112_26_gram156_run32_eq (box12112_26_gram156_run64_eq))

def box12112_26_gram156 : Tree 12 := .close 94 0x51baa1b8a8b5b194a194b873b863b5638163516386926582b972b3729172b962b53253869286928561b3956386926582a18253869286a8b5a2859285b1948693b873b863b5639563b263816386926582b972b3729172b9629362b532b432b13242514310539854969286928586939563b26351639582b37293624031539843989286b26386929582b372936292859563b263b37295629362b2639263b37293629283b263b3729365b2636532713251329586928672835382b3728632
private theorem box12112_26_gram156_checked : box12112_26_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram156_run (by decide +kernel)

private def box12112_26_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram155_right.bind (run row12112Orientation.signs 32 0x614343b2b43243614231432142966194b263645343b2b3724251431054bab263b372b532b43242514031431054969563b263b372956240319283b26351639182b372936265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_26_gram157_run0 : Option (Grid 12) := box12112_26_gram157_run0Rows.map Grid.ofRows
private theorem box12112_26_gram157_run0_eq : (box12112_26_gram155_right.bind (run row12112Orientation.signs 32 0x614343b2b43243614231432142966194b263645343b2b3724251431054bab263b372b532b43242514031431054969563b263b372956240319283b26351639182b372936265325132438192867283b2635382b37286328132)) = box12112_26_gram157_run0 := by decide +kernel

private def box12112_26_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram157_run0.bind (run row12112Orientation.signs 12 0x614343b2b43243614231432142966194b263645343b2b372))).map Grid.toRows)
private def box12112_26_gram157_run32 : Option (Grid 12) := box12112_26_gram157_run32Rows.map Grid.ofRows
private theorem box12112_26_gram157_run32_eq : (box12112_26_gram157_run0.bind (run row12112Orientation.signs 12 0x614343b2b43243614231432142966194b263645343b2b372)) = box12112_26_gram157_run32 := by decide +kernel

private theorem box12112_26_gram157_run : box12112_26_gram155_right.bind (run row12112Orientation.signs 44 0x614343b2b43243614231432142966194b263645343b2b3724251431054bab263b372b532b43242514031431054969563b263b372956240319283b26351639182b372936265325132438192867283b2635382b37286328132) = box12112_26_gram157_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x614343b2b43243614231432142966194b263645343b2b3724251431054bab263b372b532b43242514031431054969563b263b372956240319283b26351639182b372936265325132438192867283b2635382b37286328132 box12112_26_gram157_run0_eq (box12112_26_gram157_run32_eq)

def box12112_26_gram157 : Tree 12 := .close 44 0x614343b2b43243614231432142966194b263645343b2b3724251431054bab263b372b532b43242514031431054969563b263b372956240319283b26351639182b372936265325132438192867283b2635382b37286328132
private theorem box12112_26_gram157_checked : box12112_26_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram157_run (by decide +kernel)

def box12112_26_gram155 : Tree 12 := .split 5 0xb276b165768386326132 2 8 (-128921639177442) box12112_26_gram156 box12112_26_gram157
private theorem box12112_26_gram155_checked : box12112_26_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram155_run box12112_26_gram155_left_eq box12112_26_gram155_right_eq box12112_26_gram156_checked box12112_26_gram157_checked

private def box12112_26_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram154_right.bind (run row12112Orientation.signs 10 0xb263b372b263b163b37293629286b27676838632))).map Grid.toRows)
private def box12112_26_gram158_run0 : Option (Grid 12) := box12112_26_gram158_run0Rows.map Grid.ofRows
private theorem box12112_26_gram158_run0_eq : (box12112_26_gram154_right.bind (run row12112Orientation.signs 10 0xb263b372b263b163b37293629286b27676838632)) = box12112_26_gram158_run0 := by decide +kernel

private theorem box12112_26_gram158_run : box12112_26_gram154_right.bind (run row12112Orientation.signs 10 0xb263b372b263b163b37293629286b27676838632) = box12112_26_gram158_run0 :=
  box12112_26_gram158_run0_eq

private def box12112_26_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram158_run0 0 0 2 8 (-128921639177442) false).map Grid.toRows)
private def box12112_26_gram158_left : Option (Grid 12) := box12112_26_gram158_leftRows.map Grid.ofRows
private theorem box12112_26_gram158_left_eq : splitChild? row12112Orientation.signs box12112_26_gram158_run0 0 0 2 8 (-128921639177442) false = box12112_26_gram158_left := by decide +kernel

private def box12112_26_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram158_run0 0 0 2 8 (-128921639177442) true).map Grid.toRows)
private def box12112_26_gram158_right : Option (Grid 12) := box12112_26_gram158_rightRows.map Grid.ofRows
private theorem box12112_26_gram158_right_eq : splitChild? row12112Orientation.signs box12112_26_gram158_run0 0 0 2 8 (-128921639177442) true = box12112_26_gram158_right := by decide +kernel

private def box12112_26_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram158_left.bind (run row12112Orientation.signs 19 0xa253a3b5a385b532a8b5b873b263b372b563b263b372653292867283b2635382b372b8328632))).map Grid.toRows)
private def box12112_26_gram159_run0 : Option (Grid 12) := box12112_26_gram159_run0Rows.map Grid.ofRows
private theorem box12112_26_gram159_run0_eq : (box12112_26_gram158_left.bind (run row12112Orientation.signs 19 0xa253a3b5a385b532a8b5b873b263b372b563b263b372653292867283b2635382b372b8328632)) = box12112_26_gram159_run0 := by decide +kernel

private theorem box12112_26_gram159_run : box12112_26_gram158_left.bind (run row12112Orientation.signs 19 0xa253a3b5a385b532a8b5b873b263b372b563b263b372653292867283b2635382b372b8328632) = box12112_26_gram159_run0 :=
  box12112_26_gram159_run0_eq

private def box12112_26_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram159_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram159_left : Option (Grid 12) := box12112_26_gram159_leftRows.map Grid.ofRows
private theorem box12112_26_gram159_left_eq : splitChild? row12112Orientation.signs box12112_26_gram159_run0 0 0 2 3 (33943101999207) false = box12112_26_gram159_left := by decide +kernel

private def box12112_26_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram159_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram159_right : Option (Grid 12) := box12112_26_gram159_rightRows.map Grid.ofRows
private theorem box12112_26_gram159_right_eq : splitChild? row12112Orientation.signs box12112_26_gram159_run0 0 0 2 3 (33943101999207) true = box12112_26_gram159_right := by decide +kernel

private def box12112_26_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram159_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130))).map Grid.toRows)
private def box12112_26_gram160_run0 : Option (Grid 12) := box12112_26_gram160_run0Rows.map Grid.ofRows
private theorem box12112_26_gram160_run0_eq : (box12112_26_gram159_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130)) = box12112_26_gram160_run0 := by decide +kernel

private theorem box12112_26_gram160_run : box12112_26_gram159_left.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130) = box12112_26_gram160_run0 :=
  box12112_26_gram160_run0_eq

def box12112_26_gram160 : Tree 12 := .close 17 0x51baa1b8a8b5b873b563816351635382b372a152b83286326532b132613251322130
private theorem box12112_26_gram160_checked : box12112_26_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram160_run (by decide +kernel)

private def box12112_26_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram159_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130))).map Grid.toRows)
private def box12112_26_gram161_run0 : Option (Grid 12) := box12112_26_gram161_run0Rows.map Grid.ofRows
private theorem box12112_26_gram161_run0_eq : (box12112_26_gram159_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130)) = box12112_26_gram161_run0 := by decide +kernel

private theorem box12112_26_gram161_run : box12112_26_gram159_right.bind (run row12112Orientation.signs 8 0xb1a5a1949182a152b132813251322130) = box12112_26_gram161_run0 :=
  box12112_26_gram161_run0_eq

def box12112_26_gram161 : Tree 12 := .close 8 0xb1a5a1949182a152b132813251322130
private theorem box12112_26_gram161_checked : box12112_26_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram161_run (by decide +kernel)

def box12112_26_gram159 : Tree 12 := .split 19 0xa253a3b5a385b532a8b5b873b263b372b563b263b372653292867283b2635382b372b8328632 2 3 (33943101999207) box12112_26_gram160 box12112_26_gram161
private theorem box12112_26_gram159_checked : box12112_26_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram159_run box12112_26_gram159_left_eq box12112_26_gram159_right_eq box12112_26_gram160_checked box12112_26_gram161_checked

private def box12112_26_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram158_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a182b532b432b1324310b387a8b5a265a6b3a253b8324031a3b5a385b873b563b263b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132))).map Grid.toRows)
private def box12112_26_gram162_run0 : Option (Grid 12) := box12112_26_gram162_run0Rows.map Grid.ofRows
private theorem box12112_26_gram162_run0_eq : (box12112_26_gram158_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a182b532b432b1324310b387a8b5a265a6b3a253b8324031a3b5a385b873b563b263b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132)) = box12112_26_gram162_run0 := by decide +kernel

private def box12112_26_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram162_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a8b5b1a4a182b532))).map Grid.toRows)
private def box12112_26_gram162_run32 : Option (Grid 12) := box12112_26_gram162_run32Rows.map Grid.ofRows
private theorem box12112_26_gram162_run32_eq : (box12112_26_gram162_run0.bind (run row12112Orientation.signs 6 0x51baa1b8a8b5b1a4a182b532)) = box12112_26_gram162_run32 := by decide +kernel

private theorem box12112_26_gram162_run : box12112_26_gram158_right.bind (run row12112Orientation.signs 38 0x51baa1b8a8b5b1a4a182b532b432b1324310b387a8b5a265a6b3a253b8324031a3b5a385b873b563b263b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132) = box12112_26_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51baa1b8a8b5b1a4a182b532b432b1324310b387a8b5a265a6b3a253b8324031a3b5a385b873b563b263b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132 box12112_26_gram162_run0_eq (box12112_26_gram162_run32_eq)

def box12112_26_gram162 : Tree 12 := .close 38 0x51baa1b8a8b5b1a4a182b532b432b1324310b387a8b5a265a6b3a253b8324031a3b5a385b873b563b263b3726532513243814298a8b592837283b873b563b26365825382b372b83286328132
private theorem box12112_26_gram162_checked : box12112_26_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram158_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram162_run (by decide +kernel)

def box12112_26_gram158 : Tree 12 := .split 10 0xb263b372b263b163b37293629286b27676838632 2 8 (-128921639177442) box12112_26_gram159 box12112_26_gram162
private theorem box12112_26_gram158_checked : box12112_26_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram154_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram158_run box12112_26_gram158_left_eq box12112_26_gram158_right_eq box12112_26_gram159_checked box12112_26_gram162_checked

def box12112_26_gram154 : Tree 12 := .split 7 0x4210728381638652653261322130 3 6 (-38851725637556) box12112_26_gram155 box12112_26_gram158
private theorem box12112_26_gram154_checked : box12112_26_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram153_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram154_run box12112_26_gram154_left_eq box12112_26_gram154_right_eq box12112_26_gram155_checked box12112_26_gram158_checked

private def box12112_26_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram153_right.bind (run row12112Orientation.signs 3 0x713272832130))).map Grid.toRows)
private def box12112_26_gram163_run0 : Option (Grid 12) := box12112_26_gram163_run0Rows.map Grid.ofRows
private theorem box12112_26_gram163_run0_eq : (box12112_26_gram153_right.bind (run row12112Orientation.signs 3 0x713272832130)) = box12112_26_gram163_run0 := by decide +kernel

private theorem box12112_26_gram163_run : box12112_26_gram153_right.bind (run row12112Orientation.signs 3 0x713272832130) = box12112_26_gram163_run0 :=
  box12112_26_gram163_run0_eq

private def box12112_26_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram163_run0 0 0 3 6 (-38851725637556) false).map Grid.toRows)
private def box12112_26_gram163_left : Option (Grid 12) := box12112_26_gram163_leftRows.map Grid.ofRows
private theorem box12112_26_gram163_left_eq : splitChild? row12112Orientation.signs box12112_26_gram163_run0 0 0 3 6 (-38851725637556) false = box12112_26_gram163_left := by decide +kernel

private def box12112_26_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram163_run0 0 0 3 6 (-38851725637556) true).map Grid.toRows)
private def box12112_26_gram163_right : Option (Grid 12) := box12112_26_gram163_rightRows.map Grid.ofRows
private theorem box12112_26_gram163_right_eq : splitChild? row12112Orientation.signs box12112_26_gram163_run0 0 0 3 6 (-38851725637556) true = box12112_26_gram163_right := by decide +kernel

private def box12112_26_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram163_left.bind (run row12112Orientation.signs 4 0x8163867386326132))).map Grid.toRows)
private def box12112_26_gram164_run0 : Option (Grid 12) := box12112_26_gram164_run0Rows.map Grid.ofRows
private theorem box12112_26_gram164_run0_eq : (box12112_26_gram163_left.bind (run row12112Orientation.signs 4 0x8163867386326132)) = box12112_26_gram164_run0 := by decide +kernel

private theorem box12112_26_gram164_run : box12112_26_gram163_left.bind (run row12112Orientation.signs 4 0x8163867386326132) = box12112_26_gram164_run0 :=
  box12112_26_gram164_run0_eq

private def box12112_26_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram164_run0 0 0 2 8 (-128921639177442) false).map Grid.toRows)
private def box12112_26_gram164_left : Option (Grid 12) := box12112_26_gram164_leftRows.map Grid.ofRows
private theorem box12112_26_gram164_left_eq : splitChild? row12112Orientation.signs box12112_26_gram164_run0 0 0 2 8 (-128921639177442) false = box12112_26_gram164_left := by decide +kernel

private def box12112_26_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram164_run0 0 0 2 8 (-128921639177442) true).map Grid.toRows)
private def box12112_26_gram164_right : Option (Grid 12) := box12112_26_gram164_rightRows.map Grid.ofRows
private theorem box12112_26_gram164_right_eq : splitChild? row12112Orientation.signs box12112_26_gram164_run0 0 0 2 8 (-128921639177442) true = box12112_26_gram164_right := by decide +kernel

private def box12112_26_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram164_left.bind (run row12112Orientation.signs 15 0x928692859563869265825382956282969263936265329271928672838632))).map Grid.toRows)
private def box12112_26_gram165_run0 : Option (Grid 12) := box12112_26_gram165_run0Rows.map Grid.ofRows
private theorem box12112_26_gram165_run0_eq : (box12112_26_gram164_left.bind (run row12112Orientation.signs 15 0x928692859563869265825382956282969263936265329271928672838632)) = box12112_26_gram165_run0 := by decide +kernel

private theorem box12112_26_gram165_run : box12112_26_gram164_left.bind (run row12112Orientation.signs 15 0x928692859563869265825382956282969263936265329271928672838632) = box12112_26_gram165_run0 :=
  box12112_26_gram165_run0_eq

def box12112_26_gram165 : Tree 12 := .close 15 0x928692859563869265825382956282969263936265329271928672838632
private theorem box12112_26_gram165_checked : box12112_26_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram164_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram165_run (by decide +kernel)

private def box12112_26_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram164_right.bind (run row12112Orientation.signs 32 0x32a5a365a6b365b3a2b3b5a3b563b263a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a821a251a194b263b37291726532713251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_26_gram166_run0 : Option (Grid 12) := box12112_26_gram166_run0Rows.map Grid.ofRows
private theorem box12112_26_gram166_run0_eq : (box12112_26_gram164_right.bind (run row12112Orientation.signs 32 0x32a5a365a6b365b3a2b3b5a3b563b263a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a821a251a194b263b37291726532713251329286b27676837283538286328132)) = box12112_26_gram166_run0 := by decide +kernel

private def box12112_26_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram166_run0.bind (run row12112Orientation.signs 10 0x32a5a365a6b365b3a2b3b5a3b563b263a653a253))).map Grid.toRows)
private def box12112_26_gram166_run32 : Option (Grid 12) := box12112_26_gram166_run32Rows.map Grid.ofRows
private theorem box12112_26_gram166_run32_eq : (box12112_26_gram166_run0.bind (run row12112Orientation.signs 10 0x32a5a365a6b365b3a2b3b5a3b563b263a653a253)) = box12112_26_gram166_run32 := by decide +kernel

private theorem box12112_26_gram166_run : box12112_26_gram164_right.bind (run row12112Orientation.signs 42 0x32a5a365a6b365b3a2b3b5a3b563b263a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a821a251a194b263b37291726532713251329286b27676837283538286328132) = box12112_26_gram166_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x32a5a365a6b365b3a2b3b5a3b563b263a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a821a251a194b263b37291726532713251329286b27676837283538286328132 box12112_26_gram166_run0_eq (box12112_26_gram166_run32_eq)

def box12112_26_gram166 : Tree 12 := .close 42 0x32a5a365a6b365b3a2b3b5a3b563b263a653a253b372a321a3b7a387a285b263b372a821a721a285a194b263a982b372a821a285a821a251a194b263b37291726532713251329286b27676837283538286328132
private theorem box12112_26_gram166_checked : box12112_26_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram166_run (by decide +kernel)

def box12112_26_gram164 : Tree 12 := .split 4 0x8163867386326132 2 8 (-128921639177442) box12112_26_gram165 box12112_26_gram166
private theorem box12112_26_gram164_checked : box12112_26_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram164_run box12112_26_gram164_left_eq box12112_26_gram164_right_eq box12112_26_gram165_checked box12112_26_gram166_checked

private def box12112_26_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram163_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132))).map Grid.toRows)
private def box12112_26_gram167_run0 : Option (Grid 12) := box12112_26_gram167_run0Rows.map Grid.ofRows
private theorem box12112_26_gram167_run0_eq : (box12112_26_gram163_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132)) = box12112_26_gram167_run0 := by decide +kernel

private theorem box12112_26_gram167_run : box12112_26_gram163_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132) = box12112_26_gram167_run0 :=
  box12112_26_gram167_run0_eq

private def box12112_26_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram167_run0 0 0 2 8 (-128921639177442) false).map Grid.toRows)
private def box12112_26_gram167_left : Option (Grid 12) := box12112_26_gram167_leftRows.map Grid.ofRows
private theorem box12112_26_gram167_left_eq : splitChild? row12112Orientation.signs box12112_26_gram167_run0 0 0 2 8 (-128921639177442) false = box12112_26_gram167_left := by decide +kernel

private def box12112_26_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram167_run0 0 0 2 8 (-128921639177442) true).map Grid.toRows)
private def box12112_26_gram167_right : Option (Grid 12) := box12112_26_gram167_rightRows.map Grid.ofRows
private theorem box12112_26_gram167_right_eq : splitChild? row12112Orientation.signs box12112_26_gram167_run0 0 0 2 8 (-128921639177442) true = box12112_26_gram167_right := by decide +kernel

private def box12112_26_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram167_left.bind (run row12112Orientation.signs 9 0x95829271a194917271325132928672838632))).map Grid.toRows)
private def box12112_26_gram168_run0 : Option (Grid 12) := box12112_26_gram168_run0Rows.map Grid.ofRows
private theorem box12112_26_gram168_run0_eq : (box12112_26_gram167_left.bind (run row12112Orientation.signs 9 0x95829271a194917271325132928672838632)) = box12112_26_gram168_run0 := by decide +kernel

private theorem box12112_26_gram168_run : box12112_26_gram167_left.bind (run row12112Orientation.signs 9 0x95829271a194917271325132928672838632) = box12112_26_gram168_run0 :=
  box12112_26_gram168_run0_eq

private def box12112_26_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram168_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram168_left : Option (Grid 12) := box12112_26_gram168_leftRows.map Grid.ofRows
private theorem box12112_26_gram168_left_eq : splitChild? row12112Orientation.signs box12112_26_gram168_run0 0 0 2 3 (46464721792967) false = box12112_26_gram168_left := by decide +kernel

private def box12112_26_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram168_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram168_right : Option (Grid 12) := box12112_26_gram168_rightRows.map Grid.ofRows
private theorem box12112_26_gram168_right_eq : splitChild? row12112Orientation.signs box12112_26_gram168_run0 0 0 2 3 (46464721792967) true = box12112_26_gram168_right := by decide +kernel

private def box12112_26_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram168_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132b27676837283538286322130))).map Grid.toRows)
private def box12112_26_gram169_run0 : Option (Grid 12) := box12112_26_gram169_run0Rows.map Grid.ofRows
private theorem box12112_26_gram169_run0_eq : (box12112_26_gram168_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132b27676837283538286322130)) = box12112_26_gram169_run0 := by decide +kernel

private theorem box12112_26_gram169_run : box12112_26_gram168_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132b27676837283538286322130) = box12112_26_gram169_run0 :=
  box12112_26_gram169_run0_eq

def box12112_26_gram169 : Tree 12 := .close 14 0x21b7b1a5b563b263b372653271325132b27676837283538286322130
private theorem box12112_26_gram169_checked : box12112_26_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram168_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram169_run (by decide +kernel)

private def box12112_26_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram168_right.bind (run row12112Orientation.signs 18 0x849184618690619881969086918393629052805286328132613260325032927150212130))).map Grid.toRows)
private def box12112_26_gram170_run0 : Option (Grid 12) := box12112_26_gram170_run0Rows.map Grid.ofRows
private theorem box12112_26_gram170_run0_eq : (box12112_26_gram168_right.bind (run row12112Orientation.signs 18 0x849184618690619881969086918393629052805286328132613260325032927150212130)) = box12112_26_gram170_run0 := by decide +kernel

private theorem box12112_26_gram170_run : box12112_26_gram168_right.bind (run row12112Orientation.signs 18 0x849184618690619881969086918393629052805286328132613260325032927150212130) = box12112_26_gram170_run0 :=
  box12112_26_gram170_run0_eq

def box12112_26_gram170 : Tree 12 := .close 18 0x849184618690619881969086918393629052805286328132613260325032927150212130
private theorem box12112_26_gram170_checked : box12112_26_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram168_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram170_run (by decide +kernel)

def box12112_26_gram168 : Tree 12 := .split 9 0x95829271a194917271325132928672838632 2 3 (46464721792967) box12112_26_gram169 box12112_26_gram170
private theorem box12112_26_gram168_checked : box12112_26_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram167_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram168_run box12112_26_gram168_left_eq box12112_26_gram168_right_eq box12112_26_gram169_checked box12112_26_gram170_checked

private def box12112_26_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram167_right.bind (run row12112Orientation.signs 26 0xb1a551bab1a5a182b132a251a8b5b873b563b263b372b263b372a194b2639182b372653251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_26_gram171_run0 : Option (Grid 12) := box12112_26_gram171_run0Rows.map Grid.ofRows
private theorem box12112_26_gram171_run0_eq : (box12112_26_gram167_right.bind (run row12112Orientation.signs 26 0xb1a551bab1a5a182b132a251a8b5b873b563b263b372b263b372a194b2639182b372653251329286b27676837283538286328132)) = box12112_26_gram171_run0 := by decide +kernel

private theorem box12112_26_gram171_run : box12112_26_gram167_right.bind (run row12112Orientation.signs 26 0xb1a551bab1a5a182b132a251a8b5b873b563b263b372b263b372a194b2639182b372653251329286b27676837283538286328132) = box12112_26_gram171_run0 :=
  box12112_26_gram171_run0_eq

def box12112_26_gram171 : Tree 12 := .close 26 0xb1a551bab1a5a182b132a251a8b5b873b563b263b372b263b372a194b2639182b372653251329286b27676837283538286328132
private theorem box12112_26_gram171_checked : box12112_26_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram167_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram171_run (by decide +kernel)

def box12112_26_gram167 : Tree 12 := .split 5 0x8163b165865265326132 2 8 (-128921639177442) box12112_26_gram168 box12112_26_gram171
private theorem box12112_26_gram167_checked : box12112_26_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram167_run box12112_26_gram167_left_eq box12112_26_gram167_right_eq box12112_26_gram168_checked box12112_26_gram171_checked

def box12112_26_gram163 : Tree 12 := .split 3 0x713272832130 3 6 (-38851725637556) box12112_26_gram164 box12112_26_gram167
private theorem box12112_26_gram163_checked : box12112_26_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram153_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram163_run box12112_26_gram163_left_eq box12112_26_gram163_right_eq box12112_26_gram164_checked box12112_26_gram167_checked

def box12112_26_gram153 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram154 box12112_26_gram163
theorem box12112_26_gram153_checked : box12112_26_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram121_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram153_run box12112_26_gram153_left_eq box12112_26_gram153_right_eq box12112_26_gram154_checked box12112_26_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
