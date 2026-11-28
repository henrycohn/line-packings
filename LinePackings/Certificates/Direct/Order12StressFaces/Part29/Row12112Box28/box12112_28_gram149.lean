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
private theorem box12112_28_gram149_run : box12112_28_gram117_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram117_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram117_right

private def box12112_28_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram117_right 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram149_left : Option (Grid 12) := box12112_28_gram149_leftRows.map Grid.ofRows
private theorem box12112_28_gram149_left_eq : splitChild? row12112Orientation.signs box12112_28_gram117_right 0 0 2 3 (41018641933202) false = box12112_28_gram149_left := by decide +kernel

private def box12112_28_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram117_right 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram149_right : Option (Grid 12) := box12112_28_gram149_rightRows.map Grid.ofRows
private theorem box12112_28_gram149_right_eq : splitChild? row12112Orientation.signs box12112_28_gram117_right 0 0 2 3 (41018641933202) true = box12112_28_gram149_right := by decide +kernel

private def box12112_28_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130))).map Grid.toRows)
private def box12112_28_gram150_run0 : Option (Grid 12) := box12112_28_gram150_run0Rows.map Grid.ofRows
private theorem box12112_28_gram150_run0_eq : (box12112_28_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130)) = box12112_28_gram150_run0 := by decide +kernel

private theorem box12112_28_gram150_run : box12112_28_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130) = box12112_28_gram150_run0 :=
  box12112_28_gram150_run0_eq

private def box12112_28_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram150_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram150_left : Option (Grid 12) := box12112_28_gram150_leftRows.map Grid.ofRows
private theorem box12112_28_gram150_left_eq : splitChild? row12112Orientation.signs box12112_28_gram150_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram150_left := by decide +kernel

private def box12112_28_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram150_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram150_right : Option (Grid 12) := box12112_28_gram150_rightRows.map Grid.ofRows
private theorem box12112_28_gram150_right_eq : splitChild? row12112Orientation.signs box12112_28_gram150_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram150_right := by decide +kernel

private def box12112_28_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram150_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b276b165768386326132))).map Grid.toRows)
private def box12112_28_gram151_run0 : Option (Grid 12) := box12112_28_gram151_run0Rows.map Grid.ofRows
private theorem box12112_28_gram151_run0_eq : (box12112_28_gram150_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b276b165768386326132)) = box12112_28_gram151_run0 := by decide +kernel

private theorem box12112_28_gram151_run : box12112_28_gram150_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b276b165768386326132) = box12112_28_gram151_run0 :=
  box12112_28_gram151_run0_eq

private def box12112_28_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram151_run0 0 0 2 8 (-129297170374098) false).map Grid.toRows)
private def box12112_28_gram151_left : Option (Grid 12) := box12112_28_gram151_leftRows.map Grid.ofRows
private theorem box12112_28_gram151_left_eq : splitChild? row12112Orientation.signs box12112_28_gram151_run0 0 0 2 8 (-129297170374098) false = box12112_28_gram151_left := by decide +kernel

private def box12112_28_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram151_run0 0 0 2 8 (-129297170374098) true).map Grid.toRows)
private def box12112_28_gram151_right : Option (Grid 12) := box12112_28_gram151_rightRows.map Grid.ofRows
private theorem box12112_28_gram151_right_eq : splitChild? row12112Orientation.signs box12112_28_gram151_run0 0 0 2 8 (-129297170374098) true = box12112_28_gram151_right := by decide +kernel

private def box12112_28_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram151_left.bind (run row12112Orientation.signs 18 0xa285a8b5b372b832b532b873b263b372b263b372b263b372b263b3729286728353828632))).map Grid.toRows)
private def box12112_28_gram152_run0 : Option (Grid 12) := box12112_28_gram152_run0Rows.map Grid.ofRows
private theorem box12112_28_gram152_run0_eq : (box12112_28_gram151_left.bind (run row12112Orientation.signs 18 0xa285a8b5b372b832b532b873b263b372b263b372b263b372b263b3729286728353828632)) = box12112_28_gram152_run0 := by decide +kernel

private theorem box12112_28_gram152_run : box12112_28_gram151_left.bind (run row12112Orientation.signs 18 0xa285a8b5b372b832b532b873b263b372b263b372b263b372b263b3729286728353828632) = box12112_28_gram152_run0 :=
  box12112_28_gram152_run0_eq

private def box12112_28_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram152_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram152_left : Option (Grid 12) := box12112_28_gram152_leftRows.map Grid.ofRows
private theorem box12112_28_gram152_left_eq : splitChild? row12112Orientation.signs box12112_28_gram152_run0 0 0 2 3 (34898502095956) false = box12112_28_gram152_left := by decide +kernel

private def box12112_28_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram152_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram152_right : Option (Grid 12) := box12112_28_gram152_rightRows.map Grid.ofRows
private theorem box12112_28_gram152_right_eq : splitChild? row12112Orientation.signs box12112_28_gram152_run0 0 0 2 3 (34898502095956) true = box12112_28_gram152_right := by decide +kernel

private def box12112_28_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram152_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b26381635382863261322130))).map Grid.toRows)
private def box12112_28_gram153_run0 : Option (Grid 12) := box12112_28_gram153_run0Rows.map Grid.ofRows
private theorem box12112_28_gram153_run0_eq : (box12112_28_gram152_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b26381635382863261322130)) = box12112_28_gram153_run0 := by decide +kernel

private theorem box12112_28_gram153_run : box12112_28_gram152_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b26381635382863261322130) = box12112_28_gram153_run0 :=
  box12112_28_gram153_run0_eq

def box12112_28_gram153 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b26381635382863261322130
private theorem box12112_28_gram153_checked : box12112_28_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram152_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram153_run (by decide +kernel)

private def box12112_28_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram152_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130))).map Grid.toRows)
private def box12112_28_gram154_run0 : Option (Grid 12) := box12112_28_gram154_run0Rows.map Grid.ofRows
private theorem box12112_28_gram154_run0_eq : (box12112_28_gram152_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130)) = box12112_28_gram154_run0 := by decide +kernel

private theorem box12112_28_gram154_run : box12112_28_gram152_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130) = box12112_28_gram154_run0 :=
  box12112_28_gram154_run0_eq

def box12112_28_gram154 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130
private theorem box12112_28_gram154_checked : box12112_28_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram152_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram154_run (by decide +kernel)

def box12112_28_gram152 : Tree 12 := .split 18 0xa285a8b5b372b832b532b873b263b372b263b372b263b372b263b3729286728353828632 2 3 (34898502095956) box12112_28_gram153 box12112_28_gram154
private theorem box12112_28_gram152_checked : box12112_28_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram151_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram152_run box12112_28_gram152_left_eq box12112_28_gram152_right_eq box12112_28_gram153_checked box12112_28_gram154_checked

private def box12112_28_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram151_right.bind (run row12112Orientation.signs 32 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b432403143104298a3b7a8b5a7b5a2b3b873b2639263b372a352b832b5324031a3b7a2b39283b2635163b3729362753265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_28_gram155_run0 : Option (Grid 12) := box12112_28_gram155_run0Rows.map Grid.ofRows
private theorem box12112_28_gram155_run0_eq : (box12112_28_gram151_right.bind (run row12112Orientation.signs 32 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b432403143104298a3b7a8b5a7b5a2b3b873b2639263b372a352b832b5324031a3b7a2b39283b2635163b3729362753265325132438192867283b2635382b37286328132)) = box12112_28_gram155_run0 := by decide +kernel

private def box12112_28_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram155_run0.bind (run row12112Orientation.signs 32 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b4324031))).map Grid.toRows)
private def box12112_28_gram155_run32 : Option (Grid 12) := box12112_28_gram155_run32Rows.map Grid.ofRows
private theorem box12112_28_gram155_run32_eq : (box12112_28_gram155_run0.bind (run row12112Orientation.signs 32 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b4324031)) = box12112_28_gram155_run32 := by decide +kernel

private def box12112_28_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram155_run32.bind (run row12112Orientation.signs 6 0x532151ba21b7b1a4a163a653))).map Grid.toRows)
private def box12112_28_gram155_run64 : Option (Grid 12) := box12112_28_gram155_run64Rows.map Grid.ofRows
private theorem box12112_28_gram155_run64_eq : (box12112_28_gram155_run32.bind (run row12112Orientation.signs 6 0x532151ba21b7b1a4a163a653)) = box12112_28_gram155_run64 := by decide +kernel

private theorem box12112_28_gram155_run : box12112_28_gram151_right.bind (run row12112Orientation.signs 70 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b432403143104298a3b7a8b5a7b5a2b3b873b2639263b372a352b832b5324031a3b7a2b39283b2635163b3729362753265325132438192867283b2635382b37286328132) = box12112_28_gram155_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b432403143104298a3b7a8b5a7b5a2b3b873b2639263b372a352b832b5324031a3b7a2b39283b2635163b3729362753265325132438192867283b2635382b37286328132 box12112_28_gram155_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b4324031 box12112_28_gram155_run32_eq (box12112_28_gram155_run64_eq))

def box12112_28_gram155 : Tree 12 := .close 70 0x532151ba21b7b1a4a163a653b432b132a132a341423143214296a3b5a285a2b3645343b2a182b3724251a341431054baa3b7a8b5a7b5a285a2b3b873b263a182b372a352b832b532b432403143104298a3b7a8b5a7b5a2b3b873b2639263b372a352b832b5324031a3b7a2b39283b2635163b3729362753265325132438192867283b2635382b37286328132
private theorem box12112_28_gram155_checked : box12112_28_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram155_run (by decide +kernel)

def box12112_28_gram151 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b276b165768386326132 2 8 (-129297170374098) box12112_28_gram152 box12112_28_gram155
private theorem box12112_28_gram151_checked : box12112_28_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram151_run box12112_28_gram151_left_eq box12112_28_gram151_right_eq box12112_28_gram152_checked box12112_28_gram155_checked

private def box12112_28_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram150_right.bind (run row12112Orientation.signs 8 0xb263b372b263b163b372b27676838632))).map Grid.toRows)
private def box12112_28_gram156_run0 : Option (Grid 12) := box12112_28_gram156_run0Rows.map Grid.ofRows
private theorem box12112_28_gram156_run0_eq : (box12112_28_gram150_right.bind (run row12112Orientation.signs 8 0xb263b372b263b163b372b27676838632)) = box12112_28_gram156_run0 := by decide +kernel

private theorem box12112_28_gram156_run : box12112_28_gram150_right.bind (run row12112Orientation.signs 8 0xb263b372b263b163b372b27676838632) = box12112_28_gram156_run0 :=
  box12112_28_gram156_run0_eq

private def box12112_28_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram156_run0 0 0 2 8 (-129297170374098) false).map Grid.toRows)
private def box12112_28_gram156_left : Option (Grid 12) := box12112_28_gram156_leftRows.map Grid.ofRows
private theorem box12112_28_gram156_left_eq : splitChild? row12112Orientation.signs box12112_28_gram156_run0 0 0 2 8 (-129297170374098) false = box12112_28_gram156_left := by decide +kernel

private def box12112_28_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram156_run0 0 0 2 8 (-129297170374098) true).map Grid.toRows)
private def box12112_28_gram156_right : Option (Grid 12) := box12112_28_gram156_rightRows.map Grid.ofRows
private theorem box12112_28_gram156_right_eq : splitChild? row12112Orientation.signs box12112_28_gram156_run0 0 0 2 8 (-129297170374098) true = box12112_28_gram156_right := by decide +kernel

private def box12112_28_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram156_left.bind (run row12112Orientation.signs 21 0xa253a3b5a385b532a8b5b873b263b372b832b532b263b372b263b37292867283b26381635382b3728632))).map Grid.toRows)
private def box12112_28_gram157_run0 : Option (Grid 12) := box12112_28_gram157_run0Rows.map Grid.ofRows
private theorem box12112_28_gram157_run0_eq : (box12112_28_gram156_left.bind (run row12112Orientation.signs 21 0xa253a3b5a385b532a8b5b873b263b372b832b532b263b372b263b37292867283b26381635382b3728632)) = box12112_28_gram157_run0 := by decide +kernel

private theorem box12112_28_gram157_run : box12112_28_gram156_left.bind (run row12112Orientation.signs 21 0xa253a3b5a385b532a8b5b873b263b372b832b532b263b372b263b37292867283b26381635382b3728632) = box12112_28_gram157_run0 :=
  box12112_28_gram157_run0_eq

private def box12112_28_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram157_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram157_left : Option (Grid 12) := box12112_28_gram157_leftRows.map Grid.ofRows
private theorem box12112_28_gram157_left_eq : splitChild? row12112Orientation.signs box12112_28_gram157_run0 0 0 2 3 (34898502095956) false = box12112_28_gram157_left := by decide +kernel

private def box12112_28_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram157_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram157_right : Option (Grid 12) := box12112_28_gram157_rightRows.map Grid.ofRows
private theorem box12112_28_gram157_right_eq : splitChild? row12112Orientation.signs box12112_28_gram157_run0 0 0 2 3 (34898502095956) true = box12112_28_gram157_right := by decide +kernel

private def box12112_28_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram157_left.bind (run row12112Orientation.signs 19 0x5031502151baa1b8a8b5b873b563816351635382b372a152b8326532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram158_run0 : Option (Grid 12) := box12112_28_gram158_run0Rows.map Grid.ofRows
private theorem box12112_28_gram158_run0_eq : (box12112_28_gram157_left.bind (run row12112Orientation.signs 19 0x5031502151baa1b8a8b5b873b563816351635382b372a152b8326532b1328132613251322130)) = box12112_28_gram158_run0 := by decide +kernel

private theorem box12112_28_gram158_run : box12112_28_gram157_left.bind (run row12112Orientation.signs 19 0x5031502151baa1b8a8b5b873b563816351635382b372a152b8326532b1328132613251322130) = box12112_28_gram158_run0 :=
  box12112_28_gram158_run0_eq

def box12112_28_gram158 : Tree 12 := .close 19 0x5031502151baa1b8a8b5b873b563816351635382b372a152b8326532b1328132613251322130
private theorem box12112_28_gram158_checked : box12112_28_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram158_run (by decide +kernel)

private def box12112_28_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram157_right.bind (run row12112Orientation.signs 9 0xb1a5a1949182a152b532b132813251322130))).map Grid.toRows)
private def box12112_28_gram159_run0 : Option (Grid 12) := box12112_28_gram159_run0Rows.map Grid.ofRows
private theorem box12112_28_gram159_run0_eq : (box12112_28_gram157_right.bind (run row12112Orientation.signs 9 0xb1a5a1949182a152b532b132813251322130)) = box12112_28_gram159_run0 := by decide +kernel

private theorem box12112_28_gram159_run : box12112_28_gram157_right.bind (run row12112Orientation.signs 9 0xb1a5a1949182a152b532b132813251322130) = box12112_28_gram159_run0 :=
  box12112_28_gram159_run0_eq

def box12112_28_gram159 : Tree 12 := .close 9 0xb1a5a1949182a152b532b132813251322130
private theorem box12112_28_gram159_checked : box12112_28_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram159_run (by decide +kernel)

def box12112_28_gram157 : Tree 12 := .split 21 0xa253a3b5a385b532a8b5b873b263b372b832b532b263b372b263b37292867283b26381635382b3728632 2 3 (34898502095956) box12112_28_gram158 box12112_28_gram159
private theorem box12112_28_gram157_checked : box12112_28_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram157_run box12112_28_gram157_left_eq box12112_28_gram157_right_eq box12112_28_gram158_checked box12112_28_gram159_checked

private def box12112_28_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram156_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b453431054baa182b432b13240314310a8b5a265b372b832b5324031b263b372653251324381429892867283b873b2635382b37286328132))).map Grid.toRows)
private def box12112_28_gram160_run0 : Option (Grid 12) := box12112_28_gram160_run0Rows.map Grid.ofRows
private theorem box12112_28_gram160_run0_eq : (box12112_28_gram156_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b453431054baa182b432b13240314310a8b5a265b372b832b5324031b263b372653251324381429892867283b873b2635382b37286328132)) = box12112_28_gram160_run0 := by decide +kernel

private def box12112_28_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram160_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_28_gram160_run32 : Option (Grid 12) := box12112_28_gram160_run32Rows.map Grid.ofRows
private theorem box12112_28_gram160_run32_eq : (box12112_28_gram160_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_28_gram160_run32 := by decide +kernel

private theorem box12112_28_gram160_run : box12112_28_gram156_right.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a4b873b453431054baa182b432b13240314310a8b5a265b372b832b5324031b263b372653251324381429892867283b873b2635382b37286328132) = box12112_28_gram160_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a4b873b453431054baa182b432b13240314310a8b5a265b372b832b5324031b263b372653251324381429892867283b873b2635382b37286328132 box12112_28_gram160_run0_eq (box12112_28_gram160_run32_eq)

def box12112_28_gram160 : Tree 12 := .close 33 0x51baa1b8a8b5b1a4b873b453431054baa182b432b13240314310a8b5a265b372b832b5324031b263b372653251324381429892867283b873b2635382b37286328132
private theorem box12112_28_gram160_checked : box12112_28_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram160_run (by decide +kernel)

def box12112_28_gram156 : Tree 12 := .split 8 0xb263b372b263b163b372b27676838632 2 8 (-129297170374098) box12112_28_gram157 box12112_28_gram160
private theorem box12112_28_gram156_checked : box12112_28_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram150_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram156_run box12112_28_gram156_left_eq box12112_28_gram156_right_eq box12112_28_gram157_checked box12112_28_gram160_checked

def box12112_28_gram150 : Tree 12 := .split 7 0x4210728381638652653261322130 3 6 (-37853415446960) box12112_28_gram151 box12112_28_gram156
private theorem box12112_28_gram150_checked : box12112_28_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram150_run box12112_28_gram150_left_eq box12112_28_gram150_right_eq box12112_28_gram151_checked box12112_28_gram156_checked

private def box12112_28_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram149_right.bind (run row12112Orientation.signs 4 0x71327283b2632130))).map Grid.toRows)
private def box12112_28_gram161_run0 : Option (Grid 12) := box12112_28_gram161_run0Rows.map Grid.ofRows
private theorem box12112_28_gram161_run0_eq : (box12112_28_gram149_right.bind (run row12112Orientation.signs 4 0x71327283b2632130)) = box12112_28_gram161_run0 := by decide +kernel

private theorem box12112_28_gram161_run : box12112_28_gram149_right.bind (run row12112Orientation.signs 4 0x71327283b2632130) = box12112_28_gram161_run0 :=
  box12112_28_gram161_run0_eq

private def box12112_28_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram161_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram161_left : Option (Grid 12) := box12112_28_gram161_leftRows.map Grid.ofRows
private theorem box12112_28_gram161_left_eq : splitChild? row12112Orientation.signs box12112_28_gram161_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram161_left := by decide +kernel

private def box12112_28_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram161_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram161_right : Option (Grid 12) := box12112_28_gram161_rightRows.map Grid.ofRows
private theorem box12112_28_gram161_right_eq : splitChild? row12112Orientation.signs box12112_28_gram161_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram161_right := by decide +kernel

private def box12112_28_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram161_left.bind (run row12112Orientation.signs 6 0x936292718673816386326132))).map Grid.toRows)
private def box12112_28_gram162_run0 : Option (Grid 12) := box12112_28_gram162_run0Rows.map Grid.ofRows
private theorem box12112_28_gram162_run0_eq : (box12112_28_gram161_left.bind (run row12112Orientation.signs 6 0x936292718673816386326132)) = box12112_28_gram162_run0 := by decide +kernel

private theorem box12112_28_gram162_run : box12112_28_gram161_left.bind (run row12112Orientation.signs 6 0x936292718673816386326132) = box12112_28_gram162_run0 :=
  box12112_28_gram162_run0_eq

private def box12112_28_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram162_run0 0 0 2 8 (-129297170374098) false).map Grid.toRows)
private def box12112_28_gram162_left : Option (Grid 12) := box12112_28_gram162_leftRows.map Grid.ofRows
private theorem box12112_28_gram162_left_eq : splitChild? row12112Orientation.signs box12112_28_gram162_run0 0 0 2 8 (-129297170374098) false = box12112_28_gram162_left := by decide +kernel

private def box12112_28_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram162_run0 0 0 2 8 (-129297170374098) true).map Grid.toRows)
private def box12112_28_gram162_right : Option (Grid 12) := box12112_28_gram162_rightRows.map Grid.ofRows
private theorem box12112_28_gram162_right_eq : splitChild? row12112Orientation.signs box12112_28_gram162_run0 0 0 2 8 (-129297170374098) true = box12112_28_gram162_right := by decide +kernel

private def box12112_28_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram162_left.bind (run row12112Orientation.signs 15 0x839693868693869293629286869292639362927192867283918386328132))).map Grid.toRows)
private def box12112_28_gram163_run0 : Option (Grid 12) := box12112_28_gram163_run0Rows.map Grid.ofRows
private theorem box12112_28_gram163_run0_eq : (box12112_28_gram162_left.bind (run row12112Orientation.signs 15 0x839693868693869293629286869292639362927192867283918386328132)) = box12112_28_gram163_run0 := by decide +kernel

private theorem box12112_28_gram163_run : box12112_28_gram162_left.bind (run row12112Orientation.signs 15 0x839693868693869293629286869292639362927192867283918386328132) = box12112_28_gram163_run0 :=
  box12112_28_gram163_run0_eq

def box12112_28_gram163 : Tree 12 := .close 15 0x839693868693869293629286869292639362927192867283918386328132
private theorem box12112_28_gram163_checked : box12112_28_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram162_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram163_run (by decide +kernel)

private def box12112_28_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram162_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639172713251329286b376b16576837283538286328132))).map Grid.toRows)
private def box12112_28_gram164_run0 : Option (Grid 12) := box12112_28_gram164_run0Rows.map Grid.ofRows
private theorem box12112_28_gram164_run0_eq : (box12112_28_gram162_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639172713251329286b376b16576837283538286328132)) = box12112_28_gram164_run0 := by decide +kernel

private theorem box12112_28_gram164_run : box12112_28_gram162_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639172713251329286b376b16576837283538286328132) = box12112_28_gram164_run0 :=
  box12112_28_gram164_run0_eq

private def box12112_28_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram164_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram164_left : Option (Grid 12) := box12112_28_gram164_leftRows.map Grid.ofRows
private theorem box12112_28_gram164_left_eq : splitChild? row12112Orientation.signs box12112_28_gram164_run0 0 0 2 3 (47138781770448) false = box12112_28_gram164_left := by decide +kernel

private def box12112_28_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram164_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram164_right : Option (Grid 12) := box12112_28_gram164_rightRows.map Grid.ofRows
private theorem box12112_28_gram164_right_eq : splitChild? row12112Orientation.signs box12112_28_gram164_run0 0 0 2 3 (47138781770448) true = box12112_28_gram164_right := by decide +kernel

private def box12112_28_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram164_left.bind (run row12112Orientation.signs 11 0x21b7b1a57283b563b26353825182b372653281322130))).map Grid.toRows)
private def box12112_28_gram165_run0 : Option (Grid 12) := box12112_28_gram165_run0Rows.map Grid.ofRows
private theorem box12112_28_gram165_run0_eq : (box12112_28_gram164_left.bind (run row12112Orientation.signs 11 0x21b7b1a57283b563b26353825182b372653281322130)) = box12112_28_gram165_run0 := by decide +kernel

private theorem box12112_28_gram165_run : box12112_28_gram164_left.bind (run row12112Orientation.signs 11 0x21b7b1a57283b563b26353825182b372653281322130) = box12112_28_gram165_run0 :=
  box12112_28_gram165_run0_eq

def box12112_28_gram165 : Tree 12 := .close 11 0x21b7b1a57283b563b26353825182b372653281322130
private theorem box12112_28_gram165_checked : box12112_28_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram164_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram165_run (by decide +kernel)

private def box12112_28_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram164_right.bind (run row12112Orientation.signs 20 0x316061b7b1a5a194b563a982538291825182b3726532b13281327132513260329271a251a8212130))).map Grid.toRows)
private def box12112_28_gram166_run0 : Option (Grid 12) := box12112_28_gram166_run0Rows.map Grid.ofRows
private theorem box12112_28_gram166_run0_eq : (box12112_28_gram164_right.bind (run row12112Orientation.signs 20 0x316061b7b1a5a194b563a982538291825182b3726532b13281327132513260329271a251a8212130)) = box12112_28_gram166_run0 := by decide +kernel

private theorem box12112_28_gram166_run : box12112_28_gram164_right.bind (run row12112Orientation.signs 20 0x316061b7b1a5a194b563a982538291825182b3726532b13281327132513260329271a251a8212130) = box12112_28_gram166_run0 :=
  box12112_28_gram166_run0_eq

def box12112_28_gram166 : Tree 12 := .close 20 0x316061b7b1a5a194b563a982538291825182b3726532b13281327132513260329271a251a8212130
private theorem box12112_28_gram166_checked : box12112_28_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram166_run (by decide +kernel)

def box12112_28_gram164 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372a251a194b2639172713251329286b376b16576837283538286328132 2 3 (47138781770448) box12112_28_gram165 box12112_28_gram166
private theorem box12112_28_gram164_checked : box12112_28_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram162_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram164_run box12112_28_gram164_left_eq box12112_28_gram164_right_eq box12112_28_gram165_checked box12112_28_gram166_checked

def box12112_28_gram162 : Tree 12 := .split 6 0x936292718673816386326132 2 8 (-129297170374098) box12112_28_gram163 box12112_28_gram164
private theorem box12112_28_gram162_checked : box12112_28_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram161_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram162_run box12112_28_gram162_left_eq box12112_28_gram162_right_eq box12112_28_gram163_checked box12112_28_gram164_checked

private def box12112_28_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram161_right.bind (run row12112Orientation.signs 5 0x81638632867376326132))).map Grid.toRows)
private def box12112_28_gram167_run0 : Option (Grid 12) := box12112_28_gram167_run0Rows.map Grid.ofRows
private theorem box12112_28_gram167_run0_eq : (box12112_28_gram161_right.bind (run row12112Orientation.signs 5 0x81638632867376326132)) = box12112_28_gram167_run0 := by decide +kernel

private theorem box12112_28_gram167_run : box12112_28_gram161_right.bind (run row12112Orientation.signs 5 0x81638632867376326132) = box12112_28_gram167_run0 :=
  box12112_28_gram167_run0_eq

private def box12112_28_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram167_run0 0 0 2 8 (-129297170374098) false).map Grid.toRows)
private def box12112_28_gram167_left : Option (Grid 12) := box12112_28_gram167_leftRows.map Grid.ofRows
private theorem box12112_28_gram167_left_eq : splitChild? row12112Orientation.signs box12112_28_gram167_run0 0 0 2 8 (-129297170374098) false = box12112_28_gram167_left := by decide +kernel

private def box12112_28_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram167_run0 0 0 2 8 (-129297170374098) true).map Grid.toRows)
private def box12112_28_gram167_right : Option (Grid 12) := box12112_28_gram167_rightRows.map Grid.ofRows
private theorem box12112_28_gram167_right_eq : splitChild? row12112Orientation.signs box12112_28_gram167_run0 0 0 2 8 (-129297170374098) true = box12112_28_gram167_right := by decide +kernel

private def box12112_28_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram167_left.bind (run row12112Orientation.signs 6 0x849191729286728386328132))).map Grid.toRows)
private def box12112_28_gram168_run0 : Option (Grid 12) := box12112_28_gram168_run0Rows.map Grid.ofRows
private theorem box12112_28_gram168_run0_eq : (box12112_28_gram167_left.bind (run row12112Orientation.signs 6 0x849191729286728386328132)) = box12112_28_gram168_run0 := by decide +kernel

private theorem box12112_28_gram168_run : box12112_28_gram167_left.bind (run row12112Orientation.signs 6 0x849191729286728386328132) = box12112_28_gram168_run0 :=
  box12112_28_gram168_run0_eq

private def box12112_28_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram168_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram168_left : Option (Grid 12) := box12112_28_gram168_leftRows.map Grid.ofRows
private theorem box12112_28_gram168_left_eq : splitChild? row12112Orientation.signs box12112_28_gram168_run0 0 0 2 3 (47138781770448) false = box12112_28_gram168_left := by decide +kernel

private def box12112_28_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram168_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram168_right : Option (Grid 12) := box12112_28_gram168_rightRows.map Grid.ofRows
private theorem box12112_28_gram168_right_eq : splitChild? row12112Orientation.signs box12112_28_gram168_run0 0 0 2 3 (47138781770448) true = box12112_28_gram168_right := by decide +kernel

private def box12112_28_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram168_left.bind (run row12112Orientation.signs 18 0x864184906480849140819071908691838063936290628632813261327032603292712130))).map Grid.toRows)
private def box12112_28_gram169_run0 : Option (Grid 12) := box12112_28_gram169_run0Rows.map Grid.ofRows
private theorem box12112_28_gram169_run0_eq : (box12112_28_gram168_left.bind (run row12112Orientation.signs 18 0x864184906480849140819071908691838063936290628632813261327032603292712130)) = box12112_28_gram169_run0 := by decide +kernel

private theorem box12112_28_gram169_run : box12112_28_gram168_left.bind (run row12112Orientation.signs 18 0x864184906480849140819071908691838063936290628632813261327032603292712130) = box12112_28_gram169_run0 :=
  box12112_28_gram169_run0_eq

def box12112_28_gram169 : Tree 12 := .close 18 0x864184906480849140819071908691838063936290628632813261327032603292712130
private theorem box12112_28_gram169_checked : box12112_28_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram168_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram169_run (by decide +kernel)

private def box12112_28_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram168_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927181969286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_28_gram170_run0 : Option (Grid 12) := box12112_28_gram170_run0Rows.map Grid.ofRows
private theorem box12112_28_gram170_run0_eq : (box12112_28_gram168_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927181969286728391839362863281327132613292712130)) = box12112_28_gram170_run0 := by decide +kernel

private theorem box12112_28_gram170_run : box12112_28_gram168_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927181969286728391839362863281327132613292712130) = box12112_28_gram170_run0 :=
  box12112_28_gram170_run0_eq

def box12112_28_gram170 : Tree 12 := .close 17 0x61846483869284914391927181969286728391839362863281327132613292712130
private theorem box12112_28_gram170_checked : box12112_28_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram168_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram170_run (by decide +kernel)

def box12112_28_gram168 : Tree 12 := .split 6 0x849191729286728386328132 2 3 (47138781770448) box12112_28_gram169 box12112_28_gram170
private theorem box12112_28_gram168_checked : box12112_28_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram167_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram168_run box12112_28_gram168_left_eq box12112_28_gram168_right_eq box12112_28_gram169_checked box12112_28_gram170_checked

private def box12112_28_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram167_right.bind (run row12112Orientation.signs 32 0xb1a5a182a25151bab1a5b563a182b372b132a25151baa8b5b1a5a285b873b563b263a182b372b832b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b276b16576837283538286328132))).map Grid.toRows)
private def box12112_28_gram171_run0 : Option (Grid 12) := box12112_28_gram171_run0Rows.map Grid.ofRows
private theorem box12112_28_gram171_run0_eq : (box12112_28_gram167_right.bind (run row12112Orientation.signs 32 0xb1a5a182a25151bab1a5b563a182b372b132a25151baa8b5b1a5a285b873b563b263a182b372b832b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b276b16576837283538286328132)) = box12112_28_gram171_run0 := by decide +kernel

private def box12112_28_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram171_run0.bind (run row12112Orientation.signs 12 0xb1a5a182a25151bab1a5b563a182b372b132a25151baa8b5))).map Grid.toRows)
private def box12112_28_gram171_run32 : Option (Grid 12) := box12112_28_gram171_run32Rows.map Grid.ofRows
private theorem box12112_28_gram171_run32_eq : (box12112_28_gram171_run0.bind (run row12112Orientation.signs 12 0xb1a5a182a25151bab1a5b563a182b372b132a25151baa8b5)) = box12112_28_gram171_run32 := by decide +kernel

private theorem box12112_28_gram171_run : box12112_28_gram167_right.bind (run row12112Orientation.signs 44 0xb1a5a182a25151bab1a5b563a182b372b132a25151baa8b5b1a5a285b873b563b263a182b372b832b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b276b16576837283538286328132) = box12112_28_gram171_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a5a182a25151bab1a5b563a182b372b132a25151baa8b5b1a5a285b873b563b263a182b372b832b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b276b16576837283538286328132 box12112_28_gram171_run0_eq (box12112_28_gram171_run32_eq)

def box12112_28_gram171 : Tree 12 := .close 44 0xb1a5a182a25151bab1a5b563a182b372b132a25151baa8b5b1a5a285b873b563b263a182b372b832b132a8b5b873b563b263b372b832b263b372a251a194b2639182b372653251329286b276b16576837283538286328132
private theorem box12112_28_gram171_checked : box12112_28_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram167_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram171_run (by decide +kernel)

def box12112_28_gram167 : Tree 12 := .split 5 0x81638632867376326132 2 8 (-129297170374098) box12112_28_gram168 box12112_28_gram171
private theorem box12112_28_gram167_checked : box12112_28_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram161_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram167_run box12112_28_gram167_left_eq box12112_28_gram167_right_eq box12112_28_gram168_checked box12112_28_gram171_checked

def box12112_28_gram161 : Tree 12 := .split 4 0x71327283b2632130 3 6 (-37853415446960) box12112_28_gram162 box12112_28_gram167
private theorem box12112_28_gram161_checked : box12112_28_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram161_run box12112_28_gram161_left_eq box12112_28_gram161_right_eq box12112_28_gram162_checked box12112_28_gram167_checked

def box12112_28_gram149 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram150 box12112_28_gram161
theorem box12112_28_gram149_checked : box12112_28_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram149_run box12112_28_gram149_left_eq box12112_28_gram149_right_eq box12112_28_gram150_checked box12112_28_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
