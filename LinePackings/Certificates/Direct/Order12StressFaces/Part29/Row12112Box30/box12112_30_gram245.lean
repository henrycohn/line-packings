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
private theorem box12112_30_gram245_run : box12112_30_gram197_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram197_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram197_right

private def box12112_30_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram197_right 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram245_left : Option (Grid 12) := box12112_30_gram245_leftRows.map Grid.ofRows
private theorem box12112_30_gram245_left_eq : splitChild? row12112Orientation.signs box12112_30_gram197_right 0 0 2 3 (41831480650853) false = box12112_30_gram245_left := by decide +kernel

private def box12112_30_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram197_right 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram245_right : Option (Grid 12) := box12112_30_gram245_rightRows.map Grid.ofRows
private theorem box12112_30_gram245_right_eq : splitChild? row12112Orientation.signs box12112_30_gram197_right 0 0 2 3 (41831480650853) true = box12112_30_gram245_right := by decide +kernel

private def box12112_30_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram245_left.bind (run row12112Orientation.signs 10 0xb2768163863276324210b1657283865265322130))).map Grid.toRows)
private def box12112_30_gram246_run0 : Option (Grid 12) := box12112_30_gram246_run0Rows.map Grid.ofRows
private theorem box12112_30_gram246_run0_eq : (box12112_30_gram245_left.bind (run row12112Orientation.signs 10 0xb2768163863276324210b1657283865265322130)) = box12112_30_gram246_run0 := by decide +kernel

private theorem box12112_30_gram246_run : box12112_30_gram245_left.bind (run row12112Orientation.signs 10 0xb2768163863276324210b1657283865265322130) = box12112_30_gram246_run0 :=
  box12112_30_gram246_run0_eq

private def box12112_30_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram246_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram246_left : Option (Grid 12) := box12112_30_gram246_leftRows.map Grid.ofRows
private theorem box12112_30_gram246_left_eq : splitChild? row12112Orientation.signs box12112_30_gram246_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram246_left := by decide +kernel

private def box12112_30_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram246_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram246_right : Option (Grid 12) := box12112_30_gram246_rightRows.map Grid.ofRows
private theorem box12112_30_gram246_right_eq : splitChild? row12112Orientation.signs box12112_30_gram246_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram246_right := by decide +kernel

private def box12112_30_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram246_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372))).map Grid.toRows)
private def box12112_30_gram247_run0 : Option (Grid 12) := box12112_30_gram247_run0Rows.map Grid.ofRows
private theorem box12112_30_gram247_run0_eq : (box12112_30_gram246_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372)) = box12112_30_gram247_run0 := by decide +kernel

private theorem box12112_30_gram247_run : box12112_30_gram246_left.bind (run row12112Orientation.signs 4 0xb263b372b263b372) = box12112_30_gram247_run0 :=
  box12112_30_gram247_run0_eq

private def box12112_30_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram247_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram247_left : Option (Grid 12) := box12112_30_gram247_leftRows.map Grid.ofRows
private theorem box12112_30_gram247_left_eq : splitChild? row12112Orientation.signs box12112_30_gram247_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram247_left := by decide +kernel

private def box12112_30_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram247_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram247_right : Option (Grid 12) := box12112_30_gram247_rightRows.map Grid.ofRows
private theorem box12112_30_gram247_right_eq : splitChild? row12112Orientation.signs box12112_30_gram247_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram247_right := by decide +kernel

private def box12112_30_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram247_left.bind (run row12112Orientation.signs 15 0xa285a8b5b873b563b263b3729283b263b372936265329286728353828632))).map Grid.toRows)
private def box12112_30_gram248_run0 : Option (Grid 12) := box12112_30_gram248_run0Rows.map Grid.ofRows
private theorem box12112_30_gram248_run0_eq : (box12112_30_gram247_left.bind (run row12112Orientation.signs 15 0xa285a8b5b873b563b263b3729283b263b372936265329286728353828632)) = box12112_30_gram248_run0 := by decide +kernel

private theorem box12112_30_gram248_run : box12112_30_gram247_left.bind (run row12112Orientation.signs 15 0xa285a8b5b873b563b263b3729283b263b372936265329286728353828632) = box12112_30_gram248_run0 :=
  box12112_30_gram248_run0_eq

private def box12112_30_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram248_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram248_left : Option (Grid 12) := box12112_30_gram248_leftRows.map Grid.ofRows
private theorem box12112_30_gram248_left_eq : splitChild? row12112Orientation.signs box12112_30_gram248_run0 0 0 2 3 (35853926302227) false = box12112_30_gram248_left := by decide +kernel

private def box12112_30_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram248_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram248_right : Option (Grid 12) := box12112_30_gram248_rightRows.map Grid.ofRows
private theorem box12112_30_gram248_right_eq : splitChild? row12112Orientation.signs box12112_30_gram248_run0 0 0 2 3 (35853926302227) true = box12112_30_gram248_right := by decide +kernel

private def box12112_30_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram248_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b832753265327283b26381635382b372b13261322130))).map Grid.toRows)
private def box12112_30_gram249_run0 : Option (Grid 12) := box12112_30_gram249_run0Rows.map Grid.ofRows
private theorem box12112_30_gram249_run0_eq : (box12112_30_gram248_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b832753265327283b26381635382b372b13261322130)) = box12112_30_gram249_run0 := by decide +kernel

private theorem box12112_30_gram249_run : box12112_30_gram248_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b832753265327283b26381635382b372b13261322130) = box12112_30_gram249_run0 :=
  box12112_30_gram249_run0_eq

def box12112_30_gram249 : Tree 12 := .close 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b832753265327283b26381635382b372b13261322130
private theorem box12112_30_gram249_checked : box12112_30_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram248_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram249_run (by decide +kernel)

private def box12112_30_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram248_right.bind (run row12112Orientation.signs 19 0xb1a5a194b563b3726532b132918672839183b2635382b3729362a15286328132613251322130))).map Grid.toRows)
private def box12112_30_gram250_run0 : Option (Grid 12) := box12112_30_gram250_run0Rows.map Grid.ofRows
private theorem box12112_30_gram250_run0_eq : (box12112_30_gram248_right.bind (run row12112Orientation.signs 19 0xb1a5a194b563b3726532b132918672839183b2635382b3729362a15286328132613251322130)) = box12112_30_gram250_run0 := by decide +kernel

private theorem box12112_30_gram250_run : box12112_30_gram248_right.bind (run row12112Orientation.signs 19 0xb1a5a194b563b3726532b132918672839183b2635382b3729362a15286328132613251322130) = box12112_30_gram250_run0 :=
  box12112_30_gram250_run0_eq

def box12112_30_gram250 : Tree 12 := .close 19 0xb1a5a194b563b3726532b132918672839183b2635382b3729362a15286328132613251322130
private theorem box12112_30_gram250_checked : box12112_30_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram248_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram250_run (by decide +kernel)

def box12112_30_gram248 : Tree 12 := .split 15 0xa285a8b5b873b563b263b3729283b263b372936265329286728353828632 2 3 (35853926302227) box12112_30_gram249 box12112_30_gram250
private theorem box12112_30_gram248_checked : box12112_30_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram248_run box12112_30_gram248_left_eq box12112_30_gram248_right_eq box12112_30_gram249_checked box12112_30_gram250_checked

private def box12112_30_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram247_right.bind (run row12112Orientation.signs 31 0x51baa1b8b1a4b453431054baa182b432b13242514031431054969586a8b5a265b873b563b263b372b832653251324031b263b37243817283538286328132))).map Grid.toRows)
private def box12112_30_gram251_run0 : Option (Grid 12) := box12112_30_gram251_run0Rows.map Grid.ofRows
private theorem box12112_30_gram251_run0_eq : (box12112_30_gram247_right.bind (run row12112Orientation.signs 31 0x51baa1b8b1a4b453431054baa182b432b13242514031431054969586a8b5a265b873b563b263b372b832653251324031b263b37243817283538286328132)) = box12112_30_gram251_run0 := by decide +kernel

private theorem box12112_30_gram251_run : box12112_30_gram247_right.bind (run row12112Orientation.signs 31 0x51baa1b8b1a4b453431054baa182b432b13242514031431054969586a8b5a265b873b563b263b372b832653251324031b263b37243817283538286328132) = box12112_30_gram251_run0 :=
  box12112_30_gram251_run0_eq

def box12112_30_gram251 : Tree 12 := .close 31 0x51baa1b8b1a4b453431054baa182b432b13242514031431054969586a8b5a265b873b563b263b372b832653251324031b263b37243817283538286328132
private theorem box12112_30_gram251_checked : box12112_30_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram251_run (by decide +kernel)

def box12112_30_gram247 : Tree 12 := .split 4 0xb263b372b263b372 2 8 (-130922616308686) box12112_30_gram248 box12112_30_gram251
private theorem box12112_30_gram247_checked : box12112_30_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram247_run box12112_30_gram247_left_eq box12112_30_gram247_right_eq box12112_30_gram248_checked box12112_30_gram251_checked

private def box12112_30_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram246_right.bind (run row12112Orientation.signs 14 0xb3726532b263b3725386b873b263b3726532b263b372b263b3728632))).map Grid.toRows)
private def box12112_30_gram252_run0 : Option (Grid 12) := box12112_30_gram252_run0Rows.map Grid.ofRows
private theorem box12112_30_gram252_run0_eq : (box12112_30_gram246_right.bind (run row12112Orientation.signs 14 0xb3726532b263b3725386b873b263b3726532b263b372b263b3728632)) = box12112_30_gram252_run0 := by decide +kernel

private theorem box12112_30_gram252_run : box12112_30_gram246_right.bind (run row12112Orientation.signs 14 0xb3726532b263b3725386b873b263b3726532b263b372b263b3728632) = box12112_30_gram252_run0 :=
  box12112_30_gram252_run0_eq

private def box12112_30_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram252_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram252_left : Option (Grid 12) := box12112_30_gram252_leftRows.map Grid.ofRows
private theorem box12112_30_gram252_left_eq : splitChild? row12112Orientation.signs box12112_30_gram252_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram252_left := by decide +kernel

private def box12112_30_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram252_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram252_right : Option (Grid 12) := box12112_30_gram252_rightRows.map Grid.ofRows
private theorem box12112_30_gram252_right_eq : splitChild? row12112Orientation.signs box12112_30_gram252_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram252_right := by decide +kernel

private def box12112_30_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram252_left.bind (run row12112Orientation.signs 11 0xa253a3b5a385b563b3726532a8b57283b5635382b832))).map Grid.toRows)
private def box12112_30_gram253_run0 : Option (Grid 12) := box12112_30_gram253_run0Rows.map Grid.ofRows
private theorem box12112_30_gram253_run0_eq : (box12112_30_gram252_left.bind (run row12112Orientation.signs 11 0xa253a3b5a385b563b3726532a8b57283b5635382b832)) = box12112_30_gram253_run0 := by decide +kernel

private theorem box12112_30_gram253_run : box12112_30_gram252_left.bind (run row12112Orientation.signs 11 0xa253a3b5a385b563b3726532a8b57283b5635382b832) = box12112_30_gram253_run0 :=
  box12112_30_gram253_run0_eq

private def box12112_30_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram253_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram253_left : Option (Grid 12) := box12112_30_gram253_leftRows.map Grid.ofRows
private theorem box12112_30_gram253_left_eq : splitChild? row12112Orientation.signs box12112_30_gram253_run0 0 0 2 3 (35853926302227) false = box12112_30_gram253_left := by decide +kernel

private def box12112_30_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram253_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram253_right : Option (Grid 12) := box12112_30_gram253_rightRows.map Grid.ofRows
private theorem box12112_30_gram253_right_eq : splitChild? row12112Orientation.signs box12112_30_gram253_run0 0 0 2 3 (35853926302227) true = box12112_30_gram253_right := by decide +kernel

private def box12112_30_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram253_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b56381635163a152b8326532b132613251322130))).map Grid.toRows)
private def box12112_30_gram254_run0 : Option (Grid 12) := box12112_30_gram254_run0Rows.map Grid.ofRows
private theorem box12112_30_gram254_run0_eq : (box12112_30_gram253_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b56381635163a152b8326532b132613251322130)) = box12112_30_gram254_run0 := by decide +kernel

private theorem box12112_30_gram254_run : box12112_30_gram253_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b873b56381635163a152b8326532b132613251322130) = box12112_30_gram254_run0 :=
  box12112_30_gram254_run0_eq

def box12112_30_gram254 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5b873b56381635163a152b8326532b132613251322130
private theorem box12112_30_gram254_checked : box12112_30_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram254_run (by decide +kernel)

private def box12112_30_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram253_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_30_gram255_run0 : Option (Grid 12) := box12112_30_gram255_run0Rows.map Grid.ofRows
private theorem box12112_30_gram255_run0_eq : (box12112_30_gram253_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_30_gram255_run0 := by decide +kernel

private theorem box12112_30_gram255_run : box12112_30_gram253_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_30_gram255_run0 :=
  box12112_30_gram255_run0_eq

def box12112_30_gram255 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_30_gram255_checked : box12112_30_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram253_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram255_run (by decide +kernel)

def box12112_30_gram253 : Tree 12 := .split 11 0xa253a3b5a385b563b3726532a8b57283b5635382b832 2 3 (35853926302227) box12112_30_gram254 box12112_30_gram255
private theorem box12112_30_gram253_checked : box12112_30_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram252_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram253_run box12112_30_gram253_left_eq box12112_30_gram253_right_eq box12112_30_gram254_checked box12112_30_gram255_checked

private def box12112_30_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram252_right.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132))).map Grid.toRows)
private def box12112_30_gram256_run0 : Option (Grid 12) := box12112_30_gram256_run0Rows.map Grid.ofRows
private theorem box12112_30_gram256_run0_eq : (box12112_30_gram252_right.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132)) = box12112_30_gram256_run0 := by decide +kernel

private theorem box12112_30_gram256_run : box12112_30_gram252_right.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132) = box12112_30_gram256_run0 :=
  box12112_30_gram256_run0_eq

def box12112_30_gram256 : Tree 12 := .close 18 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13251325386728386328132
private theorem box12112_30_gram256_checked : box12112_30_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram256_run (by decide +kernel)

def box12112_30_gram252 : Tree 12 := .split 14 0xb3726532b263b3725386b873b263b3726532b263b372b263b3728632 2 8 (-130922616308686) box12112_30_gram253 box12112_30_gram256
private theorem box12112_30_gram252_checked : box12112_30_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram246_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram252_run box12112_30_gram252_left_eq box12112_30_gram252_right_eq box12112_30_gram253_checked box12112_30_gram256_checked

def box12112_30_gram246 : Tree 12 := .split 10 0xb2768163863276324210b1657283865265322130 3 6 (-13386241291612) box12112_30_gram247 box12112_30_gram252
private theorem box12112_30_gram246_checked : box12112_30_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram246_run box12112_30_gram246_left_eq box12112_30_gram246_right_eq box12112_30_gram247_checked box12112_30_gram252_checked

private def box12112_30_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram245_right.bind (run row12112Orientation.signs 3 0x865251322130))).map Grid.toRows)
private def box12112_30_gram257_run0 : Option (Grid 12) := box12112_30_gram257_run0Rows.map Grid.ofRows
private theorem box12112_30_gram257_run0_eq : (box12112_30_gram245_right.bind (run row12112Orientation.signs 3 0x865251322130)) = box12112_30_gram257_run0 := by decide +kernel

private theorem box12112_30_gram257_run : box12112_30_gram245_right.bind (run row12112Orientation.signs 3 0x865251322130) = box12112_30_gram257_run0 :=
  box12112_30_gram257_run0_eq

private def box12112_30_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram257_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram257_left : Option (Grid 12) := box12112_30_gram257_leftRows.map Grid.ofRows
private theorem box12112_30_gram257_left_eq : splitChild? row12112Orientation.signs box12112_30_gram257_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram257_left := by decide +kernel

private def box12112_30_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram257_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram257_right : Option (Grid 12) := box12112_30_gram257_rightRows.map Grid.ofRows
private theorem box12112_30_gram257_right_eq : splitChild? row12112Orientation.signs box12112_30_gram257_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram257_right := by decide +kernel

private def box12112_30_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram257_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_30_gram258_run0 : Option (Grid 12) := box12112_30_gram258_run0Rows.map Grid.ofRows
private theorem box12112_30_gram258_run0_eq : (box12112_30_gram257_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_30_gram258_run0 := by decide +kernel

private theorem box12112_30_gram258_run : box12112_30_gram257_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_30_gram258_run0 :=
  box12112_30_gram258_run0_eq

private def box12112_30_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram258_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram258_left : Option (Grid 12) := box12112_30_gram258_leftRows.map Grid.ofRows
private theorem box12112_30_gram258_left_eq : splitChild? row12112Orientation.signs box12112_30_gram258_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram258_left := by decide +kernel

private def box12112_30_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram258_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram258_right : Option (Grid 12) := box12112_30_gram258_rightRows.map Grid.ofRows
private theorem box12112_30_gram258_right_eq : splitChild? row12112Orientation.signs box12112_30_gram258_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram258_right := by decide +kernel

private def box12112_30_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram258_left.bind (run row12112Orientation.signs 5 0x72837285753275217283))).map Grid.toRows)
private def box12112_30_gram259_run0 : Option (Grid 12) := box12112_30_gram259_run0Rows.map Grid.ofRows
private theorem box12112_30_gram259_run0_eq : (box12112_30_gram258_left.bind (run row12112Orientation.signs 5 0x72837285753275217283)) = box12112_30_gram259_run0 := by decide +kernel

private theorem box12112_30_gram259_run : box12112_30_gram258_left.bind (run row12112Orientation.signs 5 0x72837285753275217283) = box12112_30_gram259_run0 :=
  box12112_30_gram259_run0_eq

private def box12112_30_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram259_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram259_left : Option (Grid 12) := box12112_30_gram259_leftRows.map Grid.ofRows
private theorem box12112_30_gram259_left_eq : splitChild? row12112Orientation.signs box12112_30_gram259_run0 0 0 2 3 (47809034999479) false = box12112_30_gram259_left := by decide +kernel

private def box12112_30_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram259_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram259_right : Option (Grid 12) := box12112_30_gram259_rightRows.map Grid.ofRows
private theorem box12112_30_gram259_right_eq : splitChild? row12112Orientation.signs box12112_30_gram259_run0 0 0 2 3 (47809034999479) true = box12112_30_gram259_right := by decide +kernel

private def box12112_30_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram259_left.bind (run row12112Orientation.signs 22 0x321021b7b1a5b563b263b372a194b263b163b37291726532713251329286b276768372835382863261322130))).map Grid.toRows)
private def box12112_30_gram260_run0 : Option (Grid 12) := box12112_30_gram260_run0Rows.map Grid.ofRows
private theorem box12112_30_gram260_run0_eq : (box12112_30_gram259_left.bind (run row12112Orientation.signs 22 0x321021b7b1a5b563b263b372a194b263b163b37291726532713251329286b276768372835382863261322130)) = box12112_30_gram260_run0 := by decide +kernel

private theorem box12112_30_gram260_run : box12112_30_gram259_left.bind (run row12112Orientation.signs 22 0x321021b7b1a5b563b263b372a194b263b163b37291726532713251329286b276768372835382863261322130) = box12112_30_gram260_run0 :=
  box12112_30_gram260_run0_eq

def box12112_30_gram260 : Tree 12 := .close 22 0x321021b7b1a5b563b263b372a194b263b163b37291726532713251329286b276768372835382863261322130
private theorem box12112_30_gram260_checked : box12112_30_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram259_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram260_run (by decide +kernel)

private def box12112_30_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram259_right.bind (run row12112Orientation.signs 32 0x916464818690819690868491907186908196908681939183869293629062805270325032927190719286728391838673936290628632763281327132613270326032927150212130))).map Grid.toRows)
private def box12112_30_gram261_run0 : Option (Grid 12) := box12112_30_gram261_run0Rows.map Grid.ofRows
private theorem box12112_30_gram261_run0_eq : (box12112_30_gram259_right.bind (run row12112Orientation.signs 32 0x916464818690819690868491907186908196908681939183869293629062805270325032927190719286728391838673936290628632763281327132613270326032927150212130)) = box12112_30_gram261_run0 := by decide +kernel

private def box12112_30_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram261_run0.bind (run row12112Orientation.signs 4 0x9164648186908196))).map Grid.toRows)
private def box12112_30_gram261_run32 : Option (Grid 12) := box12112_30_gram261_run32Rows.map Grid.ofRows
private theorem box12112_30_gram261_run32_eq : (box12112_30_gram261_run0.bind (run row12112Orientation.signs 4 0x9164648186908196)) = box12112_30_gram261_run32 := by decide +kernel

private theorem box12112_30_gram261_run : box12112_30_gram259_right.bind (run row12112Orientation.signs 36 0x916464818690819690868491907186908196908681939183869293629062805270325032927190719286728391838673936290628632763281327132613270326032927150212130) = box12112_30_gram261_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x916464818690819690868491907186908196908681939183869293629062805270325032927190719286728391838673936290628632763281327132613270326032927150212130 box12112_30_gram261_run0_eq (box12112_30_gram261_run32_eq)

def box12112_30_gram261 : Tree 12 := .close 36 0x916464818690819690868491907186908196908681939183869293629062805270325032927190719286728391838673936290628632763281327132613270326032927150212130
private theorem box12112_30_gram261_checked : box12112_30_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram259_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram261_run (by decide +kernel)

def box12112_30_gram259 : Tree 12 := .split 5 0x72837285753275217283 2 3 (47809034999479) box12112_30_gram260 box12112_30_gram261
private theorem box12112_30_gram259_checked : box12112_30_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram258_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram259_run box12112_30_gram259_left_eq box12112_30_gram259_right_eq box12112_30_gram260_checked box12112_30_gram261_checked

private def box12112_30_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram258_right.bind (run row12112Orientation.signs 23 0xa285a8b5b873b563b263b372b832b263b372b263b372b2639182653271329286b376b16576837283816353828632))).map Grid.toRows)
private def box12112_30_gram262_run0 : Option (Grid 12) := box12112_30_gram262_run0Rows.map Grid.ofRows
private theorem box12112_30_gram262_run0_eq : (box12112_30_gram258_right.bind (run row12112Orientation.signs 23 0xa285a8b5b873b563b263b372b832b263b372b263b372b2639182653271329286b376b16576837283816353828632)) = box12112_30_gram262_run0 := by decide +kernel

private theorem box12112_30_gram262_run : box12112_30_gram258_right.bind (run row12112Orientation.signs 23 0xa285a8b5b873b563b263b372b832b263b372b263b372b2639182653271329286b376b16576837283816353828632) = box12112_30_gram262_run0 :=
  box12112_30_gram262_run0_eq

private def box12112_30_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram262_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram262_left : Option (Grid 12) := box12112_30_gram262_leftRows.map Grid.ofRows
private theorem box12112_30_gram262_left_eq : splitChild? row12112Orientation.signs box12112_30_gram262_run0 0 0 2 3 (47809034999479) false = box12112_30_gram262_left := by decide +kernel

private def box12112_30_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram262_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram262_right : Option (Grid 12) := box12112_30_gram262_rightRows.map Grid.ofRows
private theorem box12112_30_gram262_right_eq : splitChild? row12112Orientation.signs box12112_30_gram262_run0 0 0 2 3 (47809034999479) true = box12112_30_gram262_right := by decide +kernel

private def box12112_30_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram262_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130))).map Grid.toRows)
private def box12112_30_gram263_run0 : Option (Grid 12) := box12112_30_gram263_run0Rows.map Grid.ofRows
private theorem box12112_30_gram263_run0_eq : (box12112_30_gram262_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130)) = box12112_30_gram263_run0 := by decide +kernel

private theorem box12112_30_gram263_run : box12112_30_gram262_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130) = box12112_30_gram263_run0 :=
  box12112_30_gram263_run0_eq

def box12112_30_gram263 : Tree 12 := .close 16 0x21b7b1a5a1947283b563b263538291825182b372a15265328132713251322130
private theorem box12112_30_gram263_checked : box12112_30_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram262_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram263_run (by decide +kernel)

private def box12112_30_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram262_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram264_run0 : Option (Grid 12) := box12112_30_gram264_run0Rows.map Grid.ofRows
private theorem box12112_30_gram264_run0_eq : (box12112_30_gram262_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130)) = box12112_30_gram264_run0 := by decide +kernel

private theorem box12112_30_gram264_run : box12112_30_gram262_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130) = box12112_30_gram264_run0 :=
  box12112_30_gram264_run0_eq

def box12112_30_gram264 : Tree 12 := .close 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130
private theorem box12112_30_gram264_checked : box12112_30_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram264_run (by decide +kernel)

def box12112_30_gram262 : Tree 12 := .split 23 0xa285a8b5b873b563b263b372b832b263b372b263b372b2639182653271329286b376b16576837283816353828632 2 3 (47809034999479) box12112_30_gram263 box12112_30_gram264
private theorem box12112_30_gram262_checked : box12112_30_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram262_run box12112_30_gram262_left_eq box12112_30_gram262_right_eq box12112_30_gram263_checked box12112_30_gram264_checked

def box12112_30_gram258 : Tree 12 := .split 1 0x7263 2 8 (-130922616308686) box12112_30_gram259 box12112_30_gram262
private theorem box12112_30_gram258_checked : box12112_30_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram257_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram258_run box12112_30_gram258_left_eq box12112_30_gram258_right_eq box12112_30_gram259_checked box12112_30_gram262_checked

private def box12112_30_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram257_right.bind (run row12112Orientation.signs 3 0xb165b2637263))).map Grid.toRows)
private def box12112_30_gram265_run0 : Option (Grid 12) := box12112_30_gram265_run0Rows.map Grid.ofRows
private theorem box12112_30_gram265_run0_eq : (box12112_30_gram257_right.bind (run row12112Orientation.signs 3 0xb165b2637263)) = box12112_30_gram265_run0 := by decide +kernel

private theorem box12112_30_gram265_run : box12112_30_gram257_right.bind (run row12112Orientation.signs 3 0xb165b2637263) = box12112_30_gram265_run0 :=
  box12112_30_gram265_run0_eq

private def box12112_30_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram265_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram265_left : Option (Grid 12) := box12112_30_gram265_leftRows.map Grid.ofRows
private theorem box12112_30_gram265_left_eq : splitChild? row12112Orientation.signs box12112_30_gram265_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram265_left := by decide +kernel

private def box12112_30_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram265_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram265_right : Option (Grid 12) := box12112_30_gram265_rightRows.map Grid.ofRows
private theorem box12112_30_gram265_right_eq : splitChild? row12112Orientation.signs box12112_30_gram265_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram265_right := by decide +kernel

private def box12112_30_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram265_left.bind (run row12112Orientation.signs 7 0x8673763272837285753275217283))).map Grid.toRows)
private def box12112_30_gram266_run0 : Option (Grid 12) := box12112_30_gram266_run0Rows.map Grid.ofRows
private theorem box12112_30_gram266_run0_eq : (box12112_30_gram265_left.bind (run row12112Orientation.signs 7 0x8673763272837285753275217283)) = box12112_30_gram266_run0 := by decide +kernel

private theorem box12112_30_gram266_run : box12112_30_gram265_left.bind (run row12112Orientation.signs 7 0x8673763272837285753275217283) = box12112_30_gram266_run0 :=
  box12112_30_gram266_run0_eq

private def box12112_30_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram266_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram266_left : Option (Grid 12) := box12112_30_gram266_leftRows.map Grid.ofRows
private theorem box12112_30_gram266_left_eq : splitChild? row12112Orientation.signs box12112_30_gram266_run0 0 0 2 3 (47809034999479) false = box12112_30_gram266_left := by decide +kernel

private def box12112_30_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram266_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram266_right : Option (Grid 12) := box12112_30_gram266_rightRows.map Grid.ofRows
private theorem box12112_30_gram266_right_eq : splitChild? row12112Orientation.signs box12112_30_gram266_run0 0 0 2 3 (47809034999479) true = box12112_30_gram266_right := by decide +kernel

private def box12112_30_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram266_left.bind (run row12112Orientation.signs 32 0xb172b162713272b1b27161b7b1a5a1949183b563b263b163b372936276326532b1327132513292719286b376b27676837283918353829362863281327132613292712130))).map Grid.toRows)
private def box12112_30_gram267_run0 : Option (Grid 12) := box12112_30_gram267_run0Rows.map Grid.ofRows
private theorem box12112_30_gram267_run0_eq : (box12112_30_gram266_left.bind (run row12112Orientation.signs 32 0xb172b162713272b1b27161b7b1a5a1949183b563b263b163b372936276326532b1327132513292719286b376b27676837283918353829362863281327132613292712130)) = box12112_30_gram267_run0 := by decide +kernel

private def box12112_30_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram267_run0.bind (run row12112Orientation.signs 2 0xb172b162))).map Grid.toRows)
private def box12112_30_gram267_run32 : Option (Grid 12) := box12112_30_gram267_run32Rows.map Grid.ofRows
private theorem box12112_30_gram267_run32_eq : (box12112_30_gram267_run0.bind (run row12112Orientation.signs 2 0xb172b162)) = box12112_30_gram267_run32 := by decide +kernel

private theorem box12112_30_gram267_run : box12112_30_gram266_left.bind (run row12112Orientation.signs 34 0xb172b162713272b1b27161b7b1a5a1949183b563b263b163b372936276326532b1327132513292719286b376b27676837283918353829362863281327132613292712130) = box12112_30_gram267_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb172b162713272b1b27161b7b1a5a1949183b563b263b163b372936276326532b1327132513292719286b376b27676837283918353829362863281327132613292712130 box12112_30_gram267_run0_eq (box12112_30_gram267_run32_eq)

def box12112_30_gram267 : Tree 12 := .close 34 0xb172b162713272b1b27161b7b1a5a1949183b563b263b163b372936276326532b1327132513292719286b376b27676837283918353829362863281327132613292712130
private theorem box12112_30_gram267_checked : box12112_30_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram266_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram267_run (by decide +kernel)

private def box12112_30_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram266_right.bind (run row12112Orientation.signs 32 0x61946481849040819071403181969086918381639362906286328491439192719286918386739362815276325132703292719286728386738632763281327132613260322130))).map Grid.toRows)
private def box12112_30_gram268_run0 : Option (Grid 12) := box12112_30_gram268_run0Rows.map Grid.ofRows
private theorem box12112_30_gram268_run0_eq : (box12112_30_gram266_right.bind (run row12112Orientation.signs 32 0x61946481849040819071403181969086918381639362906286328491439192719286918386739362815276325132703292719286728386738632763281327132613260322130)) = box12112_30_gram268_run0 := by decide +kernel

private def box12112_30_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram268_run0.bind (run row12112Orientation.signs 3 0x619464818490))).map Grid.toRows)
private def box12112_30_gram268_run32 : Option (Grid 12) := box12112_30_gram268_run32Rows.map Grid.ofRows
private theorem box12112_30_gram268_run32_eq : (box12112_30_gram268_run0.bind (run row12112Orientation.signs 3 0x619464818490)) = box12112_30_gram268_run32 := by decide +kernel

private theorem box12112_30_gram268_run : box12112_30_gram266_right.bind (run row12112Orientation.signs 35 0x61946481849040819071403181969086918381639362906286328491439192719286918386739362815276325132703292719286728386738632763281327132613260322130) = box12112_30_gram268_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x61946481849040819071403181969086918381639362906286328491439192719286918386739362815276325132703292719286728386738632763281327132613260322130 box12112_30_gram268_run0_eq (box12112_30_gram268_run32_eq)

def box12112_30_gram268 : Tree 12 := .close 35 0x61946481849040819071403181969086918381639362906286328491439192719286918386739362815276325132703292719286728386738632763281327132613260322130
private theorem box12112_30_gram268_checked : box12112_30_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram268_run (by decide +kernel)

def box12112_30_gram266 : Tree 12 := .split 7 0x8673763272837285753275217283 2 3 (47809034999479) box12112_30_gram267 box12112_30_gram268
private theorem box12112_30_gram266_checked : box12112_30_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram266_run box12112_30_gram266_left_eq box12112_30_gram266_right_eq box12112_30_gram267_checked box12112_30_gram268_checked

private def box12112_30_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram265_right.bind (run row12112Orientation.signs 18 0xb372a285a8b5b873b563b263b372b263b372b2639182b372653281327132728353828152))).map Grid.toRows)
private def box12112_30_gram269_run0 : Option (Grid 12) := box12112_30_gram269_run0Rows.map Grid.ofRows
private theorem box12112_30_gram269_run0_eq : (box12112_30_gram265_right.bind (run row12112Orientation.signs 18 0xb372a285a8b5b873b563b263b372b263b372b2639182b372653281327132728353828152)) = box12112_30_gram269_run0 := by decide +kernel

private theorem box12112_30_gram269_run : box12112_30_gram265_right.bind (run row12112Orientation.signs 18 0xb372a285a8b5b873b563b263b372b263b372b2639182b372653281327132728353828152) = box12112_30_gram269_run0 :=
  box12112_30_gram269_run0_eq

private def box12112_30_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram269_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram269_left : Option (Grid 12) := box12112_30_gram269_leftRows.map Grid.ofRows
private theorem box12112_30_gram269_left_eq : splitChild? row12112Orientation.signs box12112_30_gram269_run0 0 0 2 3 (47809034999479) false = box12112_30_gram269_left := by decide +kernel

private def box12112_30_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram269_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram269_right : Option (Grid 12) := box12112_30_gram269_rightRows.map Grid.ofRows
private theorem box12112_30_gram269_right_eq : splitChild? row12112Orientation.signs box12112_30_gram269_run0 0 0 2 3 (47809034999479) true = box12112_30_gram269_right := by decide +kernel

private def box12112_30_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram269_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b26353825182a15265328132713251322130))).map Grid.toRows)
private def box12112_30_gram270_run0 : Option (Grid 12) := box12112_30_gram270_run0Rows.map Grid.ofRows
private theorem box12112_30_gram270_run0_eq : (box12112_30_gram269_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b26353825182a15265328132713251322130)) = box12112_30_gram270_run0 := by decide +kernel

private theorem box12112_30_gram270_run : box12112_30_gram269_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b26353825182a15265328132713251322130) = box12112_30_gram270_run0 :=
  box12112_30_gram270_run0_eq

def box12112_30_gram270 : Tree 12 := .close 13 0x21b7b1a57283b563b26353825182a15265328132713251322130
private theorem box12112_30_gram270_checked : box12112_30_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram269_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram270_run (by decide +kernel)

private def box12112_30_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram269_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram271_run0 : Option (Grid 12) := box12112_30_gram271_run0Rows.map Grid.ofRows
private theorem box12112_30_gram271_run0_eq : (box12112_30_gram269_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130)) = box12112_30_gram271_run0 := by decide +kernel

private theorem box12112_30_gram271_run : box12112_30_gram269_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130) = box12112_30_gram271_run0 :=
  box12112_30_gram271_run0_eq

def box12112_30_gram271 : Tree 12 := .close 13 0xb1a5a1949183b56353829362a1526532b1328132513292712130
private theorem box12112_30_gram271_checked : box12112_30_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram269_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram271_run (by decide +kernel)

def box12112_30_gram269 : Tree 12 := .split 18 0xb372a285a8b5b873b563b263b372b263b372b2639182b372653281327132728353828152 2 3 (47809034999479) box12112_30_gram270 box12112_30_gram271
private theorem box12112_30_gram269_checked : box12112_30_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram269_run box12112_30_gram269_left_eq box12112_30_gram269_right_eq box12112_30_gram270_checked box12112_30_gram271_checked

def box12112_30_gram265 : Tree 12 := .split 3 0xb165b2637263 2 8 (-130922616308686) box12112_30_gram266 box12112_30_gram269
private theorem box12112_30_gram265_checked : box12112_30_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram257_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram265_run box12112_30_gram265_left_eq box12112_30_gram265_right_eq box12112_30_gram266_checked box12112_30_gram269_checked

def box12112_30_gram257 : Tree 12 := .split 3 0x865251322130 3 6 (-13386241291612) box12112_30_gram258 box12112_30_gram265
private theorem box12112_30_gram257_checked : box12112_30_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram257_run box12112_30_gram257_left_eq box12112_30_gram257_right_eq box12112_30_gram258_checked box12112_30_gram265_checked

def box12112_30_gram245 : Tree 12 := .split 0 0x0 2 3 (41831480650853) box12112_30_gram246 box12112_30_gram257
theorem box12112_30_gram245_checked : box12112_30_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram245_run box12112_30_gram245_left_eq box12112_30_gram245_right_eq box12112_30_gram246_checked box12112_30_gram257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
